module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanath Kumar Vengaldas, Adarsh Reddy
   Muthyala, Bharath Chaitanya Konkati, P. Venkata Subba Reddy, "Integer Linear Programming
   Formulations for Triple and Quadruple Roman Domination Problems", arXiv:2305.00730 (v1),
   https://arxiv.org/abs/2305.00730v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00730.RomanVariants

/-!
# Section 3: Quadruple Roman Domination and ILP Formulations M4RDP-1, M4RDP-2, and M4RDP-3

Formalization of Section 3 (, , , ,
`ws-dmaa.tex:323–531`) of Vengaldas, Muthyala, Konkati, and Reddy, *Integer Linear Programming
Formulations for Triple and Quadruple Roman Domination Problems* (`arXiv:2305.00730v1`).

## Main declarations (in `namespace Papers.arxiv_2305_00730`)

- **Lemma 2 (`ws-dmaa.tex:469–474`)**:
  `isQuadrupleRomanDominatingFunction_replaceOneWithZero_of_adj_five`,
  `no_adj_one_five_of_isMinQuadrupleRomanDominatingFunction`.
- **Theorem 3 combinatorial reduction (`ws-dmaa.tex:476–502`)**:
  `one_le_neighborCountGe_two_of_eq_two`,
  `isQuadrupleRomanDominatingFunction_shiftOneToNeighbor_of_adj_four`,
  `isQuadrupleRomanDominatingFunction_replaceOneWithZero_of_two_ge_three`,
  `isQuadrupleRomanDominatingFunction_shiftOneToNeighbor_of_three_and_two`,
  `isQuadrupleRomanDominatingFunction_shiftOneToNeighbor_of_three_twos`,
  `exists_oneCount_lt_isQuadrupleRomanDominatingFunction_of_pos`,
  `exists_no_one_isQuadrupleRomanDominatingFunction_le`,
  `exists_no_one_isMinQuadrupleRomanDominatingFunction`,
  `quadrupleRomanDominationNumber_eq_sInf_no_one`.
- **ILP formulations M4RDP-1, M4RDP-2, and M4RDP-3 (–)**:
  `Papers.arxiv_2305_00730.M4RDP1Vars`, `Papers.arxiv_2305_00730.M4RDP2Vars`,
  `Papers.arxiv_2305_00730.IsM4RDP1Feasible`, `Papers.arxiv_2305_00730.IsM4RDP2Feasible`,
  `Papers.arxiv_2305_00730.IsM4RDP3Feasible`,
  `Papers.arxiv_2305_00730.isM4RDP1Feasible_iff_linear`,
  `Papers.arxiv_2305_00730.isM4RDP2Feasible_iff_linear`,
  `Papers.arxiv_2305_00730.isM4RDP3Feasible_iff_linear`,
  `Papers.arxiv_2305_00730.m4rdp1Opt`, `Papers.arxiv_2305_00730.m4rdp2Opt`,
  `Papers.arxiv_2305_00730.m4rdp3Opt`,
  `Papers.arxiv_2305_00730.m4rdp1Opt_eq_quadrupleRomanDominationNumber`,
  `Papers.arxiv_2305_00730.m4rdp2Opt_eq_quadrupleRomanDominationNumber`,
  `Papers.arxiv_2305_00730.m4rdp1Opt_eq_m4rdp2Opt`,
  `Papers.arxiv_2305_00730.five_le_vertexWeight_of_two_le_sum`,
  `Papers.arxiv_2305_00730.isM4RDP2Feasible_projectToS2`,
  `Papers.arxiv_2305_00730.M4RDP2Vars.objective_projectToS2_le`,
  `Papers.arxiv_2305_00730.m4rdp2Opt_eq_m4rdp3Opt`,
  `Papers.arxiv_2305_00730.m4rdp3Opt_eq_quadrupleRomanDominationNumber`,
  `Papers.arxiv_2305_00730.five_le_labelingWeight_of_isQuadrupleRomanDominatingFunction`,
  `Papers.arxiv_2305_00730.quadrupleRomanDominationNumber_complete_fin_three`,
  `Papers.arxiv_2305_00730.quadrupleRomanDominationNumber_complete_fin_four`.

## Source correspondence

-  (`ws-dmaa.tex:325–439`): M4RDP-1 variables, objective, and feasibility.
-  (`ws-dmaa.tex:440–503`): M4RDP-2, Lemma 2, and Theorem 3.
-  (`ws-dmaa.tex:504–531`): M4RDP-3 and equivalence
  $\gamma_{4R}''(G) = \gamma_{4R}(G)$.

## Formalization Notes

See `Papers/arxiv_2305_00730/LiteralILPErrata.lean` and `README.md#formalization-notes` for
the literal rational constraints (4b)–(4c), (5b), and (6b) together with compiling
counterexamples on connected graphs ($K_3$, $P_3$, and $K_4$).
-/

@[expose] public section

namespace Papers.arxiv_2305_00730

open SimpleGraph

/-! ### 1. Label-`1` Elimination for Quadruple Roman Dominating Functions -/

section EliminateOne

variable {V : Type*} [Fintype V]

private lemma dom_of_counts_eq {G : SimpleGraph V} {f g : V → ℕ}
    (hf : IsQuadrupleRomanDominatingFunction G f) {x : V}
    (hEq : ∀ k, 2 ≤ k → neighborCountEq G g x k = neighborCountEq G f x k)
    (hGe : ∀ k, 2 ≤ k → neighborCountGe G g x k = neighborCountGe G f x k) :
    (f x = 0 → 1 ≤ neighborCountEq G g x 5 ∨
      (1 ≤ neighborCountEq G g x 4 ∧ 2 ≤ neighborCountGe G g x 2) ∨
      2 ≤ neighborCountGe G g x 3 ∨ 4 ≤ neighborCountEq G g x 2 ∨
      (2 ≤ neighborCountEq G g x 2 ∧ 1 ≤ neighborCountEq G g x 3)) ∧
    (f x = 1 → 1 ≤ neighborCountGe G g x 4 ∨
      (1 ≤ neighborCountEq G g x 3 ∧ 2 ≤ neighborCountGe G g x 2) ∨ 3 ≤ neighborCountEq G g x 2) ∧
    (f x = 2 → 1 ≤ neighborCountGe G g x 3 ∨ 2 ≤ neighborCountEq G g x 2) ∧
    (f x = 3 → 1 ≤ neighborCountGe G g x 2) := by
  rw [hEq 5 (by decide), hEq 4 (by decide), hEq 3 (by decide), hEq 2 (by decide),
    hGe 4 (by decide), hGe 3 (by decide), hGe 2 (by decide)]
  exact ⟨hf.2.1 x, hf.2.2.1 x, hf.2.2.2.1 x, hf.2.2.2.2 x⟩

private lemma is4RDF_replace {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsQuadrupleRomanDominatingFunction G f) {v : V} (hv : f v = 1)
    (hv0 : 1 ≤ neighborCountEq G f v 5 ∨
      (1 ≤ neighborCountEq G f v 4 ∧ 2 ≤ neighborCountGe G f v 2) ∨
      2 ≤ neighborCountGe G f v 3 ∨ 4 ≤ neighborCountEq G f v 2 ∨
      (2 ≤ neighborCountEq G f v 2 ∧ 1 ≤ neighborCountEq G f v 3)) :
    IsQuadrupleRomanDominatingFunction G (replaceOneWithZero f v) := by
  refine ⟨fun x ↦ by by_cases h : x = v; · subst h; simp
                     · rw [replaceOneWithZero_of_ne f h]; exact hf.1 x, ?_⟩
  rw [← forall_and, ← forall_and, ← forall_and]; intro x
  by_cases hxv : x = v
  · subst hxv; simp only [replaceOneWithZero_self, zero_ne_one, OfNat.zero_ne_ofNat,
      IsEmpty.forall_iff, and_true, forall_true_left]
    have hE (k : ℕ) := neighborCountEq_replaceOneWithZero G hv x (k := k)
    have hG (k : ℕ) := neighborCountGe_replaceOneWithZero G hv x (k := k)
    rwa [hE 5 (by decide), hE 4 (by decide), hE 3 (by decide), hE 2 (by decide),
      hG 3 (by decide), hG 2 (by decide)]
  · rw [replaceOneWithZero_of_ne f hxv]
    exact dom_of_counts_eq hf (fun k hk ↦ neighborCountEq_replaceOneWithZero G hv x hk)
      (fun k hk ↦ neighborCountGe_replaceOneWithZero G hv x hk)

/-- Replacing $f(v) = 1$ by $0$ preserves the 4RDF property when $v$ has a neighbor of label $5$. -/
theorem isQuadrupleRomanDominatingFunction_replaceOneWithZero_of_adj_five {G : SimpleGraph V}
    {f : V → ℕ} (hf : IsQuadrupleRomanDominatingFunction G f) {v u : V} (hvu : G.Adj v u)
    (hv : f v = 1) (hu : f u = 5) : IsQuadrupleRomanDominatingFunction G (replaceOneWithZero f v) :=
  is4RDF_replace hf hv (Or.inl ((one_le_neighborCountEq_iff G f v 5).mpr ⟨u, hvu, hu⟩))

/-- No $\gamma_{4R}$-function assigns labels $1$ and $5$ to adjacent vertices. -/
theorem no_adj_one_five_of_isMinQuadrupleRomanDominatingFunction {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsMinQuadrupleRomanDominatingFunction G f) :
    ¬ ∃ v u : V, G.Adj v u ∧ f v = 1 ∧ f u = 5 := by
  rintro ⟨v, u, hvu, hv, hu⟩
  have hg := isQuadrupleRomanDominatingFunction_replaceOneWithZero_of_adj_five hf.1 hvu hv hu
  have hle := quadrupleRomanDominationNumber_le_of_isQuadrupleRomanDominatingFunction hg
  have hw := labelingWeight_replaceOneWithZero hv; have hmin := hf.2; omega

/-- Every vertex $w$ with $f(w) = 2$ under a 4RDF $f$ has a neighbor with label $\ge 2$. -/
lemma one_le_neighborCountGe_two_of_eq_two {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsQuadrupleRomanDominatingFunction G f) {w : V} (hw : f w = 2) :
    1 ≤ neighborCountGe G f w 2 := by
  rcases hf.2.2.2.1 w hw with h3 | h2
  · exact h3.trans (neighborCountGe_anti G f w (by decide : 2 ≤ 3))
  · exact (by decide : 1 ≤ 2).trans (h2.trans (neighborCountEq_le_neighborCountGe G f w le_rfl))

/-- Shifting label $1$ from $v$ to an adjacent vertex $u$ of label $4$ preserves 4RDF validity. -/
theorem isQuadrupleRomanDominatingFunction_shiftOneToNeighbor_of_adj_four {G : SimpleGraph V}
    {f : V → ℕ} (hf : IsQuadrupleRomanDominatingFunction G f) {v u : V} (hv : f v = 1)
    (hvu : G.Adj v u) (hu : f u = 4) :
    IsQuadrupleRomanDominatingFunction G (shiftOneToNeighbor f v u) := by
  have hu2 : 2 ≤ f u := (by omega); have huv : u ≠ v := (by intro h; subst h; omega)
  refine ⟨fun x ↦ by
    by_cases hxv : x = v; · subst hxv; simp
    · by_cases hxu : x = u; · subst hxu; rw [shiftOneToNeighbor_second f huv]; omega
      · rw [shiftOneToNeighbor_other f hxv hxu]; exact hf.1 x, ?_⟩
  rw [← forall_and, ← forall_and, ← forall_and]; intro x
  by_cases hxu : G.Adj x u
  · have hge {k : ℕ} := one_le_neighborCountGe_shiftOneToNeighbor_succ G hv hu2 hxu (k := k)
    exact ⟨fun _ ↦ Or.inl (by simpa [hu] using
      one_le_neighborCountEq_shiftOneToNeighbor_succ G hv hu2 hxu),
      fun _ ↦ Or.inl (hge (by omega)), fun _ ↦ Or.inl (hge (by omega)), fun _ ↦ hge (by omega)⟩
  · by_cases hxne : x = u
    · subst hxne; rw [shiftOneToNeighbor_second f huv]; omega
    · rw [shiftOneToNeighbor_other f (by rintro rfl; exact hxu hvu) hxne]
      exact dom_of_counts_eq hf
        (fun k hk ↦ neighborCountEq_shiftOneToNeighbor_of_not_adj G hv hu2 hxu hk)
        (fun k hk ↦ neighborCountGe_shiftOneToNeighbor_of_not_adj G hv hu2 hxu hk)

/-- Replacing $f(v) = 1$ by $0$ preserves 4RDF validity when $v$ has at least two neighbors of
label $\ge 3$. -/
theorem isQuadrupleRomanDominatingFunction_replaceOneWithZero_of_two_ge_three {G : SimpleGraph V}
    {f : V → ℕ} (hf : IsQuadrupleRomanDominatingFunction G f) {v : V} (hv : f v = 1)
    (h23 : 2 ≤ neighborCountGe G f v 3) :
    IsQuadrupleRomanDominatingFunction G (replaceOneWithZero f v) :=
  is4RDF_replace hf hv (Or.inr (Or.inr (Or.inl h23)))

private lemma is4RDF_shift_two {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsQuadrupleRomanDominatingFunction G f) {v u : V} (hv : f v = 1) (hu : f u = 2)
    (hv0 : 1 ≤ neighborCountEq G (shiftOneToNeighbor f v u) v 5 ∨
      (1 ≤ neighborCountEq G (shiftOneToNeighbor f v u) v 4 ∧
        2 ≤ neighborCountGe G (shiftOneToNeighbor f v u) v 2) ∨
      2 ≤ neighborCountGe G (shiftOneToNeighbor f v u) v 3 ∨
      4 ≤ neighborCountEq G (shiftOneToNeighbor f v u) v 2 ∨
      (2 ≤ neighborCountEq G (shiftOneToNeighbor f v u) v 2 ∧
        1 ≤ neighborCountEq G (shiftOneToNeighbor f v u) v 3)) :
    IsQuadrupleRomanDominatingFunction G (shiftOneToNeighbor f v u) := by
  have hu2 : 2 ≤ f u := (by omega); have huv : u ≠ v := (by intro h; subst h; omega)
  refine ⟨fun x ↦ by
    by_cases hxv : x = v; · subst hxv; simp
    · by_cases hxu : x = u; · subst hxu; rw [shiftOneToNeighbor_second f huv]; omega
      · rw [shiftOneToNeighbor_other f hxv hxu]; exact hf.1 x, ?_⟩
  rw [← forall_and, ← forall_and, ← forall_and]; intro x
  by_cases hxv : x = v
  · subst hxv; simp only [shiftOneToNeighbor_first, zero_ne_one, OfNat.zero_ne_ofNat,
      IsEmpty.forall_iff, and_true, forall_true_left]; exact hv0
  · by_cases hxu : x = u
    · subst hxu; rw [shiftOneToNeighbor_second f huv, hu]
      exact ⟨by omega, by omega, by omega,
        fun _ ↦ (one_le_neighborCountGe_two_of_eq_two hf hu).trans
        (neighborCountGe_le_shiftOneToNeighbor G hv hu2 x (by decide))⟩
    · rw [shiftOneToNeighbor_other f hxv hxu]
      by_cases hadj : G.Adj x u
      · have h13 : 1 ≤ neighborCountEq G (shiftOneToNeighbor f v u) x 3 :=
          (by simpa [hu] using one_le_neighborCountEq_shiftOneToNeighbor_succ G hv hu2 hadj)
        have hGe2 := neighborCountGe_le_shiftOneToNeighbor G hv hu2 x (k := 2) (by decide)
        have hGe3 := neighborCountGe_le_shiftOneToNeighbor G hv hu2 x (k := 3) (by decide)
        have hGe4 := neighborCountGe_le_shiftOneToNeighbor G hv hu2 x (k := 4) (by decide)
        have hge {k : ℕ} := one_le_neighborCountGe_shiftOneToNeighbor_succ G hv hu2 hadj (k := k)
        refine ⟨fun hx0 ↦ ?_, fun hx1 ↦ ?_, fun _ ↦ Or.inl (hge (by omega)), fun _ ↦ hge (by omega)⟩
        · have hEq2 : neighborCountEq G (shiftOneToNeighbor f v u) x 2 + 1 =
              neighborCountEq G f x 2 :=
            (by simpa [hu] using neighborCountEq_shiftOneToNeighbor_self_add_one G hv hu2 hadj)
          have hEq3 : neighborCountEq G (shiftOneToNeighbor f v u) x 3 =
              neighborCountEq G f x 3 + 1 :=
            (by simpa [hu] using neighborCountEq_shiftOneToNeighbor_succ G hv hu2 hadj)
          have hEq4 := neighborCountEq_shiftOneToNeighbor_of_ne G hv hu2 x (k := 4)
            (by decide) (by omega) (by omega)
          have hEq5 := neighborCountEq_shiftOneToNeighbor_of_ne G hv hu2 x (k := 5)
            (by decide) (by omega) (by omega)
          rcases hf.2.1 x hx0 with h5 | ⟨h4, hg2⟩ | hg3 | h24 | ⟨h22, h31⟩
          · exact Or.inl (hEq5.symm ▸ h5)
          · exact Or.inr (Or.inl ⟨hEq4.symm ▸ h4, hg2.trans hGe2⟩)
          · exact Or.inr (Or.inr (Or.inl (hg3.trans hGe3)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, h13⟩)))
          · exact Or.inr (Or.inr (Or.inl ((by omega : 2 ≤
              neighborCountEq G (shiftOneToNeighbor f v u) x 3).trans
              (neighborCountEq_le_neighborCountGe G _ x le_rfl))))
        · rcases hf.2.2.1 x hx1 with hg4 | ⟨_, hg2⟩ | h23
          · exact Or.inl (hg4.trans hGe4)
          · exact Or.inr (Or.inl ⟨h13, hg2.trans hGe2⟩)
          · exact Or.inr (Or.inl ⟨h13, ((by decide : 2 ≤ 3).trans
              (h23.trans (neighborCountEq_le_neighborCountGe G f x le_rfl))).trans hGe2⟩)
      · exact dom_of_counts_eq hf
          (fun k hk ↦ neighborCountEq_shiftOneToNeighbor_of_not_adj G hv hu2 hadj hk)
          (fun k hk ↦ neighborCountGe_shiftOneToNeighbor_of_not_adj G hv hu2 hadj hk)

/-- Shifting label $1$ from $v$ to an adjacent label-$2$ vertex $w$ preserves 4RDF validity when
$v$ has at least one neighbor of label $3$. -/
theorem isQuadrupleRomanDominatingFunction_shiftOneToNeighbor_of_three_and_two {G : SimpleGraph V}
    {f : V → ℕ} (hf : IsQuadrupleRomanDominatingFunction G f) {v w : V} (hv : f v = 1)
    (h3 : 1 ≤ neighborCountEq G f v 3) (hvw : G.Adj v w) (hw : f w = 2) :
    IsQuadrupleRomanDominatingFunction G (shiftOneToNeighbor f v w) := by
  refine is4RDF_shift_two hf hv hw
    (Or.inr (Or.inr (Or.inl ?_)))
  have hEq3 : neighborCountEq G (shiftOneToNeighbor f v w) v 3 = neighborCountEq G f v 3 + 1 :=
    (by simpa [hw] using neighborCountEq_shiftOneToNeighbor_succ G hv (by omega) hvw)
  exact (by omega : 2 ≤ neighborCountEq G (shiftOneToNeighbor f v w) v 3).trans
    (neighborCountEq_le_neighborCountGe G _ v le_rfl)

/-- Shifting label $1$ from $v$ to an adjacent label-$2$ vertex $y$ preserves 4RDF validity when
$v$ has at least three neighbors of label $2$. -/
theorem isQuadrupleRomanDominatingFunction_shiftOneToNeighbor_of_three_twos {G : SimpleGraph V}
    {f : V → ℕ} (hf : IsQuadrupleRomanDominatingFunction G f) {v y : V} (hv : f v = 1)
    (h2 : 3 ≤ neighborCountEq G f v 2) (hvy : G.Adj v y) (hy : f y = 2) :
    IsQuadrupleRomanDominatingFunction G (shiftOneToNeighbor f v y) := by
  refine is4RDF_shift_two hf hv hy
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_,
      by simpa [hy] using one_le_neighborCountEq_shiftOneToNeighbor_succ G hv (by omega) hvy⟩))))
  have hEq2 : neighborCountEq G (shiftOneToNeighbor f v y) v 2 + 1 = neighborCountEq G f v 2 :=
    (by simpa [hy] using neighborCountEq_shiftOneToNeighbor_self_add_one G hv (by omega) hvy)
  omega

/-- Single-step label-$1$ elimination decreasing `oneCount` without increasing `labelingWeight`. -/
theorem exists_oneCount_lt_isQuadrupleRomanDominatingFunction_of_pos {G : SimpleGraph V}
    {f : V → ℕ} (hf : IsQuadrupleRomanDominatingFunction G f) (hpos : 0 < oneCount f) :
    ∃ g : V → ℕ, IsQuadrupleRomanDominatingFunction G g ∧
      labelingWeight g ≤ labelingWeight f ∧ oneCount g < oneCount f := by
  obtain ⟨v, hv⟩ := exists_eq_one_of_oneCount_pos hpos
  have hrep (hg : IsQuadrupleRomanDominatingFunction G (replaceOneWithZero f v)) :
      ∃ g, IsQuadrupleRomanDominatingFunction G g ∧
        labelingWeight g ≤ labelingWeight f ∧ oneCount g < oneCount f :=
    ⟨_, hg, by have := labelingWeight_replaceOneWithZero hv; omega,
      by have := oneCount_replaceOneWithZero hv; omega⟩
  have hsh {u : V} (hu2 : 2 ≤ f u)
      (hg : IsQuadrupleRomanDominatingFunction G (shiftOneToNeighbor f v u)) :
      ∃ g, IsQuadrupleRomanDominatingFunction G g ∧
        labelingWeight g ≤ labelingWeight f ∧ oneCount g < oneCount f :=
    ⟨_, hg, by rw [labelingWeight_shiftOneToNeighbor hv (by rintro rfl; omega)],
      by have := oneCount_shiftOneToNeighbor hv hu2; omega⟩
  rcases hf.2.2.1 v hv with hge4 | ⟨h3, hge2⟩ | h23
  · obtain ⟨u, hvu, hfu4⟩ := (one_le_neighborCountGe_iff G f v 4).mp hge4; have hfu5 := hf.1 u
    rcases eq_or_lt_of_le hfu4 with h4 | h5
    · exact hsh (by omega)
        (isQuadrupleRomanDominatingFunction_shiftOneToNeighbor_of_adj_four hf hv hvu h4.symm)
    · exact hrep
        (isQuadrupleRomanDominatingFunction_replaceOneWithZero_of_adj_five hf hvu hv (by omega))
  · by_cases h2ge3 : 2 ≤ neighborCountGe G f v 3
    · exact hrep (isQuadrupleRomanDominatingFunction_replaceOneWithZero_of_two_ge_three hf hv h2ge3)
    · have hsplit : neighborCountEq G f v 2 + neighborCountGe G f v 3 =
          neighborCountGe G f v 2 := neighborCountEq_add_neighborCountGe_succ G f v 2
      obtain ⟨w, hvw, hfw⟩ := (one_le_neighborCountEq_iff G f v 2).mp (by omega)
      exact hsh (by omega)
        (isQuadrupleRomanDominatingFunction_shiftOneToNeighbor_of_three_and_two hf hv h3 hvw hfw)
  · obtain ⟨y, hvy, hfy⟩ := (one_le_neighborCountEq_iff G f v 2).mp ((by decide : 1 ≤ 3).trans h23)
    exact hsh (by omega)
      (isQuadrupleRomanDominatingFunction_shiftOneToNeighbor_of_three_twos hf hv h23 hvy hfy)

private lemma exists_no_one_aux {G : SimpleGraph V} :
    ∀ n : ℕ, ∀ {f : V → ℕ}, IsQuadrupleRomanDominatingFunction G f → oneCount f ≤ n →
      ∃ g : V → ℕ, IsQuadrupleRomanDominatingFunction G g ∧
        (∀ v, g v ≠ 1) ∧ labelingWeight g ≤ labelingWeight f
  | 0, f, hf, hn => ⟨f, hf, (oneCount_eq_zero_iff f).mp (Nat.eq_zero_of_le_zero hn), le_rfl⟩
  | n + 1, f, hf, hn => by
    by_cases h0 : oneCount f = 0; · exact ⟨f, hf, (oneCount_eq_zero_iff f).mp h0, le_rfl⟩
    · obtain ⟨g, hg, hgw, hgc⟩ :=
        exists_oneCount_lt_isQuadrupleRomanDominatingFunction_of_pos hf (Nat.pos_of_ne_zero h0)
      obtain ⟨h, hh, hh1, hhw⟩ := exists_no_one_aux n hg (by omega)
      exact ⟨h, hh, hh1, hhw.trans hgw⟩

/-- Every 4RDF $f$ admits a 4RDF $g$ avoiding label $1$ with $w(g) \le w(f)$. -/
theorem exists_no_one_isQuadrupleRomanDominatingFunction_le {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsQuadrupleRomanDominatingFunction G f) :
    ∃ g : V → ℕ, IsQuadrupleRomanDominatingFunction G g ∧
      (∀ v, g v ≠ 1) ∧ labelingWeight g ≤ labelingWeight f :=
  exists_no_one_aux (oneCount f) hf le_rfl

/-- Every finite graph $G$ admits a $\gamma_{4R}$-function avoiding label $1$. -/
theorem exists_no_one_isMinQuadrupleRomanDominatingFunction (G : SimpleGraph V) :
    ∃ g : V → ℕ, IsMinQuadrupleRomanDominatingFunction G g ∧ ∀ v, g v ≠ 1 := by
  obtain ⟨f, hf, hfw⟩ :=
    exists_isQuadrupleRomanDominatingFunction_eq_quadrupleRomanDominationNumber G
  obtain ⟨g, hg, hg1, hgw⟩ := exists_no_one_isQuadrupleRomanDominatingFunction_le hf
  have hle := quadrupleRomanDominationNumber_le_of_isQuadrupleRomanDominatingFunction hg
  exact ⟨g, ⟨hg, by omega⟩, hg1⟩

/-- $\gamma_{4R}(G)$ equals the minimum weight over all 4RDFs avoiding label $1$. -/
theorem quadrupleRomanDominationNumber_eq_sInf_no_one (G : SimpleGraph V) :
    quadrupleRomanDominationNumber G = sInf {w : ℕ | ∃ f : V → ℕ,
        IsQuadrupleRomanDominatingFunction G f ∧ (∀ v, f v ≠ 1) ∧ labelingWeight f = w} := by
  obtain ⟨g, ⟨hg, hgw⟩, hg1⟩ := exists_no_one_isMinQuadrupleRomanDominatingFunction G
  apply le_antisymm
  · refine le_csInf ⟨labelingWeight g, g, hg, hg1, rfl⟩ ?_
    rintro w ⟨f, hf, _, rfl⟩
    exact quadrupleRomanDominationNumber_le_of_isQuadrupleRomanDominatingFunction hf
  · rw [← hgw]; exact Nat.sInf_le ⟨g, hg, hg1, rfl⟩

end EliminateOne

/-! ### 2. ILP Formulations M4RDP-1, M4RDP-2, and M4RDP-3 -/

section ILPFormulations

variable {V : Type*}

/-- Decision variables $(p_v, q_v, r_v, s_v, t_v)_{v \in V}$ for M4RDP-1. -/
@[ext] structure M4RDP1Vars (V : Type*) where
  /-- Binary indicator $p_v$ for label $1$. -/ p : V → ℕ
  /-- Binary indicator $q_v$ for label $2$. -/ q : V → ℕ
  /-- Binary indicator $r_v$ for label $3$. -/ r : V → ℕ
  /-- Binary indicator $s_v$ for label $4$. -/ s : V → ℕ
  /-- Binary indicator $t_v$ for label $5$. -/ t : V → ℕ

/-- Vertex labeling $f(v) = p_v + 2 q_v + 3 r_v + 4 s_v + 5 t_v$ induced by `M4RDP1Vars V`. -/
def M4RDP1Vars.toLabeling (vars : M4RDP1Vars V) (v : V) : ℕ :=
  vars.p v + 2 * vars.q v + 3 * vars.r v + 4 * vars.s v + 5 * vars.t v

/-- Canonical M4RDP-1 indicator variables associated to a labeling $f$. -/
def M4RDP1Vars.ofLabeling (f : V → ℕ) : M4RDP1Vars V :=
  ⟨fun v ↦ if f v = 1 then 1 else 0, fun v ↦ if f v = 2 then 1 else 0,
    fun v ↦ if f v = 3 then 1 else 0, fun v ↦ if f v = 4 then 1 else 0,
    fun v ↦ if f v = 5 then 1 else 0⟩

lemma M4RDP1Vars.toLabeling_ofLabeling {f : V → ℕ} (hf : ∀ v, f v ≤ 5) :
    (M4RDP1Vars.ofLabeling f).toLabeling = f := by
  ext v; have := hf v; dsimp [M4RDP1Vars.toLabeling, M4RDP1Vars.ofLabeling]; split_ifs <;> omega

private lemma exclusive_var_iff {vars : M4RDP1Vars V} {u : V}
    (hex : vars.p u + vars.q u + vars.r u + vars.s u + vars.t u ≤ 1) :
    (vars.p u = 1 ↔ vars.toLabeling u = 1) ∧ (vars.q u = 1 ↔ vars.toLabeling u = 2) ∧
    (vars.r u = 1 ↔ vars.toLabeling u = 3) ∧ (vars.s u = 1 ↔ vars.toLabeling u = 4) ∧
    (vars.t u = 1 ↔ vars.toLabeling u = 5) ∧ (vars.t u + vars.s u = 1 ↔ 4 ≤ vars.toLabeling u) ∧
    (vars.t u + vars.s u + vars.r u = 1 ↔ 3 ≤ vars.toLabeling u) ∧
    (vars.t u + vars.s u + vars.q u + vars.r u = 1 ↔ 2 ≤ vars.toLabeling u) := by
  have hp : vars.p u = 0 ∨ vars.p u = 1 := (by omega)
  have hq : vars.q u = 0 ∨ vars.q u = 1 := (by omega)
  have hr : vars.r u = 0 ∨ vars.r u = 1 := (by omega)
  have hs : vars.s u = 0 ∨ vars.s u = 1 := (by omega)
  have ht : vars.t u = 0 ∨ vars.t u = 1 := (by omega)
  dsimp [M4RDP1Vars.toLabeling]; omega

/-- Decision variables $(q_v, r_v, s_v, t_v)_{v \in V}$ for M4RDP-2 and M4RDP-3. -/
@[ext] structure M4RDP2Vars (V : Type*) where
  /-- Binary indicator $q_v$ for label $2$. -/ q : V → ℕ
  /-- Binary indicator $r_v$ for label $3$. -/ r : V → ℕ
  /-- Binary indicator $s_v$ for label $4$. -/ s : V → ℕ
  /-- Binary indicator $t_v$ for label $5$. -/ t : V → ℕ

/-- Embed `M4RDP2Vars V` into `M4RDP1Vars V` by setting $p_v = 0$. -/
def M4RDP2Vars.toM4RDP1Vars (vars : M4RDP2Vars V) : M4RDP1Vars V :=
  ⟨fun _ ↦ 0, vars.q, vars.r, vars.s, vars.t⟩

@[simp] lemma M4RDP2Vars.toM4RDP1Vars_p (vars : M4RDP2Vars V) :
    vars.toM4RDP1Vars.p = fun _ ↦ 0 := rfl
@[simp] lemma M4RDP2Vars.toM4RDP1Vars_q (vars : M4RDP2Vars V) :
    vars.toM4RDP1Vars.q = vars.q := rfl
@[simp] lemma M4RDP2Vars.toM4RDP1Vars_r (vars : M4RDP2Vars V) :
    vars.toM4RDP1Vars.r = vars.r := rfl
@[simp] lemma M4RDP2Vars.toM4RDP1Vars_s (vars : M4RDP2Vars V) :
    vars.toM4RDP1Vars.s = vars.s := rfl
@[simp] lemma M4RDP2Vars.toM4RDP1Vars_t (vars : M4RDP2Vars V) :
    vars.toM4RDP1Vars.t = vars.t := rfl

/-- Vertex weight $H(v) = 2 q_v + 3 r_v + 4 s_v + 5 t_v$ in M4RDP-2 and M4RDP-3. -/
def M4RDP2Vars.vertexWeight (vars : M4RDP2Vars V) (v : V) : ℕ :=
  2 * vars.q v + 3 * vars.r v + 4 * vars.s v + 5 * vars.t v

lemma M4RDP2Vars.vertexWeight_def (vars : M4RDP2Vars V) (v : V) :
    vars.vertexWeight v = 2 * vars.q v + 3 * vars.r v + 4 * vars.s v + 5 * vars.t v := rfl

/-- Vertex labeling $f(v) = 2 q_v + 3 r_v + 4 s_v + 5 t_v$ induced by `vars : M4RDP2Vars V`. -/
def M4RDP2Vars.toLabeling (vars : M4RDP2Vars V) (v : V) : ℕ := vars.vertexWeight v

lemma M4RDP2Vars.toLabeling_def (vars : M4RDP2Vars V) (v : V) :
    vars.toLabeling v = vars.vertexWeight v := rfl

@[simp] lemma M4RDP2Vars.toLabeling_toM4RDP1Vars (vars : M4RDP2Vars V) :
    vars.toM4RDP1Vars.toLabeling = vars.toLabeling := by
  ext v; simp [M4RDP1Vars.toLabeling, M4RDP2Vars.toM4RDP1Vars, M4RDP2Vars.toLabeling,
    M4RDP2Vars.vertexWeight]

/-- Canonical M4RDP-2 indicator variables associated to a labeling $f$ avoiding label $1$. -/
def M4RDP2Vars.ofLabeling (f : V → ℕ) : M4RDP2Vars V :=
  ⟨fun v ↦ if f v = 2 then 1 else 0, fun v ↦ if f v = 3 then 1 else 0,
    fun v ↦ if f v = 4 then 1 else 0, fun v ↦ if f v = 5 then 1 else 0⟩

lemma M4RDP2Vars.toLabeling_ofLabeling {f : V → ℕ} (hf : ∀ v, f v ≤ 5) (h1 : ∀ v, f v ≠ 1) :
    (M4RDP2Vars.ofLabeling f).toLabeling = f := by
  ext v; have := hf v; have := h1 v
  dsimp [M4RDP2Vars.toLabeling, M4RDP2Vars.vertexWeight, M4RDP2Vars.ofLabeling]
  split_ifs <;> omega

/-- Any vertex $v$ where at least two binary variables in $(q_v, r_v, s_v, t_v)$ equal $1$ has
vertex weight between $5$ and $14$. -/
theorem five_le_vertexWeight_of_two_le_sum {vars : M4RDP2Vars V} {v : V}
    (hbin : vars.q v ≤ 1 ∧ vars.r v ≤ 1 ∧ vars.s v ≤ 1 ∧ vars.t v ≤ 1)
    (hsum : 2 ≤ vars.q v + vars.r v + vars.s v + vars.t v) :
    5 ≤ vars.vertexWeight v ∧ vars.vertexWeight v ≤ 14 := by
  dsimp [M4RDP2Vars.vertexWeight]; omega

/-- Project an M4RDP-3 assignment `vars : M4RDP2Vars V` into the M4RDP-2 feasible region $S_2$ by
replacing any vertex $v$ with $q_v + r_v + s_v + t_v \ge 2$ by $(0, 0, 0, 1)$ (label $5$). -/
def M4RDP2Vars.projectToS2 (vars : M4RDP2Vars V) : M4RDP2Vars V :=
  ⟨fun v ↦ if vars.q v + vars.r v + vars.s v + vars.t v ≤ 1 then vars.q v else 0,
    fun v ↦ if vars.q v + vars.r v + vars.s v + vars.t v ≤ 1 then vars.r v else 0,
    fun v ↦ if vars.q v + vars.r v + vars.s v + vars.t v ≤ 1 then vars.s v else 0,
    fun v ↦ if vars.q v + vars.r v + vars.s v + vars.t v ≤ 1 then vars.t v else 1⟩

variable [Fintype V]

/-- Open-neighborhood sum $\sum_{u \in N(v)} f(u)$ of a vertex quantity $f : V \to \mathbb{N}$. -/
noncomputable def neighborSum (G : SimpleGraph V) (f : V → ℕ) (v : V) : ℕ := by
  classical exact ∑ u ∈ Finset.univ.filter (fun u : V ↦ G.Adj v u), f u

lemma neighborSum_eq_sum_ite (G : SimpleGraph V) (f : V → ℕ) (v : V)
    [DecidablePred (G.Adj v)] :
    neighborSum G f v = ∑ u : V, if G.Adj v u then f u else 0 := by
  classical
  rw [neighborSum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun u _ ↦ by by_cases h : G.Adj v u <;> simp [h]

private lemma neighborSum_add (G : SimpleGraph V) (f g : V → ℕ) (v : V) :
    neighborSum G (fun u ↦ f u + g u) v = neighborSum G f v + neighborSum G g v := by
  classical exact Finset.sum_add_distrib

private lemma neighborSum_proj {G : SimpleGraph V} {vars : M4RDP2Vars V} {v : V}
    (hadj : ∀ u, G.Adj v u → vars.q u + vars.r u + vars.s u + vars.t u ≤ 1)
    (F : M4RDP2Vars V → V → ℕ)
    (hF : ∀ u, vars.q u + vars.r u + vars.s u + vars.t u ≤ 1 → F vars.projectToS2 u = F vars u) :
    neighborSum G (F vars.projectToS2) v = neighborSum G (F vars) v := by
  classical exact Finset.sum_congr rfl fun u hu ↦ hF u (hadj u (Finset.mem_filter.mp hu).2)

private lemma neighborSum_card (G : SimpleGraph V) {b : V → ℕ} (hb : ∀ u, b u ≤ 1)
    {P : V → Prop} (hP : ∀ u, b u = 1 ↔ P u) (v : V) : neighborSum G b v =
      (by classical exact (Finset.univ.filter fun u : V ↦ G.Adj v u ∧ P u).card) := by
  classical
  rw [neighborSum, Finset.card_eq_sum_ones,
    ← Finset.sum_subset (s₁ := Finset.univ.filter fun u : V ↦ G.Adj v u ∧ P u)
      (s₂ := Finset.univ.filter fun u : V ↦ G.Adj v u)]
  · exact Finset.sum_congr rfl fun u hu ↦ ((hP u).mpr (Finset.mem_filter.mp hu).2.2)
  · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu.1
  · intro u hu hnot; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hu hnot
    have hbu := hb u; have hne : b u ≠ 1 := fun h1 ↦ hnot hu ((hP u).mp h1); omega

private lemma neighborSum_countEq (G : SimpleGraph V) {b f : V → ℕ}
    (hb : ∀ u, b u ≤ 1) (v : V) (k : ℕ) (hP : ∀ u, b u = 1 ↔ f u = k) :
    neighborSum G b v = neighborCountEq G f v k := by
  rw [neighborSum_card G hb hP v, neighborCountEq_def]; congr 1; ext u; simp

private lemma neighborSum_countGe (G : SimpleGraph V) {b f : V → ℕ}
    (hb : ∀ u, b u ≤ 1) (v : V) (k : ℕ) (hP : ∀ u, b u = 1 ↔ k ≤ f u) :
    neighborSum G b v = neighborCountGe G f v k := by
  rw [neighborSum_card G hb hP v, neighborCountGe_def]; congr 1; ext u; simp

/-- Auxiliary indicator $x_v = 1$ if $\sum_{u \in N(v)} q_u \ge 1$ and $0$ otherwise. -/
noncomputable def M4RDP1Vars.xVal (G : SimpleGraph V) (vars : M4RDP1Vars V) (v : V) : ℕ :=
  if 1 ≤ neighborSum G vars.q v then 1 else 0

lemma M4RDP1Vars.xVal_def (G : SimpleGraph V) (vars : M4RDP1Vars V) (v : V) :
    vars.xVal G v = if 1 ≤ neighborSum G vars.q v then 1 else 0 := rfl

/-- Auxiliary indicator $y_v = 1$ if $\sum_{u \in N(v)} r_u \ge 1$ and $0$ otherwise. -/
noncomputable def M4RDP1Vars.yVal (G : SimpleGraph V) (vars : M4RDP1Vars V) (v : V) : ℕ :=
  if 1 ≤ neighborSum G vars.r v then 1 else 0

lemma M4RDP1Vars.yVal_def (G : SimpleGraph V) (vars : M4RDP1Vars V) (v : V) :
    vars.yVal G v = if 1 ≤ neighborSum G vars.r v then 1 else 0 := rfl

/-- Auxiliary indicator $z_v = 1$ if $\sum_{u \in N(v)} s_u \ge 1$ and $0$ otherwise. -/
noncomputable def M4RDP1Vars.zVal (G : SimpleGraph V) (vars : M4RDP1Vars V) (v : V) : ℕ :=
  if 1 ≤ neighborSum G vars.s v then 1 else 0

lemma M4RDP1Vars.zVal_def (G : SimpleGraph V) (vars : M4RDP1Vars V) (v : V) :
    vars.zVal G v = if 1 ≤ neighborSum G vars.s v then 1 else 0 := rfl

/-- Auxiliary indicator $a_v = 1$ if $\sum_{u \in N(v)} q_u \ge 2$ and $0$ otherwise. -/
noncomputable def M4RDP1Vars.aVal (G : SimpleGraph V) (vars : M4RDP1Vars V) (v : V) : ℕ :=
  if 2 ≤ neighborSum G vars.q v then 1 else 0

lemma M4RDP1Vars.aVal_def (G : SimpleGraph V) (vars : M4RDP1Vars V) (v : V) :
    vars.aVal G v = if 2 ≤ neighborSum G vars.q v then 1 else 0 := rfl

/-- Objective function $\sum_{v \in V} (p_v + 2 q_v + 3 r_v + 4 s_v + 5 t_v)$ of M4RDP-1. -/
def M4RDP1Vars.objective (vars : M4RDP1Vars V) : ℕ :=
  ∑ v : V, (vars.p v + 2 * vars.q v + 3 * vars.r v + 4 * vars.s v + 5 * vars.t v)

@[simp] lemma M4RDP1Vars.objective_eq_labelingWeight (vars : M4RDP1Vars V) :
    vars.objective = labelingWeight vars.toLabeling := rfl

/-- Objective function $\sum_{v \in V} (2 q_v + 3 r_v + 4 s_v + 5 t_v)$ of M4RDP-2 and M4RDP-3. -/
def M4RDP2Vars.objective (vars : M4RDP2Vars V) : ℕ := ∑ v : V, vars.vertexWeight v

lemma M4RDP2Vars.objective_def (vars : M4RDP2Vars V) :
    vars.objective = ∑ v : V, vars.vertexWeight v := rfl

@[simp] lemma M4RDP2Vars.objective_eq_labelingWeight (vars : M4RDP2Vars V) :
    vars.objective = labelingWeight vars.toLabeling := rfl

lemma M4RDP2Vars.objective_toM4RDP1Vars (vars : M4RDP2Vars V) :
    vars.toM4RDP1Vars.objective = vars.objective := by simp

/-- Integer-clause feasibility predicate for M4RDP-1. -/
def IsM4RDP1Feasible (G : SimpleGraph V) (vars : M4RDP1Vars V) : Prop :=
  (∀ v, vars.p v ≤ 1 ∧ vars.q v ≤ 1 ∧ vars.r v ≤ 1 ∧ vars.s v ≤ 1 ∧ vars.t v ≤ 1) ∧
  (∀ v, vars.p v + vars.q v + vars.r v + vars.s v + vars.t v ≤ 1) ∧
  (∀ v, 1 ≤ vars.p v + vars.q v + vars.r v + vars.s v + vars.t v ∨ 1 ≤ neighborSum G vars.t v ∨
    (vars.zVal G v = 1 ∧ 2 ≤ neighborSum G (fun u ↦ vars.t u + vars.s u + vars.q u + vars.r u) v) ∨
    2 ≤ neighborSum G (fun u ↦ vars.t u + vars.s u + vars.r u) v ∨ 4 ≤ neighborSum G vars.q v ∨
    (vars.aVal G v = 1 ∧ vars.yVal G v = 1)) ∧
  (∀ v, vars.p v = 1 → 1 ≤ neighborSum G (fun u ↦ vars.t u + vars.s u) v ∨
    (vars.yVal G v = 1 ∧ 2 ≤ neighborSum G (fun u ↦ vars.t u + vars.s u + vars.q u + vars.r u) v) ∨
    3 ≤ neighborSum G vars.q v) ∧
  (∀ v, 2 * vars.q v ≤
    2 * neighborSum G (fun u ↦ vars.t u + vars.s u + vars.r u) v + neighborSum G vars.q v) ∧
  (∀ v, vars.r v ≤ neighborSum G (fun u ↦ vars.t u + vars.s u + vars.q u + vars.r u) v)

/-- Pure linear integer inequality characterization of `IsM4RDP1Feasible`. -/
theorem isM4RDP1Feasible_iff_linear (G : SimpleGraph V) (vars : M4RDP1Vars V) :
    IsM4RDP1Feasible G vars ↔
      (∀ v, vars.p v ≤ 1 ∧ vars.q v ≤ 1 ∧ vars.r v ≤ 1 ∧ vars.s v ≤ 1 ∧ vars.t v ≤ 1) ∧
      (∀ v, vars.p v + vars.q v + vars.r v + vars.s v + vars.t v ≤ 1) ∧
      (∀ v, 4 ≤ 4 * (vars.p v + vars.q v + vars.r v + vars.s v + vars.t v) +
        (neighborSum G vars.q v + 2 * neighborSum G vars.r v + 3 * neighborSum G vars.s v +
          4 * neighborSum G vars.t v)) ∧
      (∀ v, 3 * vars.p v ≤ neighborSum G vars.q v + 2 * neighborSum G vars.r v +
        3 * neighborSum G vars.s v + 4 * neighborSum G vars.t v) ∧
      (∀ v, 2 * vars.q v ≤
        2 * neighborSum G (fun u ↦ vars.t u + vars.s u + vars.r u) v + neighborSum G vars.q v) ∧
      (∀ v, vars.r v ≤ neighborSum G (fun u ↦ vars.t u + vars.s u + vars.q u + vars.r u) v) := by
  refine and_congr_right fun hbin ↦ and_congr_right fun _ ↦
    and_congr (forall_congr' fun v ↦ ?_) (and_congr (forall_congr' fun v ↦ ?_) Iff.rfl)
  · have htsr : neighborSum G (fun u ↦ vars.t u + vars.s u + vars.r u) v =
        neighborSum G vars.t v + neighborSum G vars.s v + neighborSum G vars.r v := by
      rw [neighborSum_add, neighborSum_add]
    have htsqr : neighborSum G (fun u ↦ vars.t u + vars.s u + vars.q u + vars.r u) v =
        neighborSum G vars.t v + neighborSum G vars.s v + neighborSum G vars.q v +
          neighborSum G vars.r v := by
      rw [neighborSum_add, neighborSum_add, neighborSum_add]
    dsimp [M4RDP1Vars.zVal, M4RDP1Vars.aVal, M4RDP1Vars.yVal]
    rw [htsr, htsqr]
    constructor
    · rintro (h | h | ⟨h1, h2⟩ | h | h | ⟨h1, h2⟩) <;> (try split_ifs at *) <;> omega
    · intro h; split_ifs <;> omega
  · have hts : neighborSum G (fun u ↦ vars.t u + vars.s u) v =
        neighborSum G vars.t v + neighborSum G vars.s v := neighborSum_add G vars.t vars.s v
    have htsqr : neighborSum G (fun u ↦ vars.t u + vars.s u + vars.q u + vars.r u) v =
        neighborSum G vars.t v + neighborSum G vars.s v + neighborSum G vars.q v +
          neighborSum G vars.r v := by
      rw [neighborSum_add, neighborSum_add, neighborSum_add]
    have hp := (hbin v).1
    dsimp [M4RDP1Vars.yVal]
    rw [hts, htsqr]
    constructor
    · intro h
      by_cases hp1 : vars.p v = 1
      · rcases h hp1 with h1 | ⟨h1, h2⟩ | h1
        · omega
        · split_ifs at h1; omega
        · omega
      · omega
    · intro h hp1; split_ifs <;> omega

private lemma neighborSums_excl (G : SimpleGraph V) {vars : M4RDP1Vars V}
    (hex : ∀ v, vars.p v + vars.q v + vars.r v + vars.s v + vars.t v ≤ 1) (v : V) :
    neighborSum G vars.q v = neighborCountEq G vars.toLabeling v 2 ∧
    neighborSum G vars.r v = neighborCountEq G vars.toLabeling v 3 ∧
    neighborSum G vars.s v = neighborCountEq G vars.toLabeling v 4 ∧
    neighborSum G vars.t v = neighborCountEq G vars.toLabeling v 5 ∧
    neighborSum G (fun u ↦ vars.t u + vars.s u) v = neighborCountGe G vars.toLabeling v 4 ∧
    neighborSum G (fun u ↦ vars.t u + vars.s u + vars.r u) v =
      neighborCountGe G vars.toLabeling v 3 ∧
    neighborSum G (fun u ↦ vars.t u + vars.s u + vars.q u + vars.r u) v =
      neighborCountGe G vars.toLabeling v 2 := by
  have he (u : V) := exclusive_var_iff (hex u)
  exact ⟨neighborSum_countEq G (fun u ↦ by have := hex u; omega) v 2 fun u ↦ (he u).2.1,
    neighborSum_countEq G (fun u ↦ by have := hex u; omega) v 3 fun u ↦ (he u).2.2.1,
    neighborSum_countEq G (fun u ↦ by have := hex u; omega) v 4 fun u ↦ (he u).2.2.2.1,
    neighborSum_countEq G (fun u ↦ by have := hex u; omega) v 5 fun u ↦ (he u).2.2.2.2.1,
    neighborSum_countGe G (fun u ↦ by have := hex u; omega) v 4
      fun u ↦ (he u).2.2.2.2.2.1,
    neighborSum_countGe G (fun u ↦ by have := hex u; omega) v 3
      fun u ↦ (he u).2.2.2.2.2.2.1,
    neighborSum_countGe G (fun u ↦ by have := hex u; omega) v 2
      fun u ↦ (he u).2.2.2.2.2.2.2⟩

/-- Exact equivalence between M4RDP-1 feasibility and the quadruple Roman dominating function
conditions on `vars.toLabeling`. -/
theorem isM4RDP1Feasible_iff_isQuadrupleRomanDominatingFunction (G : SimpleGraph V)
    (vars : M4RDP1Vars V) : IsM4RDP1Feasible G vars ↔
      (∀ v, vars.p v ≤ 1 ∧ vars.q v ≤ 1 ∧ vars.r v ≤ 1 ∧ vars.s v ≤ 1 ∧ vars.t v ≤ 1) ∧
      (∀ v, vars.p v + vars.q v + vars.r v + vars.s v + vars.t v ≤ 1) ∧
      IsQuadrupleRomanDominatingFunction G vars.toLabeling := by
  refine ⟨fun ⟨hbin, hex, hc0, hc1, hc2, hc3⟩ ↦
    ⟨hbin, hex, fun v ↦ by have := hex v; dsimp [M4RDP1Vars.toLabeling]; omega, ?_⟩,
    fun ⟨hbin, hex, hf⟩ ↦ ⟨hbin, hex, ?_⟩⟩
  · rw [← forall_and, ← forall_and, ← forall_and]; intro v
    obtain ⟨hq, hr, hs, ht, hge4, hge3, hge2⟩ := neighborSums_excl G hex v
    have he := exclusive_var_iff (hex v)
    refine ⟨fun hv0 ↦ ?_, fun hv1 ↦ ?_, fun hv2 ↦ ?_, fun hv3 ↦ ?_⟩
    · have : vars.p v + vars.q v + vars.r v + vars.s v + vars.t v = 0 := by
        dsimp [M4RDP1Vars.toLabeling] at hv0; omega
      rcases hc0 v with hpos | h5 | ⟨hz, hg2⟩ | hg3 | h4 | ⟨ha, hy⟩; · omega
      · exact Or.inl (ht ▸ h5)
      · refine Or.inr (Or.inl ⟨?_, hge2 ▸ hg2⟩)
        dsimp [M4RDP1Vars.zVal] at hz; split_ifs at hz with h; exact hs ▸ h
      · exact Or.inr (Or.inr (Or.inl (hge3 ▸ hg3)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hq ▸ h4))))
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩)))
        · dsimp [M4RDP1Vars.aVal] at ha; split_ifs at ha with h; exact hq ▸ h
        · dsimp [M4RDP1Vars.yVal] at hy; split_ifs at hy with h; exact hr ▸ h
    · rcases hc1 v (he.1.mpr hv1) with hg4 | ⟨hy, hg2⟩ | hq3; · exact Or.inl (hge4 ▸ hg4)
      · refine Or.inr (Or.inl ⟨?_, hge2 ▸ hg2⟩)
        dsimp [M4RDP1Vars.yVal] at hy; split_ifs at hy with h; exact hr ▸ h
      · exact Or.inr (Or.inr (hq ▸ hq3))
    · have h2 := hc2 v; rw [he.2.1.mpr hv2, hge3, hq] at h2; omega
    · have h3 := hc3 v; rwa [he.2.2.1.mpr hv3, hge2] at h3
  · rw [← forall_and, ← forall_and, ← forall_and]; intro v
    obtain ⟨hq, hr, hs, ht, hge4, hge3, hge2⟩ := neighborSums_excl G hex v
    have he := exclusive_var_iff (hex v); refine ⟨?_, fun hp1 ↦ ?_, ?_, ?_⟩
    · by_cases hpos : 1 ≤ vars.p v + vars.q v + vars.r v + vars.s v + vars.t v; · exact Or.inl hpos
      · rcases hf.2.1 v (by dsimp [M4RDP1Vars.toLabeling]; omega) with
          h5 | ⟨h4, hg2⟩ | hg3 | h24 | ⟨h22, h31⟩
        · exact Or.inr (Or.inl (ht.symm ▸ h5))
        · exact Or.inr (Or.inr (Or.inl ⟨by simp [M4RDP1Vars.zVal, hs, h4], hge2.symm ▸ hg2⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hge3.symm ▸ hg3))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hq.symm ▸ h24)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨by simp [M4RDP1Vars.aVal, hq, h22], by simp [M4RDP1Vars.yVal, hr, h31]⟩))))
    · rcases hf.2.2.1 v (he.1.mp hp1) with hg4 | ⟨h3, hg2⟩ | hq3; · exact Or.inl (hge4.symm ▸ hg4)
      · exact Or.inr (Or.inl ⟨by simp [M4RDP1Vars.yVal, hr, h3], hge2.symm ▸ hg2⟩)
      · exact Or.inr (Or.inr (hq.symm ▸ hq3))
    · rw [hge3, hq]; by_cases hq1 : vars.q v = 1
      · rcases hf.2.2.2.1 v (he.2.1.mp hq1) with hg3 | h22 <;> omega
      · have := (hbin v).2.1; omega
    · rw [hge2]; by_cases hr1 : vars.r v = 1
      · have := hf.2.2.2.2 v (he.2.2.1.mp hr1); omega
      · have := (hbin v).2.2.1; omega

lemma isM4RDP1Feasible_ofLabeling {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsQuadrupleRomanDominatingFunction G f) :
    IsM4RDP1Feasible G (M4RDP1Vars.ofLabeling f) := by
  rw [isM4RDP1Feasible_iff_isQuadrupleRomanDominatingFunction,
    M4RDP1Vars.toLabeling_ofLabeling hf.1]
  refine ⟨fun v ↦ ?_, fun v ↦ ?_, hf⟩ <;> { dsimp [M4RDP1Vars.ofLabeling]; split_ifs <;> omega }

/-- Feasibility of an M4RDP-3 variable assignment, obtained from M4RDP-2 by omitting the
mutual-exclusivity constraint $q_v + r_v + s_v + t_v \le 1$. -/
def IsM4RDP3Feasible (G : SimpleGraph V) (vars : M4RDP2Vars V) : Prop :=
  (∀ v, vars.q v ≤ 1 ∧ vars.r v ≤ 1 ∧ vars.s v ≤ 1 ∧ vars.t v ≤ 1) ∧
  (∀ v, 1 ≤ vars.q v + vars.r v + vars.s v + vars.t v ∨ 1 ≤ neighborSum G vars.t v ∨
    (vars.toM4RDP1Vars.zVal G v = 1 ∧
      2 ≤ neighborSum G (fun u ↦ vars.t u + vars.s u + vars.q u + vars.r u) v) ∨
    2 ≤ neighborSum G (fun u ↦ vars.t u + vars.s u + vars.r u) v ∨ 4 ≤ neighborSum G vars.q v ∨
    (vars.toM4RDP1Vars.aVal G v = 1 ∧ vars.toM4RDP1Vars.yVal G v = 1)) ∧
  (∀ v, 2 * vars.q v ≤
    2 * neighborSum G (fun u ↦ vars.t u + vars.s u + vars.r u) v + neighborSum G vars.q v) ∧
  (∀ v, vars.r v ≤ neighborSum G (fun u ↦ vars.t u + vars.s u + vars.q u + vars.r u) v)

/-- Pure linear integer inequality characterization of `IsM4RDP3Feasible`. -/
theorem isM4RDP3Feasible_iff_linear (G : SimpleGraph V) (vars : M4RDP2Vars V) :
    IsM4RDP3Feasible G vars ↔
      (∀ v, vars.q v ≤ 1 ∧ vars.r v ≤ 1 ∧ vars.s v ≤ 1 ∧ vars.t v ≤ 1) ∧
      (∀ v, 4 ≤ 4 * (vars.q v + vars.r v + vars.s v + vars.t v) +
        (neighborSum G vars.q v + 2 * neighborSum G vars.r v + 3 * neighborSum G vars.s v +
          4 * neighborSum G vars.t v)) ∧
      (∀ v, 2 * vars.q v ≤
        2 * neighborSum G (fun u ↦ vars.t u + vars.s u + vars.r u) v + neighborSum G vars.q v) ∧
      (∀ v, vars.r v ≤ neighborSum G (fun u ↦ vars.t u + vars.s u + vars.q u + vars.r u) v) := by
  refine and_congr_right fun _ ↦ and_congr_left' (forall_congr' fun v ↦ ?_)
  have htsr : neighborSum G (fun u ↦ vars.t u + vars.s u + vars.r u) v =
      neighborSum G vars.t v + neighborSum G vars.s v + neighborSum G vars.r v := by
    rw [neighborSum_add, neighborSum_add]
  have htsqr : neighborSum G (fun u ↦ vars.t u + vars.s u + vars.q u + vars.r u) v =
      neighborSum G vars.t v + neighborSum G vars.s v + neighborSum G vars.q v +
        neighborSum G vars.r v := by
    rw [neighborSum_add, neighborSum_add, neighborSum_add]
  dsimp [M4RDP2Vars.toM4RDP1Vars, M4RDP1Vars.zVal, M4RDP1Vars.aVal, M4RDP1Vars.yVal]
  rw [htsr, htsqr]
  constructor
  · rintro (h | h | ⟨h1, h2⟩ | h | h | ⟨h1, h2⟩) <;> (try split_ifs at *) <;> omega
  · intro h; split_ifs <;> omega

/-- Feasibility of an M4RDP-2 variable assignment, comprising the M4RDP-3 constraints together
with $q_v + r_v + s_v + t_v \le 1$. -/
def IsM4RDP2Feasible (G : SimpleGraph V) (vars : M4RDP2Vars V) : Prop :=
  IsM4RDP3Feasible G vars ∧ ∀ v, vars.q v + vars.r v + vars.s v + vars.t v ≤ 1

/-- Pure linear integer inequality characterization of `IsM4RDP2Feasible`. -/
theorem isM4RDP2Feasible_iff_linear (G : SimpleGraph V) (vars : M4RDP2Vars V) :
    IsM4RDP2Feasible G vars ↔
      ((∀ v, vars.q v ≤ 1 ∧ vars.r v ≤ 1 ∧ vars.s v ≤ 1 ∧ vars.t v ≤ 1) ∧
       (∀ v, 4 ≤ 4 * (vars.q v + vars.r v + vars.s v + vars.t v) +
         (neighborSum G vars.q v + 2 * neighborSum G vars.r v + 3 * neighborSum G vars.s v +
           4 * neighborSum G vars.t v)) ∧
       (∀ v, 2 * vars.q v ≤
         2 * neighborSum G (fun u ↦ vars.t u + vars.s u + vars.r u) v + neighborSum G vars.q v) ∧
       (∀ v, vars.r v ≤ neighborSum G (fun u ↦ vars.t u + vars.s u + vars.q u + vars.r u) v)) ∧
      ∀ v, vars.q v + vars.r v + vars.s v + vars.t v ≤ 1 := by
  rw [IsM4RDP2Feasible, isM4RDP3Feasible_iff_linear]

/-- Every feasible solution of M4RDP-2 is feasible for M4RDP-3 ($S_2 \subseteq S_3$). -/
lemma IsM4RDP2Feasible.isM4RDP3Feasible {G : SimpleGraph V} {vars : M4RDP2Vars V}
    (h : IsM4RDP2Feasible G vars) : IsM4RDP3Feasible G vars := h.1

lemma isM4RDP2Feasible_iff_toM4RDP1Vars (G : SimpleGraph V) (vars : M4RDP2Vars V) :
    IsM4RDP2Feasible G vars ↔ IsM4RDP1Feasible G vars.toM4RDP1Vars := by
  dsimp [IsM4RDP2Feasible, IsM4RDP3Feasible, IsM4RDP1Feasible, M4RDP2Vars.toM4RDP1Vars]
  simp only [zero_le, true_and, zero_add, zero_ne_one, IsEmpty.forall_iff]; tauto

/-- Exact equivalence between M4RDP-2 feasibility and a 4RDF avoiding label $1$. -/
theorem isM4RDP2Feasible_iff_isQuadrupleRomanDominatingFunction_no_one (G : SimpleGraph V)
    (vars : M4RDP2Vars V) : IsM4RDP2Feasible G vars ↔
      (∀ v, vars.q v ≤ 1 ∧ vars.r v ≤ 1 ∧ vars.s v ≤ 1 ∧ vars.t v ≤ 1) ∧
      (∀ v, vars.q v + vars.r v + vars.s v + vars.t v ≤ 1) ∧
      IsQuadrupleRomanDominatingFunction G vars.toLabeling ∧ ∀ v, vars.toLabeling v ≠ 1 := by
  rw [isM4RDP2Feasible_iff_toM4RDP1Vars, isM4RDP1Feasible_iff_isQuadrupleRomanDominatingFunction,
    M4RDP2Vars.toLabeling_toM4RDP1Vars]
  have hno1 : ∀ v, vars.toLabeling v ≠ 1 := fun v ↦ by
    dsimp [M4RDP2Vars.toLabeling, M4RDP2Vars.vertexWeight]; omega
  dsimp [M4RDP2Vars.toM4RDP1Vars]; simp only [zero_le, true_and, zero_add]
  exact ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2, hno1⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩⟩

lemma isM4RDP2Feasible_ofLabeling {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsQuadrupleRomanDominatingFunction G f) (h1 : ∀ v, f v ≠ 1) :
    IsM4RDP2Feasible G (M4RDP2Vars.ofLabeling f) := by
  rw [isM4RDP2Feasible_iff_isQuadrupleRomanDominatingFunction_no_one,
    M4RDP2Vars.toLabeling_ofLabeling hf.1 h1]
  refine ⟨fun v ↦ ?_, fun v ↦ ?_, hf, h1⟩ <;> { dsimp [M4RDP2Vars.ofLabeling]; split_ifs <;> omega }

/-- Optimal objective value of M4RDP-1 on $G$. -/
noncomputable def m4rdp1Opt (G : SimpleGraph V) : ℕ :=
  sInf {w : ℕ | ∃ vars : M4RDP1Vars V, IsM4RDP1Feasible G vars ∧ vars.objective = w}

/-- Optimal objective value $\gamma_{4R}'(G)$ of M4RDP-2 on $G$. -/
noncomputable def m4rdp2Opt (G : SimpleGraph V) : ℕ :=
  sInf {w : ℕ | ∃ vars : M4RDP2Vars V, IsM4RDP2Feasible G vars ∧ vars.objective = w}

/-- Optimal objective value $\gamma_{4R}''(G)$ of M4RDP-3 on $G$. -/
noncomputable def m4rdp3Opt (G : SimpleGraph V) : ℕ :=
  sInf {w : ℕ | ∃ vars : M4RDP2Vars V, IsM4RDP3Feasible G vars ∧ vars.objective = w}

/-- The optimal value of M4RDP-1 equals the quadruple Roman domination number $\gamma_{4R}(G)$. -/
theorem m4rdp1Opt_eq_quadrupleRomanDominationNumber (G : SimpleGraph V) :
    m4rdp1Opt G = quadrupleRomanDominationNumber G := by
  rw [m4rdp1Opt, quadrupleRomanDominationNumber_def]; congr 1; ext w; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨vars, hfeas, hw⟩ ↦ ?_, fun ⟨f, hf, hw⟩ ↦ ?_⟩
  · rw [isM4RDP1Feasible_iff_isQuadrupleRomanDominatingFunction] at hfeas
    exact ⟨vars.toLabeling, hfeas.2.2, hw⟩
  · refine ⟨M4RDP1Vars.ofLabeling f, isM4RDP1Feasible_ofLabeling hf, ?_⟩
    rw [M4RDP1Vars.objective_eq_labelingWeight, M4RDP1Vars.toLabeling_ofLabeling hf.1, hw]

/-- The optimal value $\gamma_{4R}'(G)$ of M4RDP-2 equals $\gamma_{4R}(G)$. -/
theorem m4rdp2Opt_eq_quadrupleRomanDominationNumber (G : SimpleGraph V) :
    m4rdp2Opt G = quadrupleRomanDominationNumber G := by
  rw [m4rdp2Opt, quadrupleRomanDominationNumber_eq_sInf_no_one]; congr 1; ext w
  simp only [Set.mem_ofPred_eq]; refine ⟨fun ⟨vars, hfeas, hw⟩ ↦ ?_, fun ⟨f, hf, h1, hw⟩ ↦ ?_⟩
  · rw [isM4RDP2Feasible_iff_isQuadrupleRomanDominatingFunction_no_one] at hfeas
    exact ⟨vars.toLabeling, hfeas.2.2.1, hfeas.2.2.2, hw⟩
  · refine ⟨M4RDP2Vars.ofLabeling f, isM4RDP2Feasible_ofLabeling hf h1, ?_⟩
    rw [M4RDP2Vars.objective_eq_labelingWeight, M4RDP2Vars.toLabeling_ofLabeling hf.1 h1, hw]

/-- M4RDP-1 and M4RDP-2 have identical optimal objective value. -/
theorem m4rdp1Opt_eq_m4rdp2Opt (G : SimpleGraph V) : m4rdp1Opt G = m4rdp2Opt G := by
  rw [m4rdp1Opt_eq_quadrupleRomanDominationNumber, m4rdp2Opt_eq_quadrupleRomanDominationNumber]

private lemma one_le_neighborSum {G : SimpleGraph V} {f : V → ℕ} {v u : V}
    (hvu : G.Adj v u) (hfu : 1 ≤ f u) : 1 ≤ neighborSum G f v := by
  classical have hmem : u ∈ Finset.univ.filter (fun u : V ↦ G.Adj v u) := (by simp [hvu])
  exact hfu.trans (Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) hmem)

/-- Projecting any M4RDP-3 feasible solution via `projectToS2` yields an M4RDP-2 solution. -/
theorem isM4RDP2Feasible_projectToS2 {G : SimpleGraph V} {vars : M4RDP2Vars V}
    (hfeas : IsM4RDP3Feasible G vars) : IsM4RDP2Feasible G vars.projectToS2 := by
  rcases hfeas with ⟨hbin, hc0, hc2, hc3⟩; let p := vars.projectToS2; change IsM4RDP2Feasible G p
  rw [IsM4RDP2Feasible, IsM4RDP3Feasible, ← forall_and, ← forall_and, ← forall_and, ← forall_and]
  intro v; refine ⟨⟨by have := hbin v; dsimp [p, M4RDP2Vars.projectToS2]; split_ifs <;> omega, ?_⟩,
    by dsimp [p, M4RDP2Vars.projectToS2]; split_ifs <;> omega⟩
  have hqv : p.q v ≤ vars.q v := (by dsimp [p, M4RDP2Vars.projectToS2]; split_ifs <;> omega)
  have hrv : p.r v ≤ vars.r v := (by dsimp [p, M4RDP2Vars.projectToS2]; split_ifs <;> omega)
  by_cases hadj : ∀ u, G.Adj v u → vars.q u + vars.r u + vars.s u + vars.t u ≤ 1
  · have hq := neighborSum_proj hadj M4RDP2Vars.q fun u h ↦ by simp [M4RDP2Vars.projectToS2, h]
    have hr := neighborSum_proj hadj M4RDP2Vars.r fun u h ↦ by simp [M4RDP2Vars.projectToS2, h]
    have hs := neighborSum_proj hadj M4RDP2Vars.s fun u h ↦ by simp [M4RDP2Vars.projectToS2, h]
    have ht := neighborSum_proj hadj M4RDP2Vars.t fun u h ↦ by simp [M4RDP2Vars.projectToS2, h]
    have htsr := neighborSum_proj hadj (fun w u ↦ w.t u + w.s u + w.r u) fun u h ↦ by
      simp [M4RDP2Vars.projectToS2, h]
    have htsqr := neighborSum_proj hadj (fun w u ↦ w.t u + w.s u + w.q u + w.r u) fun u h ↦ by
      simp [M4RDP2Vars.projectToS2, h]
    have hz : p.toM4RDP1Vars.zVal G v = vars.toM4RDP1Vars.zVal G v :=
      (by dsimp [M4RDP1Vars.zVal, M4RDP2Vars.toM4RDP1Vars]; rw [hs])
    have hy : p.toM4RDP1Vars.yVal G v = vars.toM4RDP1Vars.yVal G v :=
      (by dsimp [M4RDP1Vars.yVal, M4RDP2Vars.toM4RDP1Vars]; rw [hr])
    have ha : p.toM4RDP1Vars.aVal G v = vars.toM4RDP1Vars.aVal G v :=
      (by dsimp [M4RDP1Vars.aVal, M4RDP2Vars.toM4RDP1Vars]; rw [hq])
    rw [ht, htsqr, htsr, hq, hz, hy, ha]; refine ⟨?_, by have := hc2 v; omega, hrv.trans (hc3 v)⟩
    by_cases hv : vars.q v + vars.r v + vars.s v + vars.t v ≤ 1
    · have hsum_v : p.q v + p.r v + p.s v + p.t v = vars.q v + vars.r v + vars.s v + vars.t v :=
        (by simp [p, M4RDP2Vars.projectToS2, hv]); rw [hsum_v]; exact hc0 v
    · exact Or.inl (by simp [p, M4RDP2Vars.projectToS2, hv])
  · push Not at hadj; obtain ⟨u, hvu, hu⟩ := hadj
    have ht1 : 1 ≤ neighborSum G p.t v :=
      one_le_neighborSum hvu (by dsimp [p, M4RDP2Vars.projectToS2]; split_ifs <;> omega)
    have htsr1 : 1 ≤ neighborSum G (fun u ↦ p.t u + p.s u + p.r u) v :=
      one_le_neighborSum hvu (by dsimp [p, M4RDP2Vars.projectToS2]; split_ifs <;> omega)
    have htsqr1 : 1 ≤ neighborSum G (fun u ↦ p.t u + p.s u + p.q u + p.r u) v :=
      one_le_neighborSum hvu (by dsimp [p, M4RDP2Vars.projectToS2]; split_ifs <;> omega)
    have := hbin v; exact ⟨Or.inr (Or.inl ht1), by omega, by omega⟩

/-- Projecting an M4RDP-3 assignment via `projectToS2` never increases its objective value. -/
theorem M4RDP2Vars.objective_projectToS2_le {vars : M4RDP2Vars V}
    (hbin : ∀ v, vars.q v ≤ 1 ∧ vars.r v ≤ 1 ∧ vars.s v ≤ 1 ∧ vars.t v ≤ 1) :
    vars.projectToS2.objective ≤ vars.objective := by
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have := hbin v; dsimp [M4RDP2Vars.vertexWeight, M4RDP2Vars.projectToS2]; split_ifs <;> omega

/-- M4RDP-2 and M4RDP-3 have identical optimal objective value
$\gamma_{4R}'(G) = \gamma_{4R}''(G)$. -/
theorem m4rdp2Opt_eq_m4rdp3Opt (G : SimpleGraph V) : m4rdp2Opt G = m4rdp3Opt G := by
  rw [m4rdp2Opt, m4rdp3Opt]
  obtain ⟨g, ⟨hg, _⟩, hg1⟩ := exists_no_one_isMinQuadrupleRomanDominatingFunction G
  have hfeas2 := isM4RDP2Feasible_ofLabeling hg hg1; apply le_antisymm
  · refine le_csInf ⟨(M4RDP2Vars.ofLabeling g).objective, M4RDP2Vars.ofLabeling g,
      hfeas2.isM4RDP3Feasible, rfl⟩ ?_
    rintro w ⟨vars, hfeas3, rfl⟩
    have hle : sInf {w : ℕ | ∃ v : M4RDP2Vars V, IsM4RDP2Feasible G v ∧ v.objective = w} ≤
        vars.projectToS2.objective :=
      Nat.sInf_le ⟨vars.projectToS2, isM4RDP2Feasible_projectToS2 hfeas3, rfl⟩
    exact hle.trans (M4RDP2Vars.objective_projectToS2_le hfeas3.1)
  · refine le_csInf ⟨(M4RDP2Vars.ofLabeling g).objective, M4RDP2Vars.ofLabeling g, hfeas2, rfl⟩ ?_
    rintro w ⟨vars, hfeas, rfl⟩; exact Nat.sInf_le ⟨vars, hfeas.isM4RDP3Feasible, rfl⟩

/-- The optimal objective value $\gamma_{4R}''(G)$ of M4RDP-3 equals $\gamma_{4R}(G)$. -/
theorem m4rdp3Opt_eq_quadrupleRomanDominationNumber (G : SimpleGraph V) :
    m4rdp3Opt G = quadrupleRomanDominationNumber G := by
  rw [← m4rdp2Opt_eq_m4rdp3Opt, m4rdp2Opt_eq_quadrupleRomanDominationNumber]

private lemma pair_le_weight {f : V → ℕ} {u w : V} (huw : u ≠ w) :
    f u + f w ≤ labelingWeight f := by
  classical
  have := Finset.sum_le_sum_of_subset (f := f) (Finset.subset_univ ({u, w} : Finset V))
  rwa [Finset.sum_pair huw] at this

private lemma six_le_weight_of_three_twos {G : SimpleGraph V}
    {f : V → ℕ} {v : V} (h3 : 3 ≤ neighborCountEq G f v 2) : 6 ≤ labelingWeight f := by
  classical
  let S := Finset.univ.filter fun u : V ↦ G.Adj v u ∧ f u = 2
  have hcard : 3 ≤ S.card := h3; have hsumS : ∑ _u ∈ S, 2 ≤ ∑ u ∈ S, f u :=
    Finset.sum_le_sum fun u hu ↦ by have := (Finset.mem_filter.mp hu).2.2; omega
  simp only [Finset.sum_const, smul_eq_mul] at hsumS
  have hle : ∑ u ∈ S, f u ≤ labelingWeight f := Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  omega

/-- On any simple graph $G$ with at least $3$ vertices, every 4RDF has weight at least $5$. -/
theorem five_le_labelingWeight_of_isQuadrupleRomanDominatingFunction {G : SimpleGraph V}
    (hcard : 3 ≤ Fintype.card V) {f : V → ℕ} (hf : IsQuadrupleRomanDominatingFunction G f) :
    5 ≤ labelingWeight f := by
  rw [isQuadrupleRomanDominatingFunction_iff_exists_neighbors] at hf
  have hpair {u w : V} (h : u ≠ w) := pair_le_weight (f := f) h
  by_cases h0 : ∃ v : V, f v = 0
  · obtain ⟨v, hv0⟩ := h0
    rcases hf.2.1 v hv0 with ⟨u, _, hu5⟩ | ⟨w, u, _, _, hwu, hfw, hfu⟩ |
      ⟨u₁, u₂, _, _, h12, hf1, hf2⟩ | h42 | ⟨⟨u₁, _, _, _, _, hf1, _⟩, ⟨w, _, hfw⟩⟩
    · have := Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
      rw [labelingWeight_def]; omega
    · have := hpair hwu; omega
    · have := hpair h12; omega
    · exact (by decide : 5 ≤ 6).trans
        (six_le_weight_of_three_twos ((by decide : 3 ≤ 4).trans h42))
    · have := hpair (by rintro rfl; omega : u₁ ≠ w); omega
  · by_cases h1 : ∃ v : V, f v = 1
    · obtain ⟨v, hv1⟩ := h1
      rcases hf.2.2.1 v hv1 with ⟨u, hvu, hfu⟩ | ⟨w, u, _, _, hwu, hfw, hfu⟩ | h32
      · have := hpair (G.ne_of_adj hvu); omega
      · have := hpair hwu; omega
      · exact (by decide : 5 ≤ 6).trans (six_le_weight_of_three_twos h32)
    · push Not at h0 h1
      have h2 : ∀ v : V, 2 ≤ f v := fun v ↦ by have := h0 v; have := h1 v; omega
      have hsum : ∑ _v : V, 2 ≤ labelingWeight f := Finset.sum_le_sum fun v _ ↦ h2 v
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum; omega

/-- Exact quadruple Roman domination number of $K_3$: $\gamma_{4R}(K_3) = 5$. -/
theorem quadrupleRomanDominationNumber_complete_fin_three :
    quadrupleRomanDominationNumber (⊤ : SimpleGraph (Fin 3)) = 5 := by
  obtain ⟨f, hf, hfw⟩ := exists_isQuadrupleRomanDominatingFunction_eq_quadrupleRomanDominationNumber
      (⊤ : SimpleGraph (Fin 3))
  refine le_antisymm ((quadrupleRomanDominationNumber_le_of_isQuadrupleRomanDominatingFunction
    (f := ![5, 0, 0]) ?_).trans (by decide))
    (hfw ▸ five_le_labelingWeight_of_isQuadrupleRomanDominatingFunction (by decide) hf)
  rw [isQuadrupleRomanDominatingFunction_iff_exists_neighbors]
  refine ⟨by decide, fun v hv ↦ ?_, by decide, by decide, by decide⟩
  fin_cases v <;> [contradiction; exact Or.inl ⟨0, by decide, rfl⟩;
    exact Or.inl ⟨0, by decide, rfl⟩]

/-- Exact quadruple Roman domination number of $K_4$: $\gamma_{4R}(K_4) = 5$. -/
theorem quadrupleRomanDominationNumber_complete_fin_four :
    quadrupleRomanDominationNumber (⊤ : SimpleGraph (Fin 4)) = 5 := by
  obtain ⟨f, hf, hfw⟩ := exists_isQuadrupleRomanDominatingFunction_eq_quadrupleRomanDominationNumber
      (⊤ : SimpleGraph (Fin 4))
  refine le_antisymm ((quadrupleRomanDominationNumber_le_of_isQuadrupleRomanDominatingFunction
    (f := ![5, 0, 0, 0]) ?_).trans (by decide))
    (hfw ▸ five_le_labelingWeight_of_isQuadrupleRomanDominatingFunction (by decide) hf)
  rw [isQuadrupleRomanDominatingFunction_iff_exists_neighbors]
  refine ⟨by decide, fun v hv ↦ ?_, by decide, by decide, by decide⟩
  fin_cases v <;> [contradiction; exact Or.inl ⟨0, by decide, rfl⟩;
    exact Or.inl ⟨0, by decide, rfl⟩; exact Or.inl ⟨0, by decide, rfl⟩]

end ILPFormulations

end Papers.arxiv_2305_00730
