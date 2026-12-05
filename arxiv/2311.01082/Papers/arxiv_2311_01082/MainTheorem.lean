module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yair Caro, Matthew Cassar, Josef Lauri,
   Christina Zarb, "The Feasibility Problem -- the family ${\cal F}$$(G)$ of all induced
   $G$-free graphs", arXiv:2311.01082, https://arxiv.org/abs/2311.01082. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_01082.Basic
public import Papers.arxiv_2311_01082.K3K2Elimination
public import Papers.arxiv_2311_01082.UEP

import Mathlib.Tactic

/-!
# The Feasibility Problem for Induced $G$-Free Graphs: Main Theorem

Formalization of Section 3 and the Main Theorem (Introduction) of
`inducedGfree3.tex` (`arXiv:2311.01082`), proved under
standard Lean axioms:

1. **Case analysis of `hGraph p q r`** (Section 3, Propositions `\label{prop31}` and the
   $p = 3$ and $p \ge 4$ propositions): complete classification of feasibility and membership in
   `InTNF` for every `hGraph p q r` (`1 ≤ p`, `q ≤ p - 1`, `r ≥ 0`).
2. **Closure of `hGraph` under induced subgraphs**: every nonempty induced subgraph of
   `hGraph p₀ q₀ r₀` is isomorphic to some `hGraph p q r` (`1 ≤ p`, `q ≤ p - 1`).
3. **Main Theorem**: for any nontrivial graph `G : SimpleGraph W` (`[Nontrivial W]`),
   `IsFeasible (inducedFreeClass G) ↔ ¬ InTNF G`; and unconditionally for arbitrary `W : Type*`,
   `IsFeasible (inducedFreeClass G) ↔ Nontrivial W ∧ ¬ InTNF G`.

## Main declarations

- `hGraphTwoZeroIsoComplCliqueMinusEdge`, `hGraphTwoOneIsoBot`, `inTNF_hGraph_two`,
  `not_isFeasible_inducedFreeClass_hGraph_two` (`\label{prop31}`, case $p = 2$).
- `hGraphThreeZeroZeroIsoTop`, `hGraphThreeOneZeroIsoCliqueMinusEdge`, `hGraphThreeOneIsoCompl`,
  `hGraphThreeOneOneIsoComplPaw`, `inTNF_hGraph_three_iff`,
  `isFeasible_inducedFreeClass_hGraph_three_iff` (case $p = 3$).
- `isFeasible_inducedFreeClass_hGraph_sub_one`, `starGraph_isIndContained_compl_hGraph_one`,
  `isFeasible_inducedFreeClass_hGraph_one_of_pos`, `not_isFeasible_inducedFreeClass_hGraph_one_zero`
  (case $p \ge 4$).
- `isFeasible_inducedFreeClass_hGraph_iff`, `exists_hGraph_iso_of_embedding`,
  `isFeasible_inducedFreeClass_iff`, `isFeasible_inducedFreeClass_iff_nontrivial`.

## Source correspondence

Corresponds to `inducedGfree3.tex`:
- Section 1 (`Theorem (Main)`, lines 100–102): `isFeasible_inducedFreeClass_iff`,
  `isFeasible_inducedFreeClass_iff_nontrivial`.
- Section 3 (`\label{prop31}`, `p = 3`, `p ≥ 4`, lines 313–359): all case theorems and
  `exists_hGraph_iso_of_embedding`.

## Formalization Notes

- Section 1 (`Theorem (Main)`): when $|V(G)| \le 1$ ($K_0$ or $K_1$), every graph on $n \ge 1$
  vertices contains $G$ as an induced subgraph, so `inducedFreeClass G` is not feasible even though
  `InTNF` restricts to $k \ge 2$; we state the main equivalence under `[Nontrivial W]` and also
  provide the unrestricted equivalence `isFeasible_inducedFreeClass_iff_nontrivial`.
-/

public section

namespace Papers.arxiv_2311_01082

open Finset SimpleGraph

/-! ### 1. Section 3 Case Analysis for `hGraph p q r` -/

section HGraphClassification

/-- Isomorphism $H(2, 0, r) \cong \overline{K_{r+2} \setminus K_2}$. -/
def hGraphTwoZeroIsoComplCliqueMinusEdge (r : ℕ) :
    hGraph 2 0 r ≃g (cliqueMinusEdge (r + 2))ᶜ where
  toEquiv := finSumFinEquiv.trans (finCongr (Nat.add_comm 2 r))
  map_rel_iff' {x y} := by
    rcases x with i | k <;> rcases y with j | l
    · change (cliqueMinusEdge (r + 2))ᶜ.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ↔
        (hGraph 2 0 r).Adj (.inl i) (.inl j)
      rw [compl_adj, cliqueMinusEdge_adj, hGraph_adj_inl]
      fin_cases i <;> fin_cases j <;> simp
    · change (cliqueMinusEdge (r + 2))ᶜ.Adj ⟨i.val, by omega⟩ ⟨2 + l.val, by omega⟩ ↔
        (hGraph 2 0 r).Adj (.inl i) (.inr l)
      simp only [compl_adj, cliqueMinusEdge_adj, hGraph_adj_inl_inr, ne_eq, Fin.ext_iff,
        not_and, not_not, iff_false]
      intro _; omega
    · change (cliqueMinusEdge (r + 2))ᶜ.Adj ⟨2 + k.val, by omega⟩ ⟨j.val, by omega⟩ ↔
        (hGraph 2 0 r).Adj (.inr k) (.inl j)
      simp only [compl_adj, cliqueMinusEdge_adj, hGraph_adj_inr_inl, ne_eq, Fin.ext_iff,
        not_and, not_not, iff_false]
      intro _; omega
    · change (cliqueMinusEdge (r + 2))ᶜ.Adj ⟨2 + k.val, by omega⟩ ⟨2 + l.val, by omega⟩ ↔
        (hGraph 2 0 r).Adj (.inr k) (.inr l)
      simp only [compl_adj, cliqueMinusEdge_adj, hGraph_adj_inr, ne_eq, Fin.ext_iff,
        not_and, not_not, iff_false]
      intro _; omega

/-- Isomorphism $H(2, 1, r) \cong \overline{K_{r+2}}$. -/
def hGraphTwoOneIsoBot (r : ℕ) : hGraph 2 1 r ≃g (⊥ : SimpleGraph (Fin (r + 2))) :=
  (hGraphSubOneIso 2 r (by omega)).trans
    { toEquiv := finSumFinEquiv.trans (finCongr (by omega : 1 + (r + 1) = r + 2))
      map_rel_iff' := fun {x y} ↦ by
        rcases x with i | k <;> rcases y with j | l
        · have hij : i = j := Fin.ext (by omega)
          subst hij
          simp
        · simp
        · simp
        · simp }

/-- For `q ≤ 1`, `hGraph 2 q r` always belongs to `InTNF`. -/
theorem inTNF_hGraph_two {q r : ℕ} (hq : q ≤ 1) : InTNF (hGraph 2 q r) := by
  have hq_cases : q = 0 ∨ q = 1 := by omega
  rcases hq_cases with rfl | rfl
  · exact ⟨r + 2, by omega, Or.inr (Or.inr (Or.inr ⟨hGraphTwoZeroIsoComplCliqueMinusEdge r⟩))⟩
  · exact ⟨r + 2, by omega, Or.inr (Or.inr (Or.inl ⟨hGraphTwoOneIsoBot r⟩))⟩

/-- For `q ≤ 1`, `inducedFreeClass (hGraph 2 q r)` is not feasible. -/
theorem not_isFeasible_inducedFreeClass_hGraph_two {q r : ℕ} (hq : q ≤ 1) :
    ¬ IsFeasible (inducedFreeClass (hGraph 2 q r)) :=
  not_isFeasible_inducedFreeClass_of_inTNF (inTNF_hGraph_two hq)

/-- Isomorphism $H(3, 0, 0) \cong K_3$. -/
def hGraphThreeZeroZeroIsoTop : hGraph 3 0 0 ≃g (⊤ : SimpleGraph (Fin 3)) where
  toEquiv := Equiv.sumEmpty (Fin 3) (Fin 0)
  map_rel_iff' {x y} := by
    rcases x with i | i <;> rcases y with j | j
    · change (⊤ : SimpleGraph (Fin 3)).Adj i j ↔ (hGraph 3 0 0).Adj (.inl i) (.inl j)
      simp [hGraph_zero_eq_top_sum_bot]
    · exact Fin.elim0 j
    · exact Fin.elim0 i
    · exact Fin.elim0 i

/-- Isomorphism $H(3, 1, 0) \cong K_3 \setminus K_2$. -/
def hGraphThreeOneZeroIsoCliqueMinusEdge : hGraph 3 1 0 ≃g cliqueMinusEdge 3 :=
  hGraphOneZeroIsoCliqueMinusEdge 3

/-- Isomorphism $H(3, 1, r) \cong \overline{H(3 + r, 2, 0)}$ realizing $(K_3 \setminus K_2) \cup
\overline{K_r}$ as the complement of $K_{3+r} \setminus K_{1,2}$ (in particular the paw
complement for $r = 1$). -/
def hGraphThreeOneIsoCompl (r : ℕ) : hGraph 3 1 r ≃g (hGraph (3 + r) 2 0)ᶜ where
  toFun
    | .inl i =>
        if i.val = 0 then .inl ⟨1, by omega⟩
        else if i.val = 1 then .inl ⟨2, by omega⟩
        else .inl ⟨0, by omega⟩
    | .inr k => .inl ⟨3 + k.val, by omega⟩
  invFun
    | .inl i =>
        if h0 : i.val = 0 then .inl 2
        else if h1 : i.val = 1 then .inl 0
        else if h2 : i.val = 2 then .inl 1
        else .inr ⟨i.val - 3, by omega⟩
    | .inr j => Fin.elim0 j
  left_inv x := by
    rcases x with i | k
    · fin_cases i <;> rfl
    · dsimp only
      split_ifs <;> first | omega | simp
  right_inv y := by
    rcases y with i | j
    · dsimp only
      split_ifs with h0 h1 h2
      · simp [Fin.ext_iff, h0]
      · simp [Fin.ext_iff, h1]
      · simp [Fin.ext_iff, h2]
      · simp [Fin.ext_iff]; omega
    · exact Fin.elim0 j
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk]
    rcases x with i | k <;> rcases y with j | l <;> dsimp only
    · fin_cases i <;> fin_cases j <;> simp [compl_adj]
    · split_ifs <;> simp [compl_adj, Fin.ext_iff]; omega
    · split_ifs <;> simp [compl_adj, Fin.ext_iff]; omega
    · simp [compl_adj, Fin.ext_iff]

/-- For $r = 1$, $H(3, 1, 1)$ is isomorphic to the complement of the paw graph $H(4, 2, 0)$. -/
def hGraphThreeOneOneIsoComplPaw : hGraph 3 1 1 ≃g (hGraph 4 2 0)ᶜ :=
  hGraphThreeOneIsoCompl 1

/-- Case $p = 3$ (feasibility): `inducedFreeClass (hGraph 3 q r)` (`q ≤ 2`) is feasible if and
only if `q ≠ 2` and `1 ≤ r`. -/
theorem isFeasible_inducedFreeClass_hGraph_three_iff {q r : ℕ} (hq : q ≤ 2) :
    IsFeasible (inducedFreeClass (hGraph 3 q r)) ↔ q ≠ 2 ∧ 1 ≤ r := by
  have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  rcases hq_cases with rfl | rfl | rfl
  · by_cases hr : r = 0
    · subst hr
      refine ⟨fun hfeas ↦ False.elim (not_isFeasible_inducedFreeClass_of_inTNF
        ⟨3, by omega, Or.inl ⟨hGraphThreeZeroZeroIsoTop⟩⟩ hfeas), fun ⟨_, h⟩ ↦ by omega⟩
    · simp only [ne_eq, OfNat.zero_ne_ofNat, not_false_eq_true, true_and]
      refine ⟨fun _ ↦ by omega, fun hr1 ↦ isFeasible_inducedFreeClass_hGraph_zero le_rfl hr1⟩
  · by_cases hr : r = 0
    · subst hr
      refine ⟨fun hfeas ↦ False.elim (not_isFeasible_inducedFreeClass_of_inTNF
        ⟨3, by omega, Or.inr (Or.inl ⟨hGraphThreeOneZeroIsoCliqueMinusEdge⟩)⟩ hfeas),
        fun h ↦ by omega⟩
    · refine ⟨fun _ ↦ ⟨by omega, by omega⟩, fun hr1 ↦ ?_⟩
      rw [inducedFreeClass_congr (hGraphThreeOneIsoCompl r),
        isFeasible_inducedFreeClass_compl_iff]
      exact isFeasible_inducedFreeClass_hGraph_of_two_le (by omega) le_rfl (by omega)
  · simp only [ne_eq, not_true_eq_false, false_and, iff_false]
    rw [inducedFreeClass_congr (hGraphSubOneIso 3 r (by omega))]
    exact not_isFeasible_inducedFreeClass_hGraph_two (Nat.zero_le 1)

/-- Case $p = 3$ (`InTNF` characterization): for `q ≤ 2`, `hGraph 3 q r` belongs to `InTNF` if
and only if `q = 2` or `r = 0`. -/
theorem inTNF_hGraph_three_iff {q r : ℕ} (hq : q ≤ 2) :
    InTNF (hGraph 3 q r) ↔ q = 2 ∨ r = 0 := by
  constructor
  · intro htnf
    by_contra hnot
    rw [not_or] at hnot
    have hfeas := (isFeasible_inducedFreeClass_hGraph_three_iff hq).mpr
      ⟨hnot.1, Nat.pos_of_ne_zero hnot.2⟩
    exact not_isFeasible_inducedFreeClass_of_inTNF htnf hfeas
  · intro h
    rcases h with rfl | rfl
    · exact InTNF.of_iso (hGraphSubOneIso 3 r (by omega)).symm (inTNF_hGraph_two (Nat.zero_le 1))
    · have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 := by omega
      rcases hq_cases with rfl | rfl | rfl
      · exact ⟨3, by omega, Or.inl ⟨hGraphThreeZeroZeroIsoTop⟩⟩
      · exact ⟨3, by omega, Or.inr (Or.inl ⟨hGraphThreeOneZeroIsoCliqueMinusEdge⟩)⟩
      · exact InTNF.of_iso (hGraphSubOneIso 3 0 (by omega)).symm (inTNF_hGraph_two (Nat.zero_le 1))

/-- Case $p \ge 4$, $q = p - 1$: `inducedFreeClass (hGraph p (p - 1) r)` is feasible for all
`r : ℕ`. -/
theorem isFeasible_inducedFreeClass_hGraph_sub_one {p r : ℕ} (hp : 4 ≤ p) :
    IsFeasible (inducedFreeClass (hGraph p (p - 1) r)) := by
  rw [inducedFreeClass_congr (hGraphSubOneIso p r (by omega))]
  exact isFeasible_inducedFreeClass_hGraph_zero (by omega) (by omega)

/-- For `4 ≤ p` and `1 ≤ r`, the complement `(hGraph p 1 r)ᶜ` contains an induced claw
`starGraph (0 : Fin 4)`. -/
theorem starGraph_isIndContained_compl_hGraph_one {p r : ℕ} (hp : 4 ≤ p) (hr : 1 ≤ r) :
    SimpleGraph.starGraph (0 : Fin 4) ⊴ (hGraph p 1 r)ᶜ := by
  let f : Fin 4 → Fin p ⊕ Fin r := fun
    | 0 => .inr ⟨0, hr⟩
    | 1 => .inl ⟨1, by omega⟩
    | 2 => .inl ⟨2, by omega⟩
    | 3 => .inl ⟨3, by omega⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [f, Fin.ext_iff] at hab ⊢
  refine ⟨⟨⟨f, hf_inj⟩, fun {a b} ↦ ?_⟩⟩
  change (hGraph p 1 r)ᶜ.Adj (f a) (f b) ↔ (SimpleGraph.starGraph (0 : Fin 4)).Adj a b
  fin_cases a <;> fin_cases b <;> simp [f, compl_adj, Fin.ext_iff]

/-- Case $p \ge 4$, $q = 1$, $r \ge 1$: `inducedFreeClass (hGraph p 1 r)` is feasible. -/
theorem isFeasible_inducedFreeClass_hGraph_one_of_pos {p r : ℕ} (hp : 4 ≤ p) (hr : 1 ≤ r) :
    IsFeasible (inducedFreeClass (hGraph p 1 r)) := by
  rw [← isFeasible_inducedFreeClass_compl_iff]
  exact (isFeasible_inducedFreeClass_starGraph (r := 3) le_rfl).inducedFreeClass_of_isIndContained
    (starGraph_isIndContained_compl_hGraph_one hp hr)

/-- Case $p \ge 4$, $q = 1$, $r = 0$: `inducedFreeClass (hGraph p 1 0)` is not feasible. -/
theorem not_isFeasible_inducedFreeClass_hGraph_one_zero {p : ℕ} (hp : 4 ≤ p) :
    ¬ IsFeasible (inducedFreeClass (hGraph p 1 0)) :=
  not_isFeasible_inducedFreeClass_of_inTNF
    ⟨p, by omega, Or.inr (Or.inl ⟨hGraphOneZeroIsoCliqueMinusEdge p⟩)⟩

private lemma not_isFeasible_of_subsingleton {W : Type*} [Subsingleton W]
    (H : SimpleGraph W) : ¬ IsFeasible (inducedFreeClass H) := by
  intro hfeas
  obtain ⟨V, _, G, hcard, hfree, _⟩ := hfeas 1 le_rfl 0 (by decide)
  obtain ⟨v0⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  refine hfree ⟨⟨⟨fun _ ↦ v0, fun _ _ _ ↦ Subsingleton.elim _ _⟩, fun {a b} ↦ ?_⟩⟩
  rw [Subsingleton.elim a b]
  simp

/-- Complete characterization of feasibility for `hGraph p q r` (`1 ≤ p`, `q ≤ p - 1`):
`inducedFreeClass (hGraph p q r)` is feasible if and only if `2 ≤ p + r` and
`¬ InTNF (hGraph p q r)`. -/
theorem isFeasible_inducedFreeClass_hGraph_iff {p q r : ℕ} (hp : 1 ≤ p) (hq : q ≤ p - 1) :
    IsFeasible (inducedFreeClass (hGraph p q r)) ↔ ¬ InTNF (hGraph p q r) ∧ 2 ≤ p + r := by
  refine ⟨fun hfeas ↦ ⟨fun htnf ↦ not_isFeasible_inducedFreeClass_of_inTNF htnf hfeas, ?_⟩, ?_⟩
  · by_contra hlt
    have hsub : Subsingleton (Fin p ⊕ Fin r) := by
      rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin]
      omega
    exact not_isFeasible_of_subsingleton (hGraph p q r) hfeas
  · rintro ⟨hntnf, h2⟩
    rcases (by omega : p = 1 ∨ p = 2 ∨ p = 3 ∨ 4 ≤ p) with rfl | rfl | rfl | hp4
    · have hq0 : q = 0 := by omega
      subst hq0
      exfalso
      exact hntnf ⟨1 + r, by omega, Or.inr (Or.inr (Or.inl ⟨{
        toEquiv := finSumFinEquiv
        map_rel_iff' := fun {x y} ↦ by
          rcases x with i | k <;> rcases y with j | l
          · simp [Subsingleton.elim i j]
          · simp
          · simp
          · simp }⟩))⟩
    · exfalso
      exact hntnf (inTNF_hGraph_two hq)
    · rw [inTNF_hGraph_three_iff hq] at hntnf
      push Not at hntnf
      exact (isFeasible_inducedFreeClass_hGraph_three_iff hq).mpr ⟨hntnf.1, by omega⟩
    · have hq_cases : q = 0 ∨ q = 1 ∨ (2 ≤ q ∧ q ≤ p - 2) ∨ q = p - 1 := by omega
      rcases hq_cases with rfl | rfl | ⟨hq2, hqp2⟩ | rfl
      · by_cases hr : r = 0
        · subst hr
          exfalso
          exact hntnf ⟨p, by omega, Or.inl ⟨{
            toEquiv := Equiv.sumEmpty (Fin p) (Fin 0)
            map_rel_iff' := fun {x y} ↦ by
              rcases x with i | i <;> rcases y with j | j
              · change (⊤ : SimpleGraph (Fin p)).Adj i j ↔ (hGraph p 0 0).Adj (.inl i) (.inl j)
                simp [hGraph_zero_eq_top_sum_bot]
              · exact Fin.elim0 j
              · exact Fin.elim0 i
              · exact Fin.elim0 i }⟩⟩
        · exact isFeasible_inducedFreeClass_hGraph_zero (by omega) (by omega)
      · by_cases hr : r = 0
        · subst hr
          exfalso
          exact hntnf ⟨p, by omega, Or.inr (Or.inl ⟨hGraphOneZeroIsoCliqueMinusEdge p⟩)⟩
        · exact isFeasible_inducedFreeClass_hGraph_one_of_pos hp4 (by omega)
      · exact isFeasible_inducedFreeClass_hGraph_of_two_le hp4 hq2 hqp2
      · exact isFeasible_inducedFreeClass_hGraph_sub_one hp4

end HGraphClassification

/-! ### 2. Induced Subgraphs of `hGraph` and the Main Theorem -/

section MainTheorem

private noncomputable def subtypeSumFinEquiv {α : Type*}
    (s : Finset α) (n : ℕ) (h : s.card = n) : s ≃ Fin n :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, h])

private theorem exists_hGraph_iso_of_embedding_hasZero {W : Type*} [Fintype W]
    {G : SimpleGraph W} {p₀ q₀ r₀ : ℕ} (e : G ↪g hGraph p₀ q₀ r₀)
    (A B : Finset W)
    (hA_spec : ∀ w : W, w ∈ A ↔ ∃ i : Fin p₀, e w = .inl i)
    (hB_spec : ∀ w : W, w ∈ B ↔ ∃ j : Fin r₀, e w = .inr j)
    (w₀ : W) (hw₀ : w₀ ∈ A) (i₀ : Fin p₀) (he₀ : e w₀ = .inl i₀) (hi₀ : i₀.val = 0) :
    ∃ p q r : ℕ, 1 ≤ p ∧ q ≤ p - 1 ∧ p + r = Fintype.card W ∧ Nonempty (G ≃g hGraph p q r) := by
  classical
  let Q : Finset W := (A.erase w₀).filter fun w ↦ ¬ G.Adj w₀ w
  let P : Finset W := (A.erase w₀).filter fun w ↦ G.Adj w₀ w
  have hdisj_AB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    obtain ⟨i, hi⟩ := (hA_spec w).mp hwA
    obtain ⟨j, hj⟩ := (hB_spec w).mp hwB
    cases hi.symm.trans hj
  have hunion_AB : A ∪ B = Finset.univ := by
    ext w
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    cases hw : e w with
    | inl i => exact Or.inl ((hA_spec w).mpr ⟨i, hw⟩)
    | inr j => exact Or.inr ((hB_spec w).mpr ⟨j, hw⟩)
  have hdisj_QP : Disjoint Q P := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
  have hunion_QP : Q ∪ P = A.erase w₀ := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter, Q, P]
    tauto
  have hQ_card : Q.card + P.card = A.card - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj_QP, hunion_QP, Finset.card_erase_of_mem hw₀]
  have hAB_card : A.card + B.card = Fintype.card W := by
    rw [← Finset.card_union_of_disjoint hdisj_AB, hunion_AB, Finset.card_univ]
  have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨w₀, hw₀⟩
  let p : ℕ := 1 + Q.card + P.card
  let q : ℕ := Q.card
  let r : ℕ := B.card
  have hp1 : 1 ≤ p := by omega
  have hqp : q ≤ p - 1 := by omega
  have hpr : p + r = Fintype.card W := by omega
  let eQ : Q ≃ Fin Q.card := subtypeSumFinEquiv Q Q.card rfl
  let eP : P ≃ Fin P.card := subtypeSumFinEquiv P P.card rfl
  let eB : B ≃ Fin B.card := subtypeSumFinEquiv B B.card rfl
  have hW_split : ∀ w : W, w = w₀ ∨ w ∈ Q ∨ w ∈ P ∨ w ∈ B := by
    intro w
    by_cases hw : w = w₀
    · exact Or.inl hw
    · have hwU : w ∈ A ∪ B := hunion_AB.symm ▸ Finset.mem_univ w
      rcases Finset.mem_union.mp hwU with hwA | hwB
      · have hw_er : w ∈ A.erase w₀ := Finset.mem_erase.mpr ⟨hw, hwA⟩
        rcases Finset.mem_union.mp (hunion_QP.symm ▸ hw_er) with hwQ | hwP
        · exact Or.inr (Or.inl hwQ)
        · exact Or.inr (Or.inr (Or.inl hwP))
      · exact Or.inr (Or.inr (Or.inr hwB))
  have hadj_inl : ∀ {u v : W}, u ∈ A → v ∈ A → u ≠ v →
      u ≠ w₀ → v ≠ w₀ → G.Adj u v := by
    intro u v hu hv huv hu0 hv0
    obtain ⟨iu, hiu⟩ := (hA_spec u).mp hu
    obtain ⟨iv, hiv⟩ := (hA_spec v).mp hv
    have hne_i : iu ≠ iv :=
      fun heq ↦ huv (e.injective (hiu.trans (congrArg Sum.inl heq |>.trans hiv.symm)))
    have hiu0 : iu.val ≠ 0 := fun h0 ↦ hu0 (e.injective (hiu.trans (by
      rw [he₀]; exact congrArg Sum.inl (Fin.ext (h0.trans hi₀.symm)))))
    have hiv0 : iv.val ≠ 0 := fun h0 ↦ hv0 (e.injective (hiv.trans (by
      rw [he₀]; exact congrArg Sum.inl (Fin.ext (h0.trans hi₀.symm)))))
    rw [← e.map_rel_iff, hiu, hiv, hGraph_adj_inl]
    refine ⟨hne_i, ?_⟩
    rintro (⟨h0, _⟩ | ⟨h0, _⟩) <;> [exact hiu0 h0; exact hiv0 h0]
  have hadj_not_B : ∀ {u v : W}, v ∈ B → ¬ G.Adj u v := by
    intro u v hv hadj
    obtain ⟨j, hj⟩ := (hB_spec v).mp hv
    have hadj' := e.map_rel_iff.mpr hadj
    rw [hj] at hadj'
    cases hu : e u with
    | inl i => rw [hu] at hadj'; simp at hadj'
    | inr k => rw [hu] at hadj'; simp at hadj'
  let f : W → Fin p ⊕ Fin r := fun w ↦
    if w = w₀ then .inl ⟨0, hp1⟩
    else if hQ : w ∈ Q then .inl ⟨1 + (eQ ⟨w, hQ⟩).val, by omega⟩
    else if hP : w ∈ P then .inl ⟨1 + Q.card + (eP ⟨w, hP⟩).val, by omega⟩
    else if hB : w ∈ B then .inr (eB ⟨w, hB⟩)
    else .inl ⟨0, hp1⟩
  have hf_w0 : f w₀ = .inl ⟨0, hp1⟩ := by simp [f]
  have hf_Q : ∀ {w} (hw : w ∈ Q), f w = .inl ⟨1 + (eQ ⟨w, hw⟩).val, by omega⟩ := by
    intro w hw
    have hne : w ≠ w₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).1
    simp [f, hne, hw]
  have hf_P : ∀ {w} (hw : w ∈ P), f w = .inl ⟨1 + Q.card + (eP ⟨w, hw⟩).val, by omega⟩ := by
    intro w hw
    have hne : w ≠ w₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).1
    have hnotQ : w ∉ Q := Finset.disjoint_right.mp hdisj_QP hw
    simp [f, hne, hnotQ, hw]
  have hf_B : ∀ {w} (hw : w ∈ B), f w = .inr (eB ⟨w, hw⟩) := by
    intro w hw
    have hnotA : w ∉ A := Finset.disjoint_right.mp hdisj_AB hw
    have hne : w ≠ w₀ := fun h ↦ hnotA (h ▸ hw₀)
    have hnotQ : w ∉ Q := fun hq ↦ hnotA (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).2
    have hnotP : w ∉ P := fun hp ↦ hnotA (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2
    simp [f, hne, hnotQ, hnotP, hw]
  have hf_inj : Function.Injective f := by
    intro u v huv
    rcases hW_split u with rfl | huQ | huP | huB <;> rcases hW_split v with rfl | hvQ | hvP | hvB
    · rfl
    · rw [hf_w0, hf_Q hvQ] at huv
      have hval := congrArg Fin.val (Sum.inl.inj huv); dsimp at hval; omega
    · rw [hf_w0, hf_P hvP] at huv
      have hval := congrArg Fin.val (Sum.inl.inj huv); dsimp at hval; omega
    · rw [hf_w0, hf_B hvB] at huv; cases huv
    · rw [hf_Q huQ, hf_w0] at huv
      have hval := congrArg Fin.val (Sum.inl.inj huv); dsimp at hval; omega
    · rw [hf_Q huQ, hf_Q hvQ] at huv
      have hval := congrArg Fin.val (Sum.inl.inj huv)
      have heq : (eQ ⟨u, huQ⟩) = (eQ ⟨v, hvQ⟩) := Fin.ext (by dsimp at hval; omega)
      exact congrArg Subtype.val (eQ.injective heq)
    · rw [hf_Q huQ, hf_P hvP] at huv
      have hval := congrArg Fin.val (Sum.inl.inj huv); dsimp at hval; omega
    · rw [hf_Q huQ, hf_B hvB] at huv; cases huv
    · rw [hf_P huP, hf_w0] at huv
      have hval := congrArg Fin.val (Sum.inl.inj huv); dsimp at hval; omega
    · rw [hf_P huP, hf_Q hvQ] at huv
      have hval := congrArg Fin.val (Sum.inl.inj huv); dsimp at hval; omega
    · rw [hf_P huP, hf_P hvP] at huv
      have hval := congrArg Fin.val (Sum.inl.inj huv)
      have heq : (eP ⟨u, huP⟩) = (eP ⟨v, hvP⟩) := Fin.ext (by dsimp at hval; omega)
      exact congrArg Subtype.val (eP.injective heq)
    · rw [hf_P huP, hf_B hvB] at huv; cases huv
    · rw [hf_B huB, hf_w0] at huv; cases huv
    · rw [hf_B huB, hf_Q hvQ] at huv; cases huv
    · rw [hf_B huB, hf_P hvP] at huv; cases huv
    · rw [hf_B huB, hf_B hvB] at huv
      exact congrArg Subtype.val (eB.injective (Sum.inr.inj huv))
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, ← hpr]⟩
  let eqv : W ≃ Fin p ⊕ Fin r := Equiv.ofBijective f hf_bij
  refine ⟨p, q, r, hp1, hqp, hpr, ⟨{
    toEquiv := eqv
    map_rel_iff' := fun {u v} ↦ by
      change (hGraph p q r).Adj (f u) (f v) ↔ G.Adj u v
      rcases hW_split u with rfl | huQ | huP | huB <;>
        rcases hW_split v with rfl | hvQ | hvP | hvB
      · simp [hf_w0]
      · have hnotadj : ¬ G.Adj u v := (Finset.mem_filter.mp hvQ).2
        simp only [hf_w0, hf_Q hvQ, hGraph_adj_inl, ne_eq, Fin.ext_iff, hnotadj, iff_false,
          not_and, not_not]
        intro _
        exact Or.inl ⟨trivial, by omega, by omega⟩
      · have hadj : G.Adj u v := (Finset.mem_filter.mp hvP).2
        simp only [hf_w0, hf_P hvP, hGraph_adj_inl, hadj, iff_true, ne_eq, Fin.ext_iff]
        refine ⟨by omega, ?_⟩
        rintro (⟨_, _, _⟩ | ⟨_, _⟩) <;> omega
      · simp [hf_w0, hf_B hvB, hadj_not_B hvB]
      · have hnotadj : ¬ G.Adj u v := fun h ↦ (Finset.mem_filter.mp huQ).2 h.symm
        simp only [hf_Q huQ, hf_w0, hGraph_adj_inl, ne_eq, Fin.ext_iff, hnotadj, iff_false,
          not_and, not_not]
        intro _
        exact Or.inr ⟨trivial, by omega, by omega⟩
      · by_cases huv : u = v
        · subst huv; simp [hf_Q huQ]
        · have hadj : G.Adj u v := hadj_inl (Finset.mem_erase.mp (Finset.mem_filter.mp huQ).1).2
            (Finset.mem_erase.mp (Finset.mem_filter.mp hvQ).1).2 huv
            (Finset.mem_erase.mp (Finset.mem_filter.mp huQ).1).1
            (Finset.mem_erase.mp (Finset.mem_filter.mp hvQ).1).1
          simp only [hf_Q huQ, hf_Q hvQ, hGraph_adj_inl, hadj, iff_true, ne_eq, Fin.ext_iff]
          refine ⟨fun h ↦ huv (congrArg Subtype.val
            (eQ.injective (Fin.ext (by omega) : eQ ⟨u, huQ⟩ = eQ ⟨v, hvQ⟩))), ?_⟩
          rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> omega
      · have huv : u ≠ v := fun h ↦ Finset.disjoint_left.mp hdisj_QP huQ (h ▸ hvP)
        have hadj : G.Adj u v := hadj_inl (Finset.mem_erase.mp (Finset.mem_filter.mp huQ).1).2
          (Finset.mem_erase.mp (Finset.mem_filter.mp hvP).1).2 huv
          (Finset.mem_erase.mp (Finset.mem_filter.mp huQ).1).1
          (Finset.mem_erase.mp (Finset.mem_filter.mp hvP).1).1
        simp only [hf_Q huQ, hf_P hvP, hGraph_adj_inl, hadj, iff_true, ne_eq, Fin.ext_iff]
        refine ⟨by omega, ?_⟩
        rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> omega
      · simp [hf_Q huQ, hf_B hvB, hadj_not_B hvB]
      · have hadj : G.Adj u v := ((Finset.mem_filter.mp huP).2).symm
        simp only [hf_P huP, hf_w0, hGraph_adj_inl, hadj, iff_true, ne_eq, Fin.ext_iff]
        refine ⟨by omega, ?_⟩
        rintro (⟨_, _⟩ | ⟨_, _, _⟩) <;> omega
      · have huv : u ≠ v := fun h ↦ Finset.disjoint_right.mp hdisj_QP (h ▸ huP) hvQ
        have hadj : G.Adj u v := hadj_inl (Finset.mem_erase.mp (Finset.mem_filter.mp huP).1).2
          (Finset.mem_erase.mp (Finset.mem_filter.mp hvQ).1).2 huv
          (Finset.mem_erase.mp (Finset.mem_filter.mp huP).1).1
          (Finset.mem_erase.mp (Finset.mem_filter.mp hvQ).1).1
        simp only [hf_P huP, hf_Q hvQ, hGraph_adj_inl, hadj, iff_true, ne_eq, Fin.ext_iff]
        refine ⟨by omega, ?_⟩
        rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> omega
      · by_cases huv : u = v
        · subst huv; simp [hf_P huP]
        · have hadj : G.Adj u v := hadj_inl (Finset.mem_erase.mp (Finset.mem_filter.mp huP).1).2
            (Finset.mem_erase.mp (Finset.mem_filter.mp hvP).1).2 huv
            (Finset.mem_erase.mp (Finset.mem_filter.mp huP).1).1
            (Finset.mem_erase.mp (Finset.mem_filter.mp hvP).1).1
          simp only [hf_P huP, hf_P hvP, hGraph_adj_inl, hadj, iff_true, ne_eq, Fin.ext_iff]
          refine ⟨fun h ↦ huv (congrArg Subtype.val
            (eP.injective (Fin.ext (by omega) : eP ⟨u, huP⟩ = eP ⟨v, hvP⟩))), ?_⟩
          rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> omega
      · simp [hf_P huP, hf_B hvB, hadj_not_B hvB]
      · simp only [hf_B huB, hf_w0, hGraph_adj_inr_inl, false_iff]
        exact fun h ↦ hadj_not_B huB h.symm
      · simp only [hf_B huB, hf_Q hvQ, hGraph_adj_inr_inl, false_iff]
        exact fun h ↦ hadj_not_B huB h.symm
      · simp only [hf_B huB, hf_P hvP, hGraph_adj_inr_inl, false_iff]
        exact fun h ↦ hadj_not_B huB h.symm
      · simp [hf_B huB, hf_B hvB, hadj_not_B hvB] }⟩⟩

private theorem exists_hGraph_iso_of_embedding_noZero {W : Type*} [Fintype W]
    [Nonempty W] {G : SimpleGraph W} {p₀ q₀ r₀ : ℕ} (e : G ↪g hGraph p₀ q₀ r₀)
    (A B : Finset W)
    (hA_spec : ∀ w : W, w ∈ A ↔ ∃ i : Fin p₀, e w = .inl i)
    (hB_spec : ∀ w : W, w ∈ B ↔ ∃ j : Fin r₀, e w = .inr j)
    (hno0 : ∀ w ∈ A, ∀ i : Fin p₀, e w = .inl i → i.val ≠ 0) :
    ∃ p q r : ℕ, 1 ≤ p ∧ q ≤ p - 1 ∧ p + r = Fintype.card W ∧ Nonempty (G ≃g hGraph p q r) := by
  classical
  have hdisj_AB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    obtain ⟨i, hi⟩ := (hA_spec w).mp hwA
    obtain ⟨j, hj⟩ := (hB_spec w).mp hwB
    cases hi.symm.trans hj
  have hunion_AB : A ∪ B = Finset.univ := by
    ext w
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    cases hw : e w with
    | inl i => exact Or.inl ((hA_spec w).mpr ⟨i, hw⟩)
    | inr j => exact Or.inr ((hB_spec w).mpr ⟨j, hw⟩)
  have hAB_card : A.card + B.card = Fintype.card W := by
    rw [← Finset.card_union_of_disjoint hdisj_AB, hunion_AB, Finset.card_univ]
  have hadj_not_B : ∀ {u v : W}, v ∈ B → ¬ G.Adj u v := by
    intro u v hv hadj
    obtain ⟨j, hj⟩ := (hB_spec v).mp hv
    have hadj' := e.map_rel_iff.mpr hadj
    rw [hj] at hadj'
    cases hu : e u with
    | inl i => rw [hu] at hadj'; simp at hadj'
    | inr k => rw [hu] at hadj'; simp at hadj'
  by_cases hAne : A.Nonempty
  · have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr hAne
    let eA : A ≃ Fin A.card := subtypeSumFinEquiv A A.card rfl
    let eB : B ≃ Fin B.card := subtypeSumFinEquiv B B.card rfl
    let f : W → Fin A.card ⊕ Fin B.card := fun w ↦
      if hA : w ∈ A then .inl (eA ⟨w, hA⟩)
      else .inr (eB ⟨w, (Finset.mem_union.mp (hunion_AB.symm ▸ Finset.mem_univ w)).resolve_left hA⟩)
    have hf_A : ∀ {x} (hx : x ∈ A), f x = .inl (eA ⟨x, hx⟩) := fun hx ↦ by simp [f, hx]
    have hf_B : ∀ {x} (hx : x ∈ B), f x = .inr (eB ⟨x, hx⟩) := fun {x} hx ↦ by
      have hnotA : x ∉ A := Finset.disjoint_right.mp hdisj_AB hx
      simp [f, hnotA]
    have hf_inj : Function.Injective f := by
      intro u v huv
      rcases Finset.mem_union.mp (hunion_AB.symm ▸ Finset.mem_univ u) with huA | huB <;>
        rcases Finset.mem_union.mp (hunion_AB.symm ▸ Finset.mem_univ v) with hvA | hvB
      · rw [hf_A huA, hf_A hvA] at huv
        exact congrArg Subtype.val (eA.injective (Sum.inl.inj huv))
      · rw [hf_A huA, hf_B hvB] at huv; cases huv
      · rw [hf_B huB, hf_A hvA] at huv; cases huv
      · rw [hf_B huB, hf_B hvB] at huv
        exact congrArg Subtype.val (eB.injective (Sum.inr.inj huv))
    have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hAB_card]⟩
    refine ⟨A.card, 0, B.card, hA_pos, Nat.zero_le _, hAB_card, ⟨{
      toEquiv := Equiv.ofBijective f hf_bij
      map_rel_iff' := fun {u v} ↦ by
        change (hGraph A.card 0 B.card).Adj (f u) (f v) ↔ G.Adj u v
        rcases Finset.mem_union.mp (hunion_AB.symm ▸ Finset.mem_univ u) with huA | huB <;>
          rcases Finset.mem_union.mp (hunion_AB.symm ▸ Finset.mem_univ v) with hvA | hvB
        · rw [hf_A huA, hf_A hvA, hGraph_zero_eq_top_sum_bot, sum_adj_inl, top_adj]
          constructor
          · intro hne
            have huv : u ≠ v := fun h ↦ hne (by subst h; rfl)
            obtain ⟨iu, hiu⟩ := (hA_spec u).mp huA
            obtain ⟨iv, hiv⟩ := (hA_spec v).mp hvA
            have hne_i : iu ≠ iv :=
              fun h ↦ huv (e.injective (hiu.trans (congrArg Sum.inl h |>.trans hiv.symm)))
            rw [← e.map_rel_iff, hiu, hiv, hGraph_adj_inl]
            refine ⟨hne_i, ?_⟩
            rintro (⟨h0, _⟩ | ⟨h0, _⟩)
            · exact hno0 u huA iu hiu h0
            · exact hno0 v hvA iv hiv h0
          · intro hadj heq
            exact G.ne_of_adj hadj (congrArg Subtype.val (eA.injective heq))
        · simp [hf_A huA, hf_B hvB, hadj_not_B hvB]
        · simp only [hf_B huB, hf_A hvA, hGraph_adj_inr_inl, false_iff]
          exact fun h ↦ hadj_not_B huB h.symm
        · simp [hf_B huB, hf_B hvB, hadj_not_B hvB] }⟩⟩
  · have hA_empty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
    have hB_univ : B = Finset.univ := by rw [← hunion_AB, hA_empty, Finset.empty_union]
    have hG_bot : G = ⊥ := by
      ext u v
      simp only [bot_adj, iff_false]
      exact hadj_not_B (hB_univ ▸ Finset.mem_univ v)
    have hcard_pos : 1 ≤ Fintype.card W := Fintype.card_pos
    let eqv : W ≃ Fin 1 ⊕ Fin (Fintype.card W - 1) :=
      (Fintype.equivFin W).trans
        ((finCongr (by omega : Fintype.card W = 1 + (Fintype.card W - 1))).trans
          finSumFinEquiv.symm)
    have hbot_iso : hGraph 1 0 (Fintype.card W - 1) = ⊥ := by
      ext (i | i) (j | j)
      · simp [Subsingleton.elim i j]
      · simp
      · simp
      · simp
    refine ⟨1, 0, Fintype.card W - 1, le_rfl, Nat.le_refl 0, by omega, ⟨{
      toEquiv := eqv
      map_rel_iff' := fun {u v} ↦ by
        rw [hG_bot, hbot_iso]
        simp }⟩⟩

/-- Every nonempty induced subgraph of `hGraph p₀ q₀ r₀` is finite and isomorphic to
`hGraph p q r` for some `p, q, r : ℕ` with `1 ≤ p`, `q ≤ p - 1`, and `p + r = Nat.card W`. -/
theorem exists_hGraph_iso_of_embedding {W : Type*} [Nonempty W] {G : SimpleGraph W}
    {p₀ q₀ r₀ : ℕ} (e : G ↪g hGraph p₀ q₀ r₀) :
    ∃ p q r : ℕ, 1 ≤ p ∧ q ≤ p - 1 ∧ p + r = Nat.card W ∧ Nonempty (G ≃g hGraph p q r) := by
  classical
  have hfin : Finite W := Finite.of_injective e e.injective
  have : Fintype W := Fintype.ofFinite W
  let A : Finset W := Finset.univ.filter fun w ↦ ∃ i : Fin p₀, e w = .inl i
  let B : Finset W := Finset.univ.filter fun w ↦ ∃ j : Fin r₀, e w = .inr j
  have hA_spec : ∀ w : W, w ∈ A ↔ ∃ i : Fin p₀, e w = .inl i := fun w ↦ by simp [A]
  have hB_spec : ∀ w : W, w ∈ B ↔ ∃ j : Fin r₀, e w = .inr j := fun w ↦ by simp [B]
  rw [Nat.card_eq_fintype_card]
  by_cases h0 : ∃ w₀ ∈ A, ∃ i₀ : Fin p₀, e w₀ = .inl i₀ ∧ i₀.val = 0
  · obtain ⟨w₀, hw₀, i₀, he₀, hi₀⟩ := h0
    exact exists_hGraph_iso_of_embedding_hasZero e A B hA_spec hB_spec w₀ hw₀ i₀ he₀ hi₀
  · push Not at h0
    exact exists_hGraph_iso_of_embedding_noZero e A B hA_spec hB_spec h0

/-- **Main Theorem**: for any nontrivial graph `G : SimpleGraph W`, the family
`inducedFreeClass G` of all induced `G`-free graphs is feasible if and only if `¬ InTNF G`, i.e.
`G` is not isomorphic to $K_k$, $K_k \setminus K_2$, $\overline{K_k}$, or
$\overline{K_k \setminus K_2}$ for any $k \ge 2$. -/
theorem isFeasible_inducedFreeClass_iff {W : Type*} [Nontrivial W] (G : SimpleGraph W) :
    IsFeasible (inducedFreeClass G) ↔ ¬ InTNF G := by
  refine ⟨fun hfeas htnf ↦ not_isFeasible_inducedFreeClass_of_inTNF htnf hfeas, fun hntnf ↦ ?_⟩
  by_contra hnotfeas
  have hnot_all : ¬ ∀ p q r : ℕ, 1 ≤ p → q ≤ p - 1 → (hGraph p q r).IsInducedSubgraphFree G := by
    intro hall
    apply hnotfeas
    intro n hn m hm
    obtain ⟨p, q, r, hp, hq, hpr, hedge⟩ := exists_card_edgeFinset_hGraph_eq hn hm
    refine ⟨Fin p ⊕ Fin r, inferInstance, hGraph p q r, ?_, hall p q r hp hq, ?_⟩
    · simp [Fintype.card_sum, Fintype.card_fin, hpr]
    · classical
      rw [Nat.card_eq_fintype_card, card_edgeSet]
      convert hedge
  push Not at hnot_all
  obtain ⟨p₀, q₀, r₀, _, _, hnotfree⟩ := hnot_all
  rw [isInducedSubgraphFree_iff, not_isEmpty_iff] at hnotfree
  obtain ⟨e⟩ := hnotfree
  have hfin : Finite W := Finite.of_injective e e.injective
  obtain ⟨p, q, r, hp, hq, hpr, ⟨iso⟩⟩ := exists_hGraph_iso_of_embedding e
  have hcard2 : 2 ≤ p + r := by
    rw [hpr]
    exact Finite.one_lt_card_iff_nontrivial.mpr ‹Nontrivial W›
  have hntnf_h : ¬ InTNF (hGraph p q r) := fun h ↦ hntnf (InTNF.of_iso iso.symm h)
  have hfeas_h : IsFeasible (inducedFreeClass (hGraph p q r)) :=
    (isFeasible_inducedFreeClass_hGraph_iff hp hq).mpr ⟨hntnf_h, hcard2⟩
  rw [← inducedFreeClass_congr iso] at hfeas_h
  exact hnotfeas hfeas_h

/-- Unrestricted Main Theorem for arbitrary `W : Type*`: `inducedFreeClass G` is feasible if and
only if `W` is nontrivial (`|W| ≥ 2`) and `¬ InTNF G`. -/
theorem isFeasible_inducedFreeClass_iff_nontrivial {W : Type*} (G : SimpleGraph W) :
    IsFeasible (inducedFreeClass G) ↔ Nontrivial W ∧ ¬ InTNF G := by
  by_cases hnt : Nontrivial W
  · simp only [hnt, true_and]
    exact isFeasible_inducedFreeClass_iff G
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact ⟨fun hfeas ↦ False.elim (not_isFeasible_of_subsingleton G hfeas),
      fun ⟨hnontriv, _⟩ ↦ False.elim (not_nontrivial_iff_subsingleton.mpr hnt hnontriv)⟩

/-- Boundary non-feasibility witness for `K_1`: `⊤ : SimpleGraph (Fin 1)` is not in `InTNF`
(since `InTNF` restricts to `k ≥ 2`), yet `inducedFreeClass (⊤ : SimpleGraph (Fin 1))` is not
feasible. -/
theorem not_inTNF_top_fin_one_and_not_isFeasible :
    ¬ InTNF (⊤ : SimpleGraph (Fin 1)) ∧
      ¬ IsFeasible (inducedFreeClass (⊤ : SimpleGraph (Fin 1))) := by
  refine ⟨?_, not_isFeasible_of_subsingleton _⟩
  rintro ⟨k, hk, hiso⟩
  rcases hiso with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ <;>
    have hcard := Fintype.card_congr f.toEquiv <;> simp at hcard <;> omega

/-- Concrete intended-domain witness: `inducedFreeClass (pathGraph 4)` ($P_4$-free graphs) is
feasible and `pathGraph 4 ∉ InTNF`. -/
theorem isFeasible_inducedFreeClass_pathGraph_four_witness :
    IsFeasible (inducedFreeClass (pathGraph 4)) ∧ ¬ InTNF (pathGraph 4) :=
  ⟨isFeasible_inducedFreeClass_pathGraph (r := 3) le_rfl,
    (isFeasible_inducedFreeClass_iff (pathGraph 4)).mp
      (isFeasible_inducedFreeClass_pathGraph (r := 3) le_rfl)⟩

end MainTheorem

end Papers.arxiv_2311_01082
