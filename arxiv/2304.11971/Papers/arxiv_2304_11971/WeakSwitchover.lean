module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dániel Keliger, László Lovász, Tamás Móri, and Gergely Ódor,
"Switchover phenomenon for general graphs", arXiv:2304.11971v1
(https://arxiv.org/abs/2304.11971; Journal of Graph Theory, 2024-10-08,
DOI 10.1002/jgt.23184). Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2304_11971.Asymptotics

import TauCeti.Probability.Distributions.Hypergeometric.Moments
import TauCeti.Probability.Distributions.Hypergeometric.Sampling

/-!
# Weak Switchover Phenomenon and Extreme-$\beta$ Comparisons

Formalization of the deterministic and random-seed extreme-$\beta$ comparisons, average-degree
ratio remarks, and weak switchover corollary from
`swtichover_2023_april.tex` (Sections 2.2 and 3.1).

## Main declarations

- **Extreme-$\beta$ deterministic comparisons**:
  `exists_expectedInfected_gt_of_edgeBoundary_gt`,
  `exists_expectedInfected_gt_of_interedgesCount_gt`,
  `exists_expectedInfected_lt_of_hasPropertyStar_singleton`,
  `exists_expectedInfected_lt_of_hasPropertyStar`,
  `exists_expectedInfected_gt_of_hasPropertyStar`,
  `not_extreme_b_of_card_ge_two`.
- **Random-seed weak switchover**:
  `exists_expectedInfectedRand_gt_of_avgDeg_gt`,
  `exists_expectedInfectedRand_lt_of_hasPropertyStar`,
  `one_le_centralExtreme_ratio`,
  `centralExtreme_ratio_sub_one_le`,
  `avgDeg_gt_implies_centralExtreme_cond`,
  `isWeakSwitchover_of_centralExtreme`.

## Source correspondence

- `swtichover_2023_april.tex`:
  - `\label{THM:EXTREME}` (a):
    `exists_expectedInfected_gt_of_edgeBoundary_gt`,
    `exists_expectedInfected_gt_of_interedgesCount_gt`
    (generalizes source by omitting unused connectedness).
  - `\label{THM:EXTREME}` (b):
    `exists_expectedInfected_lt_of_hasPropertyStar_singleton`,
    `exists_expectedInfected_lt_of_hasPropertyStar`,
    `exists_expectedInfected_gt_of_hasPropertyStar`,
    `not_extreme_b_of_card_ge_two`.
  - `\label{THM:CENTRAL-EXTREME}` (a)–(b):
    `exists_expectedInfectedRand_gt_of_avgDeg_gt` (generalizes source by omitting
    unused connectedness),
    `exists_expectedInfectedRand_lt_of_hasPropertyStar`.
  - Section 2.2 Remark on $\overline{\deg}(C) > \overline{\deg}(V)$:
    `one_le_centralExtreme_ratio`,
    `centralExtreme_ratio_sub_one_le`,
    `avgDeg_gt_implies_centralExtreme_cond`.
  - `\label{COR:CENTRAL-EXTREME}`:
    `isWeakSwitchover_of_centralExtreme`.

## Formalization Notes

- In `swtichover_2023_april.tex` (`\label{THM:EXTREME}` (b)),
  the statement asserts that $|S_1 \cap Y| > |S_2 \cap Y|$ implies
  $\mathbb{E}(|G^\beta(S_1)|) < \mathbb{E}(|G^\beta(S_2)|)$ for $\beta$ near $1$ whenever
  $|S_1| = |S_2|$ and $G$ satisfies property $(*)$. While this holds for $|S_1| = |S_2| = 1$
  (`exists_expectedInfected_lt_of_hasPropertyStar_singleton`), for $|S_1| = |S_2| \ge 2$
  equation `\eqref{eq:small_gamma}` gives
  $\mathbb{E}(|G^\beta(S)|) = n - (|Y| - |S \cap Y|)\gamma^d + O(\gamma^{d+1})$, reversing the
  comparison (`exists_expectedInfected_gt_of_hasPropertyStar`, and `<` holds under
  $|S_1 \cap Y| < |S_2 \cap Y|$ in `exists_expectedInfected_lt_of_hasPropertyStar`).
  A concrete 4-vertex counterexample is proved in `not_extreme_b_of_card_ge_two`.
-/

@[expose] public section

namespace Papers.arxiv_2304_11971

open SimpleGraph MeasureTheory ProbabilityTheory

/-! ### Deterministic extreme-$\beta$ comparisons -/

section ExtremeBeta

private lemma exists_pos_linear_gt_quad {Δ C : ℝ} (hΔ : 0 < Δ) (hC : 0 ≤ C) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ x : ℝ, x ∈ Set.Ioo 0 β₀ → C * x ^ 2 < Δ * x := by
  by_cases hC0 : C = 0
  · refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
    rw [hC0, zero_mul]
    exact mul_pos hΔ hx.1
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    refine ⟨Δ / C, div_pos hΔ hCpos, fun x hx ↦ ?_⟩
    have hCx : C * x < Δ := (lt_div_iff₀' hCpos).mp hx.2
    nlinarith [hx.1]

private lemma exists_lt_one_pow_gt_pow_succ {Δ C : ℝ} (hΔ : 0 < Δ) (hC : 0 ≤ C) (d : ℕ) :
    ∃ β₀ : ℝ, β₀ < 1 ∧
      ∀ x : ℝ, x ∈ Set.Ioo β₀ 1 → C * (1 - x) ^ (d + 1) < Δ * (1 - x) ^ d := by
  by_cases hC0 : C = 0
  · refine ⟨0, zero_lt_one, fun x hx ↦ ?_⟩
    rw [hC0, zero_mul]
    exact mul_pos hΔ (pow_pos (sub_pos.mpr hx.2) d)
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    refine ⟨1 - Δ / C, by linarith [div_pos hΔ hCpos], fun x hx ↦ ?_⟩
    have hγpos : 0 < 1 - x := sub_pos.mpr hx.2
    have hCγ : C * (1 - x) < Δ := (lt_div_iff₀' hCpos).mp (by linarith [hx.1])
    calc
      C * (1 - x) ^ (d + 1) = (C * (1 - x)) * (1 - x) ^ d := by ring
      _ < Δ * (1 - x) ^ d := mul_lt_mul_of_pos_right hCγ (pow_pos hγpos d)

/-- If $|S_1| = |S_2|$ and $|\partial_E^G S_1| > |\partial_E^G S_2|$, then
$\mathbb{E}_\beta(|G^\beta(S_1)|) > \mathbb{E}_\beta(|G^\beta(S_2)|)$ for all $\beta$ sufficiently
close to $0$ (generalizes source by omitting unused connectedness). -/
theorem exists_expectedInfected_gt_of_edgeBoundary_gt {V : Type*} [Finite V] (G : SimpleGraph V)
    {S₁ S₂ : Finset V} (hcard : S₁.card = S₂.card)
    (hbd : (G.edgeBoundarySet (S₂ : Set V)).ncard < (G.edgeBoundarySet (S₁ : Set V)).ncard) :
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : unitInterval, (β : ℝ) ∈ Set.Ioo 0 β₀ →
        expectedInfected G β S₁ > expectedInfected G β S₂ := by
  let _ : Fintype V := Fintype.ofFinite V
  let C : ℝ := (G.edgeSet.ncard.choose 2 : ℝ) * ((Fintype.card V : ℝ) + 2)
  let Δ : ℝ := ((G.edgeBoundarySet (S₁ : Set V)).ncard : ℝ) -
    ((G.edgeBoundarySet (S₂ : Set V)).ncard : ℝ)
  have hΔ : 0 < Δ := sub_pos.mpr (Nat.cast_lt.mpr hbd)
  obtain ⟨β₀, hβ₀, hquad⟩ := exists_pos_linear_gt_quad hΔ (by positivity : 0 ≤ 2 * C)
  refine ⟨β₀, hβ₀, fun β hβ ↦ ?_⟩
  have h1 := (abs_le.mp (abs_expectedInfected_sub_smallBeta_le G β S₁)).1
  have h2 := (abs_le.mp (abs_expectedInfected_sub_smallBeta_le G β S₂)).2
  have hq := hquad (β : ℝ) hβ
  have hcardR : (S₁.card : ℝ) = (S₂.card : ℝ) := by exact_mod_cast hcard
  dsimp only [C, Δ] at hq
  linarith

/-- Ordered-interedge variant of `exists_expectedInfected_gt_of_edgeBoundary_gt`. -/
theorem exists_expectedInfected_gt_of_interedgesCount_gt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {S₁ S₂ : Finset V} (hcard : S₁.card = S₂.card)
    (hbd : interedgesCount G S₂ S₂ᶜ < interedgesCount G S₁ S₁ᶜ) :
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : unitInterval, (β : ℝ) ∈ Set.Ioo 0 β₀ →
        expectedInfected G β S₁ > expectedInfected G β S₂ := by
  rw [interedgesCount_compl_eq_ncard_edgeBoundarySet G S₁,
    interedgesCount_compl_eq_ncard_edgeBoundarySet G S₂] at hbd
  exact exists_expectedInfected_gt_of_edgeBoundary_gt G hcard hbd

/-- Singleton-seed large-$\beta$ comparison: when $G$ is connected with `HasPropertyStar G d` and
$|S_1| = |S_2| = 1$ with $|S_1 \cap Y| > |S_2 \cap Y|$, we have
$\mathbb{E}_\beta(|G^\beta(S_1)|) < \mathbb{E}_\beta(|G^\beta(S_2)|)$ for $\beta$ near $1$. -/
theorem exists_expectedInfected_lt_of_hasPropertyStar_singleton {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (hconn : G.Connected) {d : ℕ}
    (hstar : HasPropertyStar G d) {S₁ S₂ : Finset V} (hS₁ : S₁.card = 1) (hS₂ : S₂.card = 1)
    (hY : (S₂ ∩ minDegVerts G d).card < (S₁ ∩ minDegVerts G d).card) :
    ∃ β₀ : ℝ, β₀ < 1 ∧
      ∀ β : unitInterval, (β : ℝ) ∈ Set.Ioo β₀ 1 →
        expectedInfected G β S₁ < expectedInfected G β S₂ := by
  obtain ⟨v₁, rfl⟩ := Finset.card_eq_one.mp hS₁
  obtain ⟨v₂, rfl⟩ := Finset.card_eq_one.mp hS₂
  have hv1 : v₁ ∈ minDegVerts G d := by
    by_contra hv1n
    have h0 : ({v₁} ∩ minDegVerts G d).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx; rw [Finset.mem_inter, Finset.mem_singleton] at hx
      exact hv1n (hx.1 ▸ hx.2)
    omega
  have hv2 : v₂ ∉ minDegVerts G d := by
    intro hv2m
    have h1 : ({v₂} ∩ minDegVerts G d).card = 1 := by
      rw [show {v₂} ∩ minDegVerts G d = {v₂} from Finset.inter_eq_left.mpr
        (Finset.singleton_subset_iff.mpr hv2m), Finset.card_singleton]
    have hle : ({v₁} ∩ minDegVerts G d).card ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq (Finset.card_singleton v₁)
    omega
  have hdeg1 : (G.neighborSet v₁).ncard = d := (mem_minDegVerts G d v₁).mp hv1
  have hdeg2 : (G.neighborSet v₂).ncard ≠ d := fun h ↦ hv2 ((mem_minDegVerts G d v₂).mpr h)
  have hdiff1 : ((minDegVerts G d \ {v₁}).card : ℝ) = ((minDegVerts G d).card : ℝ) - 1 := by
    have h1 : 1 ≤ (minDegVerts G d).card := Finset.card_pos.mpr ⟨v₁, hv1⟩
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hv1), Finset.card_singleton,
      Nat.cast_sub h1, Nat.cast_one]
  have hdiff2 : ((minDegVerts G d \ {v₂}).card : ℝ) = ((minDegVerts G d).card : ℝ) := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hv2]
  obtain ⟨_, h3n, _⟩ := one_le_and_three_le_of_connected_hasPropertyStar G hconn hstar
  let C : ℝ := (Fintype.card V : ℝ) *
    (2 * (G.edgeSet.ncard : ℝ) + (G.edgeSet.ncard.choose (d + 1) : ℝ))
  let Δ : ℝ := (Fintype.card V : ℝ) - 2
  have hΔ : 0 < Δ := by
    have : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast h3n
    dsimp [Δ]; linarith
  obtain ⟨β₀, hβ₀, hpow⟩ := exists_lt_one_pow_gt_pow_succ hΔ (by positivity : 0 ≤ 2 * C) d
  refine ⟨β₀, hβ₀, fun β hβ ↦ ?_⟩
  have h1 := (abs_le.mp (abs_expectedInfected_sub_largeBeta_singleton_le G hconn hstar β v₁)).2
  have h2 := (abs_le.mp (abs_expectedInfected_sub_largeBeta_singleton_le G hconn hstar β v₂)).1
  simp only [hdeg1, ↓reduceIte, hdeg2, hdiff1, hdiff2] at h1 h2
  have hq := hpow (β : ℝ) hβ
  dsimp only [C, Δ] at h1 h2 hq
  linarith

/-- Multi-seed large-$\beta$ comparison (`<` direction): when $G$ is connected with
`HasPropertyStar G d`, $|S_1|, |S_2| \ge 2$, and $|S_1 \cap Y| < |S_2 \cap Y|$, we have
$\mathbb{E}_\beta(|G^\beta(S_1)|) < \mathbb{E}_\beta(|G^\beta(S_2)|)$ for $\beta$ near $1$
(generalizes by omitting $|S_1| = |S_2|$). -/
theorem exists_expectedInfected_lt_of_hasPropertyStar {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) {d : ℕ} (hstar : HasPropertyStar G d)
    {S₁ S₂ : Finset V} (hS₁ : 2 ≤ S₁.card) (hS₂ : 2 ≤ S₂.card)
    (hY : (S₁ ∩ minDegVerts G d).card < (S₂ ∩ minDegVerts G d).card) :
    ∃ β₀ : ℝ, β₀ < 1 ∧
      ∀ β : unitInterval, (β : ℝ) ∈ Set.Ioo β₀ 1 →
        expectedInfected G β S₁ < expectedInfected G β S₂ := by
  have hs1 := Finset.card_sdiff_add_card_inter (minDegVerts G d) S₁
  have hs2 := Finset.card_sdiff_add_card_inter (minDegVerts G d) S₂
  rw [Finset.inter_comm] at hs1 hs2
  have hsdiff : (minDegVerts G d \ S₂).card < (minDegVerts G d \ S₁).card := by omega
  let C : ℝ := (Fintype.card V : ℝ) *
    ((G.edgeSet.ncard : ℝ) + (G.edgeSet.ncard.choose (d + 1) : ℝ))
  let Δ : ℝ := ((minDegVerts G d \ S₁).card : ℝ) - ((minDegVerts G d \ S₂).card : ℝ)
  have hΔ : 0 < Δ := sub_pos.mpr (Nat.cast_lt.mpr hsdiff)
  obtain ⟨β₀, hβ₀, hpow⟩ := exists_lt_one_pow_gt_pow_succ hΔ (by positivity : 0 ≤ 2 * C) d
  refine ⟨β₀, hβ₀, fun β hβ ↦ ?_⟩
  have h1 := (abs_le.mp (abs_expectedInfected_sub_largeBeta_le G hconn hstar β hS₁)).2
  have h2 := (abs_le.mp (abs_expectedInfected_sub_largeBeta_le G hconn hstar β hS₂)).1
  have hq := hpow (β : ℝ) hβ
  dsimp only [C, Δ] at h1 h2 hq
  linarith

/-- Multi-seed large-$\beta$ comparison (`>` direction): when $G$ is connected with
`HasPropertyStar G d`, $|S_1|, |S_2| \ge 2$, and $|S_1 \cap Y| > |S_2 \cap Y|$, we have
$\mathbb{E}_\beta(|G^\beta(S_1)|) > \mathbb{E}_\beta(|G^\beta(S_2)|)$ for $\beta$ near $1$. -/
theorem exists_expectedInfected_gt_of_hasPropertyStar {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) {d : ℕ} (hstar : HasPropertyStar G d)
    {S₁ S₂ : Finset V} (hS₁ : 2 ≤ S₁.card) (hS₂ : 2 ≤ S₂.card)
    (hY : (S₂ ∩ minDegVerts G d).card < (S₁ ∩ minDegVerts G d).card) :
    ∃ β₀ : ℝ, β₀ < 1 ∧
      ∀ β : unitInterval, (β : ℝ) ∈ Set.Ioo β₀ 1 →
        expectedInfected G β S₁ > expectedInfected G β S₂ :=
  exists_expectedInfected_lt_of_hasPropertyStar G hconn hstar hS₂ hS₁ hY

/-- Counterexample showing that for $|S_1| = |S_2| \ge 2$, $|S_1 \cap Y| > |S_2 \cap Y|$ does not
imply $\mathbb{E}_\beta(|G^\beta(S_1)|) < \mathbb{E}_\beta(|G^\beta(S_2)|)$ near $\beta = 1$: on the
4-vertex paw graph ($K_3$ with one pendant vertex $3$ attached to $0$), $G$ is connected and
satisfies `HasPropertyStar G 1`, while $S_1 = \{0, 3\}$ and $S_2 = \{1, 2\}$ satisfy
$|S_1| = |S_2| = 2$ and $|S_1 \cap Y| = 1 > 0 = |S_2 \cap Y|$, yet the strict `<` inequality fails
on every interval $(\beta_0, 1)$. -/
theorem not_extreme_b_of_card_ge_two :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (d : ℕ)
      (S₁ S₂ : Finset V),
      G.Connected ∧ HasPropertyStar G d ∧ S₁.card = S₂.card ∧ 2 ≤ S₁.card ∧
        (S₂ ∩ minDegVerts G d).card < (S₁ ∩ minDegVerts G d).card ∧
        ¬ ∃ β₀ : ℝ, β₀ < 1 ∧
          ∀ β : unitInterval, (β : ℝ) ∈ Set.Ioo β₀ 1 →
            expectedInfected G β S₁ < expectedInfected G β S₂ := by
  let adj : Fin 4 → Fin 4 → Prop :=
    fun u v ↦ u ≠ v ∧ ((u ≠ 3 ∧ v ≠ 3) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0))
  let G : SimpleGraph (Fin 4) :=
    { Adj := adj
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hconn : G.Connected := by
    refine Connected.mk fun u v ↦ ?_
    have h0 : ∀ x : Fin 4, G.Reachable x 0 := fun x ↦ by
      fin_cases x
      · exact Reachable.refl 0
      · exact (show G.Adj 1 0 from ⟨by decide, Or.inl ⟨by decide, by decide⟩⟩).reachable
      · exact (show G.Adj 2 0 from ⟨by decide, Or.inl ⟨by decide, by decide⟩⟩).reachable
      · exact (show G.Adj 3 0 from ⟨by decide, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩).reachable
    exact (h0 u).trans (h0 v).symm
  have hnb3 : G.neighborSet 3 = {0} := by
    ext x; fin_cases x <;> simp [G, adj]
  have hdeg3 : (G.neighborSet 3).ncard = 1 := by rw [hnb3, Set.ncard_singleton]
  have hnb0 : G.neighborSet 0 = {1, 2, 3} := by
    ext x; fin_cases x <;> simp [G, adj]
  have hdeg0 : (G.neighborSet 0).ncard = 3 := by
    have hset : ({(1 : Fin 4), 2, 3} : Set (Fin 4)) =
        (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by simp
    rw [hnb0, hset, Set.ncard_coe_finset]
    decide
  have hnb1 : G.neighborSet 1 = {0, 2} := by
    ext x; fin_cases x <;> simp [G, adj]
  have hdeg1 : (G.neighborSet 1).ncard = 2 := by
    have hset : ({(0 : Fin 4), 2} : Set (Fin 4)) =
        (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by simp
    rw [hnb1, hset, Set.ncard_coe_finset]
    decide
  have hnb2 : G.neighborSet 2 = {0, 1} := by
    ext x; fin_cases x <;> simp [G, adj]
  have hdeg2 : (G.neighborSet 2).ncard = 2 := by
    have hset : ({(0 : Fin 4), 1} : Set (Fin 4)) =
        (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by simp
    rw [hnb2, hset, Set.ncard_coe_finset]
    decide
  have hstar : HasPropertyStar G 1 := by
    rw [hasPropertyStar_iff G]
    refine ⟨⟨3, hdeg3⟩, fun v ↦ ?_, ⟨0, by omega⟩, fun A hAne hAcne hbd ↦ ?_⟩
    · fin_cases v
      · change 1 ≤ (G.neighborSet 0).ncard; omega
      · change 1 ≤ (G.neighborSet 1).ncard; omega
      · change 1 ≤ (G.neighborSet 2).ncard; omega
      · change 1 ≤ (G.neighborSet 3).ncard; omega
    · have hcase3 : A = {3} ∨ A = {0, 1, 2} →
          ∃ v : Fin 4, (G.neighborSet v).ncard = 1 ∧
            G.edgeBoundarySet A = G.edgeBoundarySet {v} := by
        rintro (rfl | rfl)
        · exact ⟨3, hdeg3, rfl⟩
        · refine ⟨3, hdeg3, ?_⟩
          rw [← G.edgeBoundarySet_compl]
          congr 1
          ext x
          fin_cases x <;> simp
      have hpair : ∀ {e₁ e₂ : Sym2 (Fin 4)}, e₁ ∈ G.edgeBoundarySet A →
          e₂ ∈ G.edgeBoundarySet A → e₁ ≠ e₂ → False := by
        intro e₁ e₂ he₁ he₂ hne
        have hfin : (G.edgeBoundarySet A).Finite := Set.toFinite _
        have hsub : ({e₁, e₂} : Finset (Sym2 (Fin 4))) ⊆ hfin.toFinset := by
          intro e he
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rw [Set.Finite.mem_toFinset]
          rcases he with rfl | rfl <;> assumption
        have h2le : 2 ≤ (G.edgeBoundarySet A).ncard := by
          rw [Set.ncard_eq_toFinset_card (G.edgeBoundarySet A) hfin]
          exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)
        omega
      have htri : ∀ p q : Fin 4, p ∈ A → q ∉ A → p ≠ 3 → q ≠ 3 →
          s(p, q) ∈ G.edgeBoundarySet A := fun p q hp hq hp3 hq3 ↦
        (G.mem_edgeBoundarySet_mk A p q).mpr
          ⟨⟨fun heq ↦ hq (heq ▸ hp), Or.inl ⟨hp3, hq3⟩⟩, Or.inl ⟨hp, hq⟩⟩
      by_cases h0 : (0 : Fin 4) ∈ A <;> by_cases h1 : (1 : Fin 4) ∈ A <;>
        by_cases h2 : (2 : Fin 4) ∈ A <;> by_cases h3 : (3 : Fin 4) ∈ A
      · exfalso; obtain ⟨x, hx⟩ := hAcne; fin_cases x <;> contradiction
      · exact hcase3 (Or.inr (by ext x; fin_cases x <;> simp [h0, h1, h2, h3]))
      · exact False.elim (hpair (htri 0 2 h0 h2 (by decide) (by decide))
          (htri 1 2 h1 h2 (by decide) (by decide)) (by decide))
      · exact False.elim (hpair (htri 0 2 h0 h2 (by decide) (by decide))
          (htri 1 2 h1 h2 (by decide) (by decide)) (by decide))
      · exact False.elim (hpair (htri 0 1 h0 h1 (by decide) (by decide))
          (htri 2 1 h2 h1 (by decide) (by decide)) (by decide))
      · exact False.elim (hpair (htri 0 1 h0 h1 (by decide) (by decide))
          (htri 2 1 h2 h1 (by decide) (by decide)) (by decide))
      · exact False.elim (hpair (htri 0 1 h0 h1 (by decide) (by decide))
          (htri 0 2 h0 h2 (by decide) (by decide)) (by decide))
      · exact False.elim (hpair (htri 0 1 h0 h1 (by decide) (by decide))
          (htri 0 2 h0 h2 (by decide) (by decide)) (by decide))
      · exact False.elim (hpair (htri 1 0 h1 h0 (by decide) (by decide))
          (htri 2 0 h2 h0 (by decide) (by decide)) (by decide))
      · exact False.elim (hpair (htri 1 0 h1 h0 (by decide) (by decide))
          (htri 2 0 h2 h0 (by decide) (by decide)) (by decide))
      · exact False.elim (hpair (htri 1 0 h1 h0 (by decide) (by decide))
          (htri 1 2 h1 h2 (by decide) (by decide)) (by decide))
      · exact False.elim (hpair (htri 1 0 h1 h0 (by decide) (by decide))
          (htri 1 2 h1 h2 (by decide) (by decide)) (by decide))
      · exact False.elim (hpair (htri 2 0 h2 h0 (by decide) (by decide))
          (htri 2 1 h2 h1 (by decide) (by decide)) (by decide))
      · exact False.elim (hpair (htri 2 0 h2 h0 (by decide) (by decide))
          (htri 2 1 h2 h1 (by decide) (by decide)) (by decide))
      · exact hcase3 (Or.inl (by ext x; fin_cases x <;> simp [h0, h1, h2, h3]))
      · exfalso; obtain ⟨x, hx⟩ := hAne; fin_cases x <;> contradiction
  let S₁ : Finset (Fin 4) := {0, 3}
  let S₂ : Finset (Fin 4) := {1, 2}
  have hYeq : minDegVerts G 1 = {3} := by
    ext x
    rw [mem_minDegVerts G, Finset.mem_singleton]
    fin_cases x
    · simp [hdeg0]
    · simp [hdeg1]
    · simp [hdeg2]
    · simp [hdeg3]
  have hYlt : (S₂ ∩ minDegVerts G 1).card < (S₁ ∩ minDegVerts G 1).card := by
    rw [hYeq]
    decide
  refine ⟨Fin 4, inferInstance, inferInstance, G, 1, S₁, S₂, hconn, hstar, by decide, by decide,
    hYlt, fun ⟨β₀, hβ₀, hlt⟩ ↦ ?_⟩
  obtain ⟨β₁, hβ₁, hgt⟩ := exists_expectedInfected_gt_of_hasPropertyStar G hconn hstar
    (by decide : 2 ≤ S₁.card) (by decide : 2 ≤ S₂.card) hYlt
  let r : ℝ := (max (max β₀ β₁) 0 + 1) / 2
  have hr0 : 0 ≤ r := by dsimp [r]; linarith [le_max_right (max β₀ β₁) 0]
  have hr1 : r ≤ 1 := by
    have : max (max β₀ β₁) 0 < 1 := max_lt (max_lt hβ₀ hβ₁) zero_lt_one
    dsimp [r]; linarith
  let β : unitInterval := ⟨r, hr0, hr1⟩
  have hβ0 : β₀ < (β : ℝ) := by
    have : β₀ ≤ max (max β₀ β₁) 0 := (le_max_left _ _).trans (le_max_left _ _)
    have : max (max β₀ β₁) 0 < 1 := max_lt (max_lt hβ₀ hβ₁) zero_lt_one
    change β₀ < r; dsimp [r]; linarith
  have hβ1 : β₁ < (β : ℝ) := by
    have : β₁ ≤ max (max β₀ β₁) 0 := (le_max_right _ _).trans (le_max_left _ _)
    have : max (max β₀ β₁) 0 < 1 := max_lt (max_lt hβ₀ hβ₁) zero_lt_one
    change β₁ < r; dsimp [r]; linarith
  have hβlt1 : (β : ℝ) < 1 := by
    have : max (max β₀ β₁) 0 < 1 := max_lt (max_lt hβ₀ hβ₁) zero_lt_one
    change r < 1; dsimp [r]; linarith
  linarith [hlt β ⟨hβ0, hβlt1⟩, hgt β ⟨hβ1, hβlt1⟩]

end ExtremeBeta

/-! ### Random-seed weak switchover -/

section CentralExtremeAndSwitchover

private lemma abs_integral_sub_uniSubsetMeasure_le {V : Type*}
    [MeasurableSingletonClass (Finset V)] (L : Finset V) {k : ℕ} (hk : k ≤ L.card)
    {f g : Finset V → ℝ} {E : ℝ} (hfg : ∀ S ∈ L.powersetCard k, |f S - g S| ≤ E) :
    |∫ S, f S ∂uniSubsetMeasure L k -
        ∫ S, g S ∂uniSubsetMeasure L k| ≤ E := by
  classical
  rw [integral_uniSubsetMeasure, integral_uniSubsetMeasure,
    ← sub_div, ← Finset.sum_sub_distrib, abs_div]
  have hpos : (0 : ℝ) < (L.powersetCard k).card := by
    exact_mod_cast (Finset.powersetCard_nonempty.mpr hk).card_pos
  rw [abs_of_pos hpos, div_le_iff₀ hpos]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ S ∈ L.powersetCard k, |f S - g S|
        ≤ ∑ _S ∈ L.powersetCard k, E := Finset.sum_le_sum hfg
    _ = E * ((L.powersetCard k).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Small-$\beta$ random-seed comparison: if $2 \le k < |C|$ and
$\frac{|C| - k}{|C| - 1}\overline{\deg}(C) > \frac{|V| - k}{|V| - 1}\overline{\deg}(V)$, then
$\mathbb{E}(|G^\beta(\mathbf{S}_C)|) > \mathbb{E}(|G^\beta(\mathbf{S}_V)|)$ for all $\beta$
sufficiently close to $0$ (generalizes source by omitting unused connectedness). -/
theorem exists_expectedInfectedRand_gt_of_avgDeg_gt {V : Type*} [Fintype V] (G : SimpleGraph V)
    {C : Finset V} {k : ℕ} (hk2 : 2 ≤ k) (hkC : k < C.card)
    (havg : ((Fintype.card V : ℝ) - k) / ((Fintype.card V : ℝ) - 1) * avgDeg G Finset.univ <
      ((C.card : ℝ) - k) / ((C.card : ℝ) - 1) * avgDeg G C) :
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ β : unitInterval, (β : ℝ) ∈ Set.Ioo 0 β₀ →
        expectedInfectedRand G β C k > expectedInfectedRand G β Finset.univ k := by
  have hkC_le : k ≤ C.card := hkC.le
  have hCu : C.card ≤ Fintype.card V := Finset.card_le_univ C
  have hkV_le : k ≤ Fintype.card V := hkC_le.trans hCu
  have hC2 : 2 ≤ C.card := by omega
  have hV2 : 2 ≤ Fintype.card V := by omega
  let bC : ℝ := ∫ S : Finset V, ((G.edgeBoundarySet (S : Set V)).ncard : ℝ)
    ∂uniSubsetMeasure C k
  let bV : ℝ := ∫ S : Finset V, ((G.edgeBoundarySet (S : Set V)).ncard : ℝ)
    ∂uniSubsetMeasure Finset.univ k
  have hbC_ge : (k : ℝ) * (((C.card : ℝ) - k) / ((C.card : ℝ) - 1) * avgDeg G C) ≤ bC := by
    dsimp [bC]
    rw [integral_ncard_edgeBoundarySet_uniSubsetMeasure G hC2 hkC_le]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
    have hCpos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast (by omega : 0 < C.card)
    have hCm1 : (0 : ℝ) < (C.card : ℝ) - 1 := by
      have : (2 : ℝ) ≤ C.card := by exact_mod_cast hC2
      linarith
    have hk1 : 0 ≤ ((k : ℝ) - 1) / ((C.card : ℝ) - 1) :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ k))) hCm1.le
    have heCC : (interedgesCount G C C : ℝ) / (C.card : ℝ) ≤ avgDeg G C := by
      rw [div_le_iff₀ hCpos, mul_comm]
      exact interedgesCount_self_le_card_mul_avgDeg G C
    calc
      ((C.card : ℝ) - k) / ((C.card : ℝ) - 1) * avgDeg G C
          = avgDeg G C - (((k : ℝ) - 1) / ((C.card : ℝ) - 1)) * avgDeg G C := by
        field_simp [hCm1.ne']; ring
      _ ≤ avgDeg G C - (((k : ℝ) - 1) / ((C.card : ℝ) - 1)) *
            ((interedgesCount G C C : ℝ) / (C.card : ℝ)) :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left heCC hk1) _
  have hbV_eq : bV = (k : ℝ) *
      (((Fintype.card V : ℝ) - k) / ((Fintype.card V : ℝ) - 1) * avgDeg G Finset.univ) := by
    dsimp [bV]
    rw [integral_ncard_edgeBoundarySet_uniSubsetMeasure G
      (Finset.card_univ (α := V) ▸ hV2) (Finset.card_univ (α := V) ▸ hkV_le), Finset.card_univ]
    have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast (by omega : 0 < Fintype.card V)
    have hVm1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
      have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hV2
      linarith
    have heVV : (interedgesCount G (Finset.univ : Finset V) Finset.univ : ℝ) /
        (Fintype.card V : ℝ) = avgDeg G Finset.univ := by
      rw [interedgesCount_univ_eq_card_mul_avgDeg G Finset.univ, Finset.card_univ, mul_comm,
        mul_div_cancel_right₀ _ hVpos.ne']
    rw [heVV]
    field_simp [hVm1.ne']
    ring
  have hb_lt : bV < bC := by
    rw [hbV_eq]
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    exact (mul_lt_mul_of_pos_left havg hkpos).trans_le hbC_ge
  let E₀ : ℝ := (G.edgeSet.ncard.choose 2 : ℝ) * ((Fintype.card V : ℝ) + 2)
  let Δ : ℝ := bC - bV
  have hΔ : 0 < Δ := sub_pos.mpr hb_lt
  obtain ⟨β₀, hβ₀, hquad⟩ := exists_pos_linear_gt_quad hΔ (by positivity : 0 ≤ 2 * E₀)
  refine ⟨β₀, hβ₀, fun β hβ ↦ ?_⟩
  have hrand : ∀ (L : Finset V), k ≤ L.card →
      |expectedInfectedRand G β L k - ((k : ℝ) + (β : ℝ) *
          ∫ S : Finset V, ((G.edgeBoundarySet (S : Set V)).ncard : ℝ)
            ∂uniSubsetMeasure L k)| ≤ E₀ * (β : ℝ) ^ 2 := by
    intro L hkL
    have _ := isProbabilityMeasure_uniSubsetMeasure hkL
    have hint_lin :
        (k : ℝ) + (β : ℝ) * ∫ S : Finset V, ((G.edgeBoundarySet (S : Set V)).ncard : ℝ)
          ∂uniSubsetMeasure L k =
        ∫ S : Finset V, ((k : ℝ) + (β : ℝ) * ((G.edgeBoundarySet (S : Set V)).ncard : ℝ))
          ∂uniSubsetMeasure L k := by
      rw [integral_add (integrable_const _)
        ((integrable_uniSubsetMeasure L k _).const_mul _),
        integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
        integral_const_mul]
    rw [expectedInfectedRand_def G, hint_lin]
    refine abs_integral_sub_uniSubsetMeasure_le L hkL fun S hS ↦ ?_
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    simpa only [hScard] using abs_expectedInfected_sub_smallBeta_le G β S
  have hC := (abs_le.mp (hrand C hkC_le)).1
  have hV := (abs_le.mp (hrand (Finset.univ : Finset V) (Finset.card_univ (α := V) ▸ hkV_le))).2
  have hq := hquad (β : ℝ) hβ
  dsimp only [bC, bV, Δ, E₀] at hC hV hq
  linarith

private lemma integral_card_sdiff_uniSubsetMeasure {V : Type*} [Countable V] [DecidableEq V]
    (Y L : Finset V) {k : ℕ} (hk : k ≤ L.card) :
    ∫ S, ((Y \ S).card : ℝ) ∂uniSubsetMeasure L k =
      (Y.card : ℝ) - (k : ℝ) * ((Y ∩ L).card : ℝ) / (L.card : ℝ) := by
  have _ := isProbabilityMeasure_uniSubsetMeasure hk
  have hconst : (Y.card : ℝ) - ∫ S, ((S ∩ (Y ∩ L)).card : ℝ)
        ∂uniSubsetMeasure L k =
      ∫ S, ((Y.card : ℝ) - ((S ∩ (Y ∩ L)).card : ℝ))
        ∂uniSubsetMeasure L k := by
    rw [integral_sub (integrable_const _) (integrable_uniSubsetMeasure L k _),
      integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
  have heq : ∫ S, ((Y \ S).card : ℝ) ∂uniSubsetMeasure L k =
      ∫ S, ((Y.card : ℝ) - ((S ∩ (Y ∩ L)).card : ℝ))
        ∂uniSubsetMeasure L k := by
    rw [integral_uniSubsetMeasure, integral_uniSubsetMeasure]
    congr 1
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hSL : S ⊆ L := (Finset.mem_powersetCard.mp hS).1
    have hinter : Y ∩ S = S ∩ (Y ∩ L) := by
      ext v; simp only [Finset.mem_inter]; exact ⟨fun ⟨hvY, hvS⟩ ↦ ⟨hvS, hvY, hSL hvS⟩,
        fun ⟨hvS, hvY, _⟩ ↦ ⟨hvY, hvS⟩⟩
    have hs := Finset.card_sdiff_add_card_inter Y S
    rw [← hinter, ← hs, Nat.cast_add]
    ring
  rw [heq, ← hconst]
  congr 1
  rw [uniSubsetMeasure_def]
  have hmap := Finset.map_card_inter_uniformOn_powersetCard L (Y ∩ L) k
  have hae : AEMeasurable (fun S : Finset V ↦ (S ∩ (Y ∩ L)).card)
      (uniformOn (L.powersetCard k : Set (Finset V))) := Finset.aemeasurable_uniformOn_finset _ _
  have hint_map : ∫ S, ((S ∩ (Y ∩ L)).card : ℝ)
      ∂uniformOn (L.powersetCard k : Set (Finset V)) =
      ∫ n : ℕ, (n.descFactorial 1 : ℝ) ∂((uniformOn (L.powersetCard k : Set (Finset V))).map
        fun S ↦ (S ∩ (Y ∩ L)).card) := by
    rw [integral_map hae (Measurable.of_discrete.aestronglyMeasurable)]
    simp
  have hLinter : L ∩ (Y ∩ L) = Y ∩ L := by
    ext v; simp only [Finset.mem_inter]; tauto
  rw [hint_map, hmap, hLinter, TauCeti.Probability.integral_descFactorial_hypergeometricMeasure
    (Finset.card_le_card Finset.inter_subset_right) hk 1]
  simp only [Nat.descFactorial_one, mul_div_assoc]

/-- Large-$\beta$ random-seed comparison: if $G$ is connected with `HasPropertyStar G d`,
$2 \le k < |C|$, and $\frac{|Y \cap C|}{|C|} < \frac{|Y|}{|V|}$, then
$\mathbb{E}(|G^\beta(\mathbf{S}_C)|) < \mathbb{E}(|G^\beta(\mathbf{S}_V)|)$ for all $\beta$
sufficiently close to $1$. -/
theorem exists_expectedInfectedRand_lt_of_hasPropertyStar {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) {d : ℕ} (hstar : HasPropertyStar G d)
    {C : Finset V} {k : ℕ} (hk2 : 2 ≤ k) (hkC : k < C.card)
    (hY : ((minDegVerts G d ∩ C).card : ℝ) / C.card <
      ((minDegVerts G d).card : ℝ) / Fintype.card V) :
    ∃ β₀ : ℝ, β₀ < 1 ∧
      ∀ β : unitInterval, (β : ℝ) ∈ Set.Ioo β₀ 1 →
        expectedInfectedRand G β C k < expectedInfectedRand G β Finset.univ k := by
  have hkC_le : k ≤ C.card := hkC.le
  have hkV_le : k ≤ Fintype.card V := hkC_le.trans (Finset.card_le_univ C)
  let eC : ℝ := ∫ S, (((minDegVerts G d \ S).card : ℝ)) ∂uniSubsetMeasure C k
  let eV : ℝ := ∫ S, (((minDegVerts G d \ S).card : ℝ))
    ∂uniSubsetMeasure Finset.univ k
  have heC_eq : eC = ((minDegVerts G d).card : ℝ) -
      (k : ℝ) * ((minDegVerts G d ∩ C).card : ℝ) / (C.card : ℝ) :=
    integral_card_sdiff_uniSubsetMeasure (minDegVerts G d) C hkC_le
  have heV_eq : eV = ((minDegVerts G d).card : ℝ) -
      (k : ℝ) * ((minDegVerts G d).card : ℝ) / (Fintype.card V : ℝ) := by
    simpa [Finset.inter_univ, Finset.card_univ] using
      integral_card_sdiff_uniSubsetMeasure (minDegVerts G d) (Finset.univ : Finset V)
        (Finset.card_univ (α := V) ▸ hkV_le)
  have hΔ : 0 < eC - eV := by
    rw [heC_eq, heV_eq]
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hmul : (k : ℝ) * (((minDegVerts G d ∩ C).card : ℝ) / C.card) <
        (k : ℝ) * (((minDegVerts G d).card : ℝ) / Fintype.card V) :=
      mul_lt_mul_of_pos_left hY hkpos
    linarith [mul_div_assoc (k : ℝ) ((minDegVerts G d ∩ C).card : ℝ) (C.card : ℝ),
      mul_div_assoc (k : ℝ) ((minDegVerts G d).card : ℝ) (Fintype.card V : ℝ)]
  let E₀ : ℝ := (Fintype.card V : ℝ) *
    ((G.edgeSet.ncard : ℝ) + (G.edgeSet.ncard.choose (d + 1) : ℝ))
  obtain ⟨β₀, hβ₀, hpow⟩ := exists_lt_one_pow_gt_pow_succ hΔ (by positivity : 0 ≤ 2 * E₀) d
  refine ⟨β₀, hβ₀, fun β hβ ↦ ?_⟩
  have hrand : ∀ (L : Finset V), k ≤ L.card →
      |expectedInfectedRand G β L k - ((Fintype.card V : ℝ) -
          (∫ S, ((minDegVerts G d \ S).card : ℝ) ∂uniSubsetMeasure L k) *
            (1 - (β : ℝ)) ^ d)| ≤ E₀ * (1 - (β : ℝ)) ^ (d + 1) := by
    intro L hkL
    have _ := isProbabilityMeasure_uniSubsetMeasure hkL
    have hint_lin : (Fintype.card V : ℝ) -
          (∫ S, ((minDegVerts G d \ S).card : ℝ) ∂uniSubsetMeasure L k) *
            (1 - (β : ℝ)) ^ d =
        ∫ S, ((Fintype.card V : ℝ) - ((minDegVerts G d \ S).card : ℝ) * (1 - (β : ℝ)) ^ d)
          ∂uniSubsetMeasure L k := by
      rw [integral_sub (integrable_const _)
        ((integrable_uniSubsetMeasure L k _).mul_const _),
        integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
        integral_mul_const]
    rw [expectedInfectedRand_def G, hint_lin]
    refine abs_integral_sub_uniSubsetMeasure_le L hkL fun S hS ↦ ?_
    have hS2 : 2 ≤ S.card := (Finset.mem_powersetCard.mp hS).2.symm ▸ hk2
    exact abs_expectedInfected_sub_largeBeta_le G hconn hstar β hS2
  have hC := (abs_le.mp (hrand C hkC_le)).2
  have hV := (abs_le.mp (hrand (Finset.univ : Finset V) (Finset.card_univ (α := V) ▸ hkV_le))).1
  have hq := hpow (β : ℝ) hβ
  dsimp only [eC, eV, E₀] at hC hV hq
  linarith

/-- Lower bound $1 \le \frac{r - 1}{r - k} \frac{n - k}{n - 1}$ on the finite-population correction
factor for $1 \le k < r \le n$. -/
theorem one_le_centralExtreme_ratio {k r n : ℕ} (hk : 1 ≤ k) (hkr : k < r) (hrn : r ≤ n) :
    1 ≤ (((r : ℝ) - 1) / ((r : ℝ) - k)) * (((n : ℝ) - k) / ((n : ℝ) - 1)) := by
  have hrk : (0 : ℝ) < (r : ℝ) - k := sub_pos.mpr (by exact_mod_cast hkr)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    linarith
  rw [div_mul_div_comm, one_le_div (mul_pos hrk hn1)]
  have hnr : (0 : ℝ) ≤ (n : ℝ) - r := sub_nonneg.mpr (by exact_mod_cast hrn)
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hk)
  nlinarith

/-- Quantitative upper bound $\frac{r - 1}{r - k} \frac{n - k}{n - 1} - 1 \le \frac{k - 1}{r - k}$
on the excess of the finite-population correction factor for $1 \le k < r \le n$. -/
theorem centralExtreme_ratio_sub_one_le {k r n : ℕ} (hk : 1 ≤ k) (hkr : k < r) (hrn : r ≤ n) :
    (((r : ℝ) - 1) / ((r : ℝ) - k)) * (((n : ℝ) - k) / ((n : ℝ) - 1)) - 1 ≤
      ((k : ℝ) - 1) / ((r : ℝ) - k) := by
  have hrk : (0 : ℝ) < (r : ℝ) - k := sub_pos.mpr (by exact_mod_cast hkr)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hk)
  have hnr_le : (n : ℝ) - r ≤ (n : ℝ) - 1 := by linarith
  have hid : (((r : ℝ) - 1) / ((r : ℝ) - k)) * (((n : ℝ) - k) / ((n : ℝ) - 1)) - 1 =
      (((n : ℝ) - r) / ((n : ℝ) - 1)) * (((k : ℝ) - 1) / ((r : ℝ) - k)) := by
    field_simp [hrk.ne', hn1.ne']
    ring
  rw [hid]
  exact mul_le_of_le_one_left (div_nonneg hk1 hrk.le) ((div_le_one hn1).mpr hnr_le)

/-- Sufficiency criterion for the small-$\beta$ average-degree hypothesis: when
$\overline{\deg}(C) > \overline{\deg}(V)$ and
$k\,\overline{\deg}(C) \le |C|(\overline{\deg}(C) - \overline{\deg}(V))$, we have
$\frac{|V| - k}{|V| - 1}\overline{\deg}(V) < \frac{|C| - k}{|C| - 1}\overline{\deg}(C)$. -/
theorem avgDeg_gt_implies_centralExtreme_cond {V : Type*} [Fintype V] (G : SimpleGraph V)
    {C : Finset V} {k : ℕ} (hk : 1 ≤ k) (hkC : k < C.card)
    (havg : avgDeg G Finset.univ < avgDeg G C)
    (hsmall : (k : ℝ) * avgDeg G C ≤ (C.card : ℝ) * (avgDeg G C - avgDeg G Finset.univ)) :
    ((Fintype.card V : ℝ) - k) / ((Fintype.card V : ℝ) - 1) * avgDeg G Finset.univ <
      ((C.card : ℝ) - k) / ((C.card : ℝ) - 1) * avgDeg G C := by
  have hCr : (2 : ℝ) ≤ C.card := by exact_mod_cast (by omega : 2 ≤ C.card)
  have hCk : (0 : ℝ) < (C.card : ℝ) - k := sub_pos.mpr (by exact_mod_cast hkC)
  have hCm1 : (0 : ℝ) < (C.card : ℝ) - 1 := by linarith
  have hV_nonneg : 0 ≤ avgDeg G Finset.univ := avgDeg_nonneg G Finset.univ
  have hrat : (((C.card : ℝ) - 1) / ((C.card : ℝ) - k)) *
      (((Fintype.card V : ℝ) - k) / ((Fintype.card V : ℝ) - 1)) * avgDeg G Finset.univ <
      avgDeg G C := by
    rcases eq_or_lt_of_le hV_nonneg with hV0 | hVpos
    · rw [← hV0, mul_zero]; exact hV0.symm ▸ havg
    · have hsub := centralExtreme_ratio_sub_one_le hk hkC (Finset.card_le_univ C)
      have hmul_le : ((k : ℝ) - 1) * avgDeg G Finset.univ <
          (avgDeg G C - avgDeg G Finset.univ) * ((C.card : ℝ) - k) := by
        have h1 : (k : ℝ) * avgDeg G Finset.univ ≤
            ((C.card : ℝ) - k) * (avgDeg G C - avgDeg G Finset.univ) := by linarith
        linarith
      have hdiv : ((k : ℝ) - 1) / ((C.card : ℝ) - k) * avgDeg G Finset.univ <
          avgDeg G C - avgDeg G Finset.univ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hCk]
        exact hmul_le
      calc
        (((C.card : ℝ) - 1) / ((C.card : ℝ) - k)) *
            (((Fintype.card V : ℝ) - k) / ((Fintype.card V : ℝ) - 1)) * avgDeg G Finset.univ
            ≤ (1 + ((k : ℝ) - 1) / ((C.card : ℝ) - k)) * avgDeg G Finset.univ := by
          refine mul_le_mul_of_nonneg_right (by linarith) hV_nonneg
        _ = avgDeg G Finset.univ + ((k : ℝ) - 1) / ((C.card : ℝ) - k) * avgDeg G Finset.univ := by
          ring
        _ < avgDeg G C := by linarith
  have hpos_coeff : 0 < ((C.card : ℝ) - k) / ((C.card : ℝ) - 1) := div_pos hCk hCm1
  calc
    ((Fintype.card V : ℝ) - k) / ((Fintype.card V : ℝ) - 1) * avgDeg G Finset.univ
        = (((C.card : ℝ) - k) / ((C.card : ℝ) - 1)) *
            ((((C.card : ℝ) - 1) / ((C.card : ℝ) - k)) *
              (((Fintype.card V : ℝ) - k) / ((Fintype.card V : ℝ) - 1)) *
              avgDeg G Finset.univ) := by
      field_simp [hCk.ne', hCm1.ne']
    _ < (((C.card : ℝ) - k) / ((C.card : ℝ) - 1)) * avgDeg G C :=
      mul_lt_mul_of_pos_left hrat hpos_coeff

/-- Weak switchover criterion: under connectivity, `HasPropertyStar G d`, $2 \le k < |C|$,
$\frac{|V| - k}{|V| - 1}\overline{\deg}(V) < \frac{|C| - k}{|C| - 1}\overline{\deg}(C)$, and
$\frac{|Y \cap C|}{|C|} < \frac{|Y|}{|V|}$, the pair `(C, k)` exhibits a weak switchover
(`IsWeakSwitchover G C k`). -/
theorem isWeakSwitchover_of_centralExtreme {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {d : ℕ} (hstar : HasPropertyStar G d)
    {C : Finset V} {k : ℕ} (hk2 : 2 ≤ k) (hkC : k < C.card)
    (ha : ((Fintype.card V : ℝ) - k) / ((Fintype.card V : ℝ) - 1) * avgDeg G Finset.univ <
      ((C.card : ℝ) - k) / ((C.card : ℝ) - 1) * avgDeg G C)
    (hb : ((minDegVerts G d ∩ C).card : ℝ) / C.card <
      ((minDegVerts G d).card : ℝ) / Fintype.card V) :
    IsWeakSwitchover G C k := by
  obtain ⟨β₀₁, hβ₀₁, hgt⟩ := exists_expectedInfectedRand_gt_of_avgDeg_gt G hk2 hkC ha
  obtain ⟨β₀₂, hβ₀₂, hlt⟩ :=
    exists_expectedInfectedRand_lt_of_hasPropertyStar G hconn hstar hk2 hkC hb
  let r₁ : ℝ := min β₀₁ 1 / 2
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; positivity [lt_min hβ₀₁ zero_lt_one]
  have hr₁_le1 : r₁ ≤ 1 := by
    have : min β₀₁ 1 ≤ 1 := min_le_right _ _
    dsimp [r₁]; linarith
  have hr₁_lt1 : r₁ < 1 := by
    have : min β₀₁ 1 ≤ 1 := min_le_right _ _
    dsimp [r₁]; linarith
  have hr₁_lt_β₀₁ : r₁ < β₀₁ := by
    have : min β₀₁ 1 ≤ β₀₁ := min_le_left _ _
    have : 0 < min β₀₁ 1 := lt_min hβ₀₁ zero_lt_one
    dsimp [r₁]; linarith
  let β₁ : unitInterval := ⟨r₁, hr₁_pos.le, hr₁_le1⟩
  let r₂ : ℝ := (max β₀₂ 0 + 1) / 2
  have hr₂_nonneg : 0 ≤ r₂ := by dsimp [r₂]; linarith [le_max_right β₀₂ 0]
  have hr₂_le1 : r₂ ≤ 1 := by
    have : max β₀₂ 0 < 1 := max_lt hβ₀₂ zero_lt_one
    dsimp [r₂]; linarith
  have hr₂_pos : 0 < r₂ := by dsimp [r₂]; linarith [le_max_right β₀₂ 0]
  have hr₂_lt1 : r₂ < 1 := by
    have : max β₀₂ 0 < 1 := max_lt hβ₀₂ zero_lt_one
    dsimp [r₂]; linarith
  have hr₂_gt_β₀₂ : β₀₂ < r₂ := by
    have : β₀₂ ≤ max β₀₂ 0 := le_max_left _ _
    have : max β₀₂ 0 < 1 := max_lt hβ₀₂ zero_lt_one
    dsimp [r₂]; linarith
  let β₂ : unitInterval := ⟨r₂, hr₂_nonneg, hr₂_le1⟩
  rw [isWeakSwitchover_iff G]
  exact ⟨by omega, hkC.le, β₁, β₂, ⟨hr₁_pos, hr₁_lt1⟩, ⟨hr₂_pos, hr₂_lt1⟩,
    hgt β₁ ⟨hr₁_pos, hr₁_lt_β₀₁⟩, hlt β₂ ⟨hr₂_gt_β₀₂, hr₂_lt1⟩⟩

end CentralExtremeAndSwitchover

end Papers.arxiv_2304_11971
