module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Rotenberg, Wasim Huleihel, Ofer
   Shayevitz, "Planted Bipartite Graph Detection", arXiv:2302.03658,
   https://arxiv.org/abs/2302.03658, DOI: https://doi.org/10.1109/tit.2024.3382228. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03658.LowDegreeParseval

import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Low-Degree Polynomial Converse Bounds for Planted Bipartite Detection

This module formalizes the converse direction of the low-degree polynomial threshold analysis for
$\mathsf{PDBS}(n, k_{\mathrm{R}}, k_{\mathrm{L}}, p, q)$ in `arXiv:2302.03658` (Section 3,
Theorem 3 Parts 1–2 converse and Remark 1; Section 4.4, lines 1377–1414; all declarations inside
`namespace Papers.arxiv_2302_03658`) under standard Lean axioms.

## Main declarations

- **Single-edge (`m = 1`) Parseval lower bound**: `compatibleBipartitions_singleton_mk`,
  `bipartiteCoverProb_singleton`, `probNormSq_lowDegreeLikelihoodRatio_ge_singleEdge`,
  `probNormSq_lowDegreeLikelihoodRatio_ge_singleEdge_div_sq`.
- **$D$-star (`(D, 1)`) Parseval lower bound (`2 ≤ D`)**: `starEdges`, `starEdges_def`,
  `starIndexFinset`, `starIndexFinset_def`, `starEdges_injective_of_two_le`,
  `injOn_starEdges_starIndexFinset`, `bipartiteCoverProb_starEdges_ge`,
  `probNormSq_lowDegreeLikelihoodRatio_ge_star`, `probNormSq_lowDegreeLikelihoodRatio_ge_star_max`,
  `probNormSq_lowDegreeLikelihoodRatio_ge_star_max_one_div`.
- **Master converse, regime corollaries, and non-vacuity**: `theorem_gap_converse_general`,
  `theorem_gap_dense_converse`, `theorem_gap_dense_converse_of_bounds`,
  `isBigO_bernoulliChiSq_one_of_logDensity`, `theorem_gap_logDensity_converse`,
  `theorem_gap_sparse_converse`, `exists_dense_converse_witness`.

## Source correspondence

`main.tex` (`arXiv:2302.03658`):
- Section 3, Theorem 3 (`\label{thm:gap}`, lines 500–506) and Remark 1 (lines 517–519):
  `theorem_gap_dense_converse`, `theorem_gap_dense_converse_of_bounds`,
  `theorem_gap_sparse_converse`, `theorem_gap_logDensity_converse`, `theorem_gap_converse_general`.
- Section 4.4, Converse (`\tilde{\mathcal{W}}_1` at `\ell = 1` and `\tilde{\mathcal{W}}_2` at
  `(\ell_1, \ell_2) = (D, 1)`, lines 1377–1414): `bipartiteCoverProb_singleton`,
  `probNormSq_lowDegreeLikelihoodRatio_ge_singleEdge`, `starEdges`,
  `probNormSq_lowDegreeLikelihoodRatio_ge_star`, `probNormSq_lowDegreeLikelihoodRatio_ge_star_max`.

## Formalization Notes

None in this module; the single-edge and $D$-star cover bounds use the exact hypergeometric
identity `bipartiteConfigs_filter_subset_div_card` from `LowDegreeParseval` (`main.tex` line 1381).
-/

public section

namespace Papers.arxiv_2302_03658

open scoped Finset BigOperators Asymptotics
open SimpleGraph MeasureTheory ProbabilityTheory unitInterval

/-! ### 1. Single-Edge (`m = 1`) Cover Probability and Degree-`≥ 1` Lower Bound -/

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rcases Nat.even_mul_pred_self n with ⟨k, hk⟩; rw [Nat.choose_two_right, hk]; omega

/-- The ordered compatible bipartitions of `{s(u, v)}` are `({u}, {v})` and `({v}, {u})`. -/
theorem compatibleBipartitions_singleton_mk {V : Type*} [DecidableEq V] {u v : V}
    (hnd : ¬ s(u, v).IsDiag) :
    compatibleBipartitions ({⟨s(u, v), hnd⟩} : Finset (NonDiagPair V)) =
      {({u}, {v}), ({v}, {u})} := by
  have huv : u ≠ v := by simpa using hnd
  have hSupp : edgeSupport ({⟨s(u, v), hnd⟩} : Finset (NonDiagPair V)) = {u, v} := by
    simp [edgeSupport_def, Sym2.toFinset_mk_eq]
  have hSub : ({({u}, {v}), ({v}, {u})} : Finset (Finset V × Finset V)) ⊆
      compatibleBipartitions ({⟨s(u, v), hnd⟩} : Finset (NonDiagPair V)) := by
    intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'
    · rw [mem_compatibleBipartitions_iff, hSupp]
      exact ⟨Finset.disjoint_singleton.mpr huv, by ext x; simp, fun _ he' ↦
        Finset.mem_singleton.mp he' ▸
          ⟨u, Finset.mem_singleton_self u, v, Finset.mem_singleton_self v, rfl⟩⟩
    · rw [Finset.mem_singleton.mp hp', mem_compatibleBipartitions_iff, hSupp]
      exact ⟨Finset.disjoint_singleton.mpr huv.symm, by ext x; simp [or_comm], fun _ he' ↦
        Finset.mem_singleton.mp he' ▸
          ⟨v, Finset.mem_singleton_self v, u, Finset.mem_singleton_self u, Sym2.eq_swap⟩⟩
  have hNe : (({u}, {v}) : Finset V × Finset V) ≠ ({v}, {u}) := fun hEq ↦
    huv (Finset.singleton_injective (congrArg Prod.fst hEq))
  exact (Finset.eq_of_subset_of_card_le hSub
    ((card_compatibleBipartitions_le_two_pow _).trans_eq (by simp [Finset.card_pair hNe]))).symm

section SingleEdgeBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact cover probability of a single edge `{e}` under `bipartiteConfigs V kR kL`. -/
theorem bipartiteCoverProb_singleton {kR kL : ℕ} (hkR : 1 ≤ kR) (hkL : 1 ≤ kL)
    (hsum : kR + kL ≤ Fintype.card V) (e : NonDiagPair V) :
    bipartiteCoverProb V kR kL {e} =
      2 * ((kR : ℝ) * (kL : ℝ)) / ((Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ)) := by
  rcases e with ⟨eVal, hnd⟩; induction eVal using Sym2.ind with | _ u v =>
  have huv : u ≠ v := by simpa using hnd
  have hNe : (({u}, {v}) : Finset V × Finset V) ≠ ({v}, {u}) := fun hEq ↦
    huv (Finset.singleton_injective (congrArg Prod.fst hEq))
  rw [bipartiteCoverProb_eq_sum_compatibleBipartitions, compatibleBipartitions_singleton_mk hnd,
    Finset.sum_pair hNe,
    bipartiteConfigs_filter_subset_div_card hsum (Finset.disjoint_singleton.mpr huv)
      (by simpa using hkR) (by simpa using hkL),
    bipartiteConfigs_filter_subset_div_card hsum (Finset.disjoint_singleton.mpr huv.symm)
      (by simpa using hkR) (by simpa using hkL)]
  simp only [Finset.card_singleton, Nat.choose_one_right, Nat.cast_mul]; ring

/-- Single-edge Parseval lower bound on `probNormSq` for any degree `1 ≤ D`. -/
theorem probNormSq_lowDegreeLikelihoodRatio_ge_singleEdge {kR kL D : ℕ} (hD : 1 ≤ D)
    (hkR : 1 ≤ kR) (hkL : 1 ≤ kL) (hsum : kR + kL ≤ Fintype.card V) (p : unitInterval)
    {q : unitInterval} (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    1 + 2 * bernoulliChiSq (p : ℝ) (q : ℝ) * ((kR : ℝ) ^ 2 * (kL : ℝ) ^ 2) /
        ((Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ)) ≤
      probNormSq (binomialRandomMeasure V q)
        (lowDegreeLikelihoodRatio q (plantedBipartiteMeasure V kR kL p q) D) := by
  rw [probNormSq_lowDegreeLikelihoodRatio_plantedBipartiteMeasure hsum p hq D]
  refine add_le_add le_rfl ?_
  let f : Finset (NonDiagPair V) → ℝ := fun S ↦
    bernoulliChiSq (p : ℝ) (q : ℝ) ^ S.card * bipartiteCoverProb V kR kL S ^ 2
  have hSub : (Finset.univ : Finset (NonDiagPair V)).image (fun e ↦ ({e} : Finset _)) ⊆
      (Finset.univ : Finset (Finset (NonDiagPair V))).filter (fun S ↦ 1 ≤ S.card ∧ S.card ≤ D) := by
    intro S hS; rcases Finset.mem_image.mp hS with ⟨e, _, rfl⟩; simp [hD]
  have hSumImg := Finset.sum_image (f := f) (s := Finset.univ)
    fun _ _ _ _ h ↦ Finset.singleton_injective h
  have hLe := hSumImg.symm.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ ↦
    mul_nonneg (pow_nonneg (bernoulliChiSq_nonneg (p : ℝ) hq) _) (sq_nonneg _))
  refine le_trans ?_ hLe; set n := Fintype.card V
  have hTerm : ∀ e : NonDiagPair V, f {e} = bernoulliChiSq (p : ℝ) (q : ℝ) *
      (2 * ((kR : ℝ) * (kL : ℝ)) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))) ^ 2 := fun e ↦ by
    dsimp only [f]; rw [Finset.card_singleton, pow_one, bipartiteCoverProb_singleton hkR hkL hsum e]
  simp_rw [hTerm, Finset.sum_const, Finset.card_univ, SimpleGraph.card_nonDiagPair, nsmul_eq_mul]
  have hDenNe : ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) ≠ 0 :=
    (mul_pos (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast (by omega : 0 < n - 1))).ne'
  have hCh2 : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast two_mul_choose_two n
  have hAlg : (n.choose 2 : ℝ) * (bernoulliChiSq (p : ℝ) (q : ℝ) *
      (2 * ((kR : ℝ) * (kL : ℝ)) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ))) ^ 2) =
      (2 * (n.choose 2 : ℝ)) * (2 * bernoulliChiSq (p : ℝ) (q : ℝ) *
        ((kR : ℝ) ^ 2 * (kL : ℝ) ^ 2)) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) ^ 2 := by ring
  exact le_of_eq (by rw [hAlg, hCh2]; field_simp [hDenNe])

/-- Simplified `|V|²`-denominator single-edge Parseval lower bound for any degree `1 ≤ D`. -/
theorem probNormSq_lowDegreeLikelihoodRatio_ge_singleEdge_div_sq {kR kL D : ℕ} (hD : 1 ≤ D)
    (hkR : 1 ≤ kR) (hkL : 1 ≤ kL) (hsum : kR + kL ≤ Fintype.card V) (p : unitInterval)
    {q : unitInterval} (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    1 + 2 * bernoulliChiSq (p : ℝ) (q : ℝ) * ((kR : ℝ) ^ 2 * (kL : ℝ) ^ 2) /
        (Fintype.card V : ℝ) ^ 2 ≤
      probNormSq (binomialRandomMeasure V q)
        (lowDegreeLikelihoodRatio q (plantedBipartiteMeasure V kR kL p q) D) := by
  refine le_trans ?_ (probNormSq_lowDegreeLikelihoodRatio_ge_singleEdge hD hkR hkL hsum p hq)
  set n := Fintype.card V
  have hDenPos : (0 : ℝ) < (n : ℝ) * ((n - 1 : ℕ) : ℝ) :=
    mul_pos (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast (by omega : 0 < n - 1))
  have hDenLe : (n : ℝ) * ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le n 1) (Nat.cast_nonneg n)
  have hChiNN : 0 ≤ bernoulliChiSq (p : ℝ) (q : ℝ) := bernoulliChiSq_nonneg (p : ℝ) hq
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) hDenPos hDenLe)

end SingleEdgeBound

/-! ### 2. $D$-Star Construction, Injectivity, and Degree-`≥ 2` Lower Bound -/

section DecidableStar

variable {V : Type*} [DecidableEq V]

/-- Star edge set centered at `c : V` with leaves `u ∈ U.erase c`. -/
def starEdges (c : V) (U : Finset V) : Finset (NonDiagPair V) :=
  (U.erase c).attach.image fun u ↦ ⟨s(u.1, c), by simpa using Finset.ne_of_mem_erase u.2⟩

/-- Definitional expansion of `starEdges`. -/
theorem starEdges_def (c : V) (U : Finset V) :
    starEdges c U =
      (U.erase c).attach.image fun u ↦ ⟨s(u.1, c), by simpa using Finset.ne_of_mem_erase u.2⟩ := by
  rfl

/-- Membership characterization for `starEdges c U`. -/
@[simp, grind =]
theorem mem_starEdges_iff {c : V} {U : Finset V} {e : NonDiagPair V} :
    e ∈ starEdges c U ↔ ∃ u ∈ U.erase c, e.1 = s(u, c) := by
  rw [starEdges_def, Finset.mem_image]
  exact ⟨fun ⟨⟨u, hu⟩, _, h⟩ ↦ ⟨u, hu, congrArg Subtype.val h.symm⟩,
    fun ⟨u, hu, he⟩ ↦ ⟨⟨u, hu⟩, Finset.mem_attach _ _, Subtype.ext he.symm⟩⟩

/-- When `c ∉ U`, `starEdges c U` has cardinality `U.card`. -/
theorem card_starEdges_of_notMem {c : V} {U : Finset V} (hc : c ∉ U) :
    (starEdges c U).card = U.card := by
  rw [starEdges_def, Finset.card_image_of_injOn, Finset.card_attach, Finset.erase_eq_of_notMem hc]
  intro ⟨u₁, hu₁⟩ _ ⟨u₂, _⟩ _ hEq; apply Subtype.ext
  exact (Sym2.eq_iff.mp (congrArg Subtype.val hEq)).elim And.left
    fun ⟨h, _⟩ ↦ absurd h (Finset.ne_of_mem_erase hu₁)

/-- When `c ∉ U` and `U` is nonempty, `edgeSupport (starEdges c U) = U ∪ {c}`. -/
theorem edgeSupport_starEdges_of_notMem {c : V} {U : Finset V} (hc : c ∉ U) (hU : U.Nonempty) :
    edgeSupport (starEdges c U) = U ∪ {c} := by
  ext v; rw [mem_edgeSupport_iff, Finset.mem_union, Finset.mem_singleton]; constructor
  · rintro ⟨e, he, hve⟩; rcases mem_starEdges_iff.mp he with ⟨u, hu, heEq⟩
    rw [Finset.erase_eq_of_notMem hc] at hu
    rcases Sym2.mem_iff.mp (heEq ▸ hve) with rfl | rfl
    · exact Or.inl hu
    · exact Or.inr rfl
  · rintro (hvU | rfl)
    · refine ⟨⟨s(v, c), by simpa using fun hEq : v = c ↦ hc (hEq ▸ hvU)⟩, ?_, by simp⟩
      rw [mem_starEdges_iff, Finset.erase_eq_of_notMem hc]; exact ⟨v, hvU, rfl⟩
    · rcases hU with ⟨u₀, hu₀⟩
      refine ⟨⟨s(u₀, v), by simpa using fun hEq : u₀ = v ↦ hc (hEq ▸ hu₀)⟩, ?_, by simp⟩
      rw [mem_starEdges_iff, Finset.erase_eq_of_notMem hc]; exact ⟨u₀, hu₀, rfl⟩

/-- When `c ∉ U` and `U` is nonempty, `(U, {c})` is a compatible bipartition of `starEdges c U`. -/
theorem mem_compatibleBipartitions_starEdges {c : V} {U : Finset V} (hc : c ∉ U)
    (hU : U.Nonempty) : (U, {c}) ∈ compatibleBipartitions (starEdges c U) := by
  rw [mem_compatibleBipartitions_iff]
  refine ⟨Finset.disjoint_singleton_right.mpr hc,
    (edgeSupport_starEdges_of_notMem hc hU).symm, fun e he ↦ ?_⟩
  rcases mem_starEdges_iff.mp he with ⟨u, hu, heEq⟩
  exact ⟨u, Finset.erase_eq_of_notMem hc ▸ hu, c, Finset.mem_singleton_self c, heEq⟩

private lemma leaf_subset_of_starEdges_eq {c : V} {U₁ U₂ : Finset V}
    (hc₁ : c ∉ U₁) (hc₂ : c ∉ U₂) (hEq : starEdges c U₁ = starEdges c U₂) : U₁ ⊆ U₂ := by
  intro x hx; have hxc : x ≠ c := fun h ↦ hc₁ (h ▸ hx)
  have hMem : (⟨s(x, c), by simpa using hxc⟩ : NonDiagPair V) ∈ starEdges c U₂ := by
    rw [← hEq, mem_starEdges_iff, Finset.erase_eq_of_notMem hc₁]; exact ⟨x, hx, rfl⟩
  rcases mem_starEdges_iff.mp hMem with ⟨w, hw, hwEq⟩
  rcases Sym2.eq_iff.mp hwEq with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact Finset.erase_eq_of_notMem hc₂ ▸ hw
  · exact absurd rfl hxc

/-- A star with at least two leaves uniquely determines both its center `c` and its leaf set `U`. -/
theorem starEdges_injective_of_two_le {c₁ c₂ : V} {U₁ U₂ : Finset V}
    (hc₁ : c₁ ∉ U₁) (hc₂ : c₂ ∉ U₂) (h2 : 2 ≤ U₁.card)
    (hEq : starEdges c₁ U₁ = starEdges c₂ U₂) : c₁ = c₂ ∧ U₁ = U₂ := by
  have hcEq : c₁ = c₂ := by
    by_contra hne
    rcases Finset.one_lt_card_iff.mp (by omega : 1 < U₁.card) with ⟨u₁, u₂, hu₁, hu₂, huNe⟩
    have hLeafEq : ∀ u ∈ U₁, u = c₂ := fun u hu ↦ by
      have huc₁ : u ≠ c₁ := fun h ↦ hc₁ (h ▸ hu)
      have hMem : (⟨s(u, c₁), by simpa using huc₁⟩ : NonDiagPair V) ∈ starEdges c₂ U₂ := by
        rw [← hEq, mem_starEdges_iff, Finset.erase_eq_of_notMem hc₁]; exact ⟨u, hu, rfl⟩
      rcases mem_starEdges_iff.mp hMem with ⟨w, _, hwEq⟩
      have hc₂Mem : c₂ ∈ (s(u, c₁) : Sym2 V) := by dsimp only at hwEq; rw [hwEq]; simp
      exact (Sym2.mem_iff.mp hc₂Mem).elim Eq.symm (fun h ↦ absurd h.symm hne)
    exact huNe ((hLeafEq u₁ hu₁).trans (hLeafEq u₂ hu₂).symm)
  subst hcEq
  exact ⟨rfl, Finset.Subset.antisymm (leaf_subset_of_starEdges_eq hc₁ hc₂ hEq)
    (leaf_subset_of_starEdges_eq hc₂ hc₁ hEq.symm)⟩

end DecidableStar

/-- Finset of all `(c, U)` pairs with center `c : V` and `D`-element leaf subset `U ⊆ V \ {c}`. -/
def starIndexFinset (V : Type*) [Fintype V] [DecidableEq V] (D : ℕ) :
    Finset ((_ : V) × Finset V) :=
  (Finset.univ : Finset V).sigma fun c ↦ (Finset.univ.erase c).powersetCard D

/-- Definitional expansion of `starIndexFinset`. -/
theorem starIndexFinset_def (V : Type*) [Fintype V] [DecidableEq V] (D : ℕ) :
    starIndexFinset V D =
      (Finset.univ : Finset V).sigma fun c ↦ (Finset.univ.erase c).powersetCard D := by rfl

/-- Exact cardinality of `starIndexFinset V D`: `|V| * (|V| - 1).choose D`. -/
theorem card_starIndexFinset (V : Type*) [Fintype V] [DecidableEq V] (D : ℕ) :
    #(starIndexFinset V D) = Fintype.card V * (Fintype.card V - 1).choose D := by
  rw [starIndexFinset_def, Finset.card_sigma]
  have hInner : ∀ c ∈ (Finset.univ : Finset V),
      #(((Finset.univ : Finset V).erase c).powersetCard D) = (Fintype.card V - 1).choose D :=
    fun c hc ↦ by rw [Finset.card_powersetCard, Finset.card_erase_of_mem hc, Finset.card_univ]
  rw [Finset.sum_congr rfl hInner, Finset.sum_const, Finset.card_univ, smul_eq_mul]

section FintypeStar

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Membership characterization for `starIndexFinset V D`. -/
@[simp, grind =]
theorem mem_starIndexFinset_iff {D : ℕ} {x : (_ : V) × Finset V} :
    x ∈ starIndexFinset V D ↔ x.1 ∉ x.2 ∧ x.2.card = D := by
  rw [starIndexFinset_def, Finset.mem_sigma, Finset.mem_powersetCard,
    and_iff_right (Finset.mem_univ _)]
  exact ⟨fun ⟨hSub, hC⟩ ↦ ⟨fun hx ↦ (Finset.mem_erase.mp (hSub hx)).1 rfl, hC⟩,
    fun ⟨hNot, hC⟩ ↦ ⟨fun v hv ↦ Finset.mem_erase.mpr
      ⟨fun hEq ↦ hNot (hEq ▸ hv), Finset.mem_univ v⟩, hC⟩⟩

/-- For `2 ≤ D`, the map `x ↦ starEdges x.1 x.2` is injective on `starIndexFinset V D`. -/
theorem injOn_starEdges_starIndexFinset {D : ℕ} (hD2 : 2 ≤ D) :
    Set.InjOn (fun x : (_ : V) × Finset V ↦ starEdges x.1 x.2) (starIndexFinset V D) := by
  intro ⟨c₁, U₁⟩ hx₁ ⟨c₂, U₂⟩ hx₂ hEq
  rcases mem_starIndexFinset_iff.mp hx₁ with ⟨hc₁, hCard₁⟩
  rcases starEdges_injective_of_two_le hc₁ (mem_starIndexFinset_iff.mp hx₂).1
    (hCard₁ ▸ hD2) hEq with ⟨rfl, rfl⟩
  rfl

/-- Lower bound on the planted bipartite cover probability of a nonempty star `starEdges c U`. -/
theorem bipartiteCoverProb_starEdges_ge {kR kL : ℕ} {c : V} {U : Finset V} (hc : c ∉ U)
    (hU : U.Nonempty) (hUR : U.card ≤ kR) (hkL : 1 ≤ kL) (hsum : kR + kL ≤ Fintype.card V) :
    ((kR : ℝ) / (Real.exp 1 * (Fintype.card V : ℝ))) ^ U.card *
        ((kL : ℝ) / (Fintype.card V : ℝ)) ≤
      bipartiteCoverProb V kR kL (starEdges c U) := by
  set n := Fintype.card V
  refine le_trans ?_ (bipartiteCoverProb_ge_of_mem_compatibleBipartitions hsum
    (mem_compatibleBipartitions_starEdges hc hU) hUR (by simpa using hkL))
  simp only [Finset.card_singleton, Nat.choose_one_right, Nat.cast_mul]; rw [mul_div_mul_comm]
  have hnSubPos : (0 : ℝ) < ((n - U.card : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - U.card)
  exact mul_le_mul (pow_div_exp_le_choose_div_choose hUR (by omega))
    (div_le_div_of_nonneg_left (Nat.cast_nonneg kL) hnSubPos
      (by exact_mod_cast Nat.sub_le n U.card)) (by positivity) (by positivity)

/-- Asymmetric $D$-star Parseval lower bound (`2 ≤ D`, `D ≤ kR`, `1 ≤ kL`, `kR + kL ≤ |V|`). -/
theorem probNormSq_lowDegreeLikelihoodRatio_ge_star {kR kL D : ℕ} (hD2 : 2 ≤ D) (hDR : D ≤ kR)
    (hkL : 1 ≤ kL) (hsum : kR + kL ≤ Fintype.card V) (p : unitInterval) {q : unitInterval}
    (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    1 + ((kL : ℝ) ^ 2 / (Fintype.card V : ℝ)) *
        (bernoulliChiSq (p : ℝ) (q : ℝ) * (kR : ℝ) ^ 2 /
          (2 * Real.exp 1 ^ 2 * (D : ℝ) * (Fintype.card V : ℝ))) ^ D ≤
      probNormSq (binomialRandomMeasure V q)
        (lowDegreeLikelihoodRatio q (plantedBipartiteMeasure V kR kL p q) D) := by
  set n := Fintype.card V
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hDPos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hChiNN : 0 ≤ bernoulliChiSq (p : ℝ) (q : ℝ) := bernoulliChiSq_nonneg (p : ℝ) hq
  rw [probNormSq_lowDegreeLikelihoodRatio_plantedBipartiteMeasure hsum p hq D]
  refine add_le_add le_rfl ?_
  let f : Finset (NonDiagPair V) → ℝ := fun S ↦
    bernoulliChiSq (p : ℝ) (q : ℝ) ^ S.card * bipartiteCoverProb V kR kL S ^ 2
  have hSub : (starIndexFinset V D).image (fun x ↦ starEdges x.1 x.2) ⊆
      (Finset.univ : Finset (Finset (NonDiagPair V))).filter (fun S ↦ 1 ≤ S.card ∧ S.card ≤ D) := by
    intro S hS; rcases Finset.mem_image.mp hS with ⟨x, hx, rfl⟩
    rcases mem_starIndexFinset_iff.mp hx with ⟨hc, hCard⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, card_starEdges_of_notMem hc, hCard]
    omega
  have hSumGe := (Finset.sum_image (f := f) (injOn_starEdges_starIndexFinset hD2)).symm.trans_le
    (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ ↦
      mul_nonneg (pow_nonneg hChiNN _) (sq_nonneg _))
  let term : ℝ := bernoulliChiSq (p : ℝ) (q : ℝ) ^ D *
    (((kR : ℝ) / (Real.exp 1 * (n : ℝ))) ^ D * ((kL : ℝ) / (n : ℝ))) ^ 2
  have hEach : ∀ x ∈ starIndexFinset V D, term ≤ f (starEdges x.1 x.2) := fun x hx ↦ by
    rcases mem_starIndexFinset_iff.mp hx with ⟨hc, hCard⟩
    have hCov := bipartiteCoverProb_starEdges_ge hc (Finset.card_pos.mp (by omega))
      (hCard ▸ hDR) hkL hsum
    dsimp only [f]; rw [card_starEdges_of_notMem hc, hCard]; rw [hCard] at hCov
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hCov 2) (pow_nonneg hChiNN D)
  have hCountLe : (n : ℝ) * ((n : ℝ) / (2 * (D : ℝ))) ^ D ≤ (#(starIndexFinset V D) : ℝ) := by
    rw [card_starIndexFinset, Nat.cast_mul]; refine mul_le_mul_of_nonneg_left ?_ hnPos.le
    have hHalf : (n : ℝ) / (2 * (D : ℝ)) ≤ ((n - 1 : ℕ) : ℝ) / (D : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, div_le_div_iff₀ (by positivity) hDPos]
      nlinarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 2 ≤ n)]
    exact (pow_le_pow_left₀ (by positivity) hHalf D).trans (div_pow_le_choose (by omega))
  have hAlg : ((kL : ℝ) ^ 2 / (n : ℝ)) * (bernoulliChiSq (p : ℝ) (q : ℝ) * (kR : ℝ) ^ 2 /
      (2 * Real.exp 1 ^ 2 * (D : ℝ) * (n : ℝ))) ^ D =
      ((n : ℝ) * ((n : ℝ) / (2 * (D : ℝ))) ^ D) * term := by
    dsimp only [term]; rw [mul_pow, ← pow_mul, mul_comm D 2, pow_mul]
    have hPowEq : ((n : ℝ) / (2 * (D : ℝ))) ^ D *
        (bernoulliChiSq (p : ℝ) (q : ℝ) ^ D * (((kR : ℝ) / (Real.exp 1 * (n : ℝ))) ^ 2) ^ D) =
        (bernoulliChiSq (p : ℝ) (q : ℝ) * (kR : ℝ) ^ 2 /
          (2 * Real.exp 1 ^ 2 * (D : ℝ) * (n : ℝ))) ^ D := by
      rw [← mul_assoc, ← mul_pow, ← mul_pow]
      congr 1; field_simp [hnPos.ne', hDPos.ne', (Real.exp_pos 1).ne']
    rw [← hPowEq]; field_simp [hnPos.ne']
  have hTermNN : 0 ≤ term := by dsimp only [term]; positivity
  refine le_trans ?_ hSumGe
  exact hAlg.trans_le ((mul_le_mul_of_nonneg_right hCountLe hTermNN).trans
    (by rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hEach))

/-- Swapping `kR` and `kL` preserves `lowDegreeLikelihoodRatio` for `plantedBipartiteMeasure`. -/
theorem lowDegreeLikelihoodRatio_plantedBipartiteMeasure_comm (kR kL : ℕ) (p q : unitInterval)
    (D : ℕ) :
    lowDegreeLikelihoodRatio q (plantedBipartiteMeasure V kR kL p q) D =
      lowDegreeLikelihoodRatio q (plantedBipartiteMeasure V kL kR p q) D := by
  rw [plantedBipartiteMeasure_comm]

/-- Part-symmetric $D$-star Parseval lower bound (`2 ≤ D`, `D ≤ max kR kL`, `1 ≤ min kR kL`). -/
theorem probNormSq_lowDegreeLikelihoodRatio_ge_star_max {kR kL D : ℕ} (hD2 : 2 ≤ D)
    (hDmax : D ≤ max kR kL) (hmin : 1 ≤ min kR kL) (hsum : kR + kL ≤ Fintype.card V)
    (p : unitInterval) {q : unitInterval} (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    1 + ((min kR kL : ℕ) : ℝ) ^ 2 / (Fintype.card V : ℝ) *
        (bernoulliChiSq (p : ℝ) (q : ℝ) * max ((kR : ℝ) ^ 2) ((kL : ℝ) ^ 2) /
          (2 * Real.exp 1 ^ 2 * (D : ℝ) * (Fintype.card V : ℝ))) ^ D ≤
      probNormSq (binomialRandomMeasure V q)
        (lowDegreeLikelihoodRatio q (plantedBipartiteMeasure V kR kL p q) D) := by
  rcases le_total kL kR with hLR | hRL
  · rw [min_eq_right hLR, max_eq_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr hLR) 2)]
    exact probNormSq_lowDegreeLikelihoodRatio_ge_star hD2 (by rwa [max_eq_left hLR] at hDmax)
      (by rwa [min_eq_right hLR] at hmin) hsum p hq
  · rw [min_eq_left hRL, max_eq_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr hRL) 2), lowDegreeLikelihoodRatio_plantedBipartiteMeasure_comm]
    exact probNormSq_lowDegreeLikelihoodRatio_ge_star hD2 (by rwa [max_eq_right hRL] at hDmax)
      (by rwa [min_eq_left hRL] at hmin) (by omega) p hq

/-- Simplified `(1 / |V|)`-prefactor part-symmetric $D$-star Parseval lower bound (`2 ≤ D`). -/
theorem probNormSq_lowDegreeLikelihoodRatio_ge_star_max_one_div {kR kL D : ℕ} (hD2 : 2 ≤ D)
    (hDmax : D ≤ max kR kL) (hmin : 1 ≤ min kR kL) (hsum : kR + kL ≤ Fintype.card V)
    (p : unitInterval) {q : unitInterval} (hq : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    1 + (1 / (Fintype.card V : ℝ)) *
        (bernoulliChiSq (p : ℝ) (q : ℝ) * max ((kR : ℝ) ^ 2) ((kL : ℝ) ^ 2) /
          (2 * Real.exp 1 ^ 2 * (D : ℝ) * (Fintype.card V : ℝ))) ^ D ≤
      probNormSq (binomialRandomMeasure V q)
        (lowDegreeLikelihoodRatio q (plantedBipartiteMeasure V kR kL p q) D) := by
  refine le_trans ?_ (probNormSq_lowDegreeLikelihoodRatio_ge_star_max hD2 hDmax hmin hsum p hq)
  have h1Le : (1 : ℝ) ≤ ((min kR kL : ℕ) : ℝ) ^ 2 := by
    nlinarith [show (1 : ℝ) ≤ ((min kR kL : ℕ) : ℝ) by exact_mod_cast hmin]
  have hChiNN : 0 ≤ bernoulliChiSq (p : ℝ) (q : ℝ) := bernoulliChiSq_nonneg (p : ℝ) hq
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right h1Le (Nat.cast_nonneg _)) (by positivity))

end FintypeStar

/-! ### 3. Master Converse Theorem and Dense / Sparse / Log-Density Regimes -/

private lemma eventually_le_of_isBigO {f g : ℕ → ℝ}
    (hf : ∀ᶠ n in Filter.atTop, 0 ≤ f n) (hg : ∀ᶠ n in Filter.atTop, 0 ≤ g n)
    (hO : f =O[Filter.atTop] g) : ∃ C > (0 : ℝ), ∀ᶠ n in Filter.atTop, f n ≤ C * g n := by
  rcases Asymptotics.isBigO_iff'.mp hO with ⟨C, hC, hEv⟩; refine ⟨C, hC, ?_⟩
  filter_upwards [hf, hg, hEv] with n hfn hgn hn
  simpa only [Real.norm_eq_abs, abs_of_nonneg hfn, abs_of_nonneg hgn] using hn

private lemma mul_rpow_le_of_div_le {a b C x ε y : ℝ} (hb : 0 < b) (hx : 0 < x)
    (h : a / b ≤ C * (x ^ (-ε) * y)) : a * x ^ ε ≤ C * (y * b) := by
  have hMul : x ^ (-ε) * x ^ ε = 1 := by rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  calc a * x ^ ε ≤ C * (x ^ (-ε) * y) * b * x ^ ε :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp h) (Real.rpow_pos_of_pos hx ε).le
    _ = C * (x ^ (-ε) * x ^ ε) * (y * b) := by ring
    _ = C * (y * b) := by rw [hMul, mul_one]

private lemma max_natCast_sq (a b : ℕ) :
    max ((a : ℝ) ^ 2) ((b : ℝ) ^ 2) = ((max a b : ℕ) : ℝ) ^ 2 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h) 2)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h) 2)]

/-- **Master low-degree converse**: if `1 ≤ kR n, kL n`, `kR n + kL n = o(n)`, `q n ∈ (0, 1)`,
`χ²(p n ‖ q n) = O(1)`, and `min (n² / (kR² kL²)) (n / max(kR², kL²)) ≪ χ²`, then there exists a
fixed degree `D ≥ 1` such that `‖L_{n, ≤ D}‖_{H_0} → +∞` as `n → ∞`. -/
theorem theorem_gap_converse_general {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval}
    (hkPos : ∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n)
    (hSmall : (fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n ↦ (n : ℝ)))
    (hq : ∀ᶠ n in Filter.atTop, (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (hChiBdd : (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ)) =O[Filter.atTop] (fun _ ↦ (1 : ℝ)))
    (hDom : IsPolyLess
      (fun n ↦ min ((n : ℝ) ^ 2 / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2))
        ((n : ℝ) / max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2)))
      (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ))) :
    ∃ D : ℕ, 1 ≤ D ∧ Filter.Tendsto (fun n ↦ probNorm (binomialRandomMeasure (Fin n) (q n))
      (lowDegreeLikelihoodRatio (q n)
        (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D))
      Filter.atTop Filter.atTop := by
  rcases isPolyLess_iff.mp hDom with ⟨ε, hε, hDomO⟩
  have hChiNN : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ bernoulliChiSq (p n : ℝ) (q n : ℝ) :=
    hq.mono fun n hqn ↦ bernoulliChiSq_nonneg (p n : ℝ) hqn
  rcases eventually_le_of_isBigO (Filter.Eventually.of_forall fun _ ↦ by positivity)
    (hChiNN.mono fun n hc ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) hc) hDomO
    with ⟨C, hCpos, hDomBound⟩
  rcases eventually_le_of_isBigO hChiNN (Filter.Eventually.of_forall fun _ ↦ zero_le_one) hChiBdd
    with ⟨M₀, hM₀pos, hChiBound⟩
  let D : ℕ := max 2 ⌈2 / ε⌉₊
  have hD2 : 2 ≤ D := le_max_left _ _
  have hD1 : 1 ≤ D := by omega
  have hDε : 2 ≤ ε * (D : ℝ) :=
    (div_le_iff₀' hε).mp ((Nat.le_ceil (2 / ε)).trans (Nat.cast_le.mpr (le_max_right 2 _)))
  refine ⟨D, hD1, ?_⟩
  have hSumLe : ∀ᶠ n : ℕ in Filter.atTop, kR n + kL n ≤ n := by
    filter_upwards [(Asymptotics.isLittleO_iff.mp hSmall) zero_lt_one] with n hn
    simp only [one_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (kR n + kL n : ℝ)),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hn
    exact_mod_cast hn
  let K : ℝ := 2 * Real.exp 1 ^ 2 * C * (D : ℝ)
  have hKpos : 0 < K := by positivity
  let L₁ : ℕ → ℝ := fun n ↦ (2 / C) * (n : ℝ) ^ ε
  let L₂ : ℕ → ℝ := fun n ↦ (1 / K ^ D) * (n : ℝ)
  have hBigPow : ∀ᶠ n : ℕ in Filter.atTop, C * M₀ * (D : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 + ε) :=
    ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 + ε)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hSqGe : ∀ᶠ n : ℕ in Filter.atTop, min (L₁ n) (L₂ n) ≤
      probNormSq (binomialRandomMeasure (Fin n) (q n)) (lowDegreeLikelihoodRatio (q n)
        (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D) := by
    filter_upwards [hkPos, hSumLe, hq, hDomBound, hChiBound, hBigPow] with
      n ⟨hkR, hkL⟩ hsum hqn hMinLe hchi hpow
    have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hsumFin : kR n + kL n ≤ Fintype.card (Fin n) := by simpa using hsum
    have hkRPos : (0 : ℝ) < (kR n : ℝ) := by exact_mod_cast (by omega : 0 < kR n)
    have hkLPos : (0 : ℝ) < (kL n : ℝ) := by exact_mod_cast (by omega : 0 < kL n)
    set chi2 : ℝ := bernoulliChiSq (p n : ℝ) (q n : ℝ)
    set A : ℝ := (n : ℝ) ^ 2 / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2)
    set B : ℝ := (n : ℝ) / max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2)
    rcases le_total A B with hAB | hBA
    · have hCross := mul_rpow_le_of_div_le (mul_pos (pow_pos hkRPos 2) (pow_pos hkLPos 2)) hnPos
        (by rwa [min_eq_left hAB] at hMinLe)
      have hRatio : 2 / C * (n : ℝ) ^ ε ≤
          2 * chi2 * ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hCpos (pow_pos hnPos 2)]; linarith
      have hEdge := probNormSq_lowDegreeLikelihoodRatio_ge_singleEdge_div_sq
        (V := Fin n) hD1 hkR hkL hsumFin (p n) hqn
      simp only [Fintype.card_fin] at hEdge; change min (L₁ n) (L₂ n) ≤ _
      refine (min_le_left _ _).trans (le_trans ?_ hEdge)
      dsimp only [L₁, chi2] at hRatio ⊢; linarith
    · set Mk : ℝ := max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2)
      have hMkPos : 0 < Mk := lt_of_lt_of_le (pow_pos hkRPos 2) (le_max_left _ _)
      have hCross := mul_rpow_le_of_div_le hMkPos hnPos (by rwa [min_eq_right hBA] at hMinLe)
      have hDMk : D ≤ max (kR n) (kL n) := by
        have h1 : C * M₀ * (D : ℝ) ^ 2 ≤ (n : ℝ) * (n : ℝ) ^ ε := by
          rwa [Real.rpow_add hnPos, Real.rpow_one] at hpow
        have hSqLe : C * M₀ * (D : ℝ) ^ 2 ≤ C * M₀ * Mk := h1.trans (hCross.trans (by
          nlinarith [mul_le_mul_of_nonneg_right (by linarith : chi2 ≤ M₀) hMkPos.le]))
        have hDSq : D ^ 2 ≤ (max (kR n) (kL n)) ^ 2 := by
          exact_mod_cast (max_natCast_sq (kR n) (kL n) ▸
            le_of_mul_le_mul_left hSqLe (mul_pos hCpos hM₀pos) :
            (D : ℝ) ^ 2 ≤ ((max (kR n) (kL n) : ℕ) : ℝ) ^ 2)
        exact (Nat.pow_le_pow_iff_left (by omega : 2 ≠ 0)).mp hDSq
      have hStar := probNormSq_lowDegreeLikelihoodRatio_ge_star_max_one_div
        (V := Fin n) hD2 hDMk (le_min hkR hkL) hsumFin (p n) hqn
      simp only [Fintype.card_fin] at hStar
      have hBaseGe : (n : ℝ) ^ ε / K ≤ chi2 * Mk / (2 * Real.exp 1 ^ 2 * (D : ℝ) * (n : ℝ)) := by
        dsimp only [K]; rw [div_le_div_iff₀ hKpos (by positivity)]
        linarith [mul_le_mul_of_nonneg_left hCross
          (by positivity : 0 ≤ 2 * Real.exp 1 ^ 2 * (D : ℝ))]
      have hPowDGe : (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ ε) ^ D := by
        rw [← Real.rpow_ofNat (n : ℝ) 2, ← Real.rpow_natCast ((n : ℝ) ^ ε) D,
          ← Real.rpow_mul hnPos.le]
        exact Real.rpow_le_rpow_of_exponent_le hn1R hDε
      have hEqL : L₂ n = (1 / (n : ℝ)) * ((n : ℝ) ^ 2 / K ^ D) := by
        dsimp only [L₂]; field_simp [hnPos.ne', (pow_pos hKpos D).ne']
      have hStep1 : L₂ n ≤ (1 / (n : ℝ)) * ((n : ℝ) ^ ε / K) ^ D := by
        rw [div_pow]; exact hEqL.trans_le (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hPowDGe (by positivity)) (by positivity))
      have hStep2 : (1 / (n : ℝ)) * ((n : ℝ) ^ ε / K) ^ D ≤
          (1 / (n : ℝ)) * (chi2 * Mk / (2 * Real.exp 1 ^ 2 * (D : ℝ) * (n : ℝ))) ^ D :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hBaseGe D) (by positivity)
      exact (min_le_right _ _).trans ((by linarith : L₂ n ≤ 1 + _).trans hStar)
  have hTendL₁ : Filter.Tendsto L₁ Filter.atTop Filter.atTop :=
    ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  have hTendL₂ : Filter.Tendsto L₂ Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have hTendMin : Filter.Tendsto (fun n ↦ min (L₁ n) (L₂ n)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun b ↦ by
      filter_upwards [hTendL₁.eventually_ge_atTop b, hTendL₂.eventually_ge_atTop b] with _ h1 h2
      exact le_min h1 h2
  simp_rw [probNorm_def]
  exact Real.tendsto_sqrt_atTop.comp (Filter.tendsto_atTop_mono' Filter.atTop hSqGe hTendMin)

/-- **Dense-regime low-degree converse**: when `χ²(p n ‖ q n)` is eventually bounded away from `0`
and `O(1)` while `n ≪ max (kR n²) (kL n²)` and `kR n + kL n = o(n)`, there exists a fixed degree
`D ≥ 1` for which `‖L_{n, ≤ D}‖_{H_0} → +∞`. -/
theorem theorem_gap_dense_converse {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval}
    (hkPos : ∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n)
    (hSmall : (fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n ↦ (n : ℝ)))
    (hq : ∀ᶠ n in Filter.atTop, (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
    (hChiLow : ∃ χ₀ > (0 : ℝ), ∀ᶠ n in Filter.atTop, χ₀ ≤ bernoulliChiSq (p n : ℝ) (q n : ℝ))
    (hChiBdd : (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ)) =O[Filter.atTop] (fun _ ↦ (1 : ℝ)))
    (hDom : IsPolyLess (fun n ↦ (n : ℝ)) (fun n ↦ max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2))) :
    ∃ D : ℕ, 1 ≤ D ∧ Filter.Tendsto (fun n ↦ probNorm (binomialRandomMeasure (Fin n) (q n))
      (lowDegreeLikelihoodRatio (q n)
        (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D))
      Filter.atTop Filter.atTop := by
  rcases hChiLow with ⟨χ₀, hχ₀, hEvChi⟩; rcases isPolyLess_iff.mp hDom with ⟨ε, hε, hO⟩
  rcases eventually_le_of_isBigO (Filter.Eventually.of_forall fun n ↦ Nat.cast_nonneg n)
    (Filter.Eventually.of_forall fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (by positivity)) hO with ⟨C, hCpos, hBound⟩
  refine theorem_gap_converse_general hkPos hSmall hq hChiBdd
    (isPolyLess_iff.mpr ⟨ε, hε, Asymptotics.isBigO_iff.mpr ⟨C / χ₀, ?_⟩⟩)
  filter_upwards [hkPos, hq, hEvChi, hBound] with n ⟨hkR, _⟩ hqn hχ hnLe
  have hkRPos : (0 : ℝ) < (kR n : ℝ) := by exact_mod_cast (by omega : 0 < kR n)
  have hMkPos : 0 < max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2) :=
    lt_of_lt_of_le (pow_pos hkRPos 2) (le_max_left _ _)
  have hRpowNN : 0 ≤ (n : ℝ) ^ (-ε) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hchiNN : 0 ≤ bernoulliChiSq (p n : ℝ) (q n : ℝ) := bernoulliChiSq_nonneg (p n : ℝ) hqn
  have hBLe : (n : ℝ) / max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2) ≤ C * (n : ℝ) ^ (-ε) :=
    (div_le_iff₀ hMkPos).mpr (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by positivity) (by positivity)),
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hRpowNN hchiNN)]
  exact ((min_le_right _ _).trans hBLe).trans
    ((le_mul_of_one_le_right (by positivity) ((one_le_div hχ₀).mpr hχ)).trans_eq (by ring))

/-- Explicit parameter wrapper for the dense-regime converse under `0 < q₀ ≤ q n ≤ c < 1` and
`0 < δ₀ ≤ p n - q n`. -/
theorem theorem_gap_dense_converse_of_bounds {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval}
    {q₀ c δ₀ : ℝ} (hq₀ : 0 < q₀) (hc : c < 1) (hδ₀ : 0 < δ₀)
    (hkPos : ∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n)
    (hSmall : (fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n ↦ (n : ℝ)))
    (hBounds : ∀ᶠ n in Filter.atTop,
      q₀ ≤ (q n : ℝ) ∧ (q n : ℝ) ≤ c ∧ δ₀ ≤ (p n : ℝ) - (q n : ℝ))
    (hDom : IsPolyLess (fun n ↦ (n : ℝ)) (fun n ↦ max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2))) :
    ∃ D : ℕ, 1 ≤ D ∧ Filter.Tendsto (fun n ↦ probNorm (binomialRandomMeasure (Fin n) (q n))
      (lowDegreeLikelihoodRatio (q n)
        (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D))
      Filter.atTop Filter.atTop := by
  have hq : ∀ᶠ n in Filter.atTop, (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    hBounds.mono fun _ ⟨h1, h2, _⟩ ↦ ⟨lt_of_lt_of_le hq₀ h1, lt_of_le_of_lt h2 hc⟩
  refine theorem_gap_dense_converse hkPos hSmall hq ⟨δ₀ ^ 2, sq_pos_of_pos hδ₀, ?_⟩
    (Asymptotics.isBigO_iff.mpr ⟨1 / (q₀ * (1 - c)), ?_⟩) hDom
  · filter_upwards [hBounds, hq] with n ⟨_, _, hδ⟩ hqn; rw [bernoulliChiSq_def]
    exact (div_one (δ₀ ^ 2)).symm.trans_le (div_le_div₀ (sq_nonneg _)
      (pow_le_pow_left₀ hδ₀.le hδ 2) (mul_pos hqn.1 (sub_pos.mpr hqn.2))
      (by nlinarith [hqn.1, hqn.2]))
  · filter_upwards [hBounds, hq] with n ⟨hqLow, hqUp, _⟩ hqn
    rw [Real.norm_eq_abs, abs_of_nonneg (bernoulliChiSq_nonneg (p n : ℝ) hqn),
      Real.norm_eq_abs, abs_one, mul_one, bernoulliChiSq_def]
    exact div_le_div₀ zero_le_one (by nlinarith [(p n).2.1, (p n).2.2, (q n).2.1, (q n).2.2])
      (mul_pos hq₀ (sub_pos.mpr hc)) (mul_le_mul hqLow (by linarith) (sub_pos.mpr hc).le hqn.1.le)

/-- In the log-density regime `p n = Θ(n^{-α})`, `q n = Θ(n^{-β})` with `0 < α ≤ β ≤ 2 * α`,
`q n ∈ (0, 1)` eventually and `χ²(p n ‖ q n) = O(1)`. -/
theorem isBigO_bernoulliChiSq_one_of_logDensity {p q : ℕ → unitInterval} {α β : ℝ}
    (hα : 0 < α) (hαβ : α ≤ β) (hβ2α : β ≤ 2 * α)
    (hp : (fun n ↦ (p n : ℝ)) =Θ[Filter.atTop] (fun n ↦ (n : ℝ) ^ (-α)))
    (hq : (fun n ↦ (q n : ℝ)) =Θ[Filter.atTop] (fun n ↦ (n : ℝ) ^ (-β))) :
    (∀ᶠ n in Filter.atTop, (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1) ∧
      (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ)) =O[Filter.atTop] (fun _ ↦ (1 : ℝ)) := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  rcases eventually_le_of_isBigO (Filter.Eventually.of_forall fun n ↦ (p n).2.1)
    (Filter.Eventually.of_forall fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _) hp.1 with
    ⟨Cp, hCp, hpUp⟩
  rcases eventually_le_of_isBigO (Filter.Eventually.of_forall fun n ↦ (q n).2.1)
    (Filter.Eventually.of_forall fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _) hq.1 with
    ⟨Cq, hCq, hqUp⟩
  rcases eventually_le_of_isBigO
    (Filter.Eventually.of_forall fun n ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (Filter.Eventually.of_forall fun n ↦ (q n).2.1) hq.2 with ⟨cq, hcq, hqLow⟩
  have hEvSmall : ∀ᶠ n : ℕ in Filter.atTop, Cq * (n : ℝ) ^ (-β) ≤ 1 / 2 :=
    (show Filter.Tendsto (fun n : ℕ ↦ Cq * (n : ℝ) ^ (-β)) Filter.atTop (nhds 0) by
      simpa using ((tendsto_rpow_neg_atTop hβ).comp tendsto_natCast_atTop_atTop).const_mul Cq
    ).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hqIoo : ∀ᶠ n : ℕ in Filter.atTop, (q n : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [hqUp, hqLow, hEvSmall, Filter.eventually_ge_atTop 1] with n _ hql _ hn1
    exact ⟨pos_of_mul_pos_right
      (lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast hn1) (-β)) hql) hcq.le, by linarith⟩
  refine ⟨hqIoo, Asymptotics.isBigO_iff.mpr ⟨2 * cq * (Cp + Cq) ^ 2, ?_⟩⟩
  filter_upwards [hpUp, hqUp, hqLow, hEvSmall, hqIoo, Filter.eventually_ge_atTop 1] with
    n hpu hqu hql _ hqn hn1
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hPowβPos : 0 < (n : ℝ) ^ (-β) := Real.rpow_pos_of_pos hnPos (-β)
  have hqLeα : (q n : ℝ) ≤ Cq * (n : ℝ) ^ (-α) := hqu.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1R (neg_le_neg hαβ)) hCq.le)
  have hDiffAbs : |(p n : ℝ) - (q n : ℝ)| ≤ (Cp + Cq) * (n : ℝ) ^ (-α) :=
    abs_le.mpr ⟨by linarith [(p n).2.1, (q n).2.1], by linarith [(p n).2.1, (q n).2.1]⟩
  have hNum : ((p n : ℝ) - (q n : ℝ)) ^ 2 ≤ (Cp + Cq) ^ 2 * (n : ℝ) ^ (-2 * α) := by
    refine (sq_abs ((p n : ℝ) - (q n : ℝ)) ▸ pow_le_pow_left₀ (abs_nonneg _) hDiffAbs 2).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-α)) 2, ← Real.rpow_mul hnPos.le]; ring_nf
  have hDen : (n : ℝ) ^ (-β) / (2 * cq) ≤ (q n : ℝ) * (1 - (q n : ℝ)) :=
    (show (n : ℝ) ^ (-β) / (2 * cq) = ((n : ℝ) ^ (-β) / cq) * (1 / 2) by ring).trans_le
      (mul_le_mul ((div_le_iff₀' hcq).mpr hql) (by linarith) (by norm_num) (q n).2.1)
  rw [Real.norm_eq_abs, abs_of_nonneg (bernoulliChiSq_nonneg (p n : ℝ) hqn),
    Real.norm_eq_abs, abs_one, mul_one, bernoulliChiSq_def]
  have hSubPow : (n : ℝ) ^ (-2 * α) / (n : ℝ) ^ (-β) = (n : ℝ) ^ (β - 2 * α) := by
    rw [← Real.rpow_sub hnPos]; congr 1; ring
  have hStep := div_le_div₀ (by positivity) hNum (div_pos hPowβPos (by positivity)) hDen
  have hEq : ((Cp + Cq) ^ 2 * (n : ℝ) ^ (-2 * α)) / ((n : ℝ) ^ (-β) / (2 * cq)) =
      2 * cq * (Cp + Cq) ^ 2 * (n : ℝ) ^ (β - 2 * α) := by
    rw [← hSubPow]; field_simp [hcq.ne', hPowβPos.ne']
  have hLe1 : (n : ℝ) ^ (β - 2 * α) ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le hn1R (by linarith)).trans_eq (Real.rpow_zero _)
  exact (hStep.trans_eq hEq).trans (by nlinarith [show 0 ≤ 2 * cq * (Cp + Cq) ^ 2 by positivity])

/-- **Log-density regime low-degree converse**: when `p n = Θ(n^{-α})` and `q n = Θ(n^{-β})` with
`0 < α ≤ β ≤ 2 * α`, `kR n + kL n = o(n)`, and
`min (n² / (kR² kL²)) (n / max(kR², kL²)) ≪ χ²(p n ‖ q n)`, there exists a fixed degree `D ≥ 1`
such that `‖L_{n, ≤ D}‖_{H_0} → +∞`. -/
theorem theorem_gap_logDensity_converse {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval} {α β : ℝ}
    (hkPos : ∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n)
    (hSmall : (fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n ↦ (n : ℝ)))
    (hα : 0 < α) (hαβ : α ≤ β) (hβ2α : β ≤ 2 * α)
    (hp : (fun n ↦ (p n : ℝ)) =Θ[Filter.atTop] (fun n ↦ (n : ℝ) ^ (-α)))
    (hq : (fun n ↦ (q n : ℝ)) =Θ[Filter.atTop] (fun n ↦ (n : ℝ) ^ (-β)))
    (hDom : IsPolyLess
      (fun n ↦ min ((n : ℝ) ^ 2 / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2))
        ((n : ℝ) / max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2)))
      (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ))) :
    ∃ D : ℕ, 1 ≤ D ∧ Filter.Tendsto (fun n ↦ probNorm (binomialRandomMeasure (Fin n) (q n))
      (lowDegreeLikelihoodRatio (q n)
        (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D))
      Filter.atTop Filter.atTop := by
  rcases isBigO_bernoulliChiSq_one_of_logDensity hα hαβ hβ2α hp hq with ⟨hqIoo, hChiBdd⟩
  exact theorem_gap_converse_general hkPos hSmall hqIoo hChiBdd hDom

/-- **Sparse-regime low-degree converse**: when `p n = Θ(n^{-α})` and `q n = Θ(n^{-α})` for
`α ∈ (0, 2]`, `kR n + kL n = o(n)`, and
`min (n² / (kR² kL²)) (n / max(kR², kL²)) ≪ χ²(p n ‖ q n)`, there exists a fixed degree `D ≥ 1`
such that `‖L_{n, ≤ D}‖_{H_0} → +∞`. -/
theorem theorem_gap_sparse_converse {kR kL : ℕ → ℕ} {p q : ℕ → unitInterval} {α : ℝ}
    (hkPos : ∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n)
    (hSmall : (fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n ↦ (n : ℝ)))
    (hα : α ∈ Set.Ioc (0 : ℝ) 2)
    (hp : (fun n ↦ (p n : ℝ)) =Θ[Filter.atTop] (fun n ↦ (n : ℝ) ^ (-α)))
    (hq : (fun n ↦ (q n : ℝ)) =Θ[Filter.atTop] (fun n ↦ (n : ℝ) ^ (-α)))
    (hDom : IsPolyLess
      (fun n ↦ min ((n : ℝ) ^ 2 / ((kR n : ℝ) ^ 2 * (kL n : ℝ) ^ 2))
        ((n : ℝ) / max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2)))
      (fun n ↦ bernoulliChiSq (p n : ℝ) (q n : ℝ))) :
    ∃ D : ℕ, 1 ≤ D ∧ Filter.Tendsto (fun n ↦ probNorm (binomialRandomMeasure (Fin n) (q n))
      (lowDegreeLikelihoodRatio (q n)
        (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D))
      Filter.atTop Filter.atTop :=
  theorem_gap_logDensity_converse hkPos hSmall hα.1 le_rfl (by linarith [hα.1]) hp hq hDom

/-! ### 4. Concrete Joint Non-Vacuity Witness -/

/-- Concrete non-vacuity witness for the dense-regime converse: on planted stars of size
`kR n = ⌊n^(3/4)⌋₊` and `kL n = 1` with constant densities `p = 3/4` and `q = 1/4`, all hypotheses
of `theorem_gap_dense_converse_of_bounds` hold simultaneously and `‖L_{n, ≤ D}‖_{H_0} → +∞`. -/
theorem exists_dense_converse_witness :
    ∃ (kR kL : ℕ → ℕ) (p q : ℕ → unitInterval) (D : ℕ),
      (∀ᶠ n in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n) ∧
      ((fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n ↦ (n : ℝ))) ∧
      IsPolyLess (fun n ↦ (n : ℝ)) (fun n ↦ max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2)) ∧
      1 ≤ D ∧ Filter.Tendsto (fun n ↦ probNorm (binomialRandomMeasure (Fin n) (q n))
        (lowDegreeLikelihoodRatio (q n)
          (plantedBipartiteMeasure (Fin n) (kR n) (kL n) (p n) (q n)) D))
        Filter.atTop Filter.atTop := by
  let kR : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) ^ (3 / 4 : ℝ)⌋₊
  let kL : ℕ → ℕ := fun _ ↦ 1
  let p : ℕ → unitInterval := fun _ ↦ ⟨3 / 4, by norm_num, by norm_num⟩
  let q : ℕ → unitInterval := fun _ ↦ ⟨1 / 4, by norm_num, by norm_num⟩
  have hkPos : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ kR n ∧ 1 ≤ kL n := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact ⟨Nat.le_floor (by simpa using Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)),
      le_rfl⟩
  have hSmall : (fun n ↦ (kR n + kL n : ℝ)) =o[Filter.atTop] (fun n ↦ (n : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]; intro c hc
    have hT : Filter.Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (-(1 / 4 : ℝ))) Filter.atTop (nhds 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).const_mul 2
    filter_upwards [Filter.eventually_ge_atTop 1, hT.eventually (ge_mem_nhds hc)] with n hn1 hle
    have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hkLe : (kR n : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := Nat.floor_le (Real.rpow_nonneg hnPos.le _)
    have h1Le : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
    have hMul : (n : ℝ) ^ (3 / 4 : ℝ) = (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) := by
      rw [← Real.rpow_add_one hnPos.ne']; norm_num
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs, abs_of_pos hnPos]
    dsimp only [kL]; push_cast
    exact (show (kR n : ℝ) + 1 ≤ (2 * (n : ℝ) ^ (-(1 / 4 : ℝ))) * (n : ℝ) by
      linarith [show 2 * (n : ℝ) ^ (3 / 4 : ℝ) = (2 * (n : ℝ) ^ (-(1 / 4 : ℝ))) * (n : ℝ) by
        rw [hMul]; ring]).trans (mul_le_mul_of_nonneg_right hle hnPos.le)
  have hDom : IsPolyLess (fun n ↦ (n : ℝ)) (fun n ↦ max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2)) := by
    refine isPolyLess_iff.mpr ⟨1 / 2, by norm_num, Asymptotics.isBigO_iff.mpr ⟨4, ?_⟩⟩
    have hBig : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) :=
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
    filter_upwards [Filter.eventually_ge_atTop 1, hBig] with n hn1 hge2
    have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hHalfLe : (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) ≤ (kR n : ℝ) := by
      linarith [Nat.sub_one_lt_floor ((n : ℝ) ^ (3 / 4 : ℝ))]
    have hSqGe : (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) ≤
        max ((kR n : ℝ) ^ 2) ((kL n : ℝ) ^ 2) := by
      refine le_trans ?_ ((pow_le_pow_left₀ (by positivity) hHalfLe 2).trans (le_max_left _ _))
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hnPos.le]
      norm_num
    have hPowSplit : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hnPos]; norm_num
    have hRpowNN : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hnPos.le _
    rw [Real.norm_eq_abs, abs_of_pos hnPos, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hId : (n : ℝ) =
        4 * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ((1 / 4 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ))) := by
      rw [← mul_assoc _ (1 / 4 : ℝ), mul_comm ((n : ℝ) ^ (-(1 / 2 : ℝ))) (1 / 4 : ℝ),
        mul_assoc (1 / 4 : ℝ), hPowSplit]; ring
    exact hId.trans_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSqGe hRpowNN)
      (by norm_num))
  rcases theorem_gap_dense_converse_of_bounds (p := p) (q := q) (q₀ := 1 / 4) (c := 1 / 2)
    (δ₀ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) hkPos hSmall
    (Filter.Eventually.of_forall fun _ ↦ ⟨le_rfl, by change (1 / 4 : ℝ) ≤ 1 / 2; norm_num,
      by change (1 / 2 : ℝ) ≤ 3 / 4 - 1 / 4; norm_num⟩) hDom with ⟨D, hD1, hTend⟩
  exact ⟨kR, kL, p, q, D, hkPos, hSmall, hDom, hD1, hTend⟩

end Papers.arxiv_2302_03658
