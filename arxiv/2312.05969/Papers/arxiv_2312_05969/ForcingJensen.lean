module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola Spasić, "A note on forcing triples
   with no forcing pairs", arXiv:2312.05969 (v1), https://arxiv.org/abs/2312.05969. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_05969/README.md.
-/

public import Papers.arxiv_2312_05969.Parameters
public import Papers.arxiv_2312_05969.Quasirandom

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proposition 4.1, Jensen Stability, and the First Forcing Triple

This module formalizes Proposition 4.1, Lemma 4.3 / Appendix A, and Lemma 4.2 of Nikola Spasić,
"A note on forcing triples with no forcing pairs" (`arXiv:2312.05969v1`), under standard Lean
axioms, together with shared Cauchy–Schwarz and asymptotic helpers used by the second and third
forcing triples.

## Main declarations

- **Proposition 4.1 (edge lower bound implies $C_4$ lower bound)**:
  `homDensityFin_top_two_sq_le_pathTwo`, `homDensityFin_pathTwo_sq_le_cycleGraph_four`,
  `homDensityFin_top_two_pow_four_le_cycleGraph_four`, `prop_edge_ge_imp_cycleFour_ge`,
  `prop_edge_homCount_ge_imp_cycleFour_homCount_ge`.
- **Lemma 4.3 / Appendix A (approximate equality in Jensen's inequality)**:
  `lemma_jensen_explicit`, `lemma_jensen`.
- **Lemma 4.2 ($\mathcal{H}_1(T) = \{T', \mathrm{db}_{0,1}(T'), C_{2N}\}$ is forcing)**:
  `isForcingSet_tripleFirst_of_iso`, `isForcingSet_tripleFirst`, `isForcingIsoSet_tripleFirst`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.05969v1`):
- Section 4: Proposition 4.1 (`prop_edge_ge_imp_cycleFour_ge`,
  `prop_edge_homCount_ge_imp_cycleFour_homCount_ge`) and Lemma 4.2 (`isForcingSet_tripleFirst`).
- Appendix A: Lemma 4.3 (`lemma_jensen`).

## Formalization Notes

None in the sections formalized by this module.
-/

public section
noncomputable section

open Asymptotics Filter
open scoped Finset Topology

namespace Papers.arxiv_2312_05969

/-! ### 1. Shared Finite Cauchy–Schwarz and Asymptotic Helpers -/

lemma homDensityFin_eq_zero_of_card_zero {V W : Type*} [Fintype V] [Fintype W]
    (hV : 0 < Fintype.card V) (F : SimpleGraph V) (G : SimpleGraph W)
    (hW : Fintype.card W = 0) :
    TauCeti.DenseGraphLimits.homDensityFin F G = 0 := by
  rw [TauCeti.DenseGraphLimits.homDensityFin_def, hW, Nat.cast_zero, zero_pow hV.ne', div_zero]

lemma homDensityFin_sq_le_of_card_hom {V₁ V₂ W : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype W] (hV₁ : 0 < Fintype.card V₁) (hV₂ : 0 < Fintype.card V₂)
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (G : SimpleGraph W) {k : ℕ}
    (hk : 2 * Fintype.card V₁ = k + Fintype.card V₂)
    (hcard : (Nat.card (H₁ →g G) : ℝ) ^ 2 ≤
      (Fintype.card W : ℝ) ^ k * (Nat.card (H₂ →g G) : ℝ)) :
    TauCeti.DenseGraphLimits.homDensityFin H₁ G ^ 2 ≤
      TauCeti.DenseGraphLimits.homDensityFin H₂ G := by
  rcases Nat.eq_zero_or_pos (Fintype.card W) with hW | hW
  · rw [homDensityFin_eq_zero_of_card_zero hV₁ H₁ G hW,
      homDensityFin_eq_zero_of_card_zero hV₂ H₂ G hW, zero_pow (by decide : 2 ≠ 0)]
  · have hn : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr hW
    rw [TauCeti.DenseGraphLimits.homDensityFin_def,
      TauCeti.DenseGraphLimits.homDensityFin_def, div_pow, ← pow_mul, mul_comm (Fintype.card V₁) 2,
      hk, pow_add]
    calc
      (Nat.card (H₁ →g G) : ℝ) ^ 2 /
          ((Fintype.card W : ℝ) ^ k * (Fintype.card W : ℝ) ^ Fintype.card V₂)
          ≤ ((Fintype.card W : ℝ) ^ k * (Nat.card (H₂ →g G) : ℝ)) /
            ((Fintype.card W : ℝ) ^ k * (Fintype.card W : ℝ) ^ Fintype.card V₂) :=
          div_le_div_of_nonneg_right hcard (by positivity)
      _ = (Nat.card (H₂ →g G) : ℝ) / (Fintype.card W : ℝ) ^ Fintype.card V₂ := by
          field_simp [hn.ne']

lemma card_doubleOver_zero_vert {U : Type*} [Fintype U]
    {F : PartLabeledGraph U} {u₀ : U} (hu₀ : F.label 0 = some u₀) :
    Fintype.card (DoubleOverVert ({0} : Finset ℕ) F) = 2 * Fintype.card U - 1 := by
  classical
  have h1 : Fintype.card {u : U // IsKept ({0} : Finset ℕ) F u} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨u₀, (isKept_zero_iff hu₀ u₀).mpr rfl⟩,
      fun ⟨u, hu⟩ ↦ Subtype.ext ((isKept_zero_iff hu₀ u).mp hu)⟩
  have hc := card_doubleOverVert ({0} : Finset ℕ) F
  rw [h1] at hc
  omega

lemma eventually_le_sqrt_add {f g : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (_hf0 : ∀ n : ℕ, 0 ≤ f n) (hsq : ∀ n : ℕ, f n ^ 2 ≤ g n)
    (hg : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, g n ≤ a ^ 2 + ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, f n ≤ a + ε := by
  intro ε hε
  let δ : ℝ := (a + ε) ^ 2 - a ^ 2
  have hδ : 0 < δ := by dsimp only [δ]; nlinarith
  filter_upwards [hg δ hδ] with n hn
  have hsq_le : f n ^ 2 ≤ (a + ε) ^ 2 := (hsq n).trans (hn.trans_eq (by dsimp only [δ]; ring))
  nlinarith

lemma eventually_div_le_of_le_and_tendsto {f g : ℕ → ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) (hf : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, f n ≤ a + ε)
    (hg : Filter.Tendsto g Filter.atTop (nhds b)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, f n / g n ≤ a / b + ε := by
  intro ε hε
  have hcont : ContinuousAt (fun x : ℝ ↦ (a + x) / (b - x)) 0 := by
    refine ContinuousAt.div (continuousAt_const.add continuousAt_id)
      (continuousAt_const.sub continuousAt_id) ?_
    simpa using hb.ne'
  obtain ⟨r, hr, hr_lt⟩ := Metric.continuousAt_iff.mp hcont ε hε
  let δ : ℝ := min (r / 2) (b / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (by linarith)
  have hδ_lt_b : δ < b := (min_le_right _ _).trans_lt (by linarith)
  have hbound : (a + δ) / (b - δ) < a / b + ε := by
    have hd := hr_lt (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact hδ_lt_r)
    rw [Real.dist_eq, add_zero, sub_zero, abs_lt] at hd
    linarith
  filter_upwards [hf δ hδ_pos, hg.eventually (lt_mem_nhds (by linarith : b - δ < b))] with n hfn hgn
  have hbδ_pos : 0 < b - δ := sub_pos.mpr hδ_lt_b
  have hdiv1 : f n / g n ≤ (a + δ) / g n := div_le_div_of_nonneg_right hfn (hbδ_pos.trans hgn).le
  have hdiv2 : (a + δ) / g n ≤ (a + δ) / (b - δ) :=
    div_le_div_of_nonneg_left (by positivity) hbδ_pos hgn.le
  exact (hdiv1.trans hdiv2).trans hbound.le

lemma tendsto_cycleFour_of_tendsto_top_two_and_le {G : GraphSeq} {p : ℝ}
    (he : Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin (⊤ : SimpleGraph (Fin 2)) (G n))
      Filter.atTop (nhds p))
    (hc4_le : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      TauCeti.DenseGraphLimits.homDensityFin (SimpleGraph.cycleGraph 4) (G n) ≤ p ^ 4 + ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin (SimpleGraph.cycleGraph 4) (G n))
      Filter.atTop (nhds (p ^ 4)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpow := (he.pow 4).eventually (lt_mem_nhds (by linarith : p ^ 4 - ε < p ^ 4))
  filter_upwards [hpow, hc4_le (ε / 2) (by linarith)] with n hlow hhigh
  have hspec : TauCeti.DenseGraphLimits.homDensityFin (⊤ : SimpleGraph (Fin 2)) (G n) ^ 4 ≤
      TauCeti.DenseGraphLimits.homDensityFin (SimpleGraph.cycleGraph 4) (G n) :=
    homDensityFin_top_two_pow_le_cycleGraph_two_mul (G n) (a := 2) le_rfl
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

lemma card_filter_cycleFour_mem_le_degree_sum {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (S : Finset W) {i j k l : Fin 4}
    (hadj : (SimpleGraph.cycleGraph 4).Adj i j)
    (hcov : ∀ t : Fin 4, t = i ∨ t = j ∨ t = k ∨ t = l) :
    (Finset.univ.filter fun ψ : SimpleGraph.cycleGraph 4 →g G ↦ ψ i ∈ S).card ≤
      (∑ x ∈ S, G.degree x) * Fintype.card W ^ 2 := by
  let f : {ψ : SimpleGraph.cycleGraph 4 →g G // ψ i ∈ S} →
      (Σ x : S, ↥(G.neighborFinset x.1)) × W × W := fun ψ ↦
    (⟨⟨ψ.1 i, ψ.2⟩, ⟨ψ.1 j, (G.mem_neighborFinset _ _).mpr (ψ.1.map_rel hadj)⟩⟩,
      ψ.1 k, ψ.1 l)
  have hinj : Function.Injective f := by
    intro ψ₁ ψ₂ h
    apply Subtype.ext; ext t
    have h1 := congrArg (fun p ↦ (p.1.1.1 : W)) h
    have h2 := congrArg (fun p ↦ (p.1.2.1 : W)) h
    have h3 := congrArg (fun p ↦ p.2.1) h
    have h4 := congrArg (fun p ↦ p.2.2) h
    rcases hcov t with rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  have hle := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_subtype] at hle
  have hcard_rhs :
      Fintype.card ((Σ x : S, ↥(G.neighborFinset x.1)) × W × W) =
        (∑ x ∈ S, G.degree x) * Fintype.card W ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_sigma, sq]
    congr 1
    simp_rw [Fintype.card_coe, G.card_neighborFinset_eq_degree]
    exact Finset.sum_coe_sort S (fun x ↦ G.degree x)
  exact hle.trans_eq hcard_rhs

lemma card_filter_cycleFour_mem_le_card_mul_cube {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (S : Finset W) {i j k l : Fin 4}
    (hadj : (SimpleGraph.cycleGraph 4).Adj i j)
    (hcov : ∀ t : Fin 4, t = i ∨ t = j ∨ t = k ∨ t = l) :
    (Finset.univ.filter fun ψ : SimpleGraph.cycleGraph 4 →g G ↦ ψ i ∈ S).card ≤
      S.card * Fintype.card W ^ 3 := by
  classical
  have h1 := card_filter_cycleFour_mem_le_degree_sum G S hadj hcov
  have hdeg : ∑ x ∈ S, G.degree x ≤ S.card * Fintype.card W := by
    calc ∑ x ∈ S, G.degree x ≤ ∑ _ ∈ S, Fintype.card W :=
          Finset.sum_le_sum fun x _ ↦ (G.degree_lt_card_verts x).le
      _ = S.card * Fintype.card W := by rw [Finset.sum_const, smul_eq_mul]
  calc (Finset.univ.filter fun ψ : SimpleGraph.cycleGraph 4 →g G ↦ ψ i ∈ S).card
      ≤ (∑ x ∈ S, G.degree x) * Fintype.card W ^ 2 := h1
    _ ≤ (S.card * Fintype.card W) * Fintype.card W ^ 2 :=
        Nat.mul_le_mul_right _ hdeg
    _ = S.card * Fintype.card W ^ 3 := by ring

lemma card_disconnectedPair_hom_univ_real {W : Type*} [Fintype W] (G : SimpleGraph W)
    [Fintype (disconnectedPair.graph →g G)] :
    ((Finset.univ : Finset (disconnectedPair.graph →g G)).card : ℝ) =
      (Fintype.card W : ℝ) ^ 2 := by
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, card_disconnectedPair_hom]
  push_cast; rfl

lemma card_cycleFour_hom_eq_add_sdiff {W : Type*} (G : SimpleGraph W)
    [Fintype (SimpleGraph.cycleGraph 4 →g G)]
    [DecidableEq (SimpleGraph.cycleGraph 4 →g G)]
    (Good : Finset (SimpleGraph.cycleGraph 4 →g G)) :
    (Nat.card (SimpleGraph.cycleGraph 4 →g G) : ℝ) =
      (Good.card : ℝ) + ((Finset.univ \ Good).card : ℝ) := by
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  have hpart := Finset.card_sdiff_add_card_inter
    (Finset.univ : Finset (SimpleGraph.cycleGraph 4 →g G)) Good
  rw [Finset.univ_inter] at hpart
  exact_mod_cast hpart.symm.trans (add_comm _ _)

lemma mk_finGraphIso_skeletal {m : ℕ} (F : SimpleGraph (Fin m)) :
    SimpleGraph.FinGraphIso.mk ⟨m, F⟩ = SimpleGraph.toFinGraphIso F := by
  rw [SimpleGraph.toFinGraphIso_def, SimpleGraph.mk_eq_mk_finGraphIso_iff]
  exact ⟨(SimpleGraph.Iso.comap (Finite.equivFin (Fin m)).symm F).symm⟩

lemma cycleFour_cov_0123 (t : Fin 4) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by
  fin_cases t <;> simp
lemma cycleFour_cov_2103 (t : Fin 4) : t = 2 ∨ t = 1 ∨ t = 0 ∨ t = 3 := by
  fin_cases t <;> simp

/-! ### 2. Proposition 4.1 (`prop:edge-c4`) and Density Inequalities -/

section Proposition41

/-- Cauchy–Schwarz inequality for edges and $2$-paths: $t(K_2, G)^2 \le t(P_2, G)$. -/
theorem homDensityFin_top_two_sq_le_pathTwo {W : Type*} [Fintype W] (G : SimpleGraph W) :
    TauCeti.DenseGraphLimits.homDensityFin (⊤ : SimpleGraph (Fin 2)) G ^ 2 ≤
      TauCeti.DenseGraphLimits.homDensityFin pathTwo.graph G := by
  classical
  refine homDensityFin_sq_le_of_card_hom (k := 1) (by decide) (by decide) _ _ G
    (by simp [Fintype.card_sum]) ?_
  rw [card_top_fin_two_hom_eq_sum_degree, card_pathTwo_hom]
  simpa only [Nat.cast_sum, Nat.cast_pow, Finset.card_univ, nsmul_eq_mul, pow_one] using
    sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset W)) (f := fun x : W ↦ (G.degree x : ℝ))

/-- Cauchy–Schwarz inequality for $2$-paths and $4$-cycles: $t(P_2, G)^2 \le t(C_4, G)$. -/
theorem homDensityFin_pathTwo_sq_le_cycleGraph_four {W : Type*} [Fintype W] (G : SimpleGraph W) :
    TauCeti.DenseGraphLimits.homDensityFin pathTwo.graph G ^ 2 ≤
      TauCeti.DenseGraphLimits.homDensityFin (SimpleGraph.cycleGraph 4) G := by
  classical
  refine homDensityFin_sq_le_of_card_hom (k := 2) (by decide) (by decide) _ _ G
    (by simp [Fintype.card_sum]) ?_
  have hp2 : Nat.card (pathTwo.graph →g G) =
      ∑ ψ : disconnectedPair.graph →g G, condHomCount pathTwo disconnectedPair G ψ :=
    card_hom_eq_sum_condHomCount labelSubgraph_disconnectedPair_pathTwo G
  have hc4 : Nat.card (SimpleGraph.cycleGraph 4 →g G) =
      ∑ ψ : disconnectedPair.graph →g G, condHomCount pathTwo disconnectedPair G ψ ^ 2 := by
    rw [Iso.card_hom_left_eq fourCycleIsoCycleFour.symm G, fourCycle_def]
    exact card_doubleOver_hom_eq_sum_condHomCount_sq labelSubgraph_disconnectedPair_pathTwo
      mem_one_two_iff_disconnectedPair_label_isSome G
  have hcs := sq_sum_le_card_mul_sum_sq
    (s := (Finset.univ : Finset (disconnectedPair.graph →g G)))
    (f := fun ψ : disconnectedPair.graph →g G ↦
      (condHomCount pathTwo disconnectedPair G ψ : ℝ))
  have hcard_dp := card_disconnectedPair_hom_univ_real G
  rw [hp2, hc4]
  simpa only [Nat.cast_sum, Nat.cast_pow, hcard_dp] using hcs

/-- Combinatorial $4$-cycle lower bound: $t(K_2, G)^4 \le t(C_4, G)$ for every finite graph `G`. -/
theorem homDensityFin_top_two_pow_four_le_cycleGraph_four {W : Type*} [Fintype W]
    (G : SimpleGraph W) :
    TauCeti.DenseGraphLimits.homDensityFin (⊤ : SimpleGraph (Fin 2)) G ^ 4 ≤
      TauCeti.DenseGraphLimits.homDensityFin (SimpleGraph.cycleGraph 4) G := by
  have h1 : TauCeti.DenseGraphLimits.homDensityFin (⊤ : SimpleGraph (Fin 2)) G ^ 4 =
      (TauCeti.DenseGraphLimits.homDensityFin (⊤ : SimpleGraph (Fin 2)) G ^ 2) ^ 2 := by ring
  have h2 := pow_le_pow_left₀ (sq_nonneg _) (homDensityFin_top_two_sq_le_pathTwo G) 2
  exact h1.trans_le (h2.trans (homDensityFin_pathTwo_sq_le_cycleGraph_four G))

/-- Density form of Proposition 4.1: for $p \in (0, 1)$, if $t(K_2, G_n) \ge p - o(1)$ then
$t(C_4, G_n) \ge p^4 - o(1)$. -/
theorem prop_edge_ge_imp_cycleFour_ge {G : GraphSeq} {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      p - ε ≤ TauCeti.DenseGraphLimits.homDensityFin (⊤ : SimpleGraph (Fin 2)) (G n)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      p ^ 4 - ε ≤ TauCeti.DenseGraphLimits.homDensityFin (SimpleGraph.cycleGraph 4) (G n) := by
  intro ε hε
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ 4) p := (continuous_pow 4).continuousAt
  obtain ⟨r, hr, hr_lt⟩ := Metric.continuousAt_iff.mp hcont ε hε
  let δ : ℝ := min (r / 2) p
  have hδ_pos : 0 < δ := lt_min (by linarith) hp.1
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (by linarith)
  have hδ_le_p : δ ≤ p := min_le_right _ _
  have hpow_ge : p ^ 4 - ε ≤ (p - δ) ^ 4 := by
    have hd := hr_lt (by
      rw [Real.dist_eq, show (p - δ) - p = -δ by ring, abs_neg, abs_of_pos hδ_pos]
      exact hδ_lt_r)
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  filter_upwards [h δ hδ_pos] with n hn
  have hmono : (p - δ) ^ 4 ≤
      TauCeti.DenseGraphLimits.homDensityFin (⊤ : SimpleGraph (Fin 2)) (G n) ^ 4 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hδ_le_p) hn 4
  exact hpow_ge.trans (hmono.trans (homDensityFin_top_two_pow_four_le_cycleGraph_four (G n)))

/-- Homomorphism-count form of Proposition 4.1 (`main.tex:308-310`): for $p \in (0, 1)$, if
$\#e \ge p n^2 + o(n^2)$ then $\#C_4 \ge p^4 n^4 + o(n^4)$. -/
theorem prop_edge_homCount_ge_imp_cycleFour_homCount_ge {G : GraphSeq} {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (h : ∃ err : ℕ → ℝ, err =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        p * (n : ℝ) ^ 2 + err n ≤ (Nat.card ((⊤ : SimpleGraph (Fin 2)) →g G n) : ℝ)) :
    ∃ err' : ℕ → ℝ, err' =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 4) ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        p ^ 4 * (n : ℝ) ^ 4 + err' n ≤ (Nat.card (SimpleGraph.cycleGraph 4 →g G n) : ℝ) := by
  obtain ⟨err, herr_o, herr_le⟩ := h
  have hlow_edge : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      p - ε ≤ TauCeti.DenseGraphLimits.homDensityFin (⊤ : SimpleGraph (Fin 2)) (G n) := by
    intro ε hε
    filter_upwards [herr_le, herr_o.bound hε, eventually_gt_atTop 0] with n hcard hb hn
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hn_pos, abs_le] at hb
    rw [TauCeti.DenseGraphLimits.homDensityFin_def, Fintype.card_fin, Fintype.card_fin,
      le_div_iff₀ hn_pos]
    linarith
  have hlow_c4 := prop_edge_ge_imp_cycleFour_ge hp hlow_edge
  let err' : ℕ → ℝ := fun n ↦
    min 0 ((Nat.card (SimpleGraph.cycleGraph 4 →g G n) : ℝ) - p ^ 4 * (n : ℝ) ^ 4)
  have herr'_le : ∀ n : ℕ,
      p ^ 4 * (n : ℝ) ^ 4 + err' n ≤ (Nat.card (SimpleGraph.cycleGraph 4 →g G n) : ℝ) := by
    intro n
    have hm := min_le_right 0
      ((Nat.card (SimpleGraph.cycleGraph 4 →g G n) : ℝ) - p ^ 4 * (n : ℝ) ^ 4)
    dsimp only [err']
    linarith
  refine ⟨err', Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_, Eventually.of_forall herr'_le⟩
  filter_upwards [hlow_c4 ε hε, eventually_gt_atTop 0] with n hcn hn
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
  rw [TauCeti.DenseGraphLimits.homDensityFin_def, Fintype.card_fin, Fintype.card_fin,
    le_div_iff₀ hn_pos] at hcn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hn_pos, abs_le]
  have hmin_le : err' n ≤ 0 := min_le_left _ _
  have hmin_ge : -ε * (n : ℝ) ^ 4 ≤ err' n :=
    le_min (by nlinarith [hε.le, hn_pos.le]) (by linarith)
  exact ⟨by linarith, by linarith⟩

end Proposition41

/-! ### 3. Appendix A / Lemma 4.3 (`lemma:jensen`) -/

section JensenStability

private lemma lemma_jensen_two {ι : Type*} [Fintype ι] {δ : ℝ} (hδ : 0 < δ)
    (a p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) {A : ℝ} (hA : 0 < A)
    (h1 : A * (1 - δ ^ 3 / 3) ≤ ∑ i, p i * a i)
    (h2 : ∑ i, p i * a i ^ 2 ≤ A ^ 2 * (1 + δ ^ 3 / 3)) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ δ * A ≤ |a i - A|), p i ≤ δ := by
  let ε : ℝ := δ ^ 3 / 3
  let I : Finset ι := Finset.univ.filter (fun i ↦ δ * A ≤ |a i - A|)
  have hexpand : ∑ i, p i * (a i - A) ^ 2 =
      (∑ i, p i * a i ^ 2) - 2 * A * (∑ i, p i * a i) + A ^ 2 * (∑ i, p i) := by
    have hterm : ∀ i : ι, p i * (a i - A) ^ 2 =
        p i * a i ^ 2 - 2 * A * (p i * a i) + A ^ 2 * p i := fun i ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hupper : ∑ i, p i * (a i - A) ^ 2 ≤ δ ^ 3 * A ^ 2 := by
    have h1' : A * (1 - ε) ≤ ∑ i, p i * a i := h1
    have h2' : ∑ i, p i * a i ^ 2 ≤ A ^ 2 * (1 + ε) := h2
    have hmul : 2 * A * (A * (1 - ε)) ≤ 2 * A * ∑ i, p i * a i :=
      mul_le_mul_of_nonneg_left h1' (by positivity)
    have h3 : 3 * ε * A ^ 2 = δ ^ 3 * A ^ 2 := by dsimp only [ε]; ring
    rw [hexpand, hsum]
    nlinarith
  have hlower : δ ^ 2 * A ^ 2 * ∑ i ∈ I, p i ≤ ∑ i, p i * (a i - A) ^ 2 := by
    have hsub : ∑ i ∈ I, p i * (a i - A) ^ 2 ≤ ∑ i, p i * (a i - A) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
        fun i _ _ ↦ mul_nonneg (hp i) (sq_nonneg _)
    have hterm_ge : δ ^ 2 * A ^ 2 * ∑ i ∈ I, p i ≤ ∑ i ∈ I, p i * (a i - A) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hmem : δ * A ≤ |a i - A| := (Finset.mem_filter.mp hi).2
      have hsq : δ ^ 2 * A ^ 2 ≤ (a i - A) ^ 2 := by
        calc δ ^ 2 * A ^ 2 = (δ * A) ^ 2 := by ring
          _ ≤ |a i - A| ^ 2 := pow_le_pow_left₀ (by positivity) hmem 2
          _ = (a i - A) ^ 2 := sq_abs _
      calc δ ^ 2 * A ^ 2 * p i = p i * (δ ^ 2 * A ^ 2) := by ring
        _ ≤ p i * (a i - A) ^ 2 := mul_le_mul_of_nonneg_left hsq (hp i)
    exact hterm_ge.trans hsub
  have hpos : 0 < δ ^ 2 * A ^ 2 := by positivity
  have hmul : δ ^ 2 * A ^ 2 * ∑ i ∈ I, p i ≤ δ ^ 2 * A ^ 2 * δ :=
    hlower.trans (hupper.trans_eq (by ring))
  exact le_of_mul_le_mul_left hmul hpos

lemma lemma_jensen_explicit {ι : Type*} [Fintype ι] {δ : ℝ} (hδ : 0 < δ) {k : ℕ}
    (hk : 2 ≤ k) (a p : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    {A : ℝ} (hA : 0 < A) (h1 : A * (1 - δ ^ 3 / 3) ≤ ∑ i, p i * a i)
    (hk_bound : ∑ i, p i * a i ^ k ≤ A ^ k * (1 + δ ^ 3 / 3)) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ δ * A ≤ |a i - A|), p i ≤ δ := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact lemma_jensen_two hδ a p hp hsum hA h1 hk_bound
  · let ε : ℝ := δ ^ 3 / 3
    have hε : 0 < ε := by positivity
    let r : ℝ := (2 : ℝ) / (k : ℝ)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r ≤ 1 := by rw [div_le_one hk_pos]; exact_mod_cast hk
    have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ r) :=
      Real.concaveOn_rpow hr0 hr1
    have hjensen := hconc.le_map_sum (t := Finset.univ) (w := p) (p := fun i ↦ a i ^ k)
      (fun i _ ↦ hp i) hsum (fun i _ ↦ Set.mem_Ici.mpr (pow_nonneg (ha i) k))
    have hterm_eq : ∀ i : ι, p i * (a i ^ k) ^ r = p i * a i ^ 2 := fun i ↦ by
      congr 1
      rw [← Real.rpow_natCast (a i) k, ← Real.rpow_mul (ha i)]
      have hmul : (k : ℝ) * r = (2 : ℕ) := by
        dsimp only [r]; field_simp [hk_pos.ne']; norm_num
      rw [hmul, Real.rpow_natCast]
    simp_rw [smul_eq_mul, hterm_eq] at hjensen
    have hsum_pow_le : (∑ i, p i * a i ^ k) ^ r ≤ (A ^ k * (1 + ε)) ^ r :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (pow_nonneg (ha i) k))
        hk_bound hr0
    have hA_rpow : (A ^ k * (1 + ε)) ^ r = A ^ 2 * (1 + ε) ^ r := by
      rw [Real.mul_rpow (pow_nonneg hA.le k) (by positivity)]
      congr 1
      rw [← Real.rpow_natCast A k, ← Real.rpow_mul hA.le]
      have hmul : (k : ℝ) * r = (2 : ℕ) := by
        dsimp only [r]; field_simp [hk_pos.ne']; norm_num
      rw [hmul, Real.rpow_natCast]
    have heps_rpow : (1 + ε) ^ r ≤ 1 + ε := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + ε) hr1
    have h2 : ∑ i, p i * a i ^ 2 ≤ A ^ 2 * (1 + δ ^ 3 / 3) :=
      hjensen.trans
        (hsum_pow_le.trans (hA_rpow ▸ mul_le_mul_of_nonneg_left heps_rpow (sq_nonneg A)))
    exact lemma_jensen_two hδ a p hp hsum hA h1 h2

/-- **Lemma 4.3 / Appendix A** (`lemma:jensen`): approximate equality in Jensen's inequality
forces points far from the mean to have small total probability weight. -/
theorem lemma_jensen.{u} {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 2 ≤ k) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {ι : Type u} [Fintype ι] (a p : ι → ℝ),
        (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ p i) → (∑ i, p i = 1) →
        ∀ {A : ℝ}, 0 < A →
          A * (1 - ε) ≤ ∑ i, p i * a i →
          ∑ i, p i * a i ^ k ≤ A ^ k * (1 + ε) →
          ∑ i ∈ Finset.univ.filter (fun i ↦ δ * A ≤ |a i - A|), p i ≤ δ :=
  ⟨δ ^ 3 / 3, by positivity, fun {ι} [Fintype ι] a p ha hp hsum {_} hA h1 hk_bound ↦
    lemma_jensen_explicit hδ hk a p ha hp hsum hA h1 hk_bound⟩

end JensenStability

/-! ### 4. Lemma 4.2: First Forcing Triple $\mathcal{H}_1(T)$ -/

section TripleFirst

private lemma card_graphTPrime_hom_sq_le {V W : Type*} [Finite V] [Finite W]
    (T : SimpleGraph V) (v₀ : V) (G : SimpleGraph W) :
    (Nat.card (graphTPrime T v₀ →g G) : ℝ) ^ 2 ≤
      (Nat.card ((⊤ : SimpleGraph (Fin 2)) →g G) : ℝ) *
        (Nat.card (graphDb01TPrime T v₀ →g G) : ℝ) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset W)
    (fun x : W ↦ Real.sqrt (G.degree x : ℝ))
    (fun x : W ↦ Real.sqrt (G.degree x : ℝ) * (rootedHomCount T v₀ G x : ℝ))
  have hlhs :
      (∑ x : W, Real.sqrt (G.degree x : ℝ) *
          (Real.sqrt (G.degree x : ℝ) * (rootedHomCount T v₀ G x : ℝ))) =
        (Nat.card (graphTPrime T v₀ →g G) : ℝ) := by
    rw [card_graphTPrime_hom]
    push_cast
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hrhs1 :
      (∑ x : W, Real.sqrt (G.degree x : ℝ) ^ 2) =
        (Nat.card ((⊤ : SimpleGraph (Fin 2)) →g G) : ℝ) := by
    rw [card_top_fin_two_hom_eq_sum_degree]
    push_cast
    exact Finset.sum_congr rfl fun x _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)
  have hrhs2 :
      (∑ x : W, (Real.sqrt (G.degree x : ℝ) * (rootedHomCount T v₀ G x : ℝ)) ^ 2) =
        (Nat.card (graphDb01TPrime T v₀ →g G) : ℝ) := by
    rw [card_graphDb01TPrime_hom]
    push_cast
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [hlhs, hrhs1, hrhs2] at hcs
  exact hcs

private lemma homDensityFin_graphTPrime_sq_le {V W : Type*} [Fintype V]
    [Fintype W] (T : SimpleGraph V) (v₀ : V) (G : SimpleGraph W) :
    TauCeti.DenseGraphLimits.homDensityFin (graphTPrime T v₀) G ^ 2 ≤
      TauCeti.DenseGraphLimits.homDensityFin (⊤ : SimpleGraph (Fin 2)) G *
        TauCeti.DenseGraphLimits.homDensityFin (graphDb01TPrime T v₀) G := by
  classical
  have hN_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  have hv1 : Fintype.card (V ⊕ Fin 1) = Fintype.card V + 1 := by simp
  have hv2 :
      Fintype.card (DoubleOverVert ({0, 1} : Finset ℕ) (attachOne (ofRooted T v₀))) =
        2 * Fintype.card V := by
    have hp := (params_graphDb01TPrime T v₀).1
    rwa [vertexCount_eq_card, vertexCount_eq_card] at hp
  rcases Nat.eq_zero_or_pos (Fintype.card W) with hW | hW
  · rw [homDensityFin_eq_zero_of_card_zero (by omega) _ _ hW,
      homDensityFin_eq_zero_of_card_zero (by decide) _ _ hW,
      homDensityFin_eq_zero_of_card_zero (by omega) _ _ hW]
    norm_num
  · have hn : (0 : ℝ) < Fintype.card W := Nat.cast_pos.mpr hW
    rw [TauCeti.DenseGraphLimits.homDensityFin_def, TauCeti.DenseGraphLimits.homDensityFin_def,
      TauCeti.DenseGraphLimits.homDensityFin_def, hv1, hv2, Fintype.card_fin, div_pow,
      div_mul_div_comm, ← pow_mul, ← pow_add]
    have hexp : Fintype.card V + 1 + (Fintype.card V + 1) = 2 + 2 * Fintype.card V := by omega
    rw [mul_two, hexp]
    exact div_le_div_of_nonneg_right (card_graphTPrime_hom_sq_le T v₀ G) (by positivity)

/-- Isomorphism-invariant form of **Lemma 4.2** (`lemma:triple_first`): any three skeletal
graphs isomorphic respectively to $T'$, $\mathrm{db}_{0,1}(T')$, and $C_{2N}$ (for $N \ge 2$)
form a forcing set. -/
theorem isForcingSet_tripleFirst_of_iso {V : Type*} [Fintype V] (hN : 2 ≤ Fintype.card V)
    (T : SimpleGraph V) (v₀ : V) {H₁ H₂ H₃ : SkeletalGraph}
    (e₁ : H₁.2 ≃g graphTPrime T v₀) (e₂ : H₂.2 ≃g graphDb01TPrime T v₀)
    (e₃ : H₃.2 ≃g SimpleGraph.cycleGraph (2 * Fintype.card V)) :
    IsForcingSet {H₁, H₂, H₃} := by
  classical
  rw [isForcingSet_iff_forall_tendsto_imp_isQuasirandomWith]
  intro G p hp ht
  let M : ℕ := edgeCount T
  let N : ℕ := Fintype.card V
  have hN' : 2 ≤ N := hN
  have he1_card : H₁.2.edgeSet.ncard = M + 1 := by
    rw [← edgeCount_def, Iso.edgeCount_eq e₁]; exact (params_graphTPrime T v₀).2.1
  have he2_card : H₂.2.edgeSet.ncard = 2 * M + 1 := by
    rw [← edgeCount_def, Iso.edgeCount_eq e₂]; exact (params_graphDb01TPrime T v₀).2.1
  have he3_card : H₃.2.edgeSet.ncard = 2 * N := by
    rw [← edgeCount_def, Iso.edgeCount_eq e₃]; exact (params_cycleGraph_even hN').2.1
  have ht1 : Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin (graphTPrime T v₀) (G n))
      Filter.atTop (nhds (p ^ (M + 1))) := by
    have h := ht H₁ (Set.mem_insert _ _)
    rw [he1_card] at h
    exact h.congr fun n ↦ Iso.homDensityFin_left_eq e₁ (G n)
  have ht2 : Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin (graphDb01TPrime T v₀) (G n))
      Filter.atTop (nhds (p ^ (2 * M + 1))) := by
    have h := ht H₂ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    rw [he2_card] at h
    exact h.congr fun n ↦ Iso.homDensityFin_left_eq e₂ (G n)
  have ht3 : Filter.Tendsto
      (fun n : ℕ ↦ TauCeti.DenseGraphLimits.homDensityFin (SimpleGraph.cycleGraph (2 * N)) (G n))
      Filter.atTop (nhds (p ^ (2 * N))) := by
    have h := ht H₃ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rw [he3_card] at h
    exact h.congr fun n ↦ Iso.homDensityFin_left_eq e₃ (G n)
  have hquot : Filter.Tendsto
      (fun n : ℕ ↦
        TauCeti.DenseGraphLimits.homDensityFin (graphTPrime T v₀) (G n) ^ 2 /
          TauCeti.DenseGraphLimits.homDensityFin (graphDb01TPrime T v₀) (G n))
      Filter.atTop (nhds p) := by
    have hlim := (ht1.pow 2).div ht2 (pow_pos hp.1 (2 * M + 1)).ne'
    have hval : (p ^ (M + 1)) ^ 2 / p ^ (2 * M + 1) = p := by
      have hp_ne : p ≠ 0 := hp.1.ne'
      rw [← pow_mul, show (M + 1) * 2 = (2 * M + 1) + 1 by omega, pow_succ,
        mul_div_cancel_left₀ _ (pow_ne_zero (2 * M + 1) hp_ne)]
    rwa [hval] at hlim
  have hedge_low : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      p - ε ≤ TauCeti.DenseGraphLimits.homDensityFin (⊤ : SimpleGraph (Fin 2)) (G n) := by
    intro ε hε
    have hgt := hquot.eventually (lt_mem_nhds (by linarith : p - ε < p))
    have hpos := ht2.eventually (lt_mem_nhds (pow_pos hp.1 (2 * M + 1) : 0 < p ^ (2 * M + 1)))
    filter_upwards [hgt, hpos] with n hqn hn_pos
    have hcs := homDensityFin_graphTPrime_sq_le T v₀ (G n)
    have hdiv := (div_le_iff₀ hn_pos).mpr hcs
    linarith
  have hcyc_high : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      TauCeti.DenseGraphLimits.homDensityFin (SimpleGraph.cycleGraph (2 * N)) (G n) ≤
        p ^ (2 * N) + ε := by
    intro ε hε
    exact (ht3.eventually (gt_mem_nhds (by linarith : p ^ (2 * N) < p ^ (2 * N) + ε))).mono
      fun _ h ↦ h.le
  have hedge_tendsto := tendsto_homDensityFin_top_two_of_le_and_cycleGraph_two_mul hN' hp
    hedge_low hcyc_high
  refine (isForcingSet_iff_forall_tendsto_imp_isQuasirandomWith _).mp
    (isForcingSet_edge_evenCycle hN') G p hp ?_
  intro H hH
  rcases hH with rfl | rfl
  · have hm : (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard = 1 := by
      rw [← edgeCount_def]; exact params_top_fin_two.2.1
    rwa [hm, pow_one]
  · have hm : (SimpleGraph.cycleGraph (2 * N)).edgeSet.ncard = 2 * N := by
      rw [← edgeCount_def]; exact (params_cycleGraph_even hN').2.1
    rwa [hm]

/-- **Lemma 4.2** (`lemma:triple_first`): for any finite graph `T` on at least $2$ vertices with
root `v₀`, the triple $\mathcal{H}_1(T) = \{T', \mathrm{db}_{0,1}(T'), C_{2N}\}$ is forcing. -/
theorem isForcingSet_tripleFirst {V : Type*} [Fintype V] (hN : 2 ≤ Fintype.card V)
    (T : SimpleGraph V) (v₀ : V) :
    IsForcingSet {toSkeletalGraph (graphTPrime T v₀),
      toSkeletalGraph (graphDb01TPrime T v₀),
      ⟨2 * Fintype.card V, SimpleGraph.cycleGraph (2 * Fintype.card V)⟩} :=
  isForcingSet_tripleFirst_of_iso hN T v₀ (toSkeletalGraphIso _) (toSkeletalGraphIso _)
    SimpleGraph.Iso.refl

/-- Isomorphism-quotient form of **Lemma 4.2**: $\mathcal{H}_1(T)$ is forcing in
`FinGraphIso` for any `[Finite V]` with `2 ≤ Nat.card V`. -/
theorem isForcingIsoSet_tripleFirst {V : Type*} [Finite V] (hN : 2 ≤ Nat.card V)
    (T : SimpleGraph V) (v₀ : V) :
    IsForcingIsoSet {SimpleGraph.toFinGraphIso (graphTPrime T v₀),
      SimpleGraph.toFinGraphIso (graphDb01TPrime T v₀),
      SimpleGraph.toFinGraphIso (SimpleGraph.cycleGraph (2 * Nat.card V))} := by
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hN ⊢
  have hfor := isForcingSet_tripleFirst hN T v₀
  rw [← isForcingIsoSet_image_mk_iff] at hfor
  simpa only [Set.image_insert_eq, Set.image_singleton, mk_toSkeletalGraph_eq_toFinGraphIso,
    mk_finGraphIso_skeletal] using hfor

end TripleFirst

end Papers.arxiv_2312_05969
