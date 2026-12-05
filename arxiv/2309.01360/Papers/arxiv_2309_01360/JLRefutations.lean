module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Qiu, "Random Projections of Sparse
   Adjacency Matrices", arXiv:2309.01360, https://arxiv.org/abs/2309.01360. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01360.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2309_01360.ScalingRefutations
import Papers.arxiv_2309_01360.SphericalMoments
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Refutations of the Frobenius inner-product, norm-preservation, and JL theorems

This module disproves every concentration inequality in Appendix B and Section 7.2 of Frank Qiu,
"Random Projections of Sparse Adjacency Matrices" (`arXiv:2309.01360`):

* **Theorem B.1 (`Thm:InnerProdPreserve`, `eq9:innerprodBound`, `main.tex:395-399`)**: disproved
  for every projection dimension `d ≥ 1` on vertex-disjoint simple, loopless, oriented, bipartite
  directed graphs `K_{s, s}^{(1)}, K_{s, s}^{(2)}` (`k = 0`, `q = 0`) using the open-cap method,
  and also deterministically (`LHS = 1`) at `d = 1` on `G = H = S_2` (a 2-edge star).
* **Theorem B.2 (`Thm:SelfNormPreserve`, `eq10:SelfNormBOund`, `main.tex:422-426`)**: disproved
  for every smallness threshold `ε₀ > 0` in two independent ways:
  1. Deterministically (`LHS = 1`) on the self-loop graph `A = I_k` (`k = 2d > d`), where
     `tr(π(I_k)) = k` forces `‖π(I_k)‖_F² ≥ k² / d = 2k` identically.
  2. On simple, loopless, oriented, bipartite outward stars `S_k` (`d < k`, `0 < ε < ε₀`) via a
     two-stage central limit theorem: for fixed `d`, `‖π(S_k)‖_F² / k → χ²_d / d` in distribution
     as `k → ∞`, and as `d → ∞`, `(χ²_d - d) / √(2d) → N(0, 1)`, so setting `ε = 3 / √d < ε₀`
     yields `P(|‖π(S_k)‖_F² - k| > k ε) > 2 exp(-9) = 2 exp(-d ε²)`. (At `d = 1, k = 2, ε = 9/10`,
     a concrete deterministic `LHS = 1` disproof on `S_2` is also proved.)
* **Theorem B.3 (`Thm:NormPreserve`, `eq11:sparseNormbound`, `main.tex:435-443`)**: disproved for
  every smallness threshold `ε₀ > 0` on simple, loopless, oriented graphs `(S_m, ∅)` under both
  the literal unsquared formula `|‖π(G) - π(H)‖ - m| > m ε` (via Markov's inequality on the exact
  mean `𝔼[‖π(S_m)‖_F²] = m`) and the corrected squared formula `|‖π(G) - π(H)‖² - m| > m ε` (and
  deterministically on `(I_m, ∅)`).
* **Theorem 7.1 (`Thm:JLGraph`, `eq13:JLInequality`, `main.tex:239-244`)**: disproved under the
  paper's Section 4 directed-graph definition for every `N ≥ 2`, every `d ≥ 1`, and every `ε > 0`
  by exhibiting `N` graphs (`A_0 = 0`, `A_1 = I_r` with `r = ⌊(1 + ε) d⌋ + 1`) whose JL event is
  empty (probability `0`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2309_01360

section CounterexampleGraphs

/-- Number of ordered edge pairs `(e₁, e₂) ∈ E₁ × E₂` whose endpoint sets share exactly one
vertex (`main.tex:396`, parameter `q` in Theorem B.1). -/
def sharedOneVertexCount {V : Type*} [DecidableEq V] (E₁ E₂ : Finset (V × V)) : ℕ :=
  ((E₁ ×ˢ E₂).filter fun p ↦ ({p.1.1, p.1.2} ∩ {p.2.1, p.2.2} : Finset V).card = 1).card

/-- The `k`-edge all-self-loops directed graph on `Fin k`, whose adjacency matrix is the `k × k`
identity matrix. -/
def selfLoopGraph (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.image fun i : Fin k ↦ (i, i)

/-- The `k`-edge outward star on `Fin (k + 1)` with center `0` and leaves `1, …, k`. -/
def starGraph (k : ℕ) : Finset (Fin (k + 1) × Fin (k + 1)) :=
  Finset.univ.image fun j : Fin k ↦ ((0 : Fin (k + 1)), j.succ)

/-- First complete bipartite block `K_{s, s}` on vertices `[0, 2s)` inside `Fin (4 * s)`. -/
def disjointLeftGraph (s : ℕ) : Finset (Fin (4 * s) × Fin (4 * s)) :=
  ((Finset.univ : Finset (Fin s)) ×ˢ (Finset.univ : Finset (Fin s))).image fun p ↦
    (⟨p.1.1, by omega⟩, ⟨s + p.2.1, by omega⟩)

/-- Second complete bipartite block `K_{s, s}` on vertices `[2s, 4s)` inside `Fin (4 * s)`,
vertex-disjoint from `disjointLeftGraph s`. -/
def disjointRightGraph (s : ℕ) : Finset (Fin (4 * s) × Fin (4 * s)) :=
  ((Finset.univ : Finset (Fin s)) ×ˢ (Finset.univ : Finset (Fin s))).image fun p ↦
    (⟨2 * s + p.1.1, by omega⟩, ⟨3 * s + p.2.1, by omega⟩)

/-- `selfLoopGraph k` has exactly `k` edges. -/
theorem selfLoopGraph_card (k : ℕ) : (selfLoopGraph k).card = k := by
  rw [selfLoopGraph, Finset.card_image_of_injective]
  · simp
  · intro i j h
    exact (Prod.mk.inj h).1

/-- The adjacency matrix of `selfLoopGraph k` is the identity matrix. -/
theorem adjacencyMatrix_selfLoopGraph (k : ℕ) :
    adjacencyMatrix (selfLoopGraph k) = (1 : Matrix (Fin k) (Fin k) ℝ) := by
  ext i j
  rw [adjacencyMatrix_apply, Matrix.one_apply]
  have hmem : (i, j) ∈ selfLoopGraph k ↔ i = j := by
    simp only [selfLoopGraph, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨a, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨i, rfl, rfl⟩
  rw [if_congr hmem rfl rfl]

/-- Deterministic Cauchy-Schwarz lower bound for the random projection of `selfLoopGraph k`:
for every `d ≥ 1` and every codebook `P`, `‖π(I_k)‖_F² ≥ k² / d`. -/
theorem frobenius_norm_sq_selfLoops_ge {d : ℕ} [NeZero d] (k : ℕ)
    (P : Fin k → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (k : ℝ) ^ 2 / (d : ℝ) ≤ ‖randomProjection P (adjacencyMatrix (selfLoopGraph k))‖ ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  set M : Matrix (Fin d) (Fin d) ℝ := randomProjection P (adjacencyMatrix (selfLoopGraph k))
  have htr : M.trace = (k : ℝ) := by
    rw [show M = randomProjection P (1 : Matrix (Fin k) (Fin k) ℝ) by
      simp [M, adjacencyMatrix_selfLoopGraph]]
    simpa using trace_randomProjection_one P
  have hinner_one : ⟪(1 : Matrix (Fin d) (Fin d) ℝ), M⟫_ℝ = (k : ℝ) := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    simpa using htr
  have hnorm_one : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ ^ 2 = (d : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
    simp
  have hcs : |(k : ℝ)| ≤ ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ * ‖M‖ := by
    simpa [hinner_one] using abs_real_inner_le_norm (1 : Matrix (Fin d) (Fin d) ℝ) M
  have hsq : (k : ℝ) ^ 2 ≤ (d : ℝ) * ‖M‖ ^ 2 := by
    have h1 : (k : ℝ) ^ 2 ≤ (‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ * ‖M‖) ^ 2 := by
      rw [← sq_abs (k : ℝ)]
      exact sq_le_sq' (by linarith [abs_nonneg (k : ℝ)]) hcs
    rw [mul_pow, hnorm_one] at h1
    exact h1
  exact (div_le_iff₀ hd_pos).mpr (by linarith)

/-- `starGraph k` has exactly `k` edges. -/
theorem starGraph_card (k : ℕ) : (starGraph k).card = k := by
  rw [starGraph, Finset.card_image_of_injective]
  · simp
  · intro i j h
    exact Fin.succ_injective _ (Prod.mk.inj h).2

/-- `starGraph k` is simple, loopless, and oriented (no self-loops and no opposite edge pairs). -/
theorem isOriented_starGraph (k : ℕ) : IsOriented (starGraph k) := by
  rw [isOriented_iff]
  intro u v huv hvu
  simp only [starGraph, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at huv hvu
  obtain ⟨j₁, _, hv⟩ := huv
  obtain ⟨_, hv0, _⟩ := hvu
  have h0 : (j₁.succ : Fin (k + 1)) = 0 := by rw [hv, ← hv0]
  exact Fin.succ_ne_zero j₁ h0

/-- Exact squared Frobenius norm of the random projection of `starGraph k`:
`‖π(S_k)‖_F² = ‖∑ j : Fin k, P (j.succ)‖²`. -/
theorem frobenius_norm_sq_starGraph_eq {d : ℕ} (k : ℕ)
    (P : Fin (k + 1) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ‖randomProjection P (adjacencyMatrix (starGraph k))‖ ^ 2 =
      ‖∑ j : Fin k, (P j.succ : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
  rw [frobenius_norm_sq_randomProjection_eq_sum]
  have hinj : Function.Injective (fun j : Fin k ↦ ((0 : Fin (k + 1)), j.succ)) := by
    intro i j h; exact Fin.succ_injective _ (Prod.mk.inj h).2
  rw [starGraph, Finset.sum_image (fun a _ b _ h ↦ hinj h)]
  have hinner :
      ∑ j₁ : Fin k, ∑ e₂ ∈ Finset.univ.image (fun j : Fin k ↦ ((0 : Fin (k + 1)), j.succ)),
        ⟪(P 0 : EuclideanSpace ℝ (Fin d)), (P e₂.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
          ⟪(P j₁.succ : EuclideanSpace ℝ (Fin d)), (P e₂.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ =
      ∑ j₁ : Fin k, ∑ j₂ : Fin k,
        ⟪(P j₁.succ : EuclideanSpace ℝ (Fin d)), (P j₂.succ : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    simp
  rw [hinner, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [inner_sum]

/-- Properties of the vertex-disjoint bipartite pair `(disjointLeftGraph s, disjointRightGraph s)`:
both are simple, loopless, and oriented with `s²` edges, zero common edges, and zero pairs sharing
a vertex. -/
theorem disjointBipartitePair_props (s : ℕ) :
    IsOriented (disjointLeftGraph s) ∧
    IsOriented (disjointRightGraph s) ∧
    (disjointLeftGraph s).card = s ^ 2 ∧
    (disjointRightGraph s).card = s ^ 2 ∧
    (disjointLeftGraph s ∩ disjointRightGraph s).card = 0 ∧
    sharedOneVertexCount (disjointLeftGraph s) (disjointRightGraph s) = 0 := by
  have hmemL : ∀ e ∈ disjointLeftGraph s, e.1.val < s ∧ s ≤ e.2.val ∧ e.2.val < 2 * s := by
    intro e he
    simp only [disjointLeftGraph, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      and_self, true_and] at he
    rcases he with ⟨⟨a, b⟩, rfl⟩
    have ha := a.isLt
    have hb := b.isLt
    dsimp only
    exact ⟨ha, by omega, by omega⟩
  have hmemR : ∀ e ∈ disjointRightGraph s,
      2 * s ≤ e.1.val ∧ e.1.val < 3 * s ∧ 3 * s ≤ e.2.val ∧ e.2.val < 4 * s := by
    intro e he
    simp only [disjointRightGraph, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      and_self, true_and] at he
    rcases he with ⟨⟨a, b⟩, rfl⟩
    have ha := a.isLt
    have hb := b.isLt
    dsimp only
    exact ⟨by omega, by omega, by omega, by omega⟩
  have horiL : IsOriented (disjointLeftGraph s) := by
    rw [isOriented_iff]
    intro u v huv hvu
    have h1 := hmemL (u, v) huv
    have h2 := hmemL (v, u) hvu
    dsimp only at h1 h2
    omega
  have horiR : IsOriented (disjointRightGraph s) := by
    rw [isOriented_iff]
    intro u v huv hvu
    have h1 := hmemR (u, v) huv
    have h2 := hmemR (v, u) hvu
    dsimp only at h1 h2
    omega
  have hcardL : (disjointLeftGraph s).card = s ^ 2 := by
    rw [disjointLeftGraph, Finset.card_image_of_injective]
    · simp [sq]
    · intro p q h
      have h1 := congrArg (fun x : Fin (4 * s) × Fin (4 * s) ↦ x.1.val) h
      have h2 := congrArg (fun x : Fin (4 * s) × Fin (4 * s) ↦ x.2.val) h
      dsimp only at h1 h2
      ext <;> omega
  have hcardR : (disjointRightGraph s).card = s ^ 2 := by
    rw [disjointRightGraph, Finset.card_image_of_injective]
    · simp [sq]
    · intro p q h
      have h1 := congrArg (fun x : Fin (4 * s) × Fin (4 * s) ↦ x.1.val) h
      have h2 := congrArg (fun x : Fin (4 * s) × Fin (4 * s) ↦ x.2.val) h
      dsimp only at h1 h2
      ext <;> omega
  have hinter : (disjointLeftGraph s ∩ disjointRightGraph s).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [Finset.mem_inter] at he
    have h1 := hmemL e he.1
    have h2 := hmemR e he.2
    omega
  have hq : sharedOneVertexCount (disjointLeftGraph s) (disjointRightGraph s) = 0 := by
    rw [sharedOneVertexCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨e₁, e₂⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    have h1 := hmemL e₁ hp.1.1
    have h2 := hmemR e₂ hp.1.2
    have hempty : ({e₁.1, e₁.2} ∩ {e₂.1, e₂.2} : Finset (Fin (4 * s))) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw.1 with rfl | rfl <;> rcases hw.2 with h | h <;>
        have hv := congrArg Fin.val h <;> omega
    rw [hempty, Finset.card_empty] at hp
    exact absurd hp.2 (by decide)
  exact ⟨horiL, horiR, hcardL, hcardR, hinter, hq⟩

end CounterexampleGraphs

section InnerProdRefutations

/-- **Refutation of Theorem B.1 (`Thm:InnerProdPreserve`, `eq9:innerprodBound`,
`main.tex:395-399`)**: for every projection dimension `d ≥ 1`, there exist a finite vertex set
`V = Fin (4s)`, two vertex-disjoint simple, loopless, oriented, bipartite directed graphs `E₁, E₂`
with `n₁ = n₂ = s²` edges, `k = 0` shared edges, and `q = 0` one-vertex-sharing edge pairs, and
`ε > 0` such that the projected Frobenius inner product violates `eq9:innerprodBound`:
`P(|⟨π(G), π(H)⟩ - ⟨A_G, A_H⟩| > ε) > 2 exp (-ε² / (q / d + (n₁ n₂ - k - q) / d² + ε / 3))`. -/
theorem refute_innerProdPreserve (d : ℕ) [NeZero d] :
    ∃ (s : ℕ) (E₁ E₂ : Finset (Fin (4 * s) × Fin (4 * s))) (ε : ℝ),
      IsOriented E₁ ∧ IsOriented E₂ ∧ E₁.card = s ^ 2 ∧ E₂.card = s ^ 2 ∧
      (E₁ ∩ E₂).card = 0 ∧ sharedOneVertexCount E₁ E₂ = 0 ∧ 0 < ε ∧
      2 * Real.exp (-ε ^ 2 /
        ((sharedOneVertexCount E₁ E₂ : ℝ) / (d : ℝ) +
          (((E₁.card * E₂.card : ℕ) : ℝ) - ((E₁ ∩ E₂).card : ℝ) -
            (sharedOneVertexCount E₁ E₂ : ℝ)) / (d : ℝ) ^ 2 +
          ε / 3)) <
      (sphereSampleMeasure (Fin (4 * s)) d).real
        {P | ε < |graphInner (randomProjection P (adjacencyMatrix E₁))
                    (randomProjection P (adjacencyMatrix E₂)) -
                  graphInner (adjacencyMatrix E₁) (adjacencyMatrix E₂)|} := by
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  set q : ℝ :=
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real (sphereCap d)
  have hq_pos : 0 < q := sphere_cap_measure_pos d
  obtain ⟨s, hs4, hdom⟩ := exists_nat_ge_four_two_exp_neg_sq_lt_pow
    (q := q ^ 2) (a := 1 / 32) (pow_pos hq_pos 2) (by positivity) 0
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hs_ge_one : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
  refine ⟨s, disjointLeftGraph s, disjointRightGraph s, (s : ℝ) ^ 4 / 4, ?_⟩
  obtain ⟨horiL, horiR, hcardL, hcardR, hinter, hq⟩ := disjointBipartitePair_props s
  refine ⟨horiL, horiR, hcardL, hcardR, hinter, hq, by positivity, ?_⟩
  have hsub :
      Set.univ.pi (fun _ : Fin (4 * s) ↦ sphereCap d) ⊆
      {P | (s : ℝ) ^ 4 / 4 <
        |graphInner (randomProjection P (adjacencyMatrix (disjointLeftGraph s)))
            (randomProjection P (adjacencyMatrix (disjointRightGraph s))) -
          graphInner (adjacencyMatrix (disjointLeftGraph s))
            (adjacencyMatrix (disjointRightGraph s))|} := by
    intro P hP
    simp only [Set.mem_ofPred_eq]
    rw [graphInner_adjacencyMatrix_eq_card_inter, hinter, Nat.cast_zero, sub_zero,
      graphInner_randomProjection_eq_sum]
    have hterm : ∀ e₁ ∈ disjointLeftGraph s, ∀ e₂ ∈ disjointRightGraph s,
        (1 / 4 : ℝ) <
          ⟪(P e₁.1 : EuclideanSpace ℝ (Fin d)), (P e₂.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
            ⟪(P e₁.2 : EuclideanSpace ℝ (Fin d)), (P e₂.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
      intro e₁ _ e₂ _
      have h1 := inner_gt_half_of_mem_sphereCap (hP e₁.1 trivial) (hP e₂.1 trivial)
      have h2 := inner_gt_half_of_mem_sphereCap (hP e₁.2 trivial) (hP e₂.2 trivial)
      nlinarith
    have hsum_gt : (s : ℝ) ^ 4 / 4 <
        ∑ e₁ ∈ disjointLeftGraph s, ∑ e₂ ∈ disjointRightGraph s,
          ⟪(P e₁.1 : EuclideanSpace ℝ (Fin d)), (P e₂.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
            ⟪(P e₁.2 : EuclideanSpace ℝ (Fin d)), (P e₂.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
      have hneL : (disjointLeftGraph s).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h; rw [h, Finset.card_empty] at hcardL; nlinarith
      have hneR : (disjointRightGraph s).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro h; rw [h, Finset.card_empty] at hcardR; nlinarith
      have hstrict :
          ∑ e₁ ∈ disjointLeftGraph s, ∑ e₂ ∈ disjointRightGraph s, (1 / 4 : ℝ) <
          ∑ e₁ ∈ disjointLeftGraph s, ∑ e₂ ∈ disjointRightGraph s,
            ⟪(P e₁.1 : EuclideanSpace ℝ (Fin d)), (P e₂.1 : EuclideanSpace ℝ (Fin d))⟫_ℝ *
              ⟪(P e₁.2 : EuclideanSpace ℝ (Fin d)), (P e₂.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ :=
        Finset.sum_lt_sum_of_nonempty hneL fun e₁ he₁ ↦
          Finset.sum_lt_sum_of_nonempty hneR fun e₂ he₂ ↦ hterm e₁ he₁ e₂ he₂
      have hconst :
          (∑ _e₁ ∈ disjointLeftGraph s, ∑ _e₂ ∈ disjointRightGraph s, (1 / 4 : ℝ)) =
            (s : ℝ) ^ 4 / 4 := by
        simp [hcardL, hcardR]
        ring
      linarith
    have hnonneg : (0 : ℝ) ≤ (s : ℝ) ^ 4 / 4 := by positivity
    rw [abs_of_pos (lt_of_le_of_lt hnonneg hsum_gt)]
    exact hsum_gt
  have hprob : (q ^ 2) ^ (2 * s + 0) ≤
      (sphereSampleMeasure (Fin (4 * s)) d).real
        {P | (s : ℝ) ^ 4 / 4 <
          |graphInner (randomProjection P (adjacencyMatrix (disjointLeftGraph s)))
              (randomProjection P (adjacencyMatrix (disjointRightGraph s))) -
            graphInner (adjacencyMatrix (disjointLeftGraph s))
              (adjacencyMatrix (disjointRightGraph s))|} := by
    calc
      (q ^ 2) ^ (2 * s + 0) = q ^ (4 * s) := by rw [← pow_mul]; congr 1; omega
      _ = (sphereSampleMeasure (Fin (4 * s)) d).real
            (Set.univ.pi fun _ : Fin (4 * s) ↦ sphereCap d) := by
          rw [sphereSampleMeasure_pi_sphereCap, Fintype.card_fin]
      _ ≤ _ := measureReal_mono hsub
  have hden_pos : (0 : ℝ) <
      (sharedOneVertexCount (disjointLeftGraph s) (disjointRightGraph s) : ℝ) / (d : ℝ) +
      ((((disjointLeftGraph s).card * (disjointRightGraph s).card : ℕ) : ℝ) -
        ((disjointLeftGraph s ∩ disjointRightGraph s).card : ℝ) -
        (sharedOneVertexCount (disjointLeftGraph s) (disjointRightGraph s) : ℝ)) / (d : ℝ) ^ 2 +
      ((s : ℝ) ^ 4 / 4) / 3 := by
    rw [hcardL, hcardR, hinter, hq]
    push_cast
    simp only [zero_div, sub_zero, zero_add]
    positivity
  have hden_le :
      (sharedOneVertexCount (disjointLeftGraph s) (disjointRightGraph s) : ℝ) / (d : ℝ) +
      ((((disjointLeftGraph s).card * (disjointRightGraph s).card : ℕ) : ℝ) -
        ((disjointLeftGraph s ∩ disjointRightGraph s).card : ℝ) -
        (sharedOneVertexCount (disjointLeftGraph s) (disjointRightGraph s) : ℝ)) / (d : ℝ) ^ 2 +
      ((s : ℝ) ^ 4 / 4) / 3 ≤ 2 * (s : ℝ) ^ 4 := by
    rw [hcardL, hcardR, hinter, hq]
    push_cast
    simp only [zero_div, sub_zero, zero_add]
    have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have hdiv : (s : ℝ) ^ 4 / (d : ℝ) ^ 2 ≤ (s : ℝ) ^ 4 := div_le_self (by positivity) hd2
    have hpow : (s : ℝ) ^ 2 * (s : ℝ) ^ 2 = (s : ℝ) ^ 4 := by ring
    have hs4_nn : (0 : ℝ) ≤ (s : ℝ) ^ 4 := by positivity
    rw [hpow]
    linarith
  have hexp_le :
      -((s : ℝ) ^ 4 / 4) ^ 2 /
        ((sharedOneVertexCount (disjointLeftGraph s) (disjointRightGraph s) : ℝ) / (d : ℝ) +
          ((((disjointLeftGraph s).card * (disjointRightGraph s).card : ℕ) : ℝ) -
            ((disjointLeftGraph s ∩ disjointRightGraph s).card : ℝ) -
            (sharedOneVertexCount (disjointLeftGraph s) (disjointRightGraph s) : ℝ)) /
              (d : ℝ) ^ 2 +
          ((s : ℝ) ^ 4 / 4) / 3) ≤
      -(1 / 32 * (s : ℝ) ^ 2) := by
    have hfrac : (1 / 32 : ℝ) * (s : ℝ) ^ 2 ≤
        ((s : ℝ) ^ 4 / 4) ^ 2 /
          ((sharedOneVertexCount (disjointLeftGraph s) (disjointRightGraph s) : ℝ) / (d : ℝ) +
            ((((disjointLeftGraph s).card * (disjointRightGraph s).card : ℕ) : ℝ) -
              ((disjointLeftGraph s ∩ disjointRightGraph s).card : ℝ) -
              (sharedOneVertexCount (disjointLeftGraph s) (disjointRightGraph s) : ℝ)) /
                (d : ℝ) ^ 2 +
            ((s : ℝ) ^ 4 / 4) / 3) := by
      rw [le_div_iff₀ hden_pos]
      have hs2_ge : (1 : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
      have hs24 : (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 4 := by nlinarith [sq_nonneg (s : ℝ)]
      nlinarith
    rw [neg_div]
    exact neg_le_neg hfrac
  have hrhs_le :
      2 * Real.exp (-((s : ℝ) ^ 4 / 4) ^ 2 /
        ((sharedOneVertexCount (disjointLeftGraph s) (disjointRightGraph s) : ℝ) / (d : ℝ) +
          ((((disjointLeftGraph s).card * (disjointRightGraph s).card : ℕ) : ℝ) -
            ((disjointLeftGraph s ∩ disjointRightGraph s).card : ℝ) -
            (sharedOneVertexCount (disjointLeftGraph s) (disjointRightGraph s) : ℝ)) /
              (d : ℝ) ^ 2 +
          ((s : ℝ) ^ 4 / 4) / 3)) ≤
      2 * Real.exp (-(1 / 32 * (s : ℝ) ^ 2)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
  exact (hrhs_le.trans_lt hdom).trans_le hprob

/-- Concrete deterministic (`LHS = 1`) refutation of Theorem B.1 (`Thm:InnerProdPreserve`,
`main.tex:395-399`) on `G = H = starGraph 2` at `d = 1`, `ε = 9 / 5`: on `𝕊⁰`, `‖π(S₂)‖_F² ∈ {0, 4}`
for every sample, so `|‖π(S₂)‖_F² - 2| = 2 > 9 / 5` everywhere, giving probability `1` while the
claimed RHS is `2 exp(-81 / 65) < 1`. -/
theorem refute_innerProdPreserve_same_graph :
    let E : Finset (Fin 3 × Fin 3) := starGraph 2
    IsOriented E ∧ E.card = 2 ∧ (E ∩ E).card = 2 ∧ sharedOneVertexCount E E = 2 ∧
    2 * Real.exp (-(9 / 5 : ℝ) ^ 2 /
      ((sharedOneVertexCount E E : ℝ) / (1 : ℝ) +
        (((E.card * E.card : ℕ) : ℝ) - ((E ∩ E).card : ℝ) -
          (sharedOneVertexCount E E : ℝ)) / (1 : ℝ) ^ 2 +
        (9 / 5 : ℝ) / 3)) <
    (sphereSampleMeasure (Fin 3) 1).real
      {P | (9 / 5 : ℝ) <
        |graphInner (randomProjection P (adjacencyMatrix E))
            (randomProjection P (adjacencyMatrix E)) -
          graphInner (adjacencyMatrix E) (adjacencyMatrix E)|} := by
  dsimp only
  have hori : IsOriented (starGraph 2) := isOriented_starGraph 2
  have hcard : (starGraph 2).card = 2 := starGraph_card 2
  have hinter : (starGraph 2 ∩ starGraph 2).card = 2 := by rw [Finset.inter_self, hcard]
  have hq : sharedOneVertexCount (starGraph 2) (starGraph 2) = 2 := by decide
  refine ⟨hori, hcard, hinter, hq, ?_⟩
  have hset :
      {P : Fin 3 → sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 |
        (9 / 5 : ℝ) <
          |graphInner (randomProjection P (adjacencyMatrix (starGraph 2)))
              (randomProjection P (adjacencyMatrix (starGraph 2))) -
            graphInner (adjacencyMatrix (starGraph 2)) (adjacencyMatrix (starGraph 2))|} =
      Set.univ := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [graphInner_self_eq_frobenius_norm_sq, frobenius_norm_sq_starGraph_eq,
      graphInner_adjacencyMatrix_eq_card_inter, hinter]
    have hpm : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        (x : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 1 ∨
          (x : EuclideanSpace ℝ (Fin 1)).ofLp 0 = -1 := by
      intro x
      have hx := mem_sphere_zero_iff_norm.mp x.2
      have hsq : ‖(x : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1 := by rw [hx, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at hsq
      exact sq_eq_one_iff.mp hsq
    have hsum_sq :
        ‖∑ j : Fin 2, (P j.succ : EuclideanSpace ℝ (Fin 1))‖ ^ 2 =
          ((P 1 : EuclideanSpace ℝ (Fin 1)).ofLp 0 +
            (P 2 : EuclideanSpace ℝ (Fin 1)).ofLp 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    rw [hsum_sq]
    rcases hpm (P 1) with h1 | h1 <;> rcases hpm (P 2) with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
  rw [hset, probReal_univ, hcard, hinter, hq]
  have hval :
      -(9 / 5 : ℝ) ^ 2 /
        (((2 : ℕ) : ℝ) / (1 : ℝ) +
          (((2 * 2 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)) / (1 : ℝ) ^ 2 +
          (9 / 5 : ℝ) / 3) = -(81 / 65 : ℝ) := by
    norm_num
  rw [hval, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (81 / 65 : ℝ)]

end InnerProdRefutations

section SelfNormAndCLT

/-- Elementary lower bound `2 < Real.exp 1`. -/
private theorem two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  have h := Real.add_one_le_exp (1 / 2 : ℝ)
  have hsq : (3 / 2 : ℝ) ^ 2 ≤ (Real.exp (1 / 2 : ℝ)) ^ 2 :=
    sq_le_sq' (by linarith) (by linarith)
  have heq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  linarith

/-- Elementary lower bound `12 < Real.exp (9 / 2)`, equivalently `2 exp(-9) < (1/6) exp(-9/2)`. -/
private theorem twelve_lt_exp_nine_halves : (12 : ℝ) < Real.exp (9 / 2) := by
  have h := Real.add_one_le_exp (9 / 8 : ℝ)
  have hpow : (17 / 8 : ℝ) ^ 4 ≤ (Real.exp (9 / 8 : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have heq : (Real.exp (9 / 8 : ℝ)) ^ 4 = Real.exp (9 / 2) := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [heq] at hpow
  linarith [show (12 : ℝ) < (17 / 8 : ℝ) ^ 4 by norm_num]

/-- Standard normal upper-tail lower bound:
`ENNReal.ofReal (2 * Real.exp (-9)) < gaussianReal 0 1 (Set.Ioi (3 / Real.sqrt 2))`. -/
private theorem gaussian_tail_gt_two_exp_neg_nine :
    ENNReal.ofReal (2 * Real.exp (-9)) < gaussianReal 0 1 (Set.Ioi (3 / Real.sqrt 2)) := by
  have hsqrt2_gt : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have ha_lt : 3 / Real.sqrt 2 < 15 / 7 := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    nlinarith
  have hlen : (1 / 2 : ℝ) < 3 - 3 / Real.sqrt 2 := by linarith
  have hsqrt2pi_lt : Real.sqrt (2 * Real.pi) < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [Real.pi_lt_four]
  have hinv_gt : (1 / 3 : ℝ) < (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [one_div]
    exact inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt2pi_lt
  have hsub : Set.Ioo (3 / Real.sqrt 2) 3 ⊆ Set.Ioi (3 / Real.sqrt 2) := fun _ hx ↦ hx.1
  have hpdf_ge : ∀ x ∈ Set.Ioo (3 / Real.sqrt 2) 3,
      (1 / 3 : ℝ) * Real.exp (-9 / 2) ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    rw [gaussianPDFReal]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    have ha_pos : (0 : ℝ) < 3 / Real.sqrt 2 := by positivity
    have hx_pos : 0 < x := ha_pos.trans hx.1
    have hsq : x ^ 2 ≤ 9 := by nlinarith [hx.2]
    have hexp_ge : Real.exp (-9 / 2) ≤ Real.exp (-x ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul hinv_gt.le hexp_ge (Real.exp_pos _).le
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hint_ge :
      (1 / 6 : ℝ) * Real.exp (-9 / 2) ≤
        ∫ x in Set.Ioo (3 / Real.sqrt 2) 3, gaussianPDFReal 0 1 x := by
    have hconst_int : Integrable (fun _ : ℝ ↦ (1 / 3 : ℝ) * Real.exp (-9 / 2))
        (volume.restrict (Set.Ioo (3 / Real.sqrt 2) 3)) := by
      refine integrableOn_const (hs := ?_)
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top
    have hmono :
        ∫ _ in Set.Ioo (3 / Real.sqrt 2) 3, (1 / 3 : ℝ) * Real.exp (-9 / 2) ≤
          ∫ x in Set.Ioo (3 / Real.sqrt 2) 3, gaussianPDFReal 0 1 x :=
      setIntegral_mono_on hconst_int (integrable_gaussianPDFReal 0 1).integrableOn
        measurableSet_Ioo hpdf_ge
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)] at hmono
    have hexp_pos : (0 : ℝ) < Real.exp (-9 / 2) := Real.exp_pos _
    nlinarith
  have hstrict : (2 : ℝ) * Real.exp (-9) < (1 / 6 : ℝ) * Real.exp (-9 / 2) := by
    have h12 := twelve_lt_exp_nine_halves
    have hpos : (0 : ℝ) < Real.exp (-9) := Real.exp_pos _
    have hmul : Real.exp (-9) * Real.exp (9 / 2) = Real.exp (-9 / 2) := by
      rw [← Real.exp_add]; ring_nf
    nlinarith
  calc
    ENNReal.ofReal (2 * Real.exp (-9))
        < ENNReal.ofReal ((1 / 6 : ℝ) * Real.exp (-9 / 2)) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hstrict
    _ ≤ ENNReal.ofReal (∫ x in Set.Ioo (3 / Real.sqrt 2) 3, gaussianPDFReal 0 1 x) :=
          ENNReal.ofReal_le_ofReal hint_ge
    _ = gaussianReal 0 1 (Set.Ioo (3 / Real.sqrt 2) 3) :=
          (gaussianReal_apply_eq_integral 0 one_ne_zero _).symm
    _ ≤ gaussianReal 0 1 (Set.Ioi (3 / Real.sqrt 2)) := measure_mono hsub

/-- Normalized sum of `k` i.i.d. uniform unit vectors on `𝕊^{d-1}`:
`P ↦ (√k)⁻¹ • ∑ j : Fin k, P j`. -/
private def sphereAvg (d k : ℕ)
    (P : Fin k → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt (k : ℝ))⁻¹ • ∑ j : Fin k, (P j : EuclideanSpace ℝ (Fin d))

@[fun_prop]
private theorem continuous_sphereAvg (d k : ℕ) : Continuous (sphereAvg d k) := by
  unfold sphereAvg
  fun_prop

/-- Target isotropic Gaussian measure `N(0, d⁻¹ I_d)` on `EuclideanSpace ℝ (Fin d)`. -/
private def scaledGaussianVec (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) ((d : ℝ≥0)⁻¹)).map (WithLp.toLp 2)

private instance isProbabilityMeasure_scaledGaussianVec (d : ℕ) :
    IsProbabilityMeasure (scaledGaussianVec d) := by
  unfold scaledGaussianVec
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Characteristic function of `sphereAvg d k` under `sphereSampleMeasure (Fin k) d`. -/
private theorem charFun_sphereAvg (d k : ℕ) [NeZero d] (t : EuclideanSpace ℝ (Fin d)) :
    charFun ((sphereSampleMeasure (Fin k) d).map (sphereAvg d k)) t =
      (∫ x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        Complex.exp ((((Real.sqrt (k : ℝ))⁻¹ *
          ⟪(x : EuclideanSpace ℝ (Fin d)), t⟫_ℝ : ℝ) : ℂ) * Complex.I)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) ^ k := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by
      rw [finrank_euclideanSpace_fin]
      exact Nat.pos_of_ne_zero (NeZero.ne d))
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have hexp : ∀ P : Fin k → sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      Complex.exp ((⟪sphereAvg d k P, t⟫_ℝ : ℂ) * Complex.I) =
        ∏ j : Fin k, Complex.exp ((((Real.sqrt (k : ℝ))⁻¹ *
          ⟪(P j : EuclideanSpace ℝ (Fin d)), t⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
    intro P
    rw [sphereAvg, inner_smul_left, RCLike.conj_to_real, sum_inner, Finset.mul_sum,
      Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [hexp, sphereSampleMeasure_eq_pi]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (_ : Fin k) (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ↦
      Complex.exp ((((Real.sqrt (k : ℝ))⁻¹ *
        ⟪(x : EuclideanSpace ℝ (Fin d)), t⟫_ℝ : ℝ) : ℂ) * Complex.I))]
  simp

/-- Characteristic function of `scaledGaussianVec d` at `t : EuclideanSpace ℝ (Fin d)`. -/
private theorem charFun_scaledGaussianVec (d : ℕ) (t : EuclideanSpace ℝ (Fin d)) :
    charFun (scaledGaussianVec d) t =
      Complex.exp (-((‖t‖ ^ 2 / (2 * (d : ℝ)) : ℝ) : ℂ)) := by
  rw [scaledGaussianVec, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have hexp : ∀ y : Fin d → ℝ,
      Complex.exp ((⟪WithLp.toLp 2 y, t⟫_ℝ : ℂ) * Complex.I) =
        ∏ i : Fin d, Complex.exp (((t.ofLp i * y i : ℝ) : ℂ) * Complex.I) := by
    intro y
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [hexp]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (i : Fin d) (y : ℝ) ↦ Complex.exp (((t.ofLp i * y : ℝ) : ℂ) * Complex.I))]
  have hfac : ∀ i : Fin d,
      ∫ y : ℝ, Complex.exp (((t.ofLp i * y : ℝ) : ℂ) * Complex.I)
        ∂gaussianReal (0 : ℝ) ((d : ℝ≥0)⁻¹) =
      Complex.exp (-(((t.ofLp i) ^ 2 / (2 * (d : ℝ)) : ℝ) : ℂ)) := by
    intro i
    have hc := charFun_gaussianReal (μ := (0 : ℝ)) (v := ((d : ℝ≥0)⁻¹)) (t.ofLp i)
    rw [charFun_apply_real] at hc
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hc
  simp_rw [hfac, ← Complex.exp_sum]
  congr 1
  rw [Finset.sum_neg_distrib, ← Complex.ofReal_sum, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, ← Finset.sum_div]

/-- Pointwise convergence of characteristic functions for `sphereAvg d k` to `scaledGaussianVec d`
as `k → ∞` (Stage 1 of the two-stage CLT). -/
private theorem tendsto_charFun_sphereAvg (d : ℕ) [NeZero d] (t : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun k : ℕ ↦ charFun ((sphereSampleMeasure (Fin k) d).map (sphereAvg d k)) t)
      atTop (𝓝 (charFun (scaledGaussianVec d) t)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by
      rw [finrank_euclideanSpace_fin]
      exact Nat.pos_of_ne_zero (NeZero.ne d))
  rw [charFun_scaledGaussianVec]
  by_cases ht : t = 0
  · subst ht
    simp_rw [charFun_sphereAvg, inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, integral_const, probReal_univ, one_smul, one_pow, norm_zero, zero_pow
      (by norm_num : 2 ≠ 0), zero_div, Complex.ofReal_zero, neg_zero, Complex.exp_zero]
    exact tendsto_const_nhds
  · have htnorm : (0 : ℝ) < ‖t‖ := norm_pos_iff.mpr ht
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
    set u : EuclideanSpace ℝ (Fin d) := ‖t‖⁻¹ • t
    have hunorm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ htnorm.ne']
    let X : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ :=
      fun x ↦ Real.sqrt (d : ℝ) * ⟪(x : EuclideanSpace ℝ (Fin d)), u⟫_ℝ
    have hX_meas : AEMeasurable X
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by fun_prop
    have hX_mean :
        ∫ x, X x ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = 0 := by
      simp only [X, integral_const_mul]
      have hcomm : (fun x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
            ⟪(x : EuclideanSpace ℝ (Fin d)), u⟫_ℝ) =
          fun x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
            ⟪u, (x : EuclideanSpace ℝ (Fin d))⟫_ℝ :=
        funext fun x ↦ real_inner_comm _ _
      rw [hcomm, integral_inner ((TauCeti.Probability.memLp_coe_uniformSphereMeasure 1).integrable
        le_rfl), TauCeti.Probability.integral_coe_uniformSphereMeasure, inner_zero_right, mul_zero]
    have hX_sq :
        ∫ x, (X ^ 2) x ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
          1 := by
      have hfun : (X ^ 2) = fun x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          (d : ℝ) * (⟪u, (x : EuclideanSpace ℝ (Fin d))⟫_ℝ *
            ⟪u, (x : EuclideanSpace ℝ (Fin d))⟫_ℝ) := by
        funext x
        simp only [Pi.pow_apply, X, real_inner_comm (x : EuclideanSpace ℝ (Fin d)) u]
        rw [mul_pow, Real.sq_sqrt hd_pos.le, sq]
      rw [hfun, integral_const_mul,
        TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
        real_inner_self_eq_norm_sq, hunorm, one_pow, finrank_euclideanSpace_fin,
        mul_div_cancel₀ _ hd_pos.ne']
    set s : ℝ := ‖t‖ / Real.sqrt (d : ℝ)
    have hclt := ProbabilityTheory.tendsto_charFun_inv_sqrt_mul_pow hX_meas hX_mean hX_sq s
    have hlim : Complex.exp (-(s : ℂ) ^ 2 / 2) =
        Complex.exp (-((‖t‖ ^ 2 / (2 * (d : ℝ)) : ℝ) : ℂ)) := by
      congr 1
      have hsr : -(s ^ 2 / 2) = -(‖t‖ ^ 2 / (2 * (d : ℝ))) := by
        simp only [s, div_pow, Real.sq_sqrt hd_pos.le]
        ring
      have hsc : (-(s ^ 2 / 2) : ℝ) = -(s : ℂ) ^ 2 / 2 := by push_cast; ring
      rw [← hsc, hsr, Complex.ofReal_neg]
    rw [hlim] at hclt
    refine hclt.congr fun k ↦ ?_
    rw [charFun_sphereAvg]
    congr 1
    rw [charFun_apply_real, integral_map hX_meas (by fun_prop)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hreal : ((Real.sqrt (k : ℝ))⁻¹ * s) * X x =
        (Real.sqrt (k : ℝ))⁻¹ * ⟪(x : EuclideanSpace ℝ (Fin d)), t⟫_ℝ := by
      simp only [X, s, u, inner_smul_right]
      have hsd : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
      have htn : ‖t‖ ≠ 0 := htnorm.ne'
      field_simp
    have hreal_c :
        (((Real.sqrt (k : ℝ))⁻¹ * s : ℝ) : ℂ) * (X x : ℂ) =
          ((((Real.sqrt (k : ℝ))⁻¹ * ⟪(x : EuclideanSpace ℝ (Fin d)), t⟫_ℝ : ℝ) : ℂ)) := by
      exact_mod_cast hreal
    rw [hreal_c]

/-- Stage 1 weak convergence: for fixed `d ≥ 1`, as `k → ∞`, the law of `‖sphereAvg d k P‖²`
converges weakly to `(chiSquaredMeasure d).map ((d : ℝ)⁻¹ * ·)`. -/
private theorem tendsto_sphereAvg_normSq (d : ℕ) [NeZero d] :
    TendstoInDistribution
      (fun k (P : Fin k → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ↦ ‖sphereAvg d k P‖ ^ 2)
      atTop (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
      (fun k ↦ sphereSampleMeasure (Fin k) d) (scaledGaussianVec d) := by
  have hvec : TendstoInDistribution (fun k ↦ sphereAvg d k) atTop id
      (fun k ↦ sphereSampleMeasure (Fin k) d) (scaledGaussianVec d) := by
    refine TendstoInDistribution.of_tendsto_charFun (fun k ↦ by fun_prop) (by fun_prop) fun t ↦ ?_
    simpa [Measure.map_id] using tendsto_charFun_sphereAvg d t
  exact hvec.continuous_comp (g := fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) (by fun_prop)

/-- The pushforward of `scaledGaussianVec d` by `‖·‖²` is the rescaled chi-squared law
`(chiSquaredMeasure d).map ((d : ℝ)⁻¹ * ·)`. -/
private theorem map_normSq_scaledGaussianVec (d : ℕ) :
    (scaledGaussianVec d).map (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) =
      (TauCeti.Probability.chiSquaredMeasure (d : ℝ)).map ((d : ℝ)⁻¹ * ·) := by
  rw [scaledGaussianVec, Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp :
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) ∘ (WithLp.toLp 2 : (Fin d → ℝ) → _) =
        fun y : Fin d → ℝ ↦ ∑ i : Fin d, y i ^ 2 := by
    funext y
    simp [EuclideanSpace.norm_sq_eq]
  rw [hcomp]
  simpa using TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin d) ((d : ℝ≥0)⁻¹)

/-- Standardized chi-squared map `x ↦ (x - d) / √(2 d)`. -/
private def chiStd (d : ℕ) (x : ℝ) : ℝ :=
  (x - (d : ℝ)) / Real.sqrt (2 * (d : ℝ))

@[fun_prop]
private theorem continuous_chiStd (d : ℕ) : Continuous (chiStd d) := by
  unfold chiStd
  fun_prop

/-- Stage 2 weak convergence: as `d → ∞`, `(chiSquaredMeasure d).map (chiStd d)` converges weakly
to `gaussianReal 0 1`. -/
private theorem tendsto_chiSquared_std :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun d : ℕ ↦
        ⟨(TauCeti.Probability.chiSquaredMeasure (d : ℝ)).map (chiStd d), by
          have : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (d : ℝ)) :=
            TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg d)
          exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩)
      atTop (𝓝 ⟨gaussianReal 0 1, inferInstance⟩) := by
  let μ₁ : Measure ℝ := TauCeti.Probability.chiSquaredMeasure 1
  have hprob1 : IsProbabilityMeasure μ₁ :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  let Z : ℝ → ℝ := fun x ↦ (x - 1) / Real.sqrt 2
  have hZ_meas : AEMeasurable Z μ₁ := by fun_prop
  have hvar1 : Var[id; μ₁] = 2 := by
    simp [μ₁]
  have hint_id : Integrable id μ₁ :=
    memLp_one_iff_integrable.1 <|
      (memLp_two_of_variance_ne_zero (by fun_prop) (by rw [hvar1]; norm_num)).mono_exponent
        (by simp)
  have hmean1 : ∫ x, id x ∂μ₁ = 1 := by
    simp [μ₁]
  have hZ_mean : ∫ x, Z x ∂μ₁ = 0 := by
    change ∫ x, (id x - 1) / Real.sqrt 2 ∂μ₁ = 0
    rw [integral_div, integral_sub hint_id (integrable_const 1), hmean1, integral_const,
      probReal_univ, one_smul, sub_self, zero_div]
  have hZ_sq : ∫ x, (Z ^ 2) x ∂μ₁ = 1 := by
    have hfun : (Z ^ 2) = fun x : ℝ ↦ (id x - ∫ y, id y ∂μ₁) ^ 2 / 2 := by
      funext x
      rw [hmean1]
      simp only [Pi.pow_apply, Z, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), id_eq]
    rw [hfun, integral_div, ← variance_eq_integral (X := id) measurable_id.aemeasurable, hvar1]
    norm_num
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_
  have hclt := ProbabilityTheory.tendsto_charFun_inv_sqrt_mul_pow hZ_meas hZ_mean hZ_sq t
  have hgauss : charFun (gaussianReal 0 1) t = Complex.exp (-(t : ℂ) ^ 2 / 2) := by
    rw [charFun_gaussianReal]
    simp [neg_div]
  simp only [ProbabilityMeasure.coe_mk, hgauss]
  refine hclt.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with d hd
  symm
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hchi_sum :
      TauCeti.Probability.chiSquaredMeasure (d : ℝ) =
        (Measure.pi fun _ : Fin d ↦ μ₁).map (fun y : Fin d → ℝ ↦ ∑ i : Fin d, y i) := by
    have hindep : iIndepFun (fun (i : Fin d) (y : Fin d → ℝ) ↦ y i)
        (Measure.pi fun _ : Fin d ↦ μ₁) :=
      iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
    have hlaw := TauCeti.Probability.iIndepFun.hasLaw_sum_chiSquared hindep
      (k := fun _ : Fin d ↦ (1 : ℝ)) fun i ↦
      ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hlaw.map_eq.symm
  rw [hchi_sum, Measure.map_map (by fun_prop) (by fun_prop), charFun_apply_real,
    integral_map (by fun_prop) (by fun_prop)]
  have hexp : ∀ y : Fin d → ℝ,
      Complex.exp ((t : ℂ) * ((chiStd d ∘ fun y : Fin d → ℝ ↦ ∑ i : Fin d, y i) y : ℂ) *
          Complex.I) =
        ∏ i : Fin d,
          Complex.exp (((((Real.sqrt (d : ℝ))⁻¹ * t : ℝ) : ℂ) * (Z (y i) : ℂ)) * Complex.I) := by
    intro y
    simp only [Function.comp_apply]
    have hreal : t * chiStd d (∑ i : Fin d, y i) =
        ∑ i : Fin d, ((Real.sqrt (d : ℝ))⁻¹ * t) * Z (y i) := by
      simp only [chiStd, Z, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hsd : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp
    have hreal_c :
        (t : ℂ) * (chiStd d (∑ i : Fin d, y i) : ℂ) =
          ∑ i : Fin d, (((Real.sqrt (d : ℝ))⁻¹ * t : ℝ) : ℂ) * (Z (y i) : ℂ) := by
      exact_mod_cast hreal
    rw [hreal_c, Finset.sum_mul, Complex.exp_sum]
  simp_rw [hexp]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (_ : Fin d) (y : ℝ) ↦
      Complex.exp (((((Real.sqrt (d : ℝ))⁻¹ * t : ℝ) : ℂ) * (Z y : ℂ)) * Complex.I))]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [charFun_apply_real, integral_map hZ_meas (by fun_prop)]

/-- Removing vertex `0` from `Fin (k + 1)` preserves `sphereSampleMeasure`. -/
private theorem measurePreserving_dropZero (d k : ℕ) [NeZero d] :
    MeasurePreserving
      (fun (P : Fin (k + 1) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (j : Fin k) ↦ P j.succ)
      (sphereSampleMeasure (Fin (k + 1)) d) (sphereSampleMeasure (Fin k) d) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by
      rw [finrank_euclideanSpace_fin]
      exact Nat.pos_of_ne_zero (NeZero.ne d))
  rw [sphereSampleMeasure_eq_pi, sphereSampleMeasure_eq_pi]
  have h1 := MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (k + 1) ↦ TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) 0
  have h2 := MeasureTheory.measurePreserving_snd
    (μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
    (ν := Measure.pi fun _ : Fin k ↦
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)))
  have hcomp := h2.comp h1
  have hfun :
      (Prod.snd ∘
        ⇑(MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (k + 1) ↦ sphere (0 : EuclideanSpace ℝ (Fin d)) 1) 0)) =
      fun (P : Fin (k + 1) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (j : Fin k) ↦ P j.succ := by
    funext P j
    simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.tail]
  rwa [hfun] at hcomp

/-- **Refutation of Theorem B.2 (`Thm:SelfNormPreserve`, `eq10:SelfNormBOund`,
`main.tex:422-426`) on self-loop graphs**: for every smallness threshold `ε₀ > 0`, there exist
`d ≥ 1`, `k > d`, `0 < ε < ε₀`, and a directed graph `E = selfLoopGraph k` with `k` edges such
that `|‖π(E)‖_F² - k| > k ε` holds deterministically (`LHS = 1`), violating `2 exp(-d ε²)`. -/
theorem refute_selfNormPreserve_selfLoops {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (d k : ℕ) (_ : NeZero d) (E : Finset (Fin k × Fin k)) (ε : ℝ),
      d < k ∧ 0 < ε ∧ ε < ε₀ ∧ E.card = k ∧
      2 * Real.exp (-(d : ℝ) * ε ^ 2) <
      (sphereSampleMeasure (Fin k) d).real
        {P | (k : ℝ) * ε < |‖randomProjection P (adjacencyMatrix E)‖ ^ 2 - (k : ℝ)|} := by
  set ε : ℝ := min (ε₀ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) (by norm_num)
  have hε_lt : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀)
  have hε_le_half : ε ≤ 1 / 2 := min_le_right _ _
  set d : ℕ := Nat.ceil (1 / ε ^ 2) + 1
  have hd_pos : 0 < d := Nat.succ_pos _
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hd_ge : 1 / ε ^ 2 ≤ (d : ℝ) := by
    have hceil : 1 / ε ^ 2 ≤ (Nat.ceil (1 / ε ^ 2) : ℝ) := Nat.le_ceil _
    have hle : (Nat.ceil (1 / ε ^ 2) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_succ _
    exact hceil.trans hle
  have hdε2 : (1 : ℝ) ≤ (d : ℝ) * ε ^ 2 := by
    have := (div_le_iff₀ (sq_pos_of_pos hε_pos)).mp hd_ge
    linarith
  refine ⟨d, 2 * d, inferInstance, selfLoopGraph (2 * d), ε, by omega, hε_pos, hε_lt,
    selfLoopGraph_card (2 * d), ?_⟩
  have hset :
      {P : Fin (2 * d) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        ((2 * d : ℕ) : ℝ) * ε <
          |‖randomProjection P (adjacencyMatrix (selfLoopGraph (2 * d)))‖ ^ 2 -
            ((2 * d : ℕ) : ℝ)|} = Set.univ := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hge := frobenius_norm_sq_selfLoops_ge (d := d) (2 * d) P
    have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hsimp : ((2 * d : ℕ) : ℝ) ^ 2 / (d : ℝ) = 4 * (d : ℝ) := by
      push_cast
      field_simp
      ring
    rw [hsimp] at hge
    have hdiff : ((2 * d : ℕ) : ℝ) * ε <
        ‖randomProjection P (adjacencyMatrix (selfLoopGraph (2 * d)))‖ ^ 2 -
          ((2 * d : ℕ) : ℝ) := by
      push_cast at *
      nlinarith
    have hpos : (0 : ℝ) < ((2 * d : ℕ) : ℝ) * ε := by positivity
    rw [abs_of_pos (lt_trans hpos hdiff)]
    exact hdiff
  rw [hset, probReal_univ]
  have hexp : Real.exp (-(d : ℝ) * ε ^ 2) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
  have h2e : 2 * Real.exp (-1) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 1)]
    exact two_lt_exp_one
  linarith

/-- Concrete deterministic (`LHS = 1`) refutation of Theorem B.2 (`Thm:SelfNormPreserve`,
`main.tex:422-426`) on the simple, loopless, oriented star `starGraph 2` at `d = 1 < k = 2`,
`ε = 9 / 10`. -/
theorem refute_selfNormPreserve_loopless_dim_one :
    IsOriented (starGraph 2) ∧ (starGraph 2).card = 2 ∧
    2 * Real.exp (-(1 : ℝ) * (9 / 10 : ℝ) ^ 2) <
    (sphereSampleMeasure (Fin 3) 1).real
      {P | (2 : ℝ) * (9 / 10 : ℝ) <
        |‖randomProjection P (adjacencyMatrix (starGraph 2))‖ ^ 2 - (2 : ℝ)|} := by
  refine ⟨isOriented_starGraph 2, starGraph_card 2, ?_⟩
  have hset :
      {P : Fin 3 → sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 |
        (2 : ℝ) * (9 / 10 : ℝ) <
          |‖randomProjection P (adjacencyMatrix (starGraph 2))‖ ^ 2 - (2 : ℝ)|} = Set.univ := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [frobenius_norm_sq_starGraph_eq]
    have hpm : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        (x : EuclideanSpace ℝ (Fin 1)).ofLp 0 = 1 ∨
          (x : EuclideanSpace ℝ (Fin 1)).ofLp 0 = -1 := by
      intro x
      have hx := mem_sphere_zero_iff_norm.mp x.2
      have hsq : ‖(x : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 1 := by rw [hx, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at hsq
      exact sq_eq_one_iff.mp hsq
    have hsum_sq :
        ‖∑ j : Fin 2, (P j.succ : EuclideanSpace ℝ (Fin 1))‖ ^ 2 =
          ((P 1 : EuclideanSpace ℝ (Fin 1)).ofLp 0 +
            (P 2 : EuclideanSpace ℝ (Fin 1)).ofLp 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    rw [hsum_sq]
    rcases hpm (P 1) with h1 | h1 <;> rcases hpm (P 2) with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
  rw [hset, probReal_univ]
  have hval : -(1 : ℝ) * (9 / 10 : ℝ) ^ 2 = -(81 / 100 : ℝ) := by norm_num
  rw [hval, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  have h := Real.add_one_le_exp (27 / 100 : ℝ)
  have hpow : (127 / 100 : ℝ) ^ 3 ≤ (Real.exp (27 / 100 : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have heq : (Real.exp (27 / 100 : ℝ)) ^ 3 = Real.exp (81 / 100 : ℝ) := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [heq] at hpow
  linarith [show (2 : ℝ) < (127 / 100 : ℝ) ^ 3 by norm_num]

/-- **Refutation of Theorem B.2 (`Thm:SelfNormPreserve`, `eq10:SelfNormBOund`,
`main.tex:422-426`) on simple, loopless, oriented, bipartite graphs for arbitrarily small `ε > 0`**:
for every smallness threshold `ε₀ > 0`, there exist `d ≥ 1`, `k > d`, `0 < ε < ε₀`, and a simple,
loopless, oriented star `E = starGraph k` on `Fin (k + 1)` with `k` edges such that
`P(|‖π(E)‖_F² - k| > k ε) > 2 exp(-d ε²)`. -/
theorem refute_selfNormPreserve_loopless_small_eps {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (d k : ℕ) (_ : NeZero d) (E : Finset (Fin (k + 1) × Fin (k + 1))) (ε : ℝ),
      IsOriented E ∧ d < k ∧ 0 < ε ∧ ε < ε₀ ∧ E.card = k ∧
      2 * Real.exp (-(d : ℝ) * ε ^ 2) <
      (sphereSampleMeasure (Fin (k + 1)) d).real
        {P | (k : ℝ) * ε < |‖randomProjection P (adjacencyMatrix E)‖ ^ 2 - (k : ℝ)|} := by
  have hport2 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto tendsto_chiSquared_std
    (G := Set.Ioi (3 / Real.sqrt 2)) isOpen_Ioi
  have hlt2 : ENNReal.ofReal (2 * Real.exp (-9)) <
      atTop.liminf (fun d : ℕ ↦
        (TauCeti.Probability.chiSquaredMeasure (d : ℝ)).map (chiStd d)
          (Set.Ioi (3 / Real.sqrt 2))) :=
    gaussian_tail_gt_two_exp_neg_nine.trans_le (by simpa using hport2)
  have hev2 := Filter.eventually_lt_of_lt_liminf hlt2
  have hev_eps : ∀ᶠ d : ℕ in atTop, 3 / Real.sqrt (d : ℝ) < ε₀ := by
    have htend : Tendsto (fun d : ℕ ↦ 3 / Real.sqrt (d : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (3 : ℝ))).div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    exact htend.eventually (gt_mem_nhds hε₀)
  obtain ⟨d, hd_ge1, hd_eps, hd_tail⟩ :=
    ((Filter.eventually_ge_atTop 1).and (hev_eps.and hev2)).exists
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have : NeZero d := ⟨by omega⟩
  set ε : ℝ := 3 / Real.sqrt (d : ℝ)
  have hε_pos : 0 < ε := by positivity
  have hdε2 : (d : ℝ) * ε ^ 2 = 9 := by
    simp only [ε, div_pow, Real.sq_sqrt hd_pos.le]
    field_simp
    norm_num
  set G : Set ℝ := {z : ℝ | ε < |z - 1|}
  have hG_open : IsOpen G :=
    isOpen_lt continuous_const (continuous_id.sub continuous_const).abs
  have hchi_G :
      ENNReal.ofReal (2 * Real.exp (-9)) <
        ((TauCeti.Probability.chiSquaredMeasure (d : ℝ)).map ((d : ℝ)⁻¹ * ·)) G := by
    rw [Measure.map_apply (by fun_prop) isOpen_Ioi.measurableSet] at hd_tail
    rw [Measure.map_apply (by fun_prop) hG_open.measurableSet]
    refine hd_tail.trans_le (measure_mono fun x hx ↦ ?_)
    simp only [Set.mem_preimage, Set.mem_Ioi, chiStd] at hx
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, G]
    have hsqrt_mul : Real.sqrt (2 * (d : ℝ)) = Real.sqrt 2 * Real.sqrt (d : ℝ) :=
      Real.sqrt_mul (by norm_num) (d : ℝ)
    have hgt : 3 * Real.sqrt (d : ℝ) < x - (d : ℝ) := by
      rw [hsqrt_mul, lt_div_iff₀ (mul_pos (Real.sqrt_pos.mpr (by norm_num))
        (Real.sqrt_pos.mpr hd_pos))] at hx
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsimp : 3 / Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (d : ℝ)) =
          3 * Real.sqrt (d : ℝ) := by field_simp
      linarith
    have hgt' : ε < (d : ℝ)⁻¹ * x - 1 := by
      have h1 : (3 * Real.sqrt (d : ℝ)) / (d : ℝ) < (x - (d : ℝ)) / (d : ℝ) :=
        div_lt_div_of_pos_right hgt hd_pos
      have hl : (3 * Real.sqrt (d : ℝ)) / (d : ℝ) = ε := by
        simp only [ε]
        have hsd : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
        have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
          Real.mul_self_sqrt hd_pos.le
        field_simp [hsd]
        linarith
      have hr : (x - (d : ℝ)) / (d : ℝ) = (d : ℝ)⁻¹ * x - 1 := by field_simp [hd_pos.ne']
      linarith
    exact lt_of_lt_of_le hgt' (le_abs_self _)
  have hport1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (tendsto_sphereAvg_normSq d).tendsto hG_open
  rw [ProbabilityMeasure.coe_mk, map_normSq_scaledGaussianVec] at hport1
  have hlt1 : ENNReal.ofReal (2 * Real.exp (-9)) <
      atTop.liminf (fun k : ℕ ↦
        ((sphereSampleMeasure (Fin k) d).map (fun P ↦ ‖sphereAvg d k P‖ ^ 2)) G) :=
    hchi_G.trans_le (by simpa using hport1)
  have hev1 := Filter.eventually_lt_of_lt_liminf hlt1
  obtain ⟨k, hdk, hk_tail⟩ := ((Filter.eventually_gt_atTop d).and hev1).exists
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  refine ⟨d, k, inferInstance, starGraph k, ε, isOriented_starGraph k, hdk, hε_pos, hd_eps,
    starGraph_card k, ?_⟩
  rw [neg_mul, hdε2]
  rw [Measure.map_apply (by fun_prop) hG_open.measurableSet] at hk_tail
  have hmp := measurePreserving_dropZero d k
  have hmeas_normSq : Measurable
      (fun P : Fin k → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ ‖sphereAvg d k P‖ ^ 2) := by
    fun_prop
  have hmeas_pre : MeasurableSet
      ((fun P : Fin k → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ ‖sphereAvg d k P‖ ^ 2) ⁻¹' G) :=
    hmeas_normSq hG_open.measurableSet
  have heq_set :
      (fun (P : Fin (k + 1) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (j : Fin k) ↦ P j.succ) ⁻¹'
        ((fun P : Fin k → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ ‖sphereAvg d k P‖ ^ 2) ⁻¹' G) =
      {P : Fin (k + 1) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        (k : ℝ) * ε < |‖randomProjection P (adjacencyMatrix (starGraph k))‖ ^ 2 - (k : ℝ)|} := by
    ext P
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, G, frobenius_norm_sq_starGraph_eq, sphereAvg,
      norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
      Real.sq_sqrt hk_pos.le]
    have hmul :
        |(k : ℝ)⁻¹ * ‖∑ j : Fin k, (P j.succ : EuclideanSpace ℝ (Fin d))‖ ^ 2 - 1| =
          |‖∑ j : Fin k, (P j.succ : EuclideanSpace ℝ (Fin d))‖ ^ 2 - (k : ℝ)| / (k : ℝ) := by
      have hrew :
          (k : ℝ)⁻¹ * ‖∑ j : Fin k, (P j.succ : EuclideanSpace ℝ (Fin d))‖ ^ 2 - 1 =
            (‖∑ j : Fin k, (P j.succ : EuclideanSpace ℝ (Fin d))‖ ^ 2 - (k : ℝ)) / (k : ℝ) := by
        field_simp [hk_pos.ne']
      rw [hrew, abs_div, abs_of_pos hk_pos]
    rw [hmul, lt_div_iff₀ hk_pos, mul_comm]
  have henn : ENNReal.ofReal (2 * Real.exp (-9)) <
      sphereSampleMeasure (Fin (k + 1)) d
        {P | (k : ℝ) * ε <
          |‖randomProjection P (adjacencyMatrix (starGraph k))‖ ^ 2 - (k : ℝ)|} := by
    rw [← heq_set, hmp.measure_preimage hmeas_pre.nullMeasurableSet]
    exact hk_tail
  exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) (measure_ne_top _ _)).mp henn

end SelfNormAndCLT

section NormAndJLRefutations

/-- **Refutation of Theorem B.3 (`Thm:NormPreserve`, literal unsquared `eq11:sparseNormbound`,
`main.tex:435-439`)**: for every smallness threshold `ε₀ > 0`, there exist `d ≥ 1`, `m > d`,
simple, loopless, oriented graphs `E₁, E₂` with `‖A_{E₁} - A_{E₂}‖_F² = m`, and `0 < ε < ε₀`
violating the literal unsquared inequality `P(|‖π(G) - π(H)‖ - m| > m ε) ≤ 2 exp(-d ε²)`. -/
theorem refute_normPreserve_literal {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (d m : ℕ) (_ : NeZero d)
      (E₁ E₂ : Finset (Fin (m + 1) × Fin (m + 1))) (ε : ℝ),
      IsOriented E₁ ∧ IsOriented E₂ ∧ d < m ∧ 0 < ε ∧ ε < ε₀ ∧
      ‖adjacencyMatrix E₁ - adjacencyMatrix E₂‖ ^ 2 = (m : ℝ) ∧
      2 * Real.exp (-(d : ℝ) * ε ^ 2) <
      (sphereSampleMeasure (Fin (m + 1)) d).real
        {P | (m : ℝ) * ε <
          |‖randomProjection P (adjacencyMatrix E₁) -
              randomProjection P (adjacencyMatrix E₂)‖ - (m : ℝ)|} := by
  set ε : ℝ := min (ε₀ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hε₀) (by norm_num)
  have hε_lt : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀)
  have hε_le_half : ε ≤ 1 / 2 := min_le_right _ _
  set d : ℕ := Nat.ceil (2 / ε ^ 2) + 1
  have hd_pos : 0 < d := Nat.succ_pos _
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hd_ge : 2 / ε ^ 2 ≤ (d : ℝ) := by
    have h1 : 2 / ε ^ 2 ≤ (Nat.ceil (2 / ε ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 / ε ^ 2) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_succ _
    exact h1.trans h2
  have hdε2 : (2 : ℝ) ≤ (d : ℝ) * ε ^ 2 := by
    have := (div_le_iff₀ (sq_pos_of_pos hε_pos)).mp hd_ge
    linarith
  set m : ℕ := max (d + 1) 9
  have hdm : d < m := lt_of_lt_of_le (Nat.lt_succ_self d) (le_max_left _ _)
  have hm9 : 9 ≤ m := le_max_right _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  refine ⟨d, m, inferInstance, starGraph m, ∅, ε, isOriented_starGraph m, ?_, hdm, hε_pos,
    hε_lt, ?_, ?_⟩
  · rw [isOriented_iff]
    intro _ _ h; exact absurd h (Finset.notMem_empty _)
  · rw [frobenius_norm_sq_sub_adjacencyMatrix]
    simp [symmDiff_def, starGraph_card]
  · have hmean :
        ∫ P, ‖randomProjection P (adjacencyMatrix (starGraph m))‖ ^ 2
          ∂sphereSampleMeasure (Fin (m + 1)) d = (m : ℝ) := by
      have hgi := graphInner_randomProjection_mean (d := d)
        (E₁ := starGraph m) (E₂ := starGraph m)
        (isOriented_starGraph m).isLoopless
        (fun _ _ huv hvu ↦ (isOriented_starGraph m).not_rev huv hvu)
      simp_rw [graphInner_self_eq_frobenius_norm_sq] at hgi
      simpa [frobenius_norm_sq_adjacencyMatrix, starGraph_card] using hgi
    have h1me : (1 / 2 : ℝ) ≤ 1 - ε := by linarith
    set c : ℝ := ((1 - ε) * (m : ℝ)) ^ 2
    have hc_pos : 0 < c := by positivity
    set bad : Set (Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      {P | c ≤ ‖randomProjection P (adjacencyMatrix (starGraph m))‖ ^ 2}
    have hbad_meas : MeasurableSet bad :=
      measurableSet_le measurable_const
        (continuous_frobenius_norm_sq_randomProjection (starGraph m)).measurable
    have hint_norm : Integrable
        (fun P : Fin (m + 1) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          ‖randomProjection P (adjacencyMatrix (starGraph m))‖ ^ 2)
        (sphereSampleMeasure (Fin (m + 1)) d) :=
      (continuous_frobenius_norm_sq_randomProjection (starGraph m)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hmarkov :
        ENNReal.ofReal c * sphereSampleMeasure (Fin (m + 1)) d bad ≤ ENNReal.ofReal (m : ℝ) := by
      have hmk := mul_meas_ge_le_lintegral₀ hint_norm.aemeasurable.ennreal_ofReal (ENNReal.ofReal c)
      have hset_eq :
          {P | ENNReal.ofReal c ≤
            ENNReal.ofReal (‖randomProjection P (adjacencyMatrix (starGraph m))‖ ^ 2)} = bad := by
        ext P
        simp only [Set.mem_ofPred_eq, bad]
        exact ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)
      rw [hset_eq, ← ofReal_integral_eq_lintegral_ofReal hint_norm
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _), hmean] at hmk
      exact hmk
    have hbad_le : (sphereSampleMeasure (Fin (m + 1)) d).real bad ≤ 4 / 9 := by
      have hdiv : sphereSampleMeasure (Fin (m + 1)) d bad ≤ ENNReal.ofReal ((m : ℝ) / c) := by
        rw [ENNReal.ofReal_div_of_pos hc_pos, ENNReal.le_div_iff_mul_le
          (Or.inl (ENNReal.ofReal_pos.mpr hc_pos).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
        exact hmarkov
      have hle_enn : sphereSampleMeasure (Fin (m + 1)) d bad ≤ ENNReal.ofReal (4 / 9) := by
        refine hdiv.trans (ENNReal.ofReal_le_ofReal ?_)
        have hm9r : (9 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm9
        have hc_ge : (1 / 4 : ℝ) * (m : ℝ) ^ 2 ≤ c := by
          simp only [c, mul_pow]
          have hsq : (1 / 4 : ℝ) ≤ (1 - ε) ^ 2 := by nlinarith
          nlinarith [sq_nonneg (m : ℝ)]
        rw [div_le_iff₀ hc_pos]
        nlinarith
      exact (ENNReal.toReal_le_of_le_ofReal (by norm_num) hle_enn)
    have hgood_sub : badᶜ ⊆
        {P | (m : ℝ) * ε <
          |‖randomProjection P (adjacencyMatrix (starGraph m)) -
              randomProjection P (adjacencyMatrix (∅ : Finset (Fin (m + 1) × Fin (m + 1))))‖ -
            (m : ℝ)|} := by
      intro P hP
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, bad, c] at hP
      simp only [Set.mem_ofPred_eq, adjacencyMatrix_empty, randomProjection_zero, sub_zero]
      have hlt : ‖randomProjection P (adjacencyMatrix (starGraph m))‖ < (1 - ε) * (m : ℝ) := by
        by_contra hge
        push Not at hge
        have h1me_m : (0 : ℝ) ≤ (1 - ε) * (m : ℝ) := by nlinarith
        have hsq : ((1 - ε) * (m : ℝ)) ^ 2 ≤
            ‖randomProjection P (adjacencyMatrix (starGraph m))‖ ^ 2 := by
          nlinarith [norm_nonneg (randomProjection P (adjacencyMatrix (starGraph m)))]
        linarith
      have hneg : (m : ℝ) * ε <
          -(‖randomProjection P (adjacencyMatrix (starGraph m))‖ - (m : ℝ)) := by linarith
      exact lt_of_lt_of_le hneg (neg_le_abs _)
    have hcompl_ge : (5 / 9 : ℝ) ≤ (sphereSampleMeasure (Fin (m + 1)) d).real badᶜ := by
      rw [probReal_compl_eq_one_sub hbad_meas]
      linarith
    have hrhs_lt : (2 : ℝ) * Real.exp (-(d : ℝ) * ε ^ 2) < 5 / 9 := by
      have hexp1 : Real.exp (-(d : ℝ) * ε ^ 2) ≤ Real.exp (-2) :=
        Real.exp_le_exp.mpr (by linarith)
      have hexp2 : (4 : ℝ) < Real.exp 2 := by
        have h := two_lt_exp_one
        have hsq : (2 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith [Real.exp_pos 1]
        rw [← Real.exp_nat_mul] at hsq
        norm_num at hsq
        exact hsq
      have h2e : (2 : ℝ) * Real.exp (-2) < 1 / 2 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos 2)]
        linarith
      linarith
    exact (hrhs_lt.trans_le hcompl_ge).trans_le (measureReal_mono hgood_sub)

/-- **Refutation of Theorem B.3 (`Thm:NormPreserve`, corrected squared reading `eq12:JLBounds`,
`main.tex:435-449`) on simple, loopless, oriented graphs**: for every smallness threshold
`ε₀ > 0`, there exist `d ≥ 1`, `m > d`, simple, loopless, oriented graphs `E₁, E₂` with
`‖A_{E₁} - A_{E₂}‖_F² = m`, and `0 < ε < ε₀` violating
`P(|‖π(G) - π(H)‖² - m| > m ε) ≤ 2 exp(-d ε²)`. -/
theorem refute_normPreserve_squared {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (d m : ℕ) (_ : NeZero d)
      (E₁ E₂ : Finset (Fin (m + 1) × Fin (m + 1))) (ε : ℝ),
      IsOriented E₁ ∧ IsOriented E₂ ∧ d < m ∧ 0 < ε ∧ ε < ε₀ ∧
      ‖adjacencyMatrix E₁ - adjacencyMatrix E₂‖ ^ 2 = (m : ℝ) ∧
      2 * Real.exp (-(d : ℝ) * ε ^ 2) <
      (sphereSampleMeasure (Fin (m + 1)) d).real
        {P | (m : ℝ) * ε <
          |‖randomProjection P (adjacencyMatrix E₁) -
              randomProjection P (adjacencyMatrix E₂)‖ ^ 2 - (m : ℝ)|} := by
  obtain ⟨d, m, hd, E, ε, hori, hdm, hε_pos, hε_lt, hcard, hviol⟩ :=
    refute_selfNormPreserve_loopless_small_eps hε₀
  refine ⟨d, m, hd, E, ∅, ε, hori, ?_, hdm, hε_pos, hε_lt, ?_, ?_⟩
  · rw [isOriented_iff]
    intro _ _ h; exact absurd h (Finset.notMem_empty _)
  · rw [frobenius_norm_sq_sub_adjacencyMatrix]
    simp [symmDiff_def, hcard]
  · simpa [adjacencyMatrix_empty, randomProjection_zero] using hviol

/-- **Deterministic refutation of Theorem B.3 (`Thm:NormPreserve`, corrected squared reading) on
self-loop graphs**: for every `ε₀ > 0`, taking `E₁ = selfLoopGraph m` and `E₂ = ∅` gives `LHS = 1`
violating `2 exp(-d ε²)`. -/
theorem refute_normPreserve_squared_selfLoops {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (d m : ℕ) (_ : NeZero d) (E₁ E₂ : Finset (Fin m × Fin m)) (ε : ℝ),
      d < m ∧ 0 < ε ∧ ε < ε₀ ∧
      ‖adjacencyMatrix E₁ - adjacencyMatrix E₂‖ ^ 2 = (m : ℝ) ∧
      2 * Real.exp (-(d : ℝ) * ε ^ 2) <
      (sphereSampleMeasure (Fin m) d).real
        {P | (m : ℝ) * ε <
          |‖randomProjection P (adjacencyMatrix E₁) -
              randomProjection P (adjacencyMatrix E₂)‖ ^ 2 - (m : ℝ)|} := by
  obtain ⟨d, m, hd, E, ε, hdm, hε_pos, hε_lt, hcard, hviol⟩ :=
    refute_selfNormPreserve_selfLoops hε₀
  refine ⟨d, m, hd, E, ∅, ε, hdm, hε_pos, hε_lt, ?_, ?_⟩
  · rw [frobenius_norm_sq_sub_adjacencyMatrix]
    simp [symmDiff_def, hcard]
  · simpa [adjacencyMatrix_empty, randomProjection_zero] using hviol

/-- **Refutation of Theorem 7.1 (`Thm:JLGraph`, `eq13:JLInequality`, `main.tex:239-244`)**:
under the paper's Section 4 directed-graph definition (0-1 adjacency matrices, allowing self-loops),
for **every** family size `N ≥ 2`, **every** projection dimension `d ≥ 1`, and **every**
distortion parameter `ε > 0`, there exists a finite vertex set `Fin r` (`r > d`) and a family of
`N` directed graphs `E : Fin N → Finset (Fin r × Fin r)` (with distinct graphs) such that the
Johnson-Lindenstrauss inequality `eq13:JLInequality` fails for **every** realization of the random
projection codebook `P` (the JL event is empty and has probability `0`). -/
theorem refute_jlGraph (N : ℕ) (hN : 2 ≤ N) (d : ℕ) [NeZero d] (ε : ℝ) (hε : 0 < ε) :
    ∃ (r : ℕ) (E : Fin N → Finset (Fin r × Fin r)),
      d < r ∧ (∃ i j : Fin N, E i ≠ E j) ∧
      (∀ P : Fin r → sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ¬ ∀ i j : Fin N,
          (1 - ε) * ‖adjacencyMatrix (E i) - adjacencyMatrix (E j)‖ ^ 2 ≤
            ‖randomProjection P (adjacencyMatrix (E i)) -
              randomProjection P (adjacencyMatrix (E j))‖ ^ 2 ∧
          ‖randomProjection P (adjacencyMatrix (E i)) -
              randomProjection P (adjacencyMatrix (E j))‖ ^ 2 ≤
            (1 + ε) * ‖adjacencyMatrix (E i) - adjacencyMatrix (E j)‖ ^ 2) ∧
      (sphereSampleMeasure (Fin r) d).real
        {P | ∀ i j : Fin N,
          (1 - ε) * ‖adjacencyMatrix (E i) - adjacencyMatrix (E j)‖ ^ 2 ≤
            ‖randomProjection P (adjacencyMatrix (E i)) -
              randomProjection P (adjacencyMatrix (E j))‖ ^ 2 ∧
          ‖randomProjection P (adjacencyMatrix (E i)) -
              randomProjection P (adjacencyMatrix (E j))‖ ^ 2 ≤
            (1 + ε) * ‖adjacencyMatrix (E i) - adjacencyMatrix (E j)‖ ^ 2} = 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  set r : ℕ := Nat.floor ((1 + ε) * (d : ℝ)) + 1
  have hr_gt : (1 + ε) * (d : ℝ) < (r : ℝ) := by
    simpa [r] using Nat.lt_floor_add_one ((1 + ε) * (d : ℝ))
  have hdr : d < r := by
    have hlt : (d : ℝ) < (r : ℝ) := by nlinarith
    exact_mod_cast hlt
  have hr_pos : 0 < r := Nat.succ_pos _
  let E : Fin N → Finset (Fin r × Fin r) := fun i ↦ if i.1 = 1 then selfLoopGraph r else ∅
  have h0lt : 0 < N := by omega
  have h1lt : 1 < N := by omega
  have hE0 : E ⟨0, h0lt⟩ = ∅ := by simp [E]
  have hE1 : E ⟨1, h1lt⟩ = selfLoopGraph r := by simp [E]
  have hdist : ∃ i j : Fin N, E i ≠ E j := by
    refine ⟨⟨0, h0lt⟩, ⟨1, h1lt⟩, ?_⟩
    rw [hE0, hE1]
    intro heq
    have hc := congrArg Finset.card heq
    rw [Finset.card_empty, selfLoopGraph_card] at hc
    omega
  have hfail : ∀ P : Fin r → sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ¬ ∀ i j : Fin N,
        (1 - ε) * ‖adjacencyMatrix (E i) - adjacencyMatrix (E j)‖ ^ 2 ≤
          ‖randomProjection P (adjacencyMatrix (E i)) -
            randomProjection P (adjacencyMatrix (E j))‖ ^ 2 ∧
        ‖randomProjection P (adjacencyMatrix (E i)) -
            randomProjection P (adjacencyMatrix (E j))‖ ^ 2 ≤
          (1 + ε) * ‖adjacencyMatrix (E i) - adjacencyMatrix (E j)‖ ^ 2 := by
    intro P hJL
    have hupper := (hJL ⟨1, h1lt⟩ ⟨0, h0lt⟩).2
    rw [hE1, hE0, adjacencyMatrix_empty, sub_zero, randomProjection_zero, sub_zero,
      frobenius_norm_sq_adjacencyMatrix, selfLoopGraph_card] at hupper
    have hge := frobenius_norm_sq_selfLoops_ge (d := d) r P
    have hr_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
    have hstrict : (1 + ε) * (r : ℝ) < (r : ℝ) ^ 2 / (d : ℝ) := by
      rw [lt_div_iff₀ hd_pos]
      nlinarith
    linarith
  have hempty :
      {P : Fin r → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        ∀ i j : Fin N,
          (1 - ε) * ‖adjacencyMatrix (E i) - adjacencyMatrix (E j)‖ ^ 2 ≤
            ‖randomProjection P (adjacencyMatrix (E i)) -
              randomProjection P (adjacencyMatrix (E j))‖ ^ 2 ∧
          ‖randomProjection P (adjacencyMatrix (E i)) -
              randomProjection P (adjacencyMatrix (E j))‖ ^ 2 ≤
            (1 + ε) * ‖adjacencyMatrix (E i) - adjacencyMatrix (E j)‖ ^ 2} = ∅ := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact hfail P
  exact ⟨r, E, hdr, hdist, hfail, by rw [hempty, measureReal_empty]⟩

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness for the Appendix B and
Section 7.2 refutations: `disjointLeftGraph 4` and `disjointRightGraph 4` on `Fin 16` are
non-empty simple, loopless, oriented graphs with 16 edges each, zero shared edges, and zero
one-vertex-sharing edge pairs; `starGraph 4` on `Fin 5` is a non-empty simple, loopless, oriented
graph with `d = 2 < 4` edges and `‖A_{S₄} - A_∅‖_F² = 4`; and `selfLoopGraph 4` on `Fin 4` has
4 self-loops with `d = 2 < 4`. -/
theorem standingHypotheses_jl_nonvacuity :
    IsOriented (disjointLeftGraph 4) ∧
    IsOriented (disjointRightGraph 4) ∧
    (disjointLeftGraph 4).card = 16 ∧
    (disjointRightGraph 4).card = 16 ∧
    (disjointLeftGraph 4 ∩ disjointRightGraph 4).card = 0 ∧
    sharedOneVertexCount (disjointLeftGraph 4) (disjointRightGraph 4) = 0 ∧
    IsOriented (starGraph 4) ∧
    (starGraph 4).card = 4 ∧
    ‖adjacencyMatrix (starGraph 4) -
      adjacencyMatrix (∅ : Finset (Fin 5 × Fin 5))‖ ^ 2 = (4 : ℝ) ∧
    (selfLoopGraph 4).card = 4 ∧
    (2 : ℕ) < 4 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := disjointBipartitePair_props 4
  refine ⟨h1, h2, by norm_num [h3], by norm_num [h4], h5, h6,
    isOriented_starGraph 4, starGraph_card 4, ?_, selfLoopGraph_card 4, by decide⟩
  rw [frobenius_norm_sq_sub_adjacencyMatrix]
  simp [symmDiff_def, starGraph_card]

end NormAndJLRefutations

end Papers.arxiv_2309_01360
