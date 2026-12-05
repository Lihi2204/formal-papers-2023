module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philip Kennerberg and Ernst C. Wit, "Optimal worst-risk minimization in structural equation models
with random coefficients", arXiv:2307.15350 (v1), https://arxiv.org/abs/2307.15350. Original paper
copyright (c) 2023 Philip Kennerberg and Ernst C. Wit, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_15350/README.md. -/

public import Mathlib.Analysis.Convex.Caratheodory
public import Papers.arxiv_2307_15350.Estimation
public import Papers.arxiv_2307_15350.PencilGenericity
public import Papers.arxiv_2307_15350.RealRoots

import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

/-!
# Carathéodory KKT Conditions, Quadratic Lagrange Multipliers, and Open Pair Regularity

Formalization of the finite active-set KKT condition (`kkt_caratheodory_of_isMinOn`), the exact
elementary Lagrange multiplier theorem on quadratic level sets
(`lagrange_multiplier_exists_of_isMinOn_eq`), critical-point incompatibility polynomials
(`detDiffPoly`, `critIncompatPoly`), the combined pair null set `pairFullNullSet`, open
persistence of pair regularity (`eventually_isRegularPairParam`), and candidate reduction along
intersecting risks (`lagrange_pair_candidate_mem_sortedRealRoots`) for Kennerberg and Wit
(2023), *Optimal worst-risk minimization in structural equation models with random coefficients*
(`arXiv:2307.15350v1`).

## Main declarations

- **KKT and Lagrange multipliers**: `kkt_caratheodory_of_isMinOn`,
  `lagrange_multiplier_exists_of_isMinOn_eq`.
- **Critical incompatibility and pair regularity**: `diffCovMatrixPoly`, `diffCrossVecPoly`,
  `detDiffPoly`, `critIncompatPoly`, `IsRegularPairParam`, `pairFullNullSet`,
  `measurableSet_pairFullNullSet`, `volume_pairFullNullSet`,
  `isRegularPairParam_of_notMem_pairFullNullSet`, `eventually_isRegularPairParam`,
  `lagrange_pair_candidate_mem_sortedRealRoots`.

## Source correspondence

From `arXiv_version.tex` (`arXiv:2307.15350v1`):
- Appendix A, Theorem 1 Part 2, Steps 1–5 (lines 907–1061):
  `kkt_caratheodory_of_isMinOn`, `lagrange_multiplier_exists_of_isMinOn_eq`, `pairFullNullSet`,
  `eventually_isRegularPairParam`, `lagrange_pair_candidate_mem_sortedRealRoots`.

## Formalization Notes

- For $k \ge 3$ or $\tau \neq 0$, KKT active sets can have size $3 \le p + 1$ or non-Lagrange
  pairwise intersection points when $\tau \neq 0$; `kkt_caratheodory_of_isMinOn` captures the exact
  active-set geometry (`S.card ≤ p + 1`) underlying both the $k \le 2$ constructive reduction and
  higher-$k$ counterexamples.
-/

@[expose] public section

namespace Papers.arxiv_2307_15350

open Filter MeasureTheory Matrix Polynomial ProbabilityTheory
open scoped Topology

/-! ### Carathéodory KKT Active-Set Characterization -/

section CaratheodoryKKT

variable {p k : ℕ}

/-- **Carathéodory KKT condition for minimax quadratic forms**: at any minimizer `β*` of
`f(β) = max_{1 ≤ i ≤ k} h_i(β)`, there exists a nonempty active subset `S ⊆ Fin k` with
`S.card ≤ p + 1` such that `h_i(β*) = f(β*)` for all `i ∈ S` and
`0 ∈ conv{∇h_i(β*) : i ∈ S}` (where `∇h_i(β*) = 2 (H_i β* - b_i)`). -/
theorem kkt_caratheodory_of_isMinOn (hk : 0 < k) (θ : Fin k → EnvParam p) {β_star : Fin p → ℝ}
    (hmin : IsMinOn (fun β ↦ Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      (fun i ↦ quadFormOfEnvParam (θ i) β)) Set.univ β_star) :
    ∃ S : Finset (Fin k), S.Nonempty ∧ S.card ≤ p + 1 ∧
      (∀ i ∈ S, quadFormOfEnvParam (θ i) β_star =
        Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun j ↦ quadFormOfEnvParam (θ j) β_star) ∧
      (0 : Fin p → ℝ) ∈ convexHull ℝ
        ((fun i ↦ (2 : ℝ) • (symMatrixOf (θ i) *ᵥ β_star - crossVecOf (θ i))) ''
          (S : Set (Fin k))) := by
  classical
  let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let f : (Fin p → ℝ) → ℝ := fun β ↦ Finset.univ.sup' hne fun i ↦ quadFormOfEnvParam (θ i) β
  let g : Fin k → Fin p → ℝ := fun i ↦ (2 : ℝ) • (symMatrixOf (θ i) *ᵥ β_star - crossVecOf (θ i))
  let active : Finset (Fin k) :=
    Finset.univ.filter fun i ↦ quadFormOfEnvParam (θ i) β_star = f β_star
  have hactive_ne : active.Nonempty := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne fun i ↦ quadFormOfEnvParam (θ i) β_star
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀.symm⟩⟩
  have h0_mem : (0 : Fin p → ℝ) ∈ convexHull ℝ (g '' (active : Set (Fin k))) := by
    by_contra hnot
    let K : Set (Fin p → ℝ) := convexHull ℝ (g '' (active : Set (Fin k)))
    have hK_fin : (g '' (active : Set (Fin k))).Finite := active.finite_toSet.image g
    have hK_comp : IsCompact K := by
      simpa only [K] using hK_fin.isCompact_convexHull (𝕜 := ℝ)
    have hK_ne : K.Nonempty := (hactive_ne.to_set.image g).convexHull (𝕜 := ℝ)
    let normSq : (Fin p → ℝ) → ℝ := fun x ↦ ∑ r : Fin p, x r ^ 2
    have hcont_ns : Continuous normSq := by dsimp [normSq]; fun_prop
    obtain ⟨d, hd_mem, hd_min⟩ := hK_comp.exists_isMinOn hK_ne hcont_ns.continuousOn
    have hd_ne : d ≠ 0 := fun h ↦ hnot (h ▸ hd_mem)
    have hd_pos : 0 < normSq d := by
      obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hd_ne
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hr₀)
        (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r₀))
    have hgrad_pos : ∀ i ∈ active, normSq d ≤ d ⬝ᵥ g i := fun i hi ↦ by
      have hi_K : g i ∈ K := subset_convexHull ℝ _ ⟨i, hi, rfl⟩
      have hseg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : (1 - t) • d + t • g i ∈ K :=
        (convex_convexHull ℝ _).segment_subset hd_mem hi_K ⟨1 - t, t, by linarith [ht.2], ht.1,
          sub_add_cancel 1 t, rfl⟩
      have hexp (t : ℝ) : normSq ((1 - t) • d + t • g i) =
          normSq d + 2 * t * (d ⬝ᵥ (g i - d)) + t ^ 2 * normSq (g i - d) := by
        have heq : (1 - t) • d + t • g i = d + t • (g i - d) := by
          ext r; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
        rw [heq]
        simp only [normSq, dotProduct, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      have hineq (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
          0 ≤ 2 * (d ⬝ᵥ (g i - d)) + t * normSq (g i - d) := by
        have hm := hd_min (hseg t ⟨ht0.le, ht1⟩)
        change normSq d ≤ normSq ((1 - t) • d + t • g i) at hm
        rw [hexp t] at hm
        have hpos_mul : 0 ≤ t * (2 * (d ⬝ᵥ (g i - d)) + t * normSq (g i - d)) := by linarith
        exact nonneg_of_mul_nonneg_right hpos_mul ht0
      have hdg : 0 ≤ d ⬝ᵥ (g i - d) := by
        by_contra hneg
        have hneg' : d ⬝ᵥ (g i - d) < 0 := lt_of_not_ge hneg
        let t₀ : ℝ := min (1 : ℝ) (-(d ⬝ᵥ (g i - d)) / (normSq (g i - d) + 1))
        have hns_nn : 0 ≤ normSq (g i - d) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have ht₀_pos : 0 < t₀ := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
        have ht₀_le : t₀ ≤ -(d ⬝ᵥ (g i - d)) / (normSq (g i - d) + 1) := min_le_right _ _
        have hm := hineq t₀ ht₀_pos (min_le_left _ _)
        have hprod : t₀ * normSq (g i - d) ≤ -(d ⬝ᵥ (g i - d)) := by
          have h1 := mul_le_mul_of_nonneg_right ht₀_le (by linarith : 0 ≤ normSq (g i - d) + 1)
          rw [div_mul_cancel₀ _ (by linarith)] at h1
          have h2 : t₀ * normSq (g i - d) ≤ t₀ * (normSq (g i - d) + 1) := by linarith
          exact h2.trans h1
        linarith
      have hdd : d ⬝ᵥ d = normSq d := by
        simp only [dotProduct, normSq]; exact Finset.sum_congr rfl fun r _ ↦ (sq (d r)).symm
      rw [dotProduct_sub, hdd] at hdg; linarith
    have hquad_exp (i : Fin k) (δ : ℝ) :
        quadFormOfEnvParam (θ i) (β_star - δ • d) =
          quadFormOfEnvParam (θ i) β_star - δ * (d ⬝ᵥ g i) +
            δ ^ 2 * (d ⬝ᵥ (symMatrixOf (θ i) *ᵥ d)) := by
      have hsym : (symMatrixOf (θ i)).IsSymm := symMatrixOf_isSymm (θ i)
      have hd_sym : d ⬝ᵥ (symMatrixOf (θ i) *ᵥ β_star) = β_star ⬝ᵥ (symMatrixOf (θ i) *ᵥ d) := by
        rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym.eq, dotProduct_comm]
      simp only [quadFormOfEnvParam_def, g, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub,
        dotProduct_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul, hd_sym,
        dotProduct_comm (crossVecOf (θ i)) d]
      ring
    have hless : ∀ i : Fin k, ∃ δ_i > 0, ∀ δ : ℝ, 0 < δ → δ < δ_i →
        quadFormOfEnvParam (θ i) (β_star - δ • d) < f β_star := fun i ↦ by
      by_cases hi : i ∈ active
      · let c_i := |d ⬝ᵥ (symMatrixOf (θ i) *ᵥ d)| + 1
        refine ⟨normSq d / c_i, div_pos hd_pos (by positivity), fun δ hδ0 hδi ↦ ?_⟩
        rw [hquad_exp i δ, (Finset.mem_filter.mp hi).2]
        have h1 : δ * (d ⬝ᵥ (symMatrixOf (θ i) *ᵥ d)) < normSq d := by
          have hlt := (lt_div_iff₀ (by positivity : 0 < c_i)).mp hδi
          exact (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (by linarith)) hδ0.le).trans_lt
            hlt
        have h2 : δ ^ 2 * (d ⬝ᵥ (symMatrixOf (θ i) *ᵥ d)) < δ * normSq d := by
          rw [sq, mul_assoc]; exact mul_lt_mul_of_pos_left h1 hδ0
        linarith [mul_le_mul_of_nonneg_left (hgrad_pos i hi) hδ0.le]
      · have hlt_i : quadFormOfEnvParam (θ i) β_star < f β_star :=
          lt_of_le_of_ne
            (Finset.le_sup' (fun j ↦ quadFormOfEnvParam (θ j) β_star) (Finset.mem_univ i))
            fun heq ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
        let gap := f β_star - quadFormOfEnvParam (θ i) β_star
        let B_i := |d ⬝ᵥ g i| + |d ⬝ᵥ (symMatrixOf (θ i) *ᵥ d)| + 1
        refine ⟨min 1 (gap / (2 * B_i)), lt_min zero_lt_one (div_pos (by linarith) (by positivity)),
          fun δ hδ0 hδi ↦ ?_⟩
        have hδ1 : δ ≤ 1 := (hδi.trans_le (min_le_left _ _)).le
        have hδg : δ * B_i < gap / 2 := by
          have hlt := (lt_div_iff₀ (by positivity : 0 < 2 * B_i)).mp
            (hδi.trans_le (min_le_right _ _))
          linarith
        rw [hquad_exp i δ]
        have h3 : -δ * (d ⬝ᵥ g i) + δ ^ 2 * (d ⬝ᵥ (symMatrixOf (θ i) *ᵥ d)) ≤ δ * B_i := by
          have hsq : δ ^ 2 ≤ δ := by nlinarith
          have ha := neg_le_abs (d ⬝ᵥ g i)
          have hb := le_abs_self (d ⬝ᵥ (symMatrixOf (θ i) *ᵥ d))
          nlinarith [abs_nonneg (d ⬝ᵥ g i), abs_nonneg (d ⬝ᵥ (symMatrixOf (θ i) *ᵥ d))]
        linarith
    choose δ_fun hδ_pos hδ_prop using hless
    let δ₀ : ℝ := (Finset.univ.inf' hne δ_fun) / 2
    have hδ₀_pos : 0 < δ₀ := half_pos ((Finset.lt_inf'_iff hne).mpr fun i _ ↦ hδ_pos i)
    have hf_lt : f (β_star - δ₀ • d) < f β_star := by
      rw [show f (β_star - δ₀ • d) =
          Finset.univ.sup' hne fun i ↦ quadFormOfEnvParam (θ i) (β_star - δ₀ • d) from rfl,
        Finset.sup'_lt_iff hne]
      intro i _
      have hle : Finset.univ.inf' hne δ_fun ≤ δ_fun i := Finset.inf'_le δ_fun (Finset.mem_univ i)
      exact hδ_prop i δ₀ hδ₀_pos (by dsimp only [δ₀]; linarith [hle, hδ_pos i])
    exact absurd (hmin (Set.mem_univ (β_star - δ₀ • d))) (not_le.mpr hf_lt)
  rw [_root_.convexHull_eq_union] at h0_mem
  simp only [Set.mem_iUnion, exists_prop] at h0_mem
  obtain ⟨t, ht_sub, ht_ind, h0_t⟩ := h0_mem
  have ht_ne : t.Nonempty := by
    rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
    exact ⟨0, h0_t⟩
  have ht_card : t.card ≤ p + 1 := by
    rw [← Fintype.card_coe t]
    calc Fintype.card ↥t ≤ Module.finrank ℝ ↥(vectorSpan ℝ (Set.range ((↑) : t → Fin p → ℝ))) + 1 :=
          ht_ind.card_le_finrank_succ
      _ ≤ Module.finrank ℝ (Fin p → ℝ) + 1 := Nat.add_le_add_right (Submodule.finrank_le _) 1
      _ = p + 1 := by simp [Fintype.card_fin]
  have hpre : ∀ v ∈ t, ∃ i ∈ active, g i = v := fun v hv ↦ by
    have hv' := ht_sub hv; simpa using hv'
  choose pre hpre_act hpre_eq using hpre
  let S : Finset (Fin k) := t.attach.image fun v ↦ pre v.1 v.2
  have hS_ne : S.Nonempty := by
    obtain ⟨v, hv⟩ := ht_ne
    exact ⟨pre v hv, Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩⟩
  have hS_card : S.card ≤ p + 1 :=
    (Finset.card_image_le.trans (by simp)).trans ht_card
  have hS_act : ∀ i ∈ S, quadFormOfEnvParam (θ i) β_star = f β_star := fun i hi ↦ by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_filter.mp (hpre_act v.1 v.2)).2
  have hS_img : (t : Set (Fin p → ℝ)) ⊆ g '' (S : Set (Fin k)) := fun v hv ↦
    ⟨pre v hv, Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩, hpre_eq v hv⟩
  exact ⟨S, hS_ne, hS_card, hS_act, convexHull_mono hS_img h0_t⟩

end CaratheodoryKKT

/-! ### Elementary Quadratic Lagrange Multiplier Theorem -/

section QuadraticLagrange

private lemma quad_rem_lt_zero {t c C₁ u₁v Gww Gwv Gvv wsq : ℝ}
    (ht_pos : 0 < t) (ht_le_one : t ≤ 1) (hw_pos : 0 < wsq)
    (hc_abs : |c| ≤ C₁ * t ^ 2) (hC₁ : 0 ≤ C₁)
    (ht_rem : t ≤ wsq / (2 * C₁ * |u₁v| + |Gww| + 2 * C₁ * |Gwv| + C₁ ^ 2 * |Gvv| + 1)) :
    -2 * t * wsq + 2 * c * u₁v + t ^ 2 * Gww - 2 * t * c * Gwv + c ^ 2 * Gvv < 0 := by
  let M_rem := 2 * C₁ * |u₁v| + |Gww| + 2 * C₁ * |Gwv| + C₁ ^ 2 * |Gvv|
  have h1 : 2 * c * u₁v ≤ 2 * C₁ * |u₁v| * t ^ 2 := by
    calc 2 * c * u₁v ≤ |2 * c * u₁v| := le_abs_self _
      _ = 2 * |c| * |u₁v| := by rw [abs_mul, abs_mul, abs_of_pos two_pos]
      _ ≤ 2 * (C₁ * t ^ 2) * |u₁v| := by gcongr
      _ = 2 * C₁ * |u₁v| * t ^ 2 := by ring
  have h2 : t ^ 2 * Gww ≤ |Gww| * t ^ 2 := by
    rw [mul_comm (|Gww|)]; exact mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
  have h3 : -2 * t * c * Gwv ≤ 2 * C₁ * |Gwv| * t ^ 2 := by
    calc -2 * t * c * Gwv ≤ |-(2 * t * c * Gwv)| := by
          simpa [mul_assoc] using le_abs_self (-2 * t * c * Gwv)
      _ = 2 * t * |c| * |Gwv| := by
          rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos ht_pos]
      _ ≤ 2 * t * (C₁ * t ^ 2) * |Gwv| := by gcongr
      _ = (2 * C₁ * |Gwv| * t ^ 2) * t := by ring
      _ ≤ (2 * C₁ * |Gwv| * t ^ 2) * 1 := mul_le_mul_of_nonneg_left ht_le_one (by positivity)
      _ = 2 * C₁ * |Gwv| * t ^ 2 := mul_one _
  have h4 : c ^ 2 * Gvv ≤ C₁ ^ 2 * |Gvv| * t ^ 2 := by
    have hc2 : c ^ 2 ≤ (C₁ * t ^ 2) ^ 2 := by
      rw [← sq_abs c]; exact pow_le_pow_left₀ (abs_nonneg _) hc_abs 2
    have ht4 : t ^ 4 ≤ t ^ 2 := by
      have ht2 : t ^ 2 ≤ 1 := by nlinarith
      calc t ^ 4 = t ^ 2 * t ^ 2 := by ring
        _ ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left ht2 (sq_nonneg t)
        _ = t ^ 2 := mul_one _
    calc c ^ 2 * Gvv ≤ c ^ 2 * |Gvv| := mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
      _ ≤ (C₁ * t ^ 2) ^ 2 * |Gvv| := by gcongr
      _ = C₁ ^ 2 * |Gvv| * t ^ 4 := by ring
      _ ≤ C₁ ^ 2 * |Gvv| * t ^ 2 := by gcongr
  have hrem : M_rem * t < wsq := by
    have hlt1 : t * (M_rem + 1) ≤ wsq :=
      (le_div_iff₀ (by positivity : 0 < M_rem + 1)).mp ht_rem
    nlinarith [ht_pos]
  have hsub : -2 * t * wsq + 2 * c * u₁v + t ^ 2 * Gww - 2 * t * c * Gwv + c ^ 2 * Gvv ≤
      -2 * t * wsq + M_rem * t ^ 2 := by
    dsimp [M_rem]; linarith
  have hlt2 : -2 * t * wsq + M_rem * t ^ 2 < 0 := by nlinarith [ht_pos, hw_pos, hrem]
  exact lt_of_le_of_lt hsub hlt2

/-- **Elementary quadratic equality-constrained Lagrange multiplier theorem**: if `β*` minimizes
the left quadratic risk `quadFormOfEnvParam (pairLeft θ)` over the intersection locus
`{β | quadRiskDiffAt θ β = 0}` (with `quadRiskDiffAt θ β* = 0`), and the constraint gradient
`ΔG β* - Δb ≠ 0`, then there exists a Lagrange multiplier `λ : ℝ` such that
`M(λ) β* = C(λ)`. -/
theorem lagrange_multiplier_exists_of_isMinOn_eq {p : ℕ} (θ : PairParam p)
    {β_star : Fin p → ℝ} (hfeas : quadRiskDiffAt θ β_star = 0)
    (hmin : IsMinOn (quadFormOfEnvParam (pairLeft θ)) {β | quadRiskDiffAt θ β = 0} β_star)
    (hreg : (symMatrixOf (pairLeft θ) - symMatrixOf (pairRight θ)) *ᵥ β_star -
      (crossVecOf (pairLeft θ) - crossVecOf (pairRight θ)) ≠ 0) :
    ∃ lam : ℝ, affineCovMatrixAt θ lam *ᵥ β_star = affineTargetVecAt θ lam := by
  let G₁ := symMatrixOf (pairLeft θ)
  let G₂ := symMatrixOf (pairRight θ)
  let b₁ := crossVecOf (pairLeft θ)
  let b₂ := crossVecOf (pairRight θ)
  let ΔG := G₁ - G₂
  let Δb := b₁ - b₂
  have hG₁_sym : G₁.IsSymm := symMatrixOf_isSymm (pairLeft θ)
  have hΔG_sym : ΔG.IsSymm := hG₁_sym.sub (symMatrixOf_isSymm (pairRight θ))
  let u₁ : Fin p → ℝ := G₁ *ᵥ β_star - b₁
  let v : Fin p → ℝ := ΔG *ᵥ β_star - Δb
  have hv_ne : v ≠ 0 := hreg
  have hv_sq_pos : 0 < v ⬝ᵥ v := by
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hv_ne
    rw [dotProduct]
    exact lt_of_lt_of_le (mul_self_pos.mpr hr₀)
      (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ r₀))
  let lam₀ : ℝ := (u₁ ⬝ᵥ v) / (v ⬝ᵥ v)
  let w : Fin p → ℝ := u₁ - lam₀ • v
  have h_mult : ∀ lam : ℝ, u₁ = lam • v →
      affineCovMatrixAt θ lam *ᵥ β_star = affineTargetVecAt θ lam := fun lam hlam ↦ by
    rw [affineCovMatrixAt_def, affineCovMatrix_def, affineTargetVecAt_def, affineTargetVec_def,
      sub_mulVec, smul_mulVec]
    have heq := congrArg (· + b₁ - lam • Δb) hlam
    ext i
    have hi := congrFun heq i
    simp only [u₁, v, ΔG, Δb, G₁, G₂, b₁, b₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at hi ⊢
    linarith
  by_cases hw : w = 0
  · exact ⟨lam₀, h_mult lam₀ (sub_eq_zero.mp hw)⟩
  · exfalso
    have hw_sq_pos : 0 < w ⬝ᵥ w := by
      obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hw
      rw [dotProduct]
      exact lt_of_lt_of_le (mul_self_pos.mpr hr₀)
        (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (w j)) (Finset.mem_univ r₀))
    have hvw : v ⬝ᵥ w = 0 := by
      simp only [w, dotProduct_sub, dotProduct_smul, smul_eq_mul, lam₀,
        div_mul_cancel₀ _ hv_sq_pos.ne', dotProduct_comm v u₁, sub_self]
    have huw : u₁ ⬝ᵥ w = w ⬝ᵥ w := by
      rw [show u₁ = w + lam₀ • v from by simp [w], add_dotProduct, smul_dotProduct, smul_eq_mul,
        hvw, mul_zero, add_zero]
    have hquad_shift (θ₁ : EnvParam p) (β δ : Fin p → ℝ) :
        quadFormOfEnvParam θ₁ (β + δ) - quadFormOfEnvParam θ₁ β =
          2 * ((symMatrixOf θ₁ *ᵥ β - crossVecOf θ₁) ⬝ᵥ δ) +
            δ ⬝ᵥ (symMatrixOf θ₁ *ᵥ δ) := by
      have hsym := symMatrixOf_isSymm θ₁
      have hcross : δ ⬝ᵥ (symMatrixOf θ₁ *ᵥ β) = β ⬝ᵥ (symMatrixOf θ₁ *ᵥ δ) := by
        rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym.eq, dotProduct_comm]
      have h1 : (symMatrixOf θ₁ *ᵥ β) ⬝ᵥ δ = β ⬝ᵥ (symMatrixOf θ₁ *ᵥ δ) := by
        rw [dotProduct_comm, hcross]
      simp only [quadFormOfEnvParam_def, Matrix.mulVec_add, dotProduct_add, add_dotProduct,
        sub_dotProduct, h1, hcross, dotProduct_comm (crossVecOf θ₁) δ]
      ring
    have hdiff_shift (β δ : Fin p → ℝ) :
        quadRiskDiffAt θ (β + δ) - quadRiskDiffAt θ β =
          2 * ((ΔG *ᵥ β - Δb) ⬝ᵥ δ) + δ ⬝ᵥ (ΔG *ᵥ δ) := by
      have hcross : δ ⬝ᵥ (ΔG *ᵥ β) = β ⬝ᵥ (ΔG *ᵥ δ) := by
        rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hΔG_sym.eq, dotProduct_comm]
      have h1 : (ΔG *ᵥ β) ⬝ᵥ δ = β ⬝ᵥ (ΔG *ᵥ δ) := by rw [dotProduct_comm, hcross]
      rw [quadRiskDiffAt_def, quadRiskDiffAt_def, quadRiskDiff_def, quadRiskDiff_def]
      change (β + δ) ⬝ᵥ (ΔG *ᵥ (β + δ)) - 2 * (Δb ⬝ᵥ (β + δ)) +
          (targetSqOf (pairLeft θ) - targetSqOf (pairRight θ)) -
        (β ⬝ᵥ (ΔG *ᵥ β) - 2 * (Δb ⬝ᵥ β) +
          (targetSqOf (pairLeft θ) - targetSqOf (pairRight θ))) = _
      simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, sub_dotProduct, h1, hcross,
        dotProduct_comm Δb δ]
      ring
    let A : ℝ := v ⬝ᵥ (ΔG *ᵥ v)
    let K_vw : ℝ := w ⬝ᵥ (ΔG *ᵥ v)
    let C_ww : ℝ := w ⬝ᵥ (ΔG *ᵥ w)
    have hΔG_vw : v ⬝ᵥ (ΔG *ᵥ w) = K_vw := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hΔG_sym.eq, dotProduct_comm]
    have hg_formula (t c : ℝ) :
        quadRiskDiffAt θ (β_star + ((-t) • w + c • v)) =
          A * c ^ 2 + (2 * (v ⬝ᵥ v) - 2 * t * K_vw) * c + t ^ 2 * C_ww := by
      have hs := hdiff_shift β_star ((-t) • w + c • v)
      rw [hfeas, sub_zero] at hs
      rw [hs]
      change 2 * (v ⬝ᵥ ((-t) • w + c • v)) +
          ((-t) • w + c • v) ⬝ᵥ (ΔG *ᵥ ((-t) • w + c • v)) = _
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul,
        add_dotProduct, smul_dotProduct, smul_eq_mul, hvw, hΔG_vw]
      change 2 * (-t * 0 + c * (v ⬝ᵥ v)) +
          ((-t) * ((-t) * C_ww + c * K_vw) + c * ((-t) * K_vw + c * A)) = _
      ring
    let C₁ : ℝ := 2 * |C_ww| / (v ⬝ᵥ v)
    let u₁_v : ℝ := u₁ ⬝ᵥ v
    let G_ww : ℝ := w ⬝ᵥ (G₁ *ᵥ w)
    let G_wv : ℝ := w ⬝ᵥ (G₁ *ᵥ v)
    let G_vv : ℝ := v ⬝ᵥ (G₁ *ᵥ v)
    have hG₁_vw : v ⬝ᵥ (G₁ *ᵥ w) = G_wv := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hG₁_sym.eq, dotProduct_comm]
    let M_rem : ℝ := 2 * C₁ * |u₁_v| + |G_ww| + 2 * C₁ * |G_wv| + C₁ ^ 2 * |G_vv|
    let t : ℝ := min 1 (min ((v ⬝ᵥ v) / (2 * (|K_vw| + 1)))
      (min ((v ⬝ᵥ v) ^ 2 / (4 * |A| * |C_ww| + 1)) ((w ⬝ᵥ w) / (M_rem + 1))))
    have ht_pos : 0 < t :=
      lt_min zero_lt_one (lt_min (div_pos hv_sq_pos (by positivity))
        (lt_min (div_pos (pow_pos hv_sq_pos 2) (by positivity))
          (div_pos hw_sq_pos (by positivity))))
    have ht_le_one : t ≤ 1 := min_le_left _ _
    have ht_B : t ≤ (v ⬝ᵥ v) / (2 * (|K_vw| + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have ht_disc : t ≤ (v ⬝ᵥ v) ^ 2 / (4 * |A| * |C_ww| + 1) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have ht_rem : t ≤ (w ⬝ᵥ w) / (M_rem + 1) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    let B : ℝ := 2 * (v ⬝ᵥ v) - 2 * t * K_vw
    let C : ℝ := t ^ 2 * C_ww
    have hB_lb : v ⬝ᵥ v ≤ B := by
      have h1 : 2 * t * |K_vw| ≤ v ⬝ᵥ v := by
        have h2 := (le_div_iff₀ (by positivity : 0 < 2 * (|K_vw| + 1))).mp ht_B
        nlinarith [abs_nonneg K_vw, ht_pos]
      linarith [le_abs_self K_vw, mul_le_mul_of_nonneg_left (le_abs_self K_vw)
        (by positivity : 0 ≤ 2 * t)]
    have hdisc_nn : 0 ≤ B ^ 2 - 4 * A * C := by
      have hB2 : (v ⬝ᵥ v) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hv_sq_pos.le hB_lb 2
      have h4AC : |4 * A * C| ≤ (v ⬝ᵥ v) ^ 2 := by
        have ht2_le : t ^ 2 ≤ t := by nlinarith
        have h1 : t * (4 * |A| * |C_ww| + 1) ≤ (v ⬝ᵥ v) ^ 2 :=
          (le_div_iff₀ (by positivity : 0 < 4 * |A| * |C_ww| + 1)).mp ht_disc
        calc |4 * A * C| = t ^ 2 * (4 * |A| * |C_ww|) := by
              rw [show 4 * A * C = t ^ 2 * (4 * A * C_ww) by dsimp [C]; ring,
                abs_mul, abs_pow, abs_of_pos ht_pos, abs_mul, abs_mul, abs_of_pos (by norm_num)]
          _ ≤ t * (4 * |A| * |C_ww|) := mul_le_mul_of_nonneg_right ht2_le (by positivity)
          _ ≤ t * (4 * |A| * |C_ww| + 1) := by linarith
          _ ≤ (v ⬝ᵥ v) ^ 2 := h1
      linarith [le_abs_self (4 * A * C)]
    let S : ℝ := √(B ^ 2 - 4 * A * C)
    let D : ℝ := B + S
    have hD_ge : v ⬝ᵥ v ≤ D := le_trans hB_lb (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    have hD_pos : 0 < D := lt_of_lt_of_le hv_sq_pos hD_ge
    let c : ℝ := (-2 * C) / D
    have hquad_zero : A * c ^ 2 + B * c + C = 0 := by
      have hS2 : S ^ 2 = B ^ 2 - 4 * A * C := Real.sq_sqrt hdisc_nn
      have hnum : 4 * A * C - 2 * B * D + D ^ 2 = 0 := by dsimp [D]; nlinarith [hS2]
      calc A * c ^ 2 + B * c + C
          = C * (4 * A * C - 2 * B * D + D ^ 2) / D ^ 2 := by
            dsimp [c]; field_simp [hD_pos.ne']; ring
        _ = 0 := by rw [hnum, mul_zero, zero_div]
    have hc_feas : quadRiskDiffAt θ (β_star + ((-t) • w + c • v)) = 0 := by
      rw [hg_formula t c]; exact hquad_zero
    have hc_abs : |c| ≤ C₁ * t ^ 2 := by
      rw [show c = (-2 * C) / D from rfl, abs_div, abs_of_pos hD_pos, abs_mul, abs_neg,
        abs_of_pos two_pos]
      have hC_abs : |C| = t ^ 2 * |C_ww| := by
        dsimp [C]; rw [abs_mul, abs_pow, abs_of_pos ht_pos]
      rw [hC_abs]
      calc 2 * (t ^ 2 * |C_ww|) / D ≤ 2 * (t ^ 2 * |C_ww|) / (v ⬝ᵥ v) :=
            div_le_div_of_nonneg_left (by positivity) hv_sq_pos hD_ge
        _ = C₁ * t ^ 2 := by dsimp [C₁]; ring
    have hf_lt : quadFormOfEnvParam (pairLeft θ) (β_star + ((-t) • w + c • v)) <
        quadFormOfEnvParam (pairLeft θ) β_star := by
      have hfs := hquad_shift (pairLeft θ) β_star ((-t) • w + c • v)
      have hf_eq : quadFormOfEnvParam (pairLeft θ) (β_star + ((-t) • w + c • v)) -
          quadFormOfEnvParam (pairLeft θ) β_star =
          -2 * t * (w ⬝ᵥ w) + 2 * c * u₁_v + t ^ 2 * G_ww - 2 * t * c * G_wv + c ^ 2 * G_vv := by
        rw [hfs]
        change 2 * (u₁ ⬝ᵥ ((-t) • w + c • v)) +
          ((-t) • w + c • v) ⬝ᵥ (G₁ *ᵥ ((-t) • w + c • v)) = _
        simp only [dotProduct_add, dotProduct_smul, add_dotProduct, smul_dotProduct,
          Matrix.mulVec_add, Matrix.mulVec_smul, smul_eq_mul, huw, hG₁_vw]
        change 2 * (-t * (w ⬝ᵥ w) + c * u₁_v) +
          ((-t) * ((-t) * G_ww + c * G_wv) + c * ((-t) * G_wv + c * G_vv)) = _
        ring
      have hneg := quad_rem_lt_zero ht_pos ht_le_one hw_sq_pos hc_abs (by positivity) ht_rem
      linarith
    have hge := hmin (by simpa only [Set.mem_ofPred_eq] using hc_feas)
    exact absurd hf_lt (not_lt.mpr hge)

end QuadraticLagrange

/-! ### Critical-Point Incompatibility and Open Regularity of Environment Pairs -/

section PairRegularity

/-- Universal difference covariance matrix `G₁ - G₂` over `MvPolynomial (PairParamIdx p) ℝ`. -/
noncomputable def diffCovMatrixPoly (p : ℕ) :
    Matrix (Fin p) (Fin p) (MvPolynomial (PairParamIdx p) ℝ) :=
  Matrix.of fun i j ↦
    MvPolynomial.X (Sum.inl (Sum.inl (symIdxOf i j))) -
      MvPolynomial.X (Sum.inr (Sum.inl (symIdxOf i j)))

theorem diffCovMatrixPoly_def (p : ℕ) :
    diffCovMatrixPoly p = Matrix.of fun i j ↦
      MvPolynomial.X (Sum.inl (Sum.inl (symIdxOf i j))) -
        MvPolynomial.X (Sum.inr (Sum.inl (symIdxOf i j))) := rfl

/-- Universal difference cross-moment vector `b₁ - b₂` over `MvPolynomial (PairParamIdx p) ℝ`. -/
noncomputable def diffCrossVecPoly (p : ℕ) : Fin p → MvPolynomial (PairParamIdx p) ℝ :=
  fun i ↦ MvPolynomial.X (Sum.inl (Sum.inr (Sum.inl i))) -
    MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl i)))

theorem diffCrossVecPoly_def (p : ℕ) :
    diffCrossVecPoly p = fun i ↦ MvPolynomial.X (Sum.inl (Sum.inr (Sum.inl i))) -
      MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl i))) := rfl

/-- Universal determinant polynomial `det(G₁ - G₂)`. -/
noncomputable def detDiffPoly (p : ℕ) : MvPolynomial (PairParamIdx p) ℝ :=
  (diffCovMatrixPoly p).det

theorem detDiffPoly_def (p : ℕ) : detDiffPoly p = (diffCovMatrixPoly p).det := rfl

/-- Universal constraint-critical incompatibility polynomial
`det(G₁ - G₂) (c₁ - c₂) - (b₁ - b₂)ᵀ adj(G₁ - G₂) (b₁ - b₂)`. -/
noncomputable def critIncompatPoly (p : ℕ) : MvPolynomial (PairParamIdx p) ℝ :=
  detDiffPoly p *
      (MvPolynomial.X (Sum.inl (Sum.inr (Sum.inr ()))) -
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ())))) -
    ∑ i : Fin p, diffCrossVecPoly p i * ((diffCovMatrixPoly p).adjugate *ᵥ diffCrossVecPoly p) i

theorem critIncompatPoly_def (p : ℕ) :
    critIncompatPoly p = detDiffPoly p *
        (MvPolynomial.X (Sum.inl (Sum.inr (Sum.inr ()))) -
          MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ())))) -
      ∑ i : Fin p, diffCrossVecPoly p i *
        ((diffCovMatrixPoly p).adjugate *ᵥ diffCrossVecPoly p) i := rfl

private lemma eval_diffCovMatrixPoly {p : ℕ} (θ : PairParam p) :
    (MvPolynomial.eval θ).mapMatrix (diffCovMatrixPoly p) =
      symMatrixOf (pairLeft θ) - symMatrixOf (pairRight θ) := by
  ext i j
  simp [diffCovMatrixPoly_def, symMatrixOf_apply, pairLeft_def, pairRight_def]

private lemma eval_diffCrossVecPoly {p : ℕ} (θ : PairParam p) (i : Fin p) :
    MvPolynomial.eval θ (diffCrossVecPoly p i) =
      crossVecOf (pairLeft θ) i - crossVecOf (pairRight θ) i := by
  simp [diffCrossVecPoly_def, crossVecOf_apply, pairLeft_def, pairRight_def]

@[simp]
theorem eval_detDiffPoly {p : ℕ} (θ : PairParam p) :
    MvPolynomial.eval θ (detDiffPoly p) =
      (symMatrixOf (pairLeft θ) - symMatrixOf (pairRight θ)).det := by
  rw [detDiffPoly_def, RingHom.map_det, eval_diffCovMatrixPoly]

@[simp]
theorem eval_critIncompatPoly {p : ℕ} (θ : PairParam p) :
    MvPolynomial.eval θ (critIncompatPoly p) =
      (symMatrixOf (pairLeft θ) - symMatrixOf (pairRight θ)).det *
          (targetSqOf (pairLeft θ) - targetSqOf (pairRight θ)) -
        (crossVecOf (pairLeft θ) - crossVecOf (pairRight θ)) ⬝ᵥ
          ((symMatrixOf (pairLeft θ) - symMatrixOf (pairRight θ)).adjugate *ᵥ
            (crossVecOf (pairLeft θ) - crossVecOf (pairRight θ))) := by
  rw [critIncompatPoly_def, map_sub, map_mul, eval_detDiffPoly, map_sub, MvPolynomial.eval_X,
    MvPolynomial.eval_X, map_sum]
  congr 1
  · simp [targetSqOf_def, pairLeft_def, pairRight_def]
  · rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, eval_diffCrossVecPoly, Pi.sub_apply]
    congr 1
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, eval_diffCrossVecPoly, Pi.sub_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    change ((MvPolynomial.eval θ).mapMatrix (diffCovMatrixPoly p).adjugate) i j = _
    rw [RingHom.map_adjugate, eval_diffCovMatrixPoly]

theorem detDiffPoly_ne_zero (p : ℕ) : detDiffPoly p ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval (diagonalPairParam p)) h0
  have h1 : symMatrixOf (pairLeft (diagonalPairParam p)) -
      symMatrixOf (pairRight (diagonalPairParam p)) = 1 := by
    rw [diagonalPairParam_def]
    simp [Matrix.isSymm_diagonal, Matrix.IsSymm.sub]
  simp only [eval_detDiffPoly, h1, Matrix.det_one, map_zero] at hev
  norm_num at hev

theorem critIncompatPoly_ne_zero (p : ℕ) : critIncompatPoly p ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval (diagonalPairParam p)) h0
  have hG : symMatrixOf (pairLeft (diagonalPairParam p)) -
      symMatrixOf (pairRight (diagonalPairParam p)) = 1 := by
    rw [diagonalPairParam_def]
    simp [Matrix.isSymm_diagonal, Matrix.IsSymm.sub]
  have hb : crossVecOf (pairLeft (diagonalPairParam p)) -
      crossVecOf (pairRight (diagonalPairParam p)) = 0 := by
    rw [diagonalPairParam_def]; simp
  have hc : targetSqOf (pairLeft (diagonalPairParam p)) -
      targetSqOf (pairRight (diagonalPairParam p)) = -1 := by
    rw [diagonalPairParam_def]; simp; norm_num
  simp only [eval_critIncompatPoly, hG, hb, hc, Matrix.det_one, Matrix.adjugate_one,
    Matrix.one_mulVec, dotProduct_zero, sub_zero, mul_neg, mul_one, map_zero] at hev
  norm_num at hev

/-- When `eval θ (critIncompatPoly p) ≠ 0`, any point `β` with `quadRiskDiffAt θ β = 0`
has nonzero constraint gradient `(G₁ - G₂) β - (b₁ - b₂) ≠ 0`. -/
theorem diff_grad_ne_zero_of_quadRiskDiffAt_eq_zero {p : ℕ} {θ : PairParam p}
    (hcrit : MvPolynomial.eval θ (critIncompatPoly p) ≠ 0) {β : Fin p → ℝ}
    (hfeas : quadRiskDiffAt θ β = 0) :
    (symMatrixOf (pairLeft θ) - symMatrixOf (pairRight θ)) *ᵥ β -
      (crossVecOf (pairLeft θ) - crossVecOf (pairRight θ)) ≠ 0 := by
  intro hgrad
  let ΔG := symMatrixOf (pairLeft θ) - symMatrixOf (pairRight θ)
  let Δb := crossVecOf (pairLeft θ) - crossVecOf (pairRight θ)
  let Δc := targetSqOf (pairLeft θ) - targetSqOf (pairRight θ)
  have hGβ : ΔG *ᵥ β = Δb := sub_eq_zero.mp hgrad
  have hadj : ΔG.adjugate *ᵥ Δb = ΔG.det • β := by
    rw [← hGβ, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hfeas' : -(Δb ⬝ᵥ β) + Δc = 0 := by
    rw [quadRiskDiffAt_def, quadRiskDiff_def] at hfeas
    change β ⬝ᵥ (ΔG *ᵥ β) - 2 * (Δb ⬝ᵥ β) + Δc = 0 at hfeas
    rw [hGβ, dotProduct_comm β Δb] at hfeas
    linarith
  have hcrit0 : MvPolynomial.eval θ (critIncompatPoly p) = 0 := by
    rw [eval_critIncompatPoly]
    change ΔG.det * Δc - Δb ⬝ᵥ (ΔG.adjugate *ᵥ Δb) = 0
    rw [hadj, dotProduct_smul, smul_eq_mul]
    have hbc : Δb ⬝ᵥ β = Δc := by linarith
    rw [hbc]; ring
  exact hcrit hcrit0

/-- Regularity conditions on a pair parameter vector `θ : PairParam p` (`0 < p`) ensuring that:
`det M(λ)` has degree `p` and is separable; `M(λ) β = C(λ)` is inconsistent at every root of
`det M(λ) = 0`; `lagrangePolyAt θ` has degree `2p`, is separable, and has no common real root
with `det M(λ)`; `eval θ (detDiffPoly p) ≠ 0`; and `eval θ (critIncompatPoly p) ≠ 0`. -/
def IsRegularPairParam {p : ℕ} (hp : 0 < p) (θ : PairParam p) : Prop :=
  (detPencilAt θ).natDegree = p ∧
  (detPencilAt θ).Separable ∧
  (∀ lam : ℝ, (affineCovMatrixAt θ lam).det = 0 →
    (inconsistencyAt θ hp).eval lam ≠ 0 ∧
    ¬ ∃ β : Fin p → ℝ, affineCovMatrixAt θ lam *ᵥ β = affineTargetVecAt θ lam) ∧
  (lagrangePolyAt θ).natDegree = 2 * p ∧
  (lagrangePolyAt θ).Separable ∧
  (∀ lam : ℝ, (lagrangePolyAt θ).eval lam = 0 → (detPencilAt θ).eval lam ≠ 0) ∧
  MvPolynomial.eval θ (detDiffPoly p) ≠ 0 ∧
  MvPolynomial.eval θ (critIncompatPoly p) ≠ 0

theorem isRegularPairParam_iff {p : ℕ} (hp : 0 < p) (θ : PairParam p) :
    IsRegularPairParam hp θ ↔
      (detPencilAt θ).natDegree = p ∧
      (detPencilAt θ).Separable ∧
      (∀ lam : ℝ, (affineCovMatrixAt θ lam).det = 0 →
        (inconsistencyAt θ hp).eval lam ≠ 0 ∧
        ¬ ∃ β : Fin p → ℝ, affineCovMatrixAt θ lam *ᵥ β = affineTargetVecAt θ lam) ∧
      (lagrangePolyAt θ).natDegree = 2 * p ∧
      (lagrangePolyAt θ).Separable ∧
      (∀ lam : ℝ, (lagrangePolyAt θ).eval lam = 0 → (detPencilAt θ).eval lam ≠ 0) ∧
      MvPolynomial.eval θ (detDiffPoly p) ≠ 0 ∧
      MvPolynomial.eval θ (critIncompatPoly p) ≠ 0 := Iff.rfl

/-- Combined measurable Lebesgue-null exceptional set `pairFullNullSet p hp ⊆ PairParam p`
covering pencil degeneracy, critical inconsistency, Lagrange non-separability/coprimality, and
constraint-gradient incompatibility. -/
noncomputable def pairFullNullSet (p : ℕ) (hp : 0 < p) : Set (PairParam p) :=
  pencilNullSet p hp ∪
    (generic_pencil_inconsistent_on_det_zero p hp).choose ∪
    (generic_lagrangePoly_separable_and_coprime p).choose ∪
    {θ | MvPolynomial.eval θ (detDiffPoly p) = 0} ∪
    {θ | MvPolynomial.eval θ (critIncompatPoly p) = 0}

theorem pairFullNullSet_def (p : ℕ) (hp : 0 < p) :
    pairFullNullSet p hp =
      pencilNullSet p hp ∪
        (generic_pencil_inconsistent_on_det_zero p hp).choose ∪
        (generic_lagrangePoly_separable_and_coprime p).choose ∪
        {θ | MvPolynomial.eval θ (detDiffPoly p) = 0} ∪
        {θ | MvPolynomial.eval θ (critIncompatPoly p) = 0} := rfl

theorem measurableSet_pairFullNullSet (p : ℕ) (hp : 0 < p) :
    MeasurableSet (pairFullNullSet p hp) := by
  rw [pairFullNullSet_def]
  exact ((((measurableSet_pencilNullSet p hp).union
    (generic_pencil_inconsistent_on_det_zero p hp).choose_spec.1).union
    (generic_lagrangePoly_separable_and_coprime p).choose_spec.1).union
    (MvPolynomial.measurableSet_setOfPred_eval_eq_zero _)).union
    (MvPolynomial.measurableSet_setOfPred_eval_eq_zero _)

theorem volume_pairFullNullSet (p : ℕ) (hp : 0 < p) : volume (pairFullNullSet p hp) = 0 := by
  rw [pairFullNullSet_def]
  exact measure_union_null (measure_union_null (measure_union_null (measure_union_null
    (volume_pencilNullSet p hp)
    (generic_pencil_inconsistent_on_det_zero p hp).choose_spec.2.1)
    (generic_lagrangePoly_separable_and_coprime p).choose_spec.2.1)
    (MvPolynomial.volume_setOfPred_eval_eq_zero _ (detDiffPoly_ne_zero p)))
    (MvPolynomial.volume_setOfPred_eval_eq_zero _ (critIncompatPoly_ne_zero p))

theorem isRegularPairParam_of_notMem_pairFullNullSet {p : ℕ} (hp : 0 < p) {θ : PairParam p}
    (hθ : θ ∉ pairFullNullSet p hp) : IsRegularPairParam hp θ := by
  simp only [pairFullNullSet_def, Set.mem_union, Set.mem_ofPred_eq, not_or] at hθ
  rcases hθ with ⟨⟨⟨⟨hpen, hinc⟩, hlag⟩, hdet⟩, hcrit⟩
  have h1 := generic_pencil_rank_and_row_decomp hp hpen
  have h2 := (generic_pencil_inconsistent_on_det_zero p hp).choose_spec.2.2 θ hinc
  have h3 := (generic_lagrangePoly_separable_and_coprime p).choose_spec.2.2 θ hlag
  exact ⟨h1.1, h1.2.1, h2, h3.1, h3.2.1, h3.2.2, hdet, hcrit⟩

private lemma continuous_mvPoly_eval {ι : Type*} (Q : MvPolynomial ι ℝ) :
    Continuous (fun θ : ι → ℝ ↦ MvPolynomial.eval θ Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add hb
  | mul_X a i ha =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact ha.mul (continuous_apply i)

private lemma tendsto_coeff_map_mvPoly {ι : Type*} {l : Filter ι} {p : ℕ}
    (P : (MvPolynomial (PairParamIdx p) ℝ)[X]) {θ : PairParam p} {θ_n : ι → PairParam p}
    (htend : Tendsto θ_n l (𝓝 θ)) (u : ℕ) :
    Tendsto (fun n ↦ (P.map (MvPolynomial.eval (θ_n n))).coeff u) l
      (𝓝 ((P.map (MvPolynomial.eval θ)).coeff u)) := by
  simp only [Polynomial.coeff_map]
  exact (continuous_mvPoly_eval (P.coeff u)).continuousAt.tendsto.comp htend

private lemma continuous_affineCovMatrixAt_det {p : ℕ} :
    Continuous fun q : PairParam p × ℝ ↦ (affineCovMatrixAt q.1 q.2).det := by
  refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
  simp only [affineCovMatrixAt_def, affineCovMatrix_apply, symMatrixOf_apply, pairLeft_def,
    pairRight_def, Function.comp_apply]
  exact ((continuous_apply _).comp continuous_fst).sub
    (continuous_snd.mul (((continuous_apply _).comp continuous_fst).sub
      ((continuous_apply _).comp continuous_fst)))

private lemma continuous_eval_inconsistencyAt {p : ℕ} (hp : 0 < p) :
    Continuous fun q : PairParam p × ℝ ↦ (inconsistencyAt q.1 hp).eval q.2 := by
  simp only [eval_inconsistencyAt, Matrix.mulVec, dotProduct]
  have hterm (u : Fin p) : Continuous fun q : PairParam p × ℝ ↦
      (affineCovMatrixAt q.1 q.2).adjugate ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ u *
        affineTargetVecAt q.1 q.2 u := by
    refine Continuous.mul ?_ ?_
    · refine (Continuous.matrix_adjugate (continuous_matrix fun i j ↦ ?_)).matrix_elem _ _
      simp only [affineCovMatrixAt_def, affineCovMatrix_apply, symMatrixOf_apply, pairLeft_def,
        pairRight_def, Function.comp_apply]
      exact ((continuous_apply _).comp continuous_fst).sub
        (continuous_snd.mul (((continuous_apply _).comp continuous_fst).sub
          ((continuous_apply _).comp continuous_fst)))
    · simp only [affineTargetVecAt_def, affineTargetVec_apply, crossVecOf_apply, pairLeft_def,
        pairRight_def, Function.comp_apply]
      exact ((continuous_apply _).comp continuous_fst).sub
        (continuous_snd.mul (((continuous_apply _).comp continuous_fst).sub
          ((continuous_apply _).comp continuous_fst)))
  have hsum (s : Finset (Fin p)) : Continuous fun q : PairParam p × ℝ ↦
      ∑ u ∈ s, (affineCovMatrixAt q.1 q.2).adjugate ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ u *
        affineTargetVecAt q.1 q.2 u := by
    classical
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hterm a).add ih
  exact hsum Finset.univ

private lemma continuous_eval_detPencilAt {p : ℕ} :
    Continuous fun q : PairParam p × ℝ ↦ (detPencilAt q.1).eval q.2 := by
  simpa only [eval_detPencilAt] using continuous_affineCovMatrixAt_det (p := p)

private lemma eventually_nonvanishing_on_roots {ι : Type*} {l : Filter ι} {P_n : ι → ℝ[X]}
    {P : ℝ[X]} {m : ℕ} (hm : P.natDegree = m) (hP : P ≠ 0) (hsep : P.Separable)
    (hdeg : ∀ n, (P_n n).natDegree ≤ m)
    (htend_P : ∀ u ≤ m, Tendsto (fun n ↦ (P_n n).coeff u) l (𝓝 (P.coeff u)))
    {E : Type*} [TopologicalSpace E] {x₀ : E} {x_n : ι → E} (hx : Tendsto x_n l (𝓝 x₀))
    {F : E → ℝ → ℝ} (hF : Continuous (fun q : E × ℝ ↦ F q.1 q.2))
    (hF_ne : ∀ r : ℝ, P.IsRoot r → F x₀ r ≠ 0) :
    ∀ᶠ n in l, ∀ r : ℝ, (P_n n).IsRoot r → F (x_n n) r ≠ 0 := by
  have hsimple : ∀ r : ℝ, P.IsRoot r → P.derivative.eval r ≠ 0 := fun r hr ↦ by
    simpa using hsep.eval₂_derivative_ne_zero (RingHom.id ℝ) (by simpa [IsRoot.def] using hr)
  have heps_ex : ∀ u : Fin (sortedRealRoots P).length,
      ∃ (U : Set E) (ε_u : ℝ), U ∈ 𝓝 x₀ ∧ 0 < ε_u ∧
        ∀ y ∈ U, ∀ r ∈ Metric.ball ((sortedRealRoots P)[u.val]'u.isLt) ε_u, F y r ≠ 0 := by
    intro u
    let r_u := (sortedRealRoots P)[u.val]'u.isLt
    have hr_root : P.IsRoot r_u :=
      (mem_sortedRealRoots hP).mp (List.getElem_mem u.isLt)
    have hne_open : {q : E × ℝ | F q.1 q.2 ≠ 0} ∈ 𝓝 (x₀, r_u) :=
      (isOpen_ne_fun hF continuous_const).mem_nhds (hF_ne r_u hr_root)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hne_open
    obtain ⟨U, hU, V, hV, hUV⟩ := hne_open
    obtain ⟨ε_u, hε_u, hball⟩ := Metric.mem_nhds_iff.mp hV
    exact ⟨U, ε_u, hU, hε_u, fun y hy r hr ↦ hUV (Set.mk_mem_prod hy (hball hr))⟩
  choose U ε_u hU hε_u hne_UV using heps_ex
  let ε : ℝ := if h : 0 < (sortedRealRoots P).length
    then Finset.univ.inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ ε_u else 1
  have hε_pos : 0 < ε := by
    dsimp [ε]; split_ifs with h
    · exact (Finset.lt_inf'_iff _).mpr fun u _ ↦ hε_u u
    · exact zero_lt_one
  have hU_ev : ∀ᶠ n in l, ∀ u : Fin (sortedRealRoots P).length, x_n n ∈ U u :=
    ((eventually_all_finset (Finset.univ : Finset (Fin (sortedRealRoots P).length))).mpr
      fun u _ ↦ hx.eventually (hU u)).mono fun _ hn u ↦ hn u (Finset.mem_univ u)
  have hdeg_ev := eventually_natDegree_eq_of_tendsto_coeff hm hP hdeg htend_P
  have hroots_ev :=
    eventually_forall_sortedRealRoots_getElem_dist_lt hm hP hsimple hdeg htend_P hε_pos
  filter_upwards [hU_ev, hdeg_ev, hroots_ev] with n hnU ⟨_, hn_ne⟩ ⟨hlen, hdist⟩ r hr
  have hr_mem : r ∈ sortedRealRoots (P_n n) := (mem_sortedRealRoots hn_ne).mpr hr
  obtain ⟨u_nat, hu_lt, rfl⟩ := List.mem_iff_getElem.mp hr_mem
  have hu_len : u_nat < (sortedRealRoots P).length := hlen ▸ hu_lt
  let u : Fin (sortedRealRoots P).length := ⟨u_nat, hu_len⟩
  have hε_le : ε ≤ ε_u u := by
    dsimp [ε]
    have hpos : 0 < (sortedRealRoots P).length := Nat.zero_lt_of_lt hu_len
    rw [dite_eq_left hpos]
    exact Finset.inf'_le ε_u (Finset.mem_univ u)
  have hr_ball : (sortedRealRoots (P_n n))[u_nat]'hu_lt ∈
      Metric.ball ((sortedRealRoots P)[u_nat]'hu_len) (ε_u u) := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact (hdist u_nat hu_len).trans_le hε_le
  exact hne_UV u (x_n n) (hnU u) _ hr_ball

/-- **Openness / persistence of pair regularity**: if `θ` satisfies `IsRegularPairParam hp θ` and
`θ_n → θ` along filter `l`, then eventually `IsRegularPairParam hp (θ_n n)`. -/
theorem eventually_isRegularPairParam {ι : Type*} {l : Filter ι} {p : ℕ} (hp : 0 < p)
    {θ : PairParam p} (hθ : IsRegularPairParam hp θ) {θ_n : ι → PairParam p}
    (htend : Tendsto θ_n l (𝓝 θ)) :
    ∀ᶠ n in l, IsRegularPairParam hp (θ_n n) := by
  rcases hθ with ⟨hdet_deg, hdet_sep, hinc, hlag_deg, hlag_sep, hcop, hdetDiff, hcrit⟩
  have hdet_ne : detPencilAt θ ≠ 0 := hdet_sep.ne_zero
  have hlag_ne : lagrangePolyAt θ ≠ 0 := hlag_sep.ne_zero
  have hdet_poly_deg : (detPencilPoly p).natDegree = p := by
    refine le_antisymm (natDegree_detPencilPoly_le p) ?_
    calc p = (detPencilAt θ).natDegree := hdet_deg.symm
      _ = ((detPencilPoly p).map (MvPolynomial.eval θ)).natDegree := by rw [detPencilAt_def]
      _ ≤ (detPencilPoly p).natDegree := Polynomial.natDegree_map_le
  have hlag_poly_deg : (lagrangePoly p).natDegree = 2 * p := by
    refine le_antisymm (natDegree_lagrangePoly_le p) ?_
    calc 2 * p = (lagrangePolyAt θ).natDegree := hlag_deg.symm
      _ = ((lagrangePoly p).map (MvPolynomial.eval θ)).natDegree := by rw [lagrangePolyAt_def]
      _ ≤ (lagrangePoly p).natDegree := Polynomial.natDegree_map_le
  have hdet_lc : MvPolynomial.eval θ (detPencilPoly p).leadingCoeff ≠ 0 := by
    have h0 := Polynomial.leadingCoeff_ne_zero.mpr hdet_ne
    rw [Polynomial.leadingCoeff, hdet_deg, detPencilAt_def, Polynomial.coeff_map] at h0
    rwa [Polynomial.leadingCoeff, hdet_poly_deg]
  have hlag_lc : MvPolynomial.eval θ (lagrangePoly p).leadingCoeff ≠ 0 := by
    have h0 := Polynomial.leadingCoeff_ne_zero.mpr hlag_ne
    rw [Polynomial.leadingCoeff, hlag_deg, lagrangePolyAt_def, Polynomial.coeff_map] at h0
    rwa [Polynomial.leadingCoeff, hlag_poly_deg]
  have hdet_discr : MvPolynomial.eval θ (detPencilPoly p).discr ≠ 0 := by
    rw [detPencilAt_def] at hdet_sep
    exact ((detPencilPoly p).separable_map_iff_map_discr_ne_zero _ hdet_lc).mp hdet_sep
  have hlag_discr : MvPolynomial.eval θ (lagrangePoly p).discr ≠ 0 := by
    rw [lagrangePolyAt_def] at hlag_sep
    exact ((lagrangePoly p).separable_map_iff_map_discr_ne_zero _ hlag_lc).mp hlag_sep
  have hdet_deg_ev := eventually_natDegree_eq_of_tendsto_coeff hdet_deg hdet_ne
    (fun n ↦ natDegree_detPencilAt_le (θ_n n)) fun u _ ↦ by
      simpa only [detPencilAt_def] using tendsto_coeff_map_mvPoly (detPencilPoly p) htend u
  have hlag_deg_ev := eventually_natDegree_eq_of_tendsto_coeff hlag_deg hlag_ne
    (fun n ↦ natDegree_lagrangePolyAt_le (θ_n n)) fun u _ ↦ by
      simpa only [lagrangePolyAt_def] using tendsto_coeff_map_mvPoly (lagrangePoly p) htend u
  have hdet_discr_ev : ∀ᶠ n in l, MvPolynomial.eval (θ_n n) (detPencilPoly p).discr ≠ 0 :=
    ((continuous_mvPoly_eval (detPencilPoly p).discr).continuousAt.tendsto.comp
      htend).eventually_ne hdet_discr
  have hlag_discr_ev : ∀ᶠ n in l, MvPolynomial.eval (θ_n n) (lagrangePoly p).discr ≠ 0 :=
    ((continuous_mvPoly_eval (lagrangePoly p).discr).continuousAt.tendsto.comp
      htend).eventually_ne hlag_discr
  have hdetDiff_ev : ∀ᶠ n in l, MvPolynomial.eval (θ_n n) (detDiffPoly p) ≠ 0 :=
    ((continuous_mvPoly_eval (detDiffPoly p)).continuousAt.tendsto.comp
      htend).eventually_ne hdetDiff
  have hcrit_ev : ∀ᶠ n in l, MvPolynomial.eval (θ_n n) (critIncompatPoly p) ≠ 0 :=
    ((continuous_mvPoly_eval (critIncompatPoly p)).continuousAt.tendsto.comp
      htend).eventually_ne hcrit
  have hinc_ev := eventually_nonvanishing_on_roots (P_n := fun n ↦ detPencilAt (θ_n n))
    (F := fun θ' lam ↦ (inconsistencyAt θ' hp).eval lam)
    hdet_deg hdet_ne hdet_sep (fun n ↦ natDegree_detPencilAt_le (θ_n n))
    (fun u _ ↦ by
      simpa only [detPencilAt_def] using tendsto_coeff_map_mvPoly (detPencilPoly p) htend u)
    htend (continuous_eval_inconsistencyAt hp) fun r hr ↦ by
      rw [Polynomial.IsRoot.def, eval_detPencilAt] at hr
      exact (hinc r hr).1
  have hcop_ev := eventually_nonvanishing_on_roots (P_n := fun n ↦ lagrangePolyAt (θ_n n))
    (F := fun θ' lam ↦ (detPencilAt θ').eval lam)
    hlag_deg hlag_ne hlag_sep (fun n ↦ natDegree_lagrangePolyAt_le (θ_n n))
    (fun u _ ↦ by
      simpa only [lagrangePolyAt_def] using tendsto_coeff_map_mvPoly (lagrangePoly p) htend u)
    htend continuous_eval_detPencilAt fun r hr ↦ hcop r hr.eq_zero
  filter_upwards [hdet_deg_ev, hlag_deg_ev, hdet_discr_ev, hlag_discr_ev, hdetDiff_ev, hcrit_ev,
    hinc_ev, hcop_ev] with
      n ⟨hd_deg, hd_ne⟩ ⟨hl_deg, hl_ne⟩ hd_discr hl_discr hn_detDiff hn_crit hn_inc hn_cop
  have hd_lc : MvPolynomial.eval (θ_n n) (detPencilPoly p).leadingCoeff ≠ 0 := by
    have h0 := Polynomial.leadingCoeff_ne_zero.mpr hd_ne
    rw [Polynomial.leadingCoeff, hd_deg, detPencilAt_def, Polynomial.coeff_map] at h0
    rwa [Polynomial.leadingCoeff, hdet_poly_deg]
  have hl_lc : MvPolynomial.eval (θ_n n) (lagrangePoly p).leadingCoeff ≠ 0 := by
    have h0 := Polynomial.leadingCoeff_ne_zero.mpr hl_ne
    rw [Polynomial.leadingCoeff, hl_deg, lagrangePolyAt_def, Polynomial.coeff_map] at h0
    rwa [Polynomial.leadingCoeff, hlag_poly_deg]
  have hd_sep : (detPencilAt (θ_n n)).Separable := by
    rw [detPencilAt_def, (detPencilPoly p).separable_map_iff_map_discr_ne_zero _ hd_lc]
    exact hd_discr
  have hl_sep : (lagrangePolyAt (θ_n n)).Separable := by
    rw [lagrangePolyAt_def, (lagrangePoly p).separable_map_iff_map_discr_ne_zero _ hl_lc]
    exact hl_discr
  refine ⟨hd_deg, hd_sep, fun lam hdet_lam ↦ ?_, hl_deg, hl_sep, fun lam hlag_lam ↦ ?_,
    hn_detDiff, hn_crit⟩
  · have hroot : (detPencilAt (θ_n n)).IsRoot lam := by
      rw [Polynomial.IsRoot.def, eval_detPencilAt]; exact hdet_lam
    have hinc_lam := hn_inc lam hroot
    refine ⟨hinc_lam, ?_⟩
    rintro ⟨β, hβ⟩
    apply hinc_lam
    rw [eval_inconsistencyAt]
    have hmul : (affineCovMatrixAt (θ_n n) lam).adjugate *ᵥ affineTargetVecAt (θ_n n) lam = 0 := by
      rw [← hβ, Matrix.mulVec_mulVec, Matrix.adjugate_mul, hdet_lam, zero_smul, Matrix.zero_mulVec]
    rw [hmul, Pi.zero_apply]
  · exact hn_cop lam hlag_lam

/-- **Pairwise Lagrange candidate characterization**: for a regular pair `θ : PairParam p`, any
constrained minimizer `β*` of the first risk `quadFormOfEnvParam (pairLeft θ)` subject to
`quadRiskDiffAt θ β = 0` is realized as `M(λ)⁻¹ C(λ)` at some root
`λ ∈ sortedRealRoots (lagrangePolyAt θ)`. -/
theorem lagrange_pair_candidate_mem_sortedRealRoots {p : ℕ} (hp : 0 < p) {θ : PairParam p}
    (hθ : IsRegularPairParam hp θ) {β_star : Fin p → ℝ} (hfeas : quadRiskDiffAt θ β_star = 0)
    (hmin : IsMinOn (quadFormOfEnvParam (pairLeft θ)) {β | quadRiskDiffAt θ β = 0} β_star) :
    ∃ lam ∈ sortedRealRoots (lagrangePolyAt θ),
      (affineCovMatrixAt θ lam).det ≠ 0 ∧
      β_star = (affineCovMatrixAt θ lam)⁻¹ *ᵥ affineTargetVecAt θ lam := by
  have hreg := diff_grad_ne_zero_of_quadRiskDiffAt_eq_zero hθ.2.2.2.2.2.2.2 hfeas
  obtain ⟨lam, hlam_eq⟩ := lagrange_multiplier_exists_of_isMinOn_eq θ hfeas hmin hreg
  have hdet : (affineCovMatrixAt θ lam).det ≠ 0 := fun h0 ↦
    (hθ.2.2.1 lam h0).2 ⟨β_star, hlam_eq⟩
  have hunit : IsUnit (affineCovMatrixAt θ lam) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit
  have hβ_eq : β_star = (affineCovMatrixAt θ lam)⁻¹ *ᵥ affineTargetVecAt θ lam := by
    calc β_star = (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ β_star := by simp
      _ = ((affineCovMatrixAt θ lam)⁻¹ * affineCovMatrixAt θ lam) *ᵥ β_star := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]
      _ = (affineCovMatrixAt θ lam)⁻¹ *ᵥ affineTargetVecAt θ lam := by
          rw [← Matrix.mulVec_mulVec, hlam_eq]
  have hlag_ne : lagrangePolyAt θ ≠ 0 := hθ.2.2.2.2.1.ne_zero
  have hlag_root : (lagrangePolyAt θ).IsRoot lam := by
    rw [Polynomial.IsRoot.def, eval_lagrangePolyAt_eq_det_sq_mul_quadRiskDiff θ hdet, ← hβ_eq,
      hfeas, mul_zero]
  exact ⟨lam, (mem_sortedRealRoots hlag_ne).mpr hlag_root, hdet, hβ_eq⟩

end PairRegularity

end Papers.arxiv_2307_15350
