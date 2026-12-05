module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangzhou Cai, Dominik Kwietniak, Jian Li,
   Habibeh Pourmand, "On the properties of the mean orbital pseudo-metric", arXiv:2303.11487v1,
   https://arxiv.org/abs/2303.11487v1, DOI: https://doi.org/10.1016/j.jde.2022.02.019. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.AverageShadowing.JoiningMetric
public import PaperLib.Dynamics.Topological.Embedding
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.MetricSpace.Closeds

/-!
# Mean Orbital Pseudometric, Distribution Measures, and Equicontinuity Predicates

Foundational definitions and structural lemmas for the mean orbital pseudometric $\bar{E}$ on
topological dynamical systems $(X, T)$, proved under standard Lean axioms: finite-horizon
$\bar{E}_n$ (`meanOrbitalDistN`), limiting $\bar{E}$ (`meanOrbitalDist`), distribution measures
$\hat{\omega}_T(x)$ (`distributionMeasures`, `distributionMeasuresCompacts`), the Weyl pseudometric
(`weylDist`), equicontinuity predicates, and Banach ergodic averages (`TendstoBanachAverage`).

## Main declarations

* `Papers.arxiv_2303_11487.meanOrbitalDistN`,
  `Papers.arxiv_2303_11487.meanOrbitalDistN_triangle`,
  `Papers.arxiv_2303_11487.continuous_meanOrbitalDistN`,
  `Papers.arxiv_2303_11487.meanOrbitalDistN_bool_not_two_eq_zero`.
* `Papers.arxiv_2303_11487.meanOrbitalDist`,
  `Papers.arxiv_2303_11487.meanOrbitalDist_triangle`,
  `Papers.arxiv_2303_11487.meanOrbitalDist_le_orbitBesicovitchDist`,
  `Papers.arxiv_2303_11487.meanOrbitalDist_iterate`.
* `Papers.arxiv_2303_11487.distributionMeasures`,
  `Papers.arxiv_2303_11487.distributionMeasuresCompacts`,
  `Papers.arxiv_2303_11487.measurePreserving_of_mem_distributionMeasures`,
  `Papers.arxiv_2303_11487.isGenericPoint_iff_distributionMeasures_eq_singleton`,
  `Papers.arxiv_2303_11487.isGenericPoint_unique`,
  `Papers.arxiv_2303_11487.isGenericPoint_iterate_iff`.
* `Papers.arxiv_2303_11487.weylDist`, `Papers.arxiv_2303_11487.weylDist_lt_iff`,
  `Papers.arxiv_2303_11487.IsMeanOrbitalContinuous`,
  `Papers.arxiv_2303_11487.IsMeanEquicontinuous`,
  `Papers.arxiv_2303_11487.IsWeylMeanEquicontinuous`,
  `Papers.arxiv_2303_11487.IsMeanOrbitalNEquicontinuous`,
  `Papers.arxiv_2303_11487.TendstoBanachAverage`,
  `Papers.arxiv_2303_11487.tendstoBanachAverage_iff`,
  `Papers.arxiv_2303_11487.TendstoBanachAverage.unique`.

## Source correspondence

* `arXiv:2303.11487v1`: Section 1, Section 2 (distribution measures),
  Section 3, and Section 4 (`\label{thm-Fbar-continuous}` item
  `\label{Fbar-equi-6}`, `\{\bar{E}_n\}`-equicontinuity).

## Formalization Notes

* Section 3 states that each $\bar{E}_n$ is a continuous metric on $X$. For $n \ge 2$, $\bar{E}_n$
  is only a continuous pseudometric: `meanOrbitalDistN_bool_not_two_eq_zero` witnesses
  $\bar{E}_2(\mathrm{false}, \mathrm{true}) = 0$ for `Bool.not` on `Bool`.
* Section 1 displays $D_W$ with factor $\frac{1}{n}$ and upper index $n$ instead of
  $\frac{1}{n - m} \sum_{k=m}^{n-1}$ (as used in Section 4); `weylDist` uses the standard
  normalized expression from Section 4.
-/

public section

namespace Papers.arxiv_2303_11487

open Dynamics Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction Topology ENNReal

/-! ### Finite-Horizon Mean Orbital Pseudometric -/

section MeanOrbitalDistN

variable {X : Type*} [PseudoMetricSpace X]

private lemma permDistAvg_nonneg (T : X → X) (n : ℕ) (x y : X) (σ : Equiv.Perm (Fin n)) :
    0 ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, dist (T^[k.1] x) (T^[(σ k).1] y) :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)

private lemma permDistAvg_le_diam [BoundedSpace X] (T : X → X) {n : ℕ} (hn : n ≠ 0) (x y : X)
    (σ : Equiv.Perm (Fin n)) :
    (n : ℝ)⁻¹ * ∑ k : Fin n, dist (T^[k.1] x) (T^[(σ k).1] y) ≤
      Metric.diam (Set.univ : Set X) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hbdd := Bornology.isBounded_univ.mpr (inferInstance : BoundedSpace X)
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦
    Metric.dist_le_diam_of_mem hbdd (mem_univ _) (mem_univ _)) (inv_nonneg.mpr hn_pos.le)).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne'])

/-- Finite-horizon mean orbital pseudometric $\bar{E}_n(x, y)$ for `T : X → X`: `0` if `n = 0`,
and `inf_{σ ∈ Perm (Fin n)} (1 / n) ∑_{k < n} dist (T^[k] x) (T^[σ k] y)` otherwise. -/
noncomputable def meanOrbitalDistN (T : X → X) (n : ℕ) (x y : X) : ℝ :=
  if n = 0 then 0
  else sInf (Set.range fun σ : Equiv.Perm (Fin n) ↦
    (n : ℝ)⁻¹ * ∑ k : Fin n, dist (T^[k.1] x) (T^[(σ k).1] y))

theorem meanOrbitalDistN_def (T : X → X) (n : ℕ) (x y : X) :
    meanOrbitalDistN T n x y = if n = 0 then 0 else sInf (Set.range fun σ : Equiv.Perm (Fin n) ↦
      (n : ℝ)⁻¹ * ∑ k : Fin n, dist (T^[k.1] x) (T^[(σ k).1] y)) := by rfl

@[simp, grind =] theorem meanOrbitalDistN_zero (T : X → X) (x y : X) :
    meanOrbitalDistN T 0 x y = 0 := by simp [meanOrbitalDistN_def]

@[simp, grind =] theorem meanOrbitalDistN_one (T : X → X) (x y : X) :
    meanOrbitalDistN T 1 x y = dist x y := by
  rw [meanOrbitalDistN_def, ite_eq_right_iff.mpr fun h ↦ (one_ne_zero h).elim]
  have hrange : (Set.range fun σ : Equiv.Perm (Fin 1) ↦
      ((1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin 1, dist (T^[k.1] x) (T^[(σ k).1] y)) = {dist x y} := by
    ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨σ, h⟩ ↦ by simpa using h.symm, fun h ↦ ⟨1, by simpa using h.symm⟩⟩
  rw [hrange, csInf_singleton]

private lemma bddBelow_range_permDistAvg (T : X → X) (n : ℕ) (x y : X) :
    BddBelow (Set.range fun σ : Equiv.Perm (Fin n) ↦
      (n : ℝ)⁻¹ * ∑ k : Fin n, dist (T^[k.1] x) (T^[(σ k).1] y)) :=
  ⟨0, by rintro _ ⟨σ, rfl⟩; exact permDistAvg_nonneg T n x y σ⟩

/-- Nonnegativity of `meanOrbitalDistN`. -/
theorem meanOrbitalDistN_nonneg (T : X → X) (n : ℕ) (x y : X) : 0 ≤ meanOrbitalDistN T n x y := by
  rw [meanOrbitalDistN_def]; split_ifs
  · exact le_rfl
  · exact Real.sInf_nonneg <| by rintro _ ⟨σ, rfl⟩; exact permDistAvg_nonneg T n x y σ

/-- Every permutation `σ : Equiv.Perm (Fin n)` bounds `meanOrbitalDistN T n x y` from above. -/
theorem meanOrbitalDistN_le_perm (T : X → X) (n : ℕ) (x y : X) (σ : Equiv.Perm (Fin n)) :
    meanOrbitalDistN T n x y ≤ (n : ℝ)⁻¹ * ∑ k : Fin n, dist (T^[k.1] x) (T^[(σ k).1] y) := by
  rw [meanOrbitalDistN_def]; split_ifs with hn
  · exact permDistAvg_nonneg T n x y σ
  · exact csInf_le (bddBelow_range_permDistAvg T n x y) ⟨σ, rfl⟩

/-- For every `n ≥ 1`, the infimum defining `meanOrbitalDistN T n x y` is attained by some
permutation `σ : Equiv.Perm (Fin n)`. -/
theorem exists_perm_meanOrbitalDistN_eq (T : X → X) {n : ℕ} (hn : 1 ≤ n) (x y : X) :
    ∃ σ : Equiv.Perm (Fin n),
      meanOrbitalDistN T n x y = (n : ℝ)⁻¹ * ∑ k : Fin n, dist (T^[k.1] x) (T^[(σ k).1] y) := by
  obtain ⟨σ, -, hσ_min⟩ := Finset.exists_min_image Finset.univ
    (fun σ : Equiv.Perm (Fin n) ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, dist (T^[k.1] x) (T^[(σ k).1] y))
    Finset.univ_nonempty
  refine ⟨σ, le_antisymm (meanOrbitalDistN_le_perm T n x y σ) ?_⟩
  rw [meanOrbitalDistN_def, ite_eq_right_iff.mpr fun h ↦ by omega]
  exact le_csInf ⟨_, 1, rfl⟩ fun _ ⟨τ, hτ⟩ ↦ hτ ▸ hσ_min τ (Finset.mem_univ τ)

@[simp, grind =] theorem meanOrbitalDistN_self (T : X → X) (n : ℕ) (x : X) :
    meanOrbitalDistN T n x x = 0 :=
  le_antisymm ((meanOrbitalDistN_le_perm T n x x 1).trans_eq (by simp))
    (meanOrbitalDistN_nonneg T n x x)

/-- Symmetry of `meanOrbitalDistN`. -/
theorem meanOrbitalDistN_comm (T : X → X) (n : ℕ) (x y : X) :
    meanOrbitalDistN T n x y = meanOrbitalDistN T n y x := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hle : ∀ a b : X, meanOrbitalDistN T n a b ≤ meanOrbitalDistN T n b a := fun a b ↦ by
    obtain ⟨σ, hσ⟩ := exists_perm_meanOrbitalDistN_eq T (Nat.pos_of_ne_zero hn) b a
    refine (meanOrbitalDistN_le_perm T n a b σ⁻¹).trans_eq (hσ.symm ▸ congrArg ((n : ℝ)⁻¹ * ·) ?_)
    exact Fintype.sum_equiv σ⁻¹ _ _ fun k ↦ by simp [dist_comm]
  exact le_antisymm (hle x y) (hle y x)

/-- Triangle inequality for `meanOrbitalDistN`. -/
theorem meanOrbitalDistN_triangle (T : X → X) (n : ℕ) (x y z : X) :
    meanOrbitalDistN T n x z ≤ meanOrbitalDistN T n x y + meanOrbitalDistN T n y z := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  obtain ⟨σ, hσ⟩ := exists_perm_meanOrbitalDistN_eq T (Nat.pos_of_ne_zero hn) x y
  obtain ⟨τ, hτ⟩ := exists_perm_meanOrbitalDistN_eq T (Nat.pos_of_ne_zero hn) y z
  rw [hσ, hτ]
  refine (meanOrbitalDistN_le_perm T n x z (σ.trans τ)).trans ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hreidx : ∑ k : Fin n, dist (T^[(σ k).1] y) (T^[(τ (σ k)).1] z) =
      ∑ k : Fin n, dist (T^[k.1] y) (T^[(τ k).1] z) := Fintype.sum_equiv σ _ _ fun _ ↦ rfl
  rw [← hreidx, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ dist_triangle _ _ _

/-- On a bounded pseudometric space, `meanOrbitalDistN T n x y ≤ Metric.diam Set.univ`. -/
theorem meanOrbitalDistN_le_diam [BoundedSpace X] (T : X → X) (n : ℕ) (x y : X) :
    meanOrbitalDistN T n x y ≤ Metric.diam (Set.univ : Set X) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using Metric.diam_nonneg (s := (Set.univ : Set X))
  · exact (meanOrbitalDistN_le_perm T n x y 1).trans (permDistAvg_le_diam T hn x y 1)

/-- The finite-horizon mean orbital distance is at most the unpermuted Cesàro orbit average. -/
theorem meanOrbitalDistN_le_cesaro (T : X → X) (n : ℕ) (x y : X) :
    meanOrbitalDistN T n x y ≤ (∑ k ∈ Finset.range n, dist (T^[k] x) (T^[k] y)) / (n : ℝ) := by
  refine (meanOrbitalDistN_le_perm T n x y 1).trans_eq ?_
  rw [div_eq_inv_mul]
  exact congrArg ((n : ℝ)⁻¹ * ·) (Fin.sum_univ_eq_sum_range (fun k ↦ dist (T^[k] x) (T^[k] y)) n)

/-- For continuous `T : X → X`, `meanOrbitalDistN T n` is continuous on `X × X`. -/
theorem continuous_meanOrbitalDistN {T : X → X} (hT : Continuous T) (n : ℕ) :
    Continuous (fun p : X × X ↦ meanOrbitalDistN T n p.1 p.2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using continuous_const
  let F : Equiv.Perm (Fin n) → X × X → ℝ := fun σ p ↦
    (n : ℝ)⁻¹ * ∑ k : Fin n, dist (T^[k.1] p.1) (T^[(σ k).1] p.2)
  have hcont_perm : ∀ σ, Continuous (F σ) := fun σ ↦
    continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦
      ((hT.iterate k.1).comp continuous_fst).dist ((hT.iterate (σ k).1).comp continuous_snd))
  have hfin_eq : (fun p : X × X ↦ meanOrbitalDistN T n p.1 p.2) = fun p ↦
      Finset.univ.inf' Finset.univ_nonempty fun σ ↦ F σ p := funext fun p ↦ by
    refine le_antisymm (Finset.le_inf' _ _ fun σ _ ↦ meanOrbitalDistN_le_perm T n p.1 p.2 σ) ?_
    obtain ⟨σ, hσ⟩ := exists_perm_meanOrbitalDistN_eq T (Nat.pos_of_ne_zero hn) p.1 p.2
    exact hσ ▸ Finset.inf'_le (fun τ ↦ F τ p) (Finset.mem_univ σ)
  rw [hfin_eq]
  have hcont_inf' : ∀ (s : Finset (Equiv.Perm (Fin n))) (hs : s.Nonempty),
      Continuous (fun p : X × X ↦ s.inf' hs fun σ ↦ F σ p) := fun s hs ↦ by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton σ => exact hcont_perm σ
    | cons σ s hσs hs' ih =>
      rw [show (fun p : X × X ↦ (s.cons σ hσs).inf' (Finset.cons_nonempty hσs) (F · p)) =
          fun p ↦ min (F σ p) (s.inf' hs' (F · p)) from funext fun p ↦ Finset.inf'_cons hs' (F · p)]
      exact (hcont_perm σ).min ih
  exact hcont_inf' Finset.univ Finset.univ_nonempty

/-- Counterexample showing $\bar{E}_2$ is only a pseudometric, not a metric: on `Bool` equipped
with `boolDiscreteMetricSpace` and `T = Bool.not`, `meanOrbitalDistN Bool.not 2 false true = 0`
while `false ≠ true`. -/
theorem meanOrbitalDistN_bool_not_two_eq_zero :
    let _ : MetricSpace Bool := boolDiscreteMetricSpace
    meanOrbitalDistN Bool.not 2 false true = 0 ∧ (false : Bool) ≠ true := by
  let _ : MetricSpace Bool := boolDiscreteMetricSpace
  refine ⟨le_antisymm ?_ (meanOrbitalDistN_nonneg Bool.not 2 false true), Bool.false_ne_true⟩
  exact (meanOrbitalDistN_le_perm Bool.not 2 false true (Equiv.swap 0 1)).trans_eq
    (by simp [Fin.sum_univ_two])

end MeanOrbitalDistN

/-! ### Mean Orbital Pseudometric -/

section MeanOrbitalDist

variable {X : Type*} [PseudoMetricSpace X]

/-- The mean orbital pseudometric $\bar{E}(x, y) = \limsup_{n \to \infty} \bar{E}_n(x, y)$
associated with a map `T : X → X` on a pseudometric space `X`. -/
noncomputable def meanOrbitalDist (T : X → X) (x y : X) : ℝ :=
  limsup (fun n : ℕ ↦ meanOrbitalDistN T n x y) atTop

theorem meanOrbitalDist_def (T : X → X) (x y : X) :
    meanOrbitalDist T x y = limsup (fun n : ℕ ↦ meanOrbitalDistN T n x y) atTop := by rfl

/-- Coboundedness from below of the finite-horizon sequence `n ↦ meanOrbitalDistN T n x y`. -/
theorem isCoboundedUnder_meanOrbitalDistN (T : X → X) (x y : X) :
    IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ meanOrbitalDistN T n x y) :=
  isCoboundedUnder_le_of_eventually_le atTop
    (Filter.Eventually.of_forall fun n ↦ meanOrbitalDistN_nonneg T n x y)

/-- Boundedness from above of the finite-horizon sequence `n ↦ meanOrbitalDistN T n x y` on a
bounded pseudometric space. -/
theorem isBoundedUnder_meanOrbitalDistN [BoundedSpace X] (T : X → X) (x y : X) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ meanOrbitalDistN T n x y) :=
  isBoundedUnder_of ⟨Metric.diam (Set.univ : Set X), fun n ↦ meanOrbitalDistN_le_diam T n x y⟩

/-- Nonnegativity of `meanOrbitalDist`. -/
theorem meanOrbitalDist_nonneg (T : X → X) (x y : X) : 0 ≤ meanOrbitalDist T x y := by
  rw [meanOrbitalDist_def, Filter.limsup_eq]
  exact Real.sInf_nonneg fun _ ha ↦
    let ⟨n, hn⟩ := ha.exists; (meanOrbitalDistN_nonneg T n x y).trans hn

@[simp, grind =] theorem meanOrbitalDist_self (T : X → X) (x : X) : meanOrbitalDist T x x = 0 := by
  simp [meanOrbitalDist_def]

/-- Symmetry of `meanOrbitalDist`. -/
theorem meanOrbitalDist_comm (T : X → X) (x y : X) :
    meanOrbitalDist T x y = meanOrbitalDist T y x := by
  simp only [meanOrbitalDist_def, meanOrbitalDistN_comm]

/-- On a bounded pseudometric space, `meanOrbitalDist T x y ≤ Metric.diam Set.univ`. -/
theorem meanOrbitalDist_le_diam [BoundedSpace X] (T : X → X) (x y : X) :
    meanOrbitalDist T x y ≤ Metric.diam (Set.univ : Set X) :=
  limsup_le_of_le (isCoboundedUnder_meanOrbitalDistN T x y)
    (Filter.Eventually.of_forall fun n ↦ meanOrbitalDistN_le_diam T n x y)

/-- Triangle inequality for `meanOrbitalDist` on a bounded pseudometric space. -/
theorem meanOrbitalDist_triangle [BoundedSpace X] (T : X → X) (x y z : X) :
    meanOrbitalDist T x z ≤ meanOrbitalDist T x y + meanOrbitalDist T y z :=
  (limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ meanOrbitalDistN_triangle T n x y z)
    (isCoboundedUnder_meanOrbitalDistN T x z)
    (isBoundedUnder_le_add (isBoundedUnder_meanOrbitalDistN T x y)
      (isBoundedUnder_meanOrbitalDistN T y z))).trans
    (limsup_add_le (isBoundedUnder_of ⟨0, fun n ↦ meanOrbitalDistN_nonneg T n x y⟩)
      (isBoundedUnder_meanOrbitalDistN T x y)
      (isCoboundedUnder_meanOrbitalDistN T y z) (isBoundedUnder_meanOrbitalDistN T y z))

/-- The mean orbital pseudometric is bounded above by the Besicovitch pseudometric. -/
theorem meanOrbitalDist_le_orbitBesicovitchDist [BoundedSpace X] (T : X → X) (x y : X) :
    meanOrbitalDist T x y ≤ orbitBesicovitchDist T x y := by
  rw [meanOrbitalDist_def, orbitBesicovitchDist_def, besicovitchDist_def]
  have hbdd_ces : IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ (∑ j ∈ Finset.range n, dist (T^[j] x) (T^[j] y)) / (n : ℝ)) :=
    isBoundedUnder_of ⟨Metric.diam (Set.univ : Set X), fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [Metric.diam_nonneg]
      · rw [div_eq_inv_mul, ← Fin.sum_univ_eq_sum_range]
        exact permDistAvg_le_diam T hn x y 1⟩
  exact limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ meanOrbitalDistN_le_cesaro T n x y)
    (isCoboundedUnder_meanOrbitalDistN T x y) hbdd_ces

private lemma meanOrbitalDistN_shift_self_le [BoundedSpace X] (T : X → X) {n : ℕ} (hn : 1 ≤ n)
    (x : X) : meanOrbitalDistN T n (T x) x ≤ Metric.diam (Set.univ : Set X) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbdd := Bornology.isBounded_univ.mpr (inferInstance : BoundedSpace X)
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun k ↦ ⟨(k.1 + 1) % n, Nat.mod_lt _ hn⟩
      invFun := fun k ↦ ⟨(k.1 + n - 1) % n, Nat.mod_lt _ hn⟩
      left_inv := fun k ↦ by
        ext; dsimp; rcases lt_or_ge (k.1 + 1) n with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt, show k.1 + 1 + n - 1 = k.1 + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
        · rw [show k.1 + 1 = n by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      right_inv := fun k ↦ by
        ext; dsimp; rcases eq_or_ne k.1 0 with hk0 | hk0
        · rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n), Nat.sub_add_cancel hn,
            Nat.mod_self]
        · rw [show k.1 + n - 1 = (k.1 - 1) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : k.1 - 1 < n), Nat.sub_add_cancel (by omega),
            Nat.mod_eq_of_lt k.2] }
  refine (meanOrbitalDistN_le_perm T n (T x) x σ).trans ?_
  rw [div_eq_inv_mul]; refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  have hzero : ∀ k : Fin n, k ≠ last → dist (T^[k.1] (T x)) (T^[(σ k).1] x) = 0 := fun k hk ↦ by
    have hk_lt : k.1 + 1 < n := by have : k.1 ≠ n - 1 := fun h ↦ hk (Fin.ext h); omega
    rw [show (σ k).1 = k.1 + 1 from Nat.mod_eq_of_lt hk_lt, ← Function.iterate_succ_apply,
      dist_self]
  rw [Finset.sum_eq_single last (fun k _ hk ↦ hzero k hk)
    (fun h ↦ (h (Finset.mem_univ last)).elim)]
  exact Metric.dist_le_diam_of_mem hbdd (mem_univ _) (mem_univ _)

private lemma meanOrbitalDist_step_self [BoundedSpace X] (T : X → X) (x : X) :
    meanOrbitalDist T (T x) x = 0 := by
  have hzero : Tendsto (fun n : ℕ ↦ Metric.diam (Set.univ : Set X) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine le_antisymm ?_ (meanOrbitalDist_nonneg T (T x) x); rw [← hzero.limsup_eq]
  exact limsup_le_limsup
    ((eventually_ge_atTop 1).mono fun n hn ↦ meanOrbitalDistN_shift_self_le T hn x)
    (isCoboundedUnder_meanOrbitalDistN T (T x) x) hzero.isBoundedUnder_le

/-- Left forward-orbit invariance of `meanOrbitalDist`. -/
theorem meanOrbitalDist_iterate_left [BoundedSpace X] (T : X → X) (m : ℕ) (x y : X) :
    meanOrbitalDist T (T^[m] x) y = meanOrbitalDist T x y := by
  have hstep : ∀ z : X, meanOrbitalDist T (T z) y = meanOrbitalDist T z y := fun z ↦ le_antisymm
    ((meanOrbitalDist_triangle T (T z) z y).trans_eq (by rw [meanOrbitalDist_step_self, zero_add]))
    ((meanOrbitalDist_triangle T z (T z) y).trans_eq
      (by rw [meanOrbitalDist_comm T z (T z), meanOrbitalDist_step_self, zero_add]))
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', hstep, ih]

/-- Right forward-orbit invariance of `meanOrbitalDist`. -/
theorem meanOrbitalDist_iterate_right [BoundedSpace X] (T : X → X) (k : ℕ) (x y : X) :
    meanOrbitalDist T x (T^[k] y) = meanOrbitalDist T x y := by
  rw [meanOrbitalDist_comm, meanOrbitalDist_iterate_left, meanOrbitalDist_comm]

/-- Joint forward-orbit invariance of `meanOrbitalDist`. -/
theorem meanOrbitalDist_iterate [BoundedSpace X] (T : X → X) (m k : ℕ) (x y : X) :
    meanOrbitalDist T (T^[m] x) (T^[k] y) = meanOrbitalDist T x y := by
  rw [meanOrbitalDist_iterate_left, meanOrbitalDist_iterate_right]

end MeanOrbitalDist

/-! ### Distribution Measures and Orbit Closures -/

section DistributionMeasures
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- The set $\hat{\omega}_T(x)$ of distribution measures (cluster points of empirical occupation
probability measures along `atTop`) for `x : X` under `T : X → X`. -/
def distributionMeasures (T : X → X) (x : X) : Set (ProbabilityMeasure X) :=
  {μ | MapClusterPt μ atTop (occupationProbMeasure (fun k ↦ T^[k] x))}
theorem distributionMeasures_def (T : X → X) (x : X) :
    distributionMeasures T x =
      {μ | MapClusterPt μ atTop (occupationProbMeasure (fun k ↦ T^[k] x))} := by rfl
@[simp, grind =] theorem mem_distributionMeasures_iff {T : X → X} {x : X}
    {μ : ProbabilityMeasure X} :
    μ ∈ distributionMeasures T x ↔
      MapClusterPt μ atTop (occupationProbMeasure (fun k ↦ T^[k] x)) := Iff.rfl

/-- The set of distribution measures `distributionMeasures T x` is always closed. -/
theorem isClosed_distributionMeasures (T : X → X) (x : X) : IsClosed (distributionMeasures T x) :=
  isClosed_setOfPred_clusterPt

end DistributionMeasures

section DistributionMeasuresCompact

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Sequential characterization of `distributionMeasures` on a compact metric Borel space:
`μ ∈ distributionMeasures T x` iff there exists a strictly increasing sequence `φ : ℕ → ℕ` along
which the empirical occupation probability measures converge weakly to `μ`. -/
theorem mem_distributionMeasures_iff_exists_strictMono {T : X → X} {x : X}
    {μ : ProbabilityMeasure X} :
    μ ∈ distributionMeasures T x ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k ↦ occupationProbMeasure (fun j ↦ T^[j] x) (φ k)) atTop (𝓝 μ) :=
  ⟨fun hμ ↦ hμ.tendsto_subseq, fun ⟨_, hφ, hlim⟩ ↦ hlim.mapClusterPt.of_comp hφ.tendsto_atTop⟩

/-- On a compact metric Borel space, `distributionMeasures T x` is nonempty for every `x : X`. -/
theorem distributionMeasures_nonempty (T : X → X) (x : X) :
    (distributionMeasures T x).Nonempty := by
  obtain ⟨μ, φ, hφ, hlim⟩ :=
    CompactSpace.tendsto_subseq (occupationProbMeasure (fun k ↦ T^[k] x))
  exact ⟨μ, mem_distributionMeasures_iff_exists_strictMono.mpr ⟨φ, hφ, hlim⟩⟩

/-- On a compact metric Borel space, `distributionMeasures T x` is compact. -/
theorem isCompact_distributionMeasures (T : X → X) (x : X) :
    IsCompact (distributionMeasures T x) := (isClosed_distributionMeasures T x).isCompact

private lemma tendsto_integral_occupationProbMeasure_shift_sub {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (T : Y → Y) (k : ℕ) (x : Y) (f : Y →ᵇ ℝ) :
    Tendsto (fun n ↦
      (∫ z, f z ∂(occupationProbMeasure (fun j ↦ T^[j] (T^[k] x)) n : Measure Y)) -
        (∫ z, f z ∂(occupationProbMeasure (fun j ↦ T^[j] x) n : Measure Y))) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_const_nhds (x := 2 * (k : ℝ) * ‖f‖)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [Real.norm_eq_abs, coe_occupationProbMeasure, coe_occupationProbMeasure,
    integral_occupationMeasure_real_of_stronglyMeasurable _ _ f.continuous.stronglyMeasurable,
    integral_occupationMeasure_real_of_stronglyMeasurable _ _ f.continuous.stronglyMeasurable,
    ← mul_sub, abs_mul, abs_of_nonneg (by positivity), inv_mul_eq_div]
  have hshift : ∑ j ∈ Finset.range (n + 1), f (T^[j] (T^[k] x)) =
      ∑ j ∈ Finset.Ico k (n + 1 + k), f (T^[j] x) :=
    Finset.sum_bij (fun j _ ↦ j + k)
      (fun j hj ↦ by simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - k, by simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega,
        by simp only [Finset.mem_Ico] at hj; omega⟩)
      (fun j _ ↦ by rw [Function.iterate_add_apply])
  have hsplit_eq : (∑ j ∈ Finset.range (n + 1), f (T^[j] (T^[k] x))) -
      (∑ j ∈ Finset.range (n + 1), f (T^[j] x)) =
      (∑ j ∈ Finset.Ico (n + 1) (n + 1 + k), f (T^[j] x)) -
        (∑ j ∈ Finset.range k, f (T^[j] x)) := by
    have h1 := (Finset.sum_range_add_sum_Ico (fun j ↦ f (T^[j] x)) (by omega : k ≤ n + 1 + k)).symm
    have h2 :=
      (Finset.sum_range_add_sum_Ico (fun j ↦ f (T^[j] x)) (by omega : n + 1 ≤ n + 1 + k)).symm
    rw [hshift]; linarith
  have hbd : ∀ s : Finset ℕ, |∑ j ∈ s, f (T^[j] x)| ≤ (s.card : ℝ) * ‖f‖ := fun s ↦
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun _ _ ↦ by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
  have h1 := hbd (Finset.Ico (n + 1) (n + 1 + k))
  simp only [Nat.card_Ico, add_tsub_cancel_left] at h1
  have h2 := hbd (Finset.range k); simp only [Finset.card_range] at h2
  rw [hsplit_eq]
  simpa [Nat.cast_add, Nat.cast_one] using div_le_div_of_nonneg_right
    ((abs_sub _ _).trans (by linarith)) (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)

/-- On a compact metric Borel space with continuous `T`, every distribution measure
`μ ∈ distributionMeasures T x` is `T`-invariant (`MeasurePreserving T μ μ`). -/
theorem measurePreserving_of_mem_distributionMeasures {T : X → X} (hT : Continuous T)
    {x : X} {μ : ProbabilityMeasure X} (hμ : μ ∈ distributionMeasures T x) :
    MeasurePreserving T (μ : Measure X) (μ : Measure X) := by
  obtain ⟨φ, hφ, hlim⟩ := mem_distributionMeasures_iff_exists_strictMono.mp hμ
  refine ⟨hT.measurable, congrArg (fun p : ProbabilityMeasure X ↦ (p : Measure X))
    (ProbabilityMeasure.eq_of_forall_integral_eq
      (ν₁ := ⟨(μ : Measure X).map T,
        (Measure.isProbabilityMeasure_map_iff hT.measurable.aemeasurable).mpr inferInstance⟩)
      (ν₂ := μ) fun f ↦ ?_)⟩
  change ∫ z, f z ∂((μ : Measure X).map T) = ∫ z, f z ∂(μ : Measure X)
  rw [integral_map hT.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  let fT : X →ᵇ ℝ := f.compContinuous ⟨T, hT⟩
  have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim fT
  have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim f
  have hdiff : Tendsto (fun k ↦
      (∫ z, fT z ∂(occupationProbMeasure (fun j ↦ T^[j] x) (φ k) : Measure X)) -
        (∫ z, f z ∂(occupationProbMeasure (fun j ↦ T^[j] x) (φ k) : Measure X))) atTop (𝓝 0) :=
    ((tendsto_integral_occupationProbMeasure_shift_sub T 1 x f).comp hφ.tendsto_atTop).congr
      fun k ↦ by
      simp only [Function.comp_apply, coe_occupationProbMeasure,
        integral_occupationMeasure_real_of_stronglyMeasurable _ _ f.continuous.stronglyMeasurable,
        integral_occupationMeasure_real_of_stronglyMeasurable _ _ fT.continuous.stronglyMeasurable]
      congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [fT, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
        Function.iterate_one]
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  have hlim_sub : ∫ z, f (T z) ∂(μ : Measure X) - ∫ z, f z ∂(μ : Measure X) = 0 :=
    tendsto_nhds_unique (h1.sub h2) hdiff
  linarith

/-- Shift invariance of `distributionMeasures` along forward orbits. -/
theorem distributionMeasures_iterate (T : X → X) (k : ℕ) (x : X) :
    distributionMeasures T (T^[k] x) = distributionMeasures T x := by
  ext μ; simp only [mem_distributionMeasures_iff_exists_strictMono]
  have hsub (f : X →ᵇ ℝ) {φ : ℕ → ℕ} (hφ : StrictMono φ) :=
    (tendsto_integral_occupationProbMeasure_shift_sub T k x f).comp hφ.tendsto_atTop
  refine ⟨fun ⟨φ, hφ, hlim⟩ ↦ ⟨φ, hφ, ?_⟩, fun ⟨φ, hφ, hlim⟩ ↦ ⟨φ, hφ, ?_⟩⟩
  · rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hlim ⊢
    exact fun f ↦ by simpa [sub_zero, sub_sub_cancel] using (hlim f).sub (hsub f hφ)
  · rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hlim ⊢
    exact fun f ↦ by simpa [zero_add, sub_add_cancel] using (hsub f hφ).add (hlim f)

/-- Characterization of generic points via distribution measures: on a compact metric Borel space,
`IsGenericPoint T x μ ↔ distributionMeasures T x = {μ}`. -/
theorem isGenericPoint_iff_distributionMeasures_eq_singleton {T : X → X} {x : X}
    {μ : ProbabilityMeasure X} : IsGenericPoint T x μ ↔ distributionMeasures T x = {μ} := by
  refine ⟨fun hgen ↦ ?_, fun hsing ↦ ?_⟩
  · ext ν; simp only [mem_distributionMeasures_iff_exists_strictMono, Set.mem_singleton_iff]
    exact ⟨fun ⟨φ, hφ, hlim⟩ ↦
        tendsto_nhds_unique hlim ((isGenericPoint_iff.mp hgen).comp hφ.tendsto_atTop),
      fun h ↦ ⟨id, strictMono_id, h ▸ isGenericPoint_iff.mp hgen⟩⟩
  · rw [isGenericPoint_iff]
    exact tendsto_nhds_of_unique_mapClusterPt fun ν hν ↦ Set.mem_singleton_iff.mp (hsing ▸ hν)

omit [CompactSpace X] in
/-- Uniqueness of the probability measure for which a point `x` is generic. -/
theorem isGenericPoint_unique {T : X → X} {x : X} {μ ν : ProbabilityMeasure X}
    (hμ : IsGenericPoint T x μ) (hν : IsGenericPoint T x ν) : μ = ν :=
  tendsto_nhds_unique (isGenericPoint_iff.mp hμ) (isGenericPoint_iff.mp hν)

/-- Forward-orbit invariance of generic points: `T^[k] x` is generic for `μ` if and only if `x` is
generic for `μ`. -/
theorem isGenericPoint_iterate_iff {T : X → X} (k : ℕ) {x : X} {μ : ProbabilityMeasure X} :
    IsGenericPoint T (T^[k] x) μ ↔ IsGenericPoint T x μ := by
  rw [isGenericPoint_iff_distributionMeasures_eq_singleton,
    isGenericPoint_iff_distributionMeasures_eq_singleton, distributionMeasures_iterate]

/-- Bundled nonempty compact hyperspace element representing $\hat{\omega}_T(x)$ inside
`NonemptyCompacts (LevyProkhorov (ProbabilityMeasure X))` equipped with the Hausdorff metric
induced by the Lévy–Prokhorov metric. -/
noncomputable def distributionMeasuresCompacts (T : X → X) (x : X) :
    NonemptyCompacts (LevyProkhorov (ProbabilityMeasure X)) where
  carrier := LevyProkhorov.ofMeasure '' distributionMeasures T x
  isCompact' :=
    (isCompact_distributionMeasures T x).image LevyProkhorov.continuous_ofMeasure_probabilityMeasure
  nonempty' := (distributionMeasures_nonempty T x).image _

@[simp] theorem coe_distributionMeasuresCompacts (T : X → X) (x : X) :
    (distributionMeasuresCompacts T x : Set (LevyProkhorov (ProbabilityMeasure X))) =
      LevyProkhorov.ofMeasure '' distributionMeasures T x := by rfl

/-- Shift invariance of `distributionMeasuresCompacts` along forward orbits. -/
theorem distributionMeasuresCompacts_iterate (T : X → X) (k : ℕ) (x : X) :
    distributionMeasuresCompacts T (T^[k] x) = distributionMeasuresCompacts T x := by
  ext μ; simp [distributionMeasures_iterate]

/-- Distance formula for `distributionMeasuresCompacts` in the Hausdorff metric. -/
theorem dist_distributionMeasuresCompacts_eq (T : X → X) (x y : X) :
    dist (distributionMeasuresCompacts T x) (distributionMeasuresCompacts T y) =
      Metric.hausdorffDist (LevyProkhorov.ofMeasure '' distributionMeasures T x)
        (LevyProkhorov.ofMeasure '' distributionMeasures T y) := by rfl

end DistributionMeasuresCompact

/-! ### Weyl Pseudometric and Equicontinuity Predicates -/

section WeylAndEquicontinuity

variable {X : Type*} [PseudoMetricSpace X]

/-- The Weyl (Banach) pseudometric $D_W(x, y) = \limsup_{L \to \infty} \sup_{m \in \mathbb{N}}
\frac{1}{L} \sum_{k=m}^{m+L-1} d(T^k x, T^k y)$. -/
noncomputable def weylDist (T : X → X) (x y : X) : ℝ :=
  limsup (fun L : ℕ ↦ sSup (Set.range fun m : ℕ ↦
    (L : ℝ)⁻¹ * ∑ k ∈ Finset.Ico m (m + L), dist (T^[k] x) (T^[k] y))) atTop

theorem weylDist_def (T : X → X) (x y : X) :
    weylDist T x y = limsup (fun L : ℕ ↦ sSup (Set.range fun m : ℕ ↦
      (L : ℝ)⁻¹ * ∑ k ∈ Finset.Ico m (m + L), dist (T^[k] x) (T^[k] y))) atTop := by rfl

private lemma weylBlockAvg_le_diam [BoundedSpace X] (T : X → X) (x y : X) (L m : ℕ) :
    (L : ℝ)⁻¹ * ∑ k ∈ Finset.Ico m (m + L), dist (T^[k] x) (T^[k] y) ≤
      Metric.diam (Set.univ : Set X) := by
  rcases eq_or_ne L 0 with rfl | hL
  · simp [Metric.diam_nonneg]
  · have hpos : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL)
    have hbdd := Bornology.isBounded_univ.mpr (inferInstance : BoundedSpace X)
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦
      Metric.dist_le_diam_of_mem hbdd (mem_univ _) (mem_univ _)) (inv_nonneg.mpr hpos.le)).trans_eq
      (by simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, inv_mul_cancel_left₀ hpos.ne'])

private lemma weylSup_nonneg (T : X → X) (x y : X) (L : ℕ) :
    0 ≤ sSup (Set.range fun m : ℕ ↦
      (L : ℝ)⁻¹ * ∑ k ∈ Finset.Ico m (m + L), dist (T^[k] x) (T^[k] y)) :=
  Real.sSup_nonneg <| by
    rintro _ ⟨m, rfl⟩
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L)) (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)

private lemma bddAbove_weylBlockAvg [BoundedSpace X] (T : X → X) (x y : X) (L : ℕ) :
    BddAbove (Set.range fun m : ℕ ↦
      (L : ℝ)⁻¹ * ∑ k ∈ Finset.Ico m (m + L), dist (T^[k] x) (T^[k] y)) :=
  ⟨Metric.diam (Set.univ : Set X), by rintro _ ⟨m, rfl⟩; exact weylBlockAvg_le_diam T x y L m⟩

private lemma isBoundedUnder_weylSup [BoundedSpace X] (T : X → X) (x y : X) :
    IsBoundedUnder (· ≤ ·) atTop (fun L : ℕ ↦ sSup (Set.range fun m : ℕ ↦
      (L : ℝ)⁻¹ * ∑ k ∈ Finset.Ico m (m + L), dist (T^[k] x) (T^[k] y))) :=
  isBoundedUnder_of ⟨Metric.diam (Set.univ : Set X), fun L ↦
    csSup_le ⟨_, 0, rfl⟩ <| by rintro _ ⟨m, rfl⟩; exact weylBlockAvg_le_diam T x y L m⟩

private lemma isCoboundedUnder_weylSup (T : X → X) (x y : X) :
    IsCoboundedUnder (· ≤ ·) atTop (fun L : ℕ ↦ sSup (Set.range fun m : ℕ ↦
      (L : ℝ)⁻¹ * ∑ k ∈ Finset.Ico m (m + L), dist (T^[k] x) (T^[k] y))) :=
  isCoboundedUnder_le_of_eventually_le atTop (Filter.Eventually.of_forall (weylSup_nonneg T x y))

/-- Nonnegativity of `weylDist`. -/
theorem weylDist_nonneg (T : X → X) (x y : X) : 0 ≤ weylDist T x y := by
  rw [weylDist_def, Filter.limsup_eq]
  exact Real.sInf_nonneg fun _ ha ↦ let ⟨L, hL⟩ := ha.exists; (weylSup_nonneg T x y L).trans hL

/-- The Besicovitch pseudometric is bounded above by the Weyl pseudometric on a bounded
pseudometric space. -/
theorem orbitBesicovitchDist_le_weylDist [BoundedSpace X] (T : X → X) (x y : X) :
    orbitBesicovitchDist T x y ≤ weylDist T x y := by
  rw [orbitBesicovitchDist_def, besicovitchDist_def, weylDist_def]
  refine limsup_le_limsup (Filter.Eventually.of_forall fun L ↦ by
    simpa [div_eq_inv_mul, Nat.Ico_zero_eq_range] using
      le_csSup (bddAbove_weylBlockAvg T x y L) ⟨0, rfl⟩)
    (isCoboundedUnder_le_of_eventually_le atTop (Filter.Eventually.of_forall fun n ↦
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (Nat.cast_nonneg n)))
    (isBoundedUnder_weylSup T x y)

/-- Threshold characterization of `weylDist` on a bounded pseudometric space, matching
$\limsup_{n - m \to \infty} \frac{1}{n - m} \sum_{k=m}^{n-1} d(T^k x, T^k y) < \varepsilon$. -/
theorem weylDist_lt_iff [BoundedSpace X] {T : X → X} {x y : X} {ε : ℝ} :
    weylDist T x y < ε ↔
      ∃ η < ε, ∃ L₀ : ℕ, ∀ m n : ℕ, L₀ ≤ n - m →
        ((n - m : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Ico m n, dist (T^[k] x) (T^[k] y) ≤ η := by
  refine ⟨fun hlt ↦ ?_, fun ⟨η, hηε, L₀, hL₀⟩ ↦ ?_⟩
  · obtain ⟨η, hWη, hηε⟩ := exists_between hlt
    obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp
      (eventually_lt_of_limsup_lt hWη (isBoundedUnder_weylSup T x y))
    refine ⟨η, hηε, max L₀ 1, fun m n hnm ↦ ?_⟩
    have hL_ge : L₀ ≤ n - m := (le_max_left L₀ 1).trans hnm
    have hmn : m + (n - m) = n := by have : 1 ≤ n - m := (le_max_right L₀ 1).trans hnm; omega
    have hle_sup := le_csSup (bddAbove_weylBlockAvg T x y (n - m)) ⟨m, rfl⟩
    dsimp only at hle_sup; rw [hmn] at hle_sup
    exact hle_sup.trans (hL₀ (n - m) hL_ge).le
  · refine (limsup_le_of_le (isCoboundedUnder_weylSup T x y) ?_).trans_lt hηε
    filter_upwards [eventually_ge_atTop (max L₀ 1)] with L hL
    refine csSup_le ⟨_, 0, rfl⟩ ?_
    rintro _ ⟨m, rfl⟩
    have hbound := hL₀ m (m + L) (by omega)
    rwa [show m + L - m = L by omega] at hbound

/-- A dynamical system `(X, T)` is $\bar{E}$-continuous (`IsMeanOrbitalContinuous T`) if for every
`ε > 0` there is `δ > 0` such that `dist x y < δ` implies `meanOrbitalDist T x y < ε`. -/
def IsMeanOrbitalContinuous (T : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → meanOrbitalDist T x y < ε
theorem isMeanOrbitalContinuous_def (T : X → X) : IsMeanOrbitalContinuous T =
    (∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → meanOrbitalDist T x y < ε) := by rfl
@[simp, grind =] theorem isMeanOrbitalContinuous_iff {T : X → X} : IsMeanOrbitalContinuous T ↔
    ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → meanOrbitalDist T x y < ε := Iff.rfl

/-- A dynamical system `(X, T)` is mean equicontinuous (`IsMeanEquicontinuous T`) if for every
`ε > 0` there exists `δ > 0` such that `dist x y < δ` implies `orbitBesicovitchDist T x y < ε`. -/
def IsMeanEquicontinuous (T : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → orbitBesicovitchDist T x y < ε
theorem isMeanEquicontinuous_def (T : X → X) : IsMeanEquicontinuous T =
    (∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → orbitBesicovitchDist T x y < ε) := by rfl
@[simp, grind =] theorem isMeanEquicontinuous_iff {T : X → X} : IsMeanEquicontinuous T ↔
    ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → orbitBesicovitchDist T x y < ε := Iff.rfl

/-- A dynamical system `(X, T)` is Weyl mean equicontinuous (`IsWeylMeanEquicontinuous T`) if for
every `ε > 0` there exists `δ > 0` such that `dist x y < δ` implies `weylDist T x y < ε`. -/
def IsWeylMeanEquicontinuous (T : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → weylDist T x y < ε
theorem isWeylMeanEquicontinuous_def (T : X → X) : IsWeylMeanEquicontinuous T =
    (∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → weylDist T x y < ε) := by rfl
@[simp, grind =] theorem isWeylMeanEquicontinuous_iff {T : X → X} : IsWeylMeanEquicontinuous T ↔
    ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → weylDist T x y < ε := Iff.rfl

/-- A dynamical system `(X, T)` is $\{\bar{E}_n\}$-equicontinuous (`IsMeanOrbitalNEquicontinuous T`)
if for every `ε > 0` there exists `δ > 0` such that `dist x y < δ` implies
`meanOrbitalDistN T n x y < ε` for all `n : ℕ`. -/
def IsMeanOrbitalNEquicontinuous (T : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → ∀ n : ℕ, meanOrbitalDistN T n x y < ε
theorem isMeanOrbitalNEquicontinuous_def (T : X → X) : IsMeanOrbitalNEquicontinuous T =
    (∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → ∀ n : ℕ, meanOrbitalDistN T n x y < ε) := by rfl
@[simp, grind =] theorem isMeanOrbitalNEquicontinuous_iff {T : X → X} :
    IsMeanOrbitalNEquicontinuous T ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x y : X, dist x y < δ → ∀ n : ℕ, meanOrbitalDistN T n x y < ε := Iff.rfl

/-- Every mean equicontinuous system on a bounded pseudometric space is $\bar{E}$-continuous. -/
theorem IsMeanEquicontinuous.isMeanOrbitalContinuous [BoundedSpace X] {T : X → X}
    (h : IsMeanEquicontinuous T) : IsMeanOrbitalContinuous T := fun ε hε ↦
  let ⟨δ, hδ, hδ'⟩ := h ε hε
  ⟨δ, hδ, fun x y hxy ↦ (meanOrbitalDist_le_orbitBesicovitchDist T x y).trans_lt (hδ' x y hxy)⟩

/-- Every Weyl mean equicontinuous system on a bounded pseudometric space is mean equicontinuous. -/
theorem IsWeylMeanEquicontinuous.isMeanEquicontinuous [BoundedSpace X] {T : X → X}
    (h : IsWeylMeanEquicontinuous T) : IsMeanEquicontinuous T := fun ε hε ↦
  let ⟨δ, hδ, hδ'⟩ := h ε hε
  ⟨δ, hδ, fun x y hxy ↦ (orbitBesicovitchDist_le_weylDist T x y).trans_lt (hδ' x y hxy)⟩

/-- Every $\{\bar{E}_n\}$-equicontinuous system is $\bar{E}$-continuous. -/
theorem IsMeanOrbitalNEquicontinuous.isMeanOrbitalContinuous {T : X → X}
    (h : IsMeanOrbitalNEquicontinuous T) : IsMeanOrbitalContinuous T := fun ε hε ↦
  let ⟨δ, hδ, hδ'⟩ := h (ε / 2) (half_pos hε)
  ⟨δ, hδ, fun x y hxy ↦ (limsup_le_of_le (isCoboundedUnder_meanOrbitalDistN T x y)
    (Filter.Eventually.of_forall fun n ↦ (hδ' x y hxy n).le)).trans_lt (half_lt_self hε)⟩

end WeylAndEquicontinuity

/-! ### Uniform-in-Offset Banach Ergodic Averages -/

section BanachAverage

/-- Uniform-in-offset (Banach) ergodic average convergence of `f` along the orbit of `x`
under `T` to `c`: as `n - m → ∞`, `(n - m)⁻¹ * ∑ k ∈ Finset.Ico m n, f (T^[k] x) → c`. -/
def TendstoBanachAverage {X : Type*} (T : X → X) (f : X → ℝ) (x : X) (c : ℝ) : Prop :=
  Tendsto (fun p : ℕ × ℕ ↦
    ((p.2 - p.1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Ico p.1 p.2, f (T^[k] x))
    (Filter.comap (fun p : ℕ × ℕ ↦ p.2 - p.1) atTop) (𝓝 c)

theorem tendstoBanachAverage_def {X : Type*} (T : X → X) (f : X → ℝ) (x : X) (c : ℝ) :
    TendstoBanachAverage T f x c =
      Tendsto (fun p : ℕ × ℕ ↦
        ((p.2 - p.1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Ico p.1 p.2, f (T^[k] x))
        (Filter.comap (fun p : ℕ × ℕ ↦ p.2 - p.1) atTop) (𝓝 c) := by rfl

/-- Quantitative `ε`-`L` characterization of `TendstoBanachAverage`. -/
theorem tendstoBanachAverage_iff {X : Type*} {T : X → X} {f : X → ℝ} {x : X} {c : ℝ} :
    TendstoBanachAverage T f x c ↔
      ∀ ε > 0, ∃ L : ℕ, 1 ≤ L ∧ ∀ m n : ℕ, L ≤ n - m →
        |((n - m : ℕ) : ℝ)⁻¹ * (∑ k ∈ Finset.Ico m n, f (T^[k] x)) - c| < ε := by
  rw [tendstoBanachAverage_def, Metric.tendsto_nhds]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_comap.mp (h ε hε))
    refine ⟨max L₀ 1, le_max_right L₀ 1, fun m n hmn ↦ ?_⟩
    simpa [Real.dist_eq] using hL₀ (n - m) ((le_max_left L₀ 1).trans hmn) (m, n) rfl
  · obtain ⟨L, _, hL⟩ := h ε hε
    rw [Filter.eventually_comap, Filter.eventually_atTop]
    refine ⟨L, fun y hy ⟨m, n⟩ hp ↦ ?_⟩
    simpa [Real.dist_eq] using hL m n (hp ▸ hy)

/-- Uniqueness of the Banach ergodic average limit. -/
theorem TendstoBanachAverage.unique {X : Type*} {T : X → X} {f : X → ℝ} {x : X} {c₁ c₂ : ℝ}
    (h₁ : TendstoBanachAverage T f x c₁) (h₂ : TendstoBanachAverage T f x c₂) : c₁ = c₂ := by
  have : (Filter.comap (fun p : ℕ × ℕ ↦ p.2 - p.1) atTop).NeBot :=
    Filter.comap_neBot fun t ht ↦
      let ⟨L, hL⟩ := Filter.mem_atTop_sets.mp ht; ⟨(0, L), by simpa using hL L le_rfl⟩
  exact tendsto_nhds_unique h₁ h₂

end BanachAverage

end Papers.arxiv_2303_11487

end
