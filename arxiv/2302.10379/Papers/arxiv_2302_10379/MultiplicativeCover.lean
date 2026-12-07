module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Junjie Shi, "An
   exponentially shrinking problem", arXiv:2302.10379, https://arxiv.org/abs/2302.10379v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2302_10379.Defs

import PaperLib.Dynamics.IntervalMap.AffineCantorSet
import PaperLib.MeasureTheory.Geometric.CylinderProduct

/-!
# Coordinate-Cylinder Bounds and Dyadic Hyperbolic Covering for Multiplicative Shrinking Sets

This module establishes the geometric and covering machinery for the multiplicative inhomogeneous
exponentially shrinking set $\mathcal{M}_d^{\boldsymbol{\theta}}(\tau)$ in Section 3 of
*An exponentially shrinking problem* by Mumtaz Hussain and Junjie Shi (`arXiv:2302.10379v2`):

1. **Coordinate-cylinder inclusion**: embedding the one-dimensional multiplicative shrinking set in
   the first coordinate alongside $[0, 1)^{d-1}$ in the remaining coordinates yields a subset of
   $\mathcal{M}_d^{\boldsymbol{\theta}}(\tau)$
   (`Papers.arxiv_2302_10379.cylinder_multShrinkingSet_one_subset`).
2. **Iterated open-box cylinder Hausdorff dimension lower bounds**: iterating the Eilenberg
   coordinate-cylinder Hausdorff measure lower bound across $d - 1$ non-degenerate open intervals
   shows that $\{x \in \mathbb{R}^d : x_0 \in C_0 \text{ and } x_i \in (a_i, b_i) \text{ for }
   i \ne 0\}$ has Hausdorff dimension at least $(d - 1) + \dim_H(C_0)$ whenever $C_0$ is nonempty
   (`Papers.arxiv_2302_10379.add_le_dimH_pi_Ioo_of_subset`,
   `Papers.arxiv_2302_10379.ofReal_add_le_dimH_pi_Ioo_of_subset`).
3. **Dyadic hyperbolic covering upper bound**: subdividing the hyperbolic approximation regions
   $\prod_{i=1}^d \|q_j x_i - \theta_i\| < q_j^{-\tau}$ into dyadic shells and equal-side
   Euclidean hypercubes yields
   $\dim_H(\mathcal{M}_d^{\boldsymbol{\theta}}(\tau)) \le d - 1 + \frac{1}{\tau+1}$
   whenever $q_j \to \infty$, and in particular whenever $\tau + 1 < h$
   (`Papers.arxiv_2302_10379.dimH_multShrinkingSet_le_of_tendsto_atTop`,
   `Papers.arxiv_2302_10379.dimH_multShrinkingSet_le`).

## Main declarations

- `Papers.arxiv_2302_10379.cylinder_multShrinkingSet_one_subset`: inclusion
  $\mathcal{M}_1^{\theta_1}(\tau) \times [0, 1)^{d-1} \subseteq
  \mathcal{M}_d^{\boldsymbol{\theta}}(\tau)$.
- `Papers.arxiv_2302_10379.add_le_dimH_pi_Ioo_of_subset`,
  `Papers.arxiv_2302_10379.ofReal_add_le_dimH_pi_Ioo_of_subset`:
  iterated open-box cylinder Hausdorff dimension lower bounds in `EuclideanSpace ℝ (Fin d)`.
- `Papers.arxiv_2302_10379.dimH_multShrinkingSet_le_of_tendsto_atTop`,
  `Papers.arxiv_2302_10379.dimH_multShrinkingSet_le`: Hausdorff dimension upper bound
  $\dim_H(\mathcal{M}_d^{\boldsymbol{\theta}}(\tau)) \le d - 1 + \frac{1}{\tau + 1}$.

## Source correspondence

- `main.tex` (Section 3, line 785):
  `Papers.arxiv_2302_10379.cylinder_multShrinkingSet_one_subset`,
  `Papers.arxiv_2302_10379.add_le_dimH_pi_Ioo_of_subset`,
  `Papers.arxiv_2302_10379.ofReal_add_le_dimH_pi_Ioo_of_subset`.
- `main.tex` (, Section 3.1, lines 798--868):
  `Papers.arxiv_2302_10379.dimH_multShrinkingSet_le_of_tendsto_atTop`,
  `Papers.arxiv_2302_10379.dimH_multShrinkingSet_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_10379

open scoped ENNReal

/-! ### Coordinate-cylinder inclusion into the multiplicative shrinking set -/

/-- Embedding the one-dimensional multiplicative shrinking set in coordinate $0$ and taking the
remaining $d - 1$ coordinates in $[0, 1)$ yields a subset of the $d$-dimensional multiplicative
shrinking set $\mathcal{M}_d^{\boldsymbol{\theta}}(\tau)$. -/
theorem cylinder_multShrinkingSet_one_subset
    {d : ℕ} (hd : 1 ≤ d) (q : ℕ → ℕ) (θ : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    {x : EuclideanSpace ℝ (Fin d) |
      WithLp.toLp 2 (fun _ : Fin 1 ↦ x ⟨0, hd⟩) ∈
        multShrinkingSet 1 q (WithLp.toLp 2 (fun _ : Fin 1 ↦ θ ⟨0, hd⟩)) τ ∧
      ∀ i : Fin d, i ≠ ⟨0, hd⟩ → x i ∈ Set.Ico (0 : ℝ) 1} ⊆
      multShrinkingSet d q θ τ := by
  rintro x ⟨hx0, hxi⟩
  rw [mem_multShrinkingSet] at hx0 ⊢
  let i₀ : Fin d := ⟨0, hd⟩
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [mem_unitHalfOpenCube]
    intro i
    rcases eq_or_ne i i₀ with rfl | hne
    · have h0 := hx0.1
      rw [mem_unitHalfOpenCube] at h0
      exact h0 0
    · exact hxi i hne
  · have hj0 := hx0.2 j hj
    rw [Fin.prod_univ_one] at hj0
    change Real.distInt ((q j : ℝ) * x i₀ - θ i₀) < (q j : ℝ) ^ (-τ) at hj0
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hprod_le :
        (∏ i ∈ Finset.univ.erase i₀, Real.distInt ((q j : ℝ) * x i - θ i)) ≤ 1 :=
      (Finset.prod_induction _ (fun z : ℝ ↦ 0 ≤ z ∧ z ≤ 1)
        (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_right ha.1 hb.2).trans ha.2⟩)
        ⟨zero_le_one, le_rfl⟩
        fun i _ ↦ ⟨Real.distInt_nonneg _, (Real.distInt_le_half _).trans (by norm_num)⟩).2
    exact (mul_le_of_le_one_right (Real.distInt_nonneg _) hprod_le).trans_lt hj0

/-! ### Iterated open-box cylinder Hausdorff dimension lower bounds -/

section CylinderDimensionLowerBound

open MeasureTheory
open scoped NNReal

private lemma isometry_toLp_fin_one :
    Isometry (fun t : ℝ ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ t) : EuclideanSpace ℝ (Fin 1))) := by
  intro t₁ t₂
  rw [edist_dist, edist_dist]
  congr 1
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg]

private lemma nonempty_and_one_add_dimH_le_cylinder_snoc_Ioo {m : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))} (hE : E.Nonempty) {u v : ℝ} (huv : u < v) :
    let E' : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
      {p | WithLp.toLp 2 (Fin.init p.ofLp) ∈ E ∧ p (Fin.last m) ∈ Set.Ioo u v}
    E'.Nonempty ∧ 1 + dimH E ≤ dimH E' := by
  intro E'
  obtain ⟨x₀, hx₀⟩ := hE
  have hmid : (u + v) / 2 ∈ Set.Ioo u v := ⟨by linarith, by linarith⟩
  have hE'_ne : E'.Nonempty := by
    refine ⟨euclideanSnocEquiv m (WithLp.toLp 2 (x₀, (u + v) / 2)), ?_⟩
    dsimp only [E']
    rw [← euclideanSnocEquiv_image_prod]
    exact ⟨WithLp.toLp 2 (x₀, (u + v) / 2), ⟨(x₀, (u + v) / 2), ⟨hx₀, hmid⟩, rfl⟩, rfl⟩
  have hc_ne : ENNReal.ofReal (v - u) / 2 ≠ 0 :=
    ENNReal.div_ne_zero.mpr ⟨(ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)).ne', by norm_num⟩
  have h1_le : (1 : ℝ≥0∞) ≤ dimH E' := by
    have hE0_ne : μH[(0 : ℝ)] E ≠ 0 := by
      have hpos : (0 : ℝ≥0∞) < μH[(0 : ℝ)] E :=
        zero_lt_one.trans_le <|
          (Measure.hausdorffMeasure_zero_singleton x₀).symm.le.trans <|
            measure_mono (Set.singleton_subset_iff.mpr hx₀)
      exact hpos.ne'
    have hcyl0 := ofReal_sub_div_two_mul_hausdorffMeasure_le_cylinder_snoc_Ioo m 0 E u v
    rw [zero_add] at hcyl0
    have h1_ne : μH[(1 : ℝ≥0)] E' ≠ 0 := by
      rw [NNReal.coe_one]
      exact ne_of_gt ((ENNReal.mul_pos hc_ne hE0_ne).trans_le hcyl0)
    simpa only [ENNReal.coe_one] using le_dimH_of_hausdorffMeasure_ne_zero h1_ne
  have hdim_sub : dimH E ≤ dimH E' - 1 := by
    refine dimH_le fun r hr ↦ ?_
    have hcyl := ofReal_sub_div_two_mul_hausdorffMeasure_le_cylinder_snoc_Ioo m (r : ℝ) E u v
    have hr_ne : μH[(r : ℝ)] E ≠ 0 := by
      rw [hr]
      exact ENNReal.top_ne_zero
    have hr1_ne : μH[(r + 1 : ℝ≥0)] E' ≠ 0 := by
      rw [NNReal.coe_add, NNReal.coe_one]
      exact ne_of_gt ((ENNReal.mul_pos hc_ne hr_ne).trans_le hcyl)
    have hr1_le : ((r + 1 : ℝ≥0) : ℝ≥0∞) ≤ dimH E' :=
      le_dimH_of_hausdorffMeasure_ne_zero hr1_ne
    rw [ENNReal.coe_add, ENNReal.coe_one, add_comm] at hr1_le
    exact ENNReal.le_sub_of_add_le_left (by norm_num) hr1_le
  refine ⟨hE'_ne, ?_⟩
  calc (1 : ℝ≥0∞) + dimH E
      ≤ 1 + (dimH E' - 1) := by gcongr
    _ = dimH E' := add_tsub_cancel_of_le h1_le

private def coordBoxCylinder (n : ℕ) (C₀ : Set ℝ) (a b : Fin (n + 1) → ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | x ⟨0, Nat.succ_pos n⟩ ∈ C₀ ∧
    ∀ i : Fin (n + 1), i ≠ ⟨0, Nat.succ_pos n⟩ → x i ∈ Set.Ioo (a i) (b i)}

private lemma coordBoxCylinder_zero_eq_image (C₀ : Set ℝ) (a b : Fin 1 → ℝ) :
    coordBoxCylinder 0 C₀ a b =
      (fun t : ℝ ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ t) : EuclideanSpace ℝ (Fin 1))) '' C₀ := by
  ext x
  constructor
  · rintro ⟨hx0, _⟩
    refine ⟨x ⟨0, Nat.succ_pos 0⟩, hx0, ?_⟩
    ext i
    fin_cases i
    rfl
  · rintro ⟨t, ht, rfl⟩
    refine ⟨ht, fun i hi ↦ ?_⟩
    fin_cases i
    exact absurd rfl hi

private lemma coordBoxCylinder_succ_eq_snoc (n : ℕ) (C₀ : Set ℝ) (a b : Fin (n + 2) → ℝ) :
    coordBoxCylinder (n + 1) C₀ a b =
      {p : EuclideanSpace ℝ (Fin (n + 2)) |
        WithLp.toLp 2 (Fin.init p.ofLp) ∈
          coordBoxCylinder n C₀ (fun j ↦ a j.castSucc) (fun j ↦ b j.castSucc) ∧
        p (Fin.last (n + 1)) ∈
          Set.Ioo (a (Fin.last (n + 1))) (b (Fin.last (n + 1)))} := by
  ext p
  have h0 : (WithLp.toLp 2 (Fin.init p.ofLp) : EuclideanSpace ℝ (Fin (n + 1)))
      ⟨0, Nat.succ_pos n⟩ = p ⟨0, Nat.succ_pos (n + 1)⟩ := rfl
  constructor
  · rintro ⟨hp0, hpi⟩
    refine ⟨⟨?_, fun j hj ↦ ?_⟩, ?_⟩
    · rw [h0]
      exact hp0
    · have hj' : j.castSucc ≠ ⟨0, Nat.succ_pos (n + 1)⟩ := by
        intro heq
        apply hj
        ext
        simpa only [Fin.val_castSucc] using congrArg Fin.val heq
      exact hpi j.castSucc hj'
    · refine hpi (Fin.last (n + 1)) ?_
      intro heq
      have hval := congrArg Fin.val heq
      simp only [Fin.val_last] at hval
      omega
  · rintro ⟨⟨hp0, hinit⟩, hlast⟩
    rw [h0] at hp0
    refine ⟨hp0, fun i ↦ ?_⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · intro _
      exact hlast
    · intro hj
      refine hinit j fun hjeq ↦ hj ?_
      ext
      simpa only [Fin.val_castSucc] using congrArg Fin.val hjeq

private lemma nonempty_and_add_le_dimH_coordBoxCylinder {C₀ : Set ℝ} (hC₀ : C₀.Nonempty) :
    ∀ (n : ℕ) (a b : Fin (n + 1) → ℝ),
      (∀ i : Fin (n + 1), i ≠ ⟨0, Nat.succ_pos n⟩ → a i < b i) →
      (coordBoxCylinder n C₀ a b).Nonempty ∧
        (n : ℝ≥0∞) + dimH C₀ ≤ dimH (coordBoxCylinder n C₀ a b)
  | 0, a, b, _ => by
    have heq : (coordBoxCylinder 0 C₀ a b : Set (EuclideanSpace ℝ (Fin 1))) =
        (fun t : ℝ ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ t) : EuclideanSpace ℝ (Fin 1))) '' C₀ :=
      coordBoxCylinder_zero_eq_image C₀ a b
    simpa only [heq, Nat.cast_zero, zero_add, isometry_toLp_fin_one.dimH_image, le_refl,
      and_true] using hC₀.image _
  | n + 1, a, b, hab => by
    have hab_init : ∀ j : Fin (n + 1), j ≠ ⟨0, Nat.succ_pos n⟩ →
        a j.castSucc < b j.castSucc := by
      intro j hj
      refine hab j.castSucc fun heq ↦ hj ?_
      ext
      simpa only [Fin.val_castSucc] using congrArg Fin.val heq
    have hab_last : a (Fin.last (n + 1)) < b (Fin.last (n + 1)) := by
      refine hab (Fin.last (n + 1)) fun heq ↦ ?_
      have hval := congrArg Fin.val heq
      simp only [Fin.val_last] at hval
      omega
    obtain ⟨hne, hdim⟩ :=
      nonempty_and_add_le_dimH_coordBoxCylinder hC₀ n (fun j ↦ a j.castSucc)
        (fun j ↦ b j.castSucc) hab_init
    obtain ⟨hne', hstep⟩ := nonempty_and_one_add_dimH_le_cylinder_snoc_Ioo hne hab_last
    rw [coordBoxCylinder_succ_eq_snoc]
    refine ⟨hne', ?_⟩
    calc ((n + 1 : ℕ) : ℝ≥0∞) + dimH C₀
        = 1 + ((n : ℝ≥0∞) + dimH C₀) := by rw [Nat.cast_add, Nat.cast_one, add_comm (n : ℝ≥0∞) 1,
          add_assoc]
      _ ≤ 1 + dimH (coordBoxCylinder n C₀ (fun j ↦ a j.castSucc) (fun j ↦ b j.castSucc)) := by
          gcongr
      _ ≤ _ := hstep

/-- If $d \ge 1$, $C_0 \subseteq \mathbb{R}$ is nonempty, $a_i < b_i$ for every coordinate
$i \ne 0$, and $S \subseteq \mathbb{R}^d$ contains the open-box cylinder
$\{x \in \mathbb{R}^d : x_0 \in C_0 \text{ and } x_i \in (a_i, b_i) \text{ for all } i \ne 0\}$,
then $(d - 1) + \dim_H(C_0) \le \dim_H(S)$. -/
theorem add_le_dimH_pi_Ioo_of_subset
    {d : ℕ} (hd : 1 ≤ d) {C₀ : Set ℝ} (hC₀ : C₀.Nonempty) {a b : Fin d → ℝ}
    (hab : ∀ i : Fin d, i ≠ ⟨0, hd⟩ → a i < b i)
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hsub : {x : EuclideanSpace ℝ (Fin d) |
      x ⟨0, hd⟩ ∈ C₀ ∧ ∀ i : Fin d, i ≠ ⟨0, hd⟩ → x i ∈ Set.Ioo (a i) (b i)} ⊆ S) :
    ((d - 1 : ℕ) : ℝ≥0∞) + dimH C₀ ≤ dimH S := by
  rcases d with _ | n
  · omega
  · have hdim := (nonempty_and_add_le_dimH_coordBoxCylinder hC₀ n a b hab).2
    exact hdim.trans (dimH_mono hsub)

/-- Real-valued dimension corollary of
`Papers.arxiv_2302_10379.add_le_dimH_pi_Ioo_of_subset`: if $d \ge 1$, $C_0 \subseteq \mathbb{R}$
is nonempty with $\mathrm{ofReal}(t) \le \dim_H(C_0)$ ($t \ge 0$), $a_i < b_i$ for all $i \ne 0$,
and $S \subseteq \mathbb{R}^d$ contains the corresponding open-box cylinder over $C_0$, then
$\mathrm{ofReal}(d - 1 + t) \le \dim_H(S)$. -/
theorem ofReal_add_le_dimH_pi_Ioo_of_subset
    {d : ℕ} (hd : 1 ≤ d) {C₀ : Set ℝ} (hC₀ : C₀.Nonempty) {t : ℝ} (ht : 0 ≤ t)
    (hdim : ENNReal.ofReal t ≤ dimH C₀) {a b : Fin d → ℝ}
    (hab : ∀ i : Fin d, i ≠ ⟨0, hd⟩ → a i < b i)
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hsub : {x : EuclideanSpace ℝ (Fin d) |
      x ⟨0, hd⟩ ∈ C₀ ∧ ∀ i : Fin d, i ≠ ⟨0, hd⟩ → x i ∈ Set.Ioo (a i) (b i)} ⊆ S) :
    ENNReal.ofReal ((d : ℝ) - 1 + t) ≤ dimH S := by
  have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  calc ENNReal.ofReal ((d : ℝ) - 1 + t)
      = ENNReal.ofReal (((d - 1 : ℕ) : ℝ) + t) := by rw [hd_sub]
    _ = ((d - 1 : ℕ) : ℝ≥0∞) + ENNReal.ofReal t := by
        rw [ENNReal.ofReal_add (Nat.cast_nonneg _) ht, ENNReal.ofReal_natCast]
    _ ≤ ((d - 1 : ℕ) : ℝ≥0∞) + dimH C₀ := by gcongr
    _ ≤ dimH S := add_le_dimH_pi_Ioo_of_subset hd hC₀ hab hsub

end CylinderDimensionLowerBound

/-! ### Dyadic hyperbolic covering and upper bound for the multiplicative shrinking set -/

section DyadicHyperbolicCover

open Filter
open scoped Topology

private noncomputable def shiftRangeFinset (Q : ℕ) (ϑ : ℝ) : Finset ℤ :=
  Finset.Icc ⌊-ϑ - 1⌋ ⌈(Q : ℝ) - ϑ + 1⌉

private lemma round_mem_shiftRangeFinset {Q : ℕ} {x ϑ : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    round ((Q : ℝ) * x - ϑ) ∈ shiftRangeFinset Q ϑ := by
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hx_lo : 0 ≤ (Q : ℝ) * x := mul_nonneg hQ0 hx.1
  have hx_hi : (Q : ℝ) * x ≤ (Q : ℝ) := mul_le_of_le_one_right hQ0 hx.2.le
  have hround := abs_sub_round ((Q : ℝ) * x - ϑ)
  rw [abs_le] at hround
  let p : ℤ := round ((Q : ℝ) * x - ϑ)
  have hp_lo : -ϑ - 1 ≤ (p : ℝ) := by dsimp [p]; linarith
  have hp_hi : (p : ℝ) ≤ (Q : ℝ) - ϑ + 1 := by dsimp [p]; linarith
  have h1 : ⌊-ϑ - 1⌋ ≤ p := by exact_mod_cast (Int.floor_le (-ϑ - 1)).trans hp_lo
  have h2 : p ≤ ⌈(Q : ℝ) - ϑ + 1⌉ := by exact_mod_cast hp_hi.trans (Int.le_ceil ((Q : ℝ) - ϑ + 1))
  exact Finset.mem_Icc.mpr ⟨h1, h2⟩

private lemma card_shiftRangeFinset_le {Q : ℕ} (hQ : 2 ≤ Q) (ϑ : ℝ) :
    (shiftRangeFinset Q ϑ).card ≤ 3 * Q := by
  dsimp [shiftRangeFinset]
  rw [Int.card_Icc]
  let α : ℝ := -ϑ - 1
  let β : ℝ := (Q : ℝ) - ϑ + 1
  have hfl : α - 1 < (⌊α⌋ : ℝ) := Int.sub_one_lt_floor α
  have hcl : (⌈β⌉ : ℝ) < β + 1 := Int.ceil_lt_add_one β
  have hltR : (⌈β⌉ : ℝ) + 1 - (⌊α⌋ : ℝ) < ((Q + 5 : ℕ) : ℝ) := by
    dsimp [α, β] at hfl hcl
    push_cast
    linarith
  have hltZ : ⌈β⌉ + 1 - ⌊α⌋ < ((Q + 5 : ℕ) : ℤ) := by exact_mod_cast hltR
  dsimp only [α, β] at hltZ
  omega

private noncomputable def dyadicCutoff (Q : ℕ) (τ : ℝ) : ℕ :=
  ⌈τ * Real.log (Q : ℝ) / Real.log 2⌉₊

private lemma dyadicCutoff_bounds {Q : ℕ} (hQ : 2 ≤ Q) {τ : ℝ} (hτ : 0 < τ) :
    1 ≤ dyadicCutoff Q τ ∧
      (2 : ℝ) ^ (-(dyadicCutoff Q τ : ℝ)) ≤ (Q : ℝ) ^ (-τ) ∧
      (Q : ℝ) ^ (-τ) ≤ (1 / 2 : ℝ) ^ (dyadicCutoff Q τ - 1) ∧
      ((dyadicCutoff Q τ + 1 : ℕ) : ℝ) ≤ ((τ + 2) / Real.log 2) * Real.log (Q : ℝ) := by
  have hQ_pos : (0 : ℝ) < Q := by positivity
  have hQ1 : (1 : ℝ) < Q := by exact_mod_cast (show 1 < Q by omega)
  have hlogQ_pos : 0 < Real.log (Q : ℝ) := Real.log_pos hQ1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let u : ℝ := τ * Real.log (Q : ℝ) / Real.log 2
  have hu_pos : 0 < u := div_pos (mul_pos hτ hlogQ_pos) hlog2_pos
  have hK1 : 1 ≤ dyadicCutoff Q τ := Nat.ceil_pos.mpr hu_pos
  have hu_le : u ≤ (dyadicCutoff Q τ : ℝ) := Nat.le_ceil u
  have hK_lt : (dyadicCutoff Q τ : ℝ) < u + 1 := Nat.ceil_lt_add_one hu_pos.le
  refine ⟨hK1, ?_, ?_, ?_⟩
  · have hmul : τ * Real.log (Q : ℝ) ≤ (dyadicCutoff Q τ : ℝ) * Real.log 2 :=
      (div_le_iff₀ hlog2_pos).mp hu_le
    rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos hQ_pos]
    exact Real.exp_le_exp.mpr (by linarith)
  · have hsub_cast : ((dyadicCutoff Q τ - 1 : ℕ) : ℝ) = (dyadicCutoff Q τ : ℝ) - 1 := by
      rw [Nat.cast_sub hK1, Nat.cast_one]
    have hmul : ((dyadicCutoff Q τ - 1 : ℕ) : ℝ) * Real.log 2 ≤ τ * Real.log (Q : ℝ) := by
      rw [hsub_cast]
      exact (le_div_iff₀ hlog2_pos).mp (by linarith)
    have hhalf_pow : (1 / 2 : ℝ) ^ (dyadicCutoff Q τ - 1) =
        Real.exp (-(((dyadicCutoff Q τ - 1 : ℕ) : ℝ) * Real.log 2)) := by
      have hexp : Real.exp (-Real.log 2) = (1 / 2 : ℝ) := by
        rw [Real.exp_neg, Real.exp_log two_pos, one_div]
      rw [show -(((dyadicCutoff Q τ - 1 : ℕ) : ℝ) * Real.log 2) =
        ((dyadicCutoff Q τ - 1 : ℕ) : ℝ) * (-Real.log 2) by ring,
        Real.exp_nat_mul, hexp]
    rw [Real.rpow_def_of_pos hQ_pos, hhalf_pow]
    exact Real.exp_le_exp.mpr (by linarith)
  · have hlog2_le : Real.log 2 ≤ Real.log (Q : ℝ) :=
      Real.log_le_log two_pos (by exact_mod_cast hQ)
    have h1_le_div : 1 ≤ Real.log (Q : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr (by linarith)
    calc ((dyadicCutoff Q τ + 1 : ℕ) : ℝ)
        = (dyadicCutoff Q τ : ℝ) + 1 := by push_cast; ring
      _ ≤ u + 2 := by linarith
      _ ≤ u + 2 * (Real.log (Q : ℝ) / Real.log 2) := by linarith
      _ = ((τ + 2) / Real.log 2) * Real.log (Q : ℝ) := by dsimp [u]; ring

private lemma exists_fin_dyadic_shell {K : ℕ} {z : ℝ} (hz : z ≤ 1) :
    ∃ m : Fin (K + 1),
      z ≤ (1 / 2 : ℝ) ^ (m : ℕ) ∧ ((m : ℕ) = K ∨ (1 / 2 : ℝ) ^ ((m : ℕ) + 1) < z) := by
  induction K with
  | zero =>
    exact ⟨⟨0, Nat.succ_pos 0⟩, by simpa only [pow_zero] using hz, Or.inl rfl⟩
  | succ K ih =>
    obtain ⟨m₀, hm₀_le, hm₀_or⟩ := ih
    rcases lt_or_ge ((1 / 2 : ℝ) ^ ((m₀ : ℕ) + 1)) z with hgt | hle
    · exact ⟨⟨m₀.1, by omega⟩, hm₀_le, Or.inr hgt⟩
    · rcases hm₀_or with hK | hgt
      · refine ⟨⟨K + 1, by omega⟩, ?_, Or.inl rfl⟩
        simpa only [hK] using hle
      · exact absurd hle hgt.not_ge

private lemma le_sum_dyadic_shell_add_dim {d K : ℕ} (hK1 : 1 ≤ K) {y : Fin d → ℝ} {γ : ℝ}
    (hprod : (∏ i : Fin d, |y i|) < γ) (hγ : γ ≤ (1 / 2 : ℝ) ^ (K - 1))
    {k : Fin d → Fin (K + 1)}
    (hk : ∀ i : Fin d, (k i : ℕ) = K ∨ (1 / 2 : ℝ) ^ ((k i : ℕ) + 1) < |y i|) :
    K ≤ (∑ i : Fin d, (k i : ℕ)) + d := by
  by_cases hex : ∃ i : Fin d, (k i : ℕ) = K
  · obtain ⟨i₀, hi₀⟩ := hex
    have hle : K ≤ ∑ i : Fin d, (k i : ℕ) :=
      calc K = (k i₀ : ℕ) := hi₀.symm
        _ ≤ ∑ i : Fin d, (k i : ℕ) :=
          Finset.single_le_sum (fun j _ ↦ Nat.zero_le (k j : ℕ)) (Finset.mem_univ i₀)
    omega
  · push Not at hex
    have hlt_all : ∀ i : Fin d, (1 / 2 : ℝ) ^ ((k i : ℕ) + 1) < |y i| :=
      fun i ↦ (hk i).resolve_left (hex i)
    have hpow_le : (1 / 2 : ℝ) ^ ((∑ i : Fin d, (k i : ℕ)) + d) ≤ ∏ i : Fin d, |y i| := by
      have hsum_eq : (∑ i : Fin d, ((k i : ℕ) + 1)) = (∑ i : Fin d, (k i : ℕ)) + d := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
      rw [← hsum_eq, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ (hlt_all i).le
    have hpow_lt : (1 / 2 : ℝ) ^ ((∑ i : Fin d, (k i : ℕ)) + d) < (1 / 2 : ℝ) ^ (K - 1) :=
      (hpow_le.trans_lt hprod).trans_le hγ
    by_contra hnot
    have hle_exp : (∑ i : Fin d, (k i : ℕ)) + d ≤ K - 1 := by omega
    have hge : (1 / 2 : ℝ) ^ (K - 1) ≤ (1 / 2 : ℝ) ^ ((∑ i : Fin d, (k i : ℕ)) + d) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hle_exp
    exact hpow_lt.not_ge hge

private def maxShell (d K : ℕ) (k : Fin d → Fin (K + 1)) : ℕ :=
  Finset.univ.sup fun i : Fin d ↦ (k i : ℕ)

private lemma le_maxShell {d K : ℕ} (k : Fin d → Fin (K + 1)) (i : Fin d) :
    (k i : ℕ) ≤ maxShell d K k :=
  Finset.le_sup (f := fun j : Fin d ↦ (k j : ℕ)) (Finset.mem_univ i)

private lemma maxShell_le {d K : ℕ} (k : Fin d → Fin (K + 1)) :
    maxShell d K k ≤ K :=
  Finset.sup_le fun i _ ↦ Nat.lt_succ_iff.mp (k i).2

private noncomputable def dyadicSubInterval (a m : ℕ) (t : Fin (2 ^ (m - a))) : Set ℝ :=
  let δ : ℝ := 2 * (1 / 2 : ℝ) ^ m
  Set.Icc (-(1 / 2 : ℝ) ^ a + (t.1 : ℝ) * δ) (-(1 / 2 : ℝ) ^ a + ((t.1 : ℝ) + 1) * δ)

private lemma exists_mem_dyadicSubInterval {a m : ℕ} (ham : a ≤ m) {y : ℝ}
    (hy : |y| ≤ (1 / 2 : ℝ) ^ a) :
    ∃ t : Fin (2 ^ (m - a)), y ∈ dyadicSubInterval a m t := by
  let L : ℕ := 2 ^ (m - a)
  have hL_pos : 1 ≤ L := Nat.one_le_two_pow
  let δ : ℝ := 2 * (1 / 2 : ℝ) ^ m
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hLδ : (L : ℝ) * δ = 2 * (1 / 2 : ℝ) ^ a := by
    dsimp [L, δ]
    have hpow_m : (1 / 2 : ℝ) ^ m = (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (m - a) := by
      rw [← pow_add, Nat.add_sub_of_le ham]
    rw [hpow_m, Nat.cast_pow, Nat.cast_ofNat]
    calc (2 : ℝ) ^ (m - a) * (2 * ((1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (m - a)))
        = 2 * (1 / 2 : ℝ) ^ a * ((2 : ℝ) ^ (m - a) * (1 / 2 : ℝ) ^ (m - a)) := by ring
      _ = 2 * (1 / 2 : ℝ) ^ a * 1 := by
          rw [← mul_pow, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_pow]
      _ = 2 * (1 / 2 : ℝ) ^ a := mul_one _
  rw [abs_le] at hy
  let u : ℝ := (y + (1 / 2 : ℝ) ^ a) / δ
  have hu0 : 0 ≤ u := div_nonneg (by linarith [hy.1]) hδ_pos.le
  have huL : u ≤ (L : ℝ) := by
    dsimp [u]
    rw [div_le_iff₀ hδ_pos, hLδ]
    linarith [hy.2]
  let idx : ℕ := min (L - 1) ⌊u⌋₊
  have hidx_lt : idx < L := by dsimp [idx]; omega
  refine ⟨⟨idx, hidx_lt⟩, ?_⟩
  dsimp [dyadicSubInterval]
  change -(1 / 2 : ℝ) ^ a + (idx : ℝ) * δ ≤ y ∧ y ≤ -(1 / 2 : ℝ) ^ a + ((idx : ℝ) + 1) * δ
  have huy : u * δ = y + (1 / 2 : ℝ) ^ a := div_mul_cancel₀ _ hδ_pos.ne'
  rcases le_or_gt ⌊u⌋₊ (L - 1) with hle | hgt
  · have hidx_eq : idx = ⌊u⌋₊ := min_eq_right hle
    have hlo : (idx : ℝ) ≤ u := by rw [hidx_eq]; exact Nat.floor_le hu0
    have hhi : u ≤ (idx : ℝ) + 1 := by rw [hidx_eq]; exact (Nat.lt_floor_add_one u).le
    exact ⟨by nlinarith, by nlinarith⟩
  · have hidx_eq : idx = L - 1 := min_eq_left hgt.le
    have hL_le : (L : ℝ) ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast (show L ≤ ⌊u⌋₊ by omega)
    have hu_eq : u = (L : ℝ) := le_antisymm huL (hL_le.trans (Nat.floor_le hu0))
    have hidx1 : (idx : ℝ) + 1 = (L : ℝ) := by
      rw [hidx_eq, Nat.cast_sub hL_pos, Nat.cast_one, sub_add_cancel]
    have hlo : (idx : ℝ) ≤ u := by linarith
    have hhi : u ≤ (idx : ℝ) + 1 := by linarith
    exact ⟨by nlinarith, by nlinarith⟩

private noncomputable def validShellFinset (d Q : ℕ) (τ : ℝ) :
    Finset (Fin d → Fin (dyadicCutoff Q τ + 1)) :=
  Finset.univ.filter fun k ↦ dyadicCutoff Q τ ≤ (∑ i : Fin d, (k i : ℕ)) + d

private noncomputable abbrev stageCoverIndex (d Q : ℕ) (θ : EuclideanSpace ℝ (Fin d))
    (τ : ℝ) : Type :=
  Σ (_ : Fintype.piFinset fun i : Fin d ↦ shiftRangeFinset Q (θ i))
    (k : validShellFinset d Q τ),
    ∀ i : Fin d, Fin (2 ^ (maxShell d (dyadicCutoff Q τ) k.1 - (k.1 i : ℕ)))

private def stageCoverCube {d : ℕ} (Q : ℕ) (θ : EuclideanSpace ℝ (Fin d)) (τ : ℝ)
    (idx : stageCoverIndex d Q θ τ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d,
    (Q : ℝ) * x i - θ i - (idx.1.1 i : ℝ) ∈
      dyadicSubInterval (idx.2.1.1 i : ℕ) (maxShell d (dyadicCutoff Q τ) idx.2.1.1) (idx.2.2 i)}

private lemma ediam_stageCoverCube_le {d Q : ℕ} (hQ : 2 ≤ Q) (θ : EuclideanSpace ℝ (Fin d))
    (τ : ℝ) (idx : stageCoverIndex d Q θ τ) :
    Metric.ediam (stageCoverCube Q θ τ idx) ≤
      ENNReal.ofReal
        (2 * Real.sqrt d * (1 / 2 : ℝ) ^ maxShell d (dyadicCutoff Q τ) idx.2.1.1 / (Q : ℝ)) := by
  let m : ℕ := maxShell d (dyadicCutoff Q τ) idx.2.1.1
  let w : ℝ := 2 * (1 / 2 : ℝ) ^ m / (Q : ℝ)
  have hQ_pos : (0 : ℝ) < Q := by positivity
  have hw_nonneg : 0 ≤ w := by dsimp [w]; positivity
  refine Metric.ediam_le fun x hx z hz ↦ ?_
  rw [edist_dist]
  have hcoord : ∀ i : Fin d, dist (x i) (z i) ^ 2 ≤ w ^ 2 := by
    intro i
    have hxi := hx i
    have hzi := hz i
    dsimp [dyadicSubInterval] at hxi hzi
    have hdiff : |(Q : ℝ) * (x i - z i)| ≤ 2 * (1 / 2 : ℝ) ^ m := by
      have heq : (Q : ℝ) * (x i - z i) =
          ((Q : ℝ) * x i - θ i - (idx.1.1 i : ℝ)) -
          ((Q : ℝ) * z i - θ i - (idx.1.1 i : ℝ)) := by ring
      rw [heq, abs_le]
      exact ⟨by linarith [hxi.1, hzi.2], by linarith [hxi.2, hzi.1]⟩
    rw [abs_mul, abs_of_pos hQ_pos] at hdiff
    have habs : |x i - z i| ≤ w := (le_div_iff₀' hQ_pos).mpr hdiff
    rw [Real.dist_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hdist : dist x z ≤ Real.sqrt d * w := by
    rw [EuclideanSpace.dist_eq]
    calc Real.sqrt (∑ i : Fin d, dist (x i) (z i) ^ 2)
        ≤ Real.sqrt (∑ _ : Fin d, w ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ hcoord i)
      _ = Real.sqrt ((d : ℝ) * w ^ 2) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = Real.sqrt d * w := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hw_nonneg]
  have hrhs : Real.sqrt d * w =
      2 * Real.sqrt d * (1 / 2 : ℝ) ^ m / (Q : ℝ) := by dsimp [w]; ring
  rw [← hrhs]
  exact ENNReal.ofReal_le_ofReal hdist

private lemma stageSet_subset_iUnion_stageCoverCube {d Q : ℕ} (hQ : 2 ≤ Q)
    (θ : EuclideanSpace ℝ (Fin d)) {τ : ℝ} (hτ : 0 < τ) :
    {x : EuclideanSpace ℝ (Fin d) | x ∈ unitHalfOpenCube d ∧
      (∏ i : Fin d, Real.distInt ((Q : ℝ) * x i - θ i)) < (Q : ℝ) ^ (-τ)} ⊆
      ⋃ idx : stageCoverIndex d Q θ τ, stageCoverCube Q θ τ idx := by
  rintro x ⟨hx_cube, hprod⟩
  rw [mem_unitHalfOpenCube] at hx_cube
  obtain ⟨hK1, _, hQ_le_half, _⟩ := dyadicCutoff_bounds hQ hτ
  let p : Fin d → ℤ := fun i ↦ round ((Q : ℝ) * x i - θ i)
  have hp_mem : p ∈ Fintype.piFinset fun i : Fin d ↦ shiftRangeFinset Q (θ i) :=
    Fintype.mem_piFinset.mpr fun i ↦ round_mem_shiftRangeFinset (hx_cube i)
  let y : Fin d → ℝ := fun i ↦ (Q : ℝ) * x i - θ i - (p i : ℝ)
  have hy_dist : ∀ i : Fin d, |y i| = Real.distInt ((Q : ℝ) * x i - θ i) :=
    fun i ↦ (Real.distInt_def _).symm
  have hy_le_one : ∀ i : Fin d, |y i| ≤ 1 := fun i ↦ by
    rw [hy_dist i]
    exact (Real.distInt_le_half _).trans (by norm_num)
  have hshell_ex : ∀ i : Fin d, ∃ m : Fin (dyadicCutoff Q τ + 1),
      |y i| ≤ (1 / 2 : ℝ) ^ (m : ℕ) ∧
        ((m : ℕ) = dyadicCutoff Q τ ∨ (1 / 2 : ℝ) ^ ((m : ℕ) + 1) < |y i|) :=
    fun i ↦ exists_fin_dyadic_shell (hy_le_one i)
  choose k hk_le hk_or using hshell_ex
  have hprod_y : (∏ i : Fin d, |y i|) < (Q : ℝ) ^ (-τ) := by
    simpa only [hy_dist] using hprod
  have hk_sum : dyadicCutoff Q τ ≤ (∑ i : Fin d, (k i : ℕ)) + d :=
    le_sum_dyadic_shell_add_dim hK1 hprod_y hQ_le_half hk_or
  have hk_mem : k ∈ validShellFinset d Q τ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_sum⟩
  have hsub_ex : ∀ i : Fin d,
      ∃ t : Fin (2 ^ (maxShell d (dyadicCutoff Q τ) k - (k i : ℕ))),
        y i ∈ dyadicSubInterval (k i : ℕ) (maxShell d (dyadicCutoff Q τ) k) t :=
    fun i ↦ exists_mem_dyadicSubInterval (le_maxShell k i) (hk_le i)
  choose t ht using hsub_ex
  exact Set.mem_iUnion.mpr ⟨⟨⟨p, hp_mem⟩, ⟨k, hk_mem⟩, t⟩, ht⟩

private lemma log_pow_mul_rpow_neg_le {d Q : ℕ} (hd : 1 ≤ d) (hQ : 2 ≤ Q) {η : ℝ}
    (hη : 0 < η) :
    Real.log (Q : ℝ) ^ d * (Q : ℝ) ^ (-η) ≤ (2 * (d : ℝ) / η) ^ d := by
  have hQ_pos : (0 : ℝ) < Q := by positivity
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let y : ℝ := (Q : ℝ) ^ (η / (2 * (d : ℝ)))
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hQ_pos _
  have hlog_y : Real.log y = (η / (2 * (d : ℝ))) * Real.log (Q : ℝ) :=
    Real.log_rpow hQ_pos _
  have hlog_le_y : Real.log y ≤ y := (Real.log_le_sub_one_of_pos hy_pos).trans (by linarith)
  have hlogQ_le : Real.log (Q : ℝ) ≤ (2 * (d : ℝ) / η) * y := by
    rw [hlog_y] at hlog_le_y
    have hmul := mul_le_mul_of_nonneg_left hlog_le_y (show 0 ≤ 2 * (d : ℝ) / η by positivity)
    have hcancel : (2 * (d : ℝ) / η) * (η / (2 * (d : ℝ))) = 1 := by
      field_simp [hη.ne', hd_pos.ne']
    rwa [← mul_assoc, hcancel, one_mul] at hmul
  have hlogQ_nonneg : 0 ≤ Real.log (Q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ Q by omega))
  have hyd : y ^ d = (Q : ℝ) ^ (η / 2) := by
    dsimp [y]
    rw [← Real.rpow_mul_natCast hQ_pos.le]
    congr 1
    field_simp [hd_pos.ne']
  have hpow_le : Real.log (Q : ℝ) ^ d ≤ (2 * (d : ℝ) / η) ^ d * (Q : ℝ) ^ (η / 2) := by
    calc Real.log (Q : ℝ) ^ d
        ≤ ((2 * (d : ℝ) / η) * y) ^ d := pow_le_pow_left₀ hlogQ_nonneg hlogQ_le d
      _ = (2 * (d : ℝ) / η) ^ d * y ^ d := mul_pow _ _ d
      _ = (2 * (d : ℝ) / η) ^ d * (Q : ℝ) ^ (η / 2) := by rw [hyd]
  have hrpow_le_one : (Q : ℝ) ^ (-(η / 2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ Q by omega)) (by linarith)
  calc Real.log (Q : ℝ) ^ d * (Q : ℝ) ^ (-η)
      ≤ ((2 * (d : ℝ) / η) ^ d * (Q : ℝ) ^ (η / 2)) * (Q : ℝ) ^ (-η) :=
        mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hQ_pos.le _)
    _ = (2 * (d : ℝ) / η) ^ d * ((Q : ℝ) ^ (η / 2) * (Q : ℝ) ^ (-η)) := by ring
    _ = (2 * (d : ℝ) / η) ^ d * (Q : ℝ) ^ (-(η / 2)) := by
        rw [← Real.rpow_add hQ_pos, show η / 2 + -η = -(η / 2) by ring]
    _ ≤ (2 * (d : ℝ) / η) ^ d * 1 :=
        mul_le_mul_of_nonneg_left hrpow_le_one (by positivity)
    _ = (2 * (d : ℝ) / η) ^ d := mul_one _

private lemma tsum_ediam_stageCoverCube_rpow_le {d Q : ℕ} (hd : 1 ≤ d) (hQ : 2 ≤ Q)
    (θ : EuclideanSpace ℝ (Fin d)) {τ s : ℝ} (hτ : 0 < τ)
    (hs₀ : (d : ℝ) - 1 + 1 / (τ + 1) < s) (hsd : s < (d : ℝ)) :
    let η : ℝ := τ * (s - ((d : ℝ) - 1)) - ((d : ℝ) - s)
    (∑' idx : stageCoverIndex d Q θ τ, Metric.ediam (stageCoverCube Q θ τ idx) ^ s) ≤
      ENNReal.ofReal
        ((3 : ℝ) ^ d * (2 : ℝ) ^ (d : ℝ) * (2 * Real.sqrt d) ^ s *
          (((τ + 2) / Real.log 2) * (2 * (d : ℝ) / η)) ^ d) := by
  intro η
  have hQ_pos : (0 : ℝ) < Q := by positivity
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hτ1_pos : 0 < τ + 1 := by linarith
  have hs_pos : 0 < s := by
    have h1 : 0 ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hd)
    have h2 : 0 < 1 / (τ + 1) := one_div_pos.mpr hτ1_pos
    linarith
  have hs_sub_pos : 0 < s - ((d : ℝ) - 1) := by
    have h2 : 0 < 1 / (τ + 1) := one_div_pos.mpr hτ1_pos
    linarith
  have hds_pos : 0 < (d : ℝ) - s := sub_pos.mpr hsd
  have hη_eq : η = (τ + 1) * (s - ((d : ℝ) - 1 + 1 / (τ + 1))) := by
    dsimp [η]
    field_simp [hτ1_pos.ne']
    ring
  have hη_pos : 0 < η := by
    rw [hη_eq]
    exact mul_pos hτ1_pos (sub_pos.mpr hs₀)
  obtain ⟨_, h2K_le_Q, _, hK1_le_log⟩ := dyadicCutoff_bounds hQ hτ
  let K : ℕ := dyadicCutoff Q τ
  let c₀ : ℝ := (2 * Real.sqrt d) ^ s
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (mul_pos two_pos (Real.sqrt_pos.mpr hd_pos)) s
  have hinner : ∀ (p : Fintype.piFinset fun i : Fin d ↦ shiftRangeFinset Q (θ i))
      (k : validShellFinset d Q τ),
      (∑ t : ∀ i : Fin d, Fin (2 ^ (maxShell d K k.1 - (k.1 i : ℕ))),
        Metric.ediam (stageCoverCube Q θ τ ⟨p, k, t⟩) ^ s) ≤
      ENNReal.ofReal
        ((2 : ℝ) ^ (d : ℝ) * c₀ * (Q : ℝ) ^ (-s - τ * (s - ((d : ℝ) - 1)))) := by
    intro p k
    let m : ℕ := maxShell d K k.1
    have hm_le_K : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast maxShell_le k.1
    have hk_valid : K ≤ (∑ i : Fin d, (k.1 i : ℕ)) + d := (Finset.mem_filter.mp k.2).2
    have hk_real : (K : ℝ) - (d : ℝ) ≤ ∑ i : Fin d, ((k.1 i : ℕ) : ℝ) := by
      have hcast : (K : ℝ) ≤ (∑ i : Fin d, ((k.1 i : ℕ) : ℝ)) + (d : ℝ) := by
        exact_mod_cast hk_valid
      linarith
    let u : ℝ := 2 * Real.sqrt d * (1 / 2 : ℝ) ^ m / (Q : ℝ)
    have hu_pos : 0 < u := by dsimp [u]; positivity
    have hterm : ∀ t : ∀ i : Fin d, Fin (2 ^ (m - (k.1 i : ℕ))),
        Metric.ediam (stageCoverCube Q θ τ ⟨p, k, t⟩) ^ s ≤ ENNReal.ofReal (u ^ s) := by
      intro t
      calc Metric.ediam (stageCoverCube Q θ τ ⟨p, k, t⟩) ^ s
          ≤ (ENNReal.ofReal u) ^ s :=
            ENNReal.rpow_le_rpow (ediam_stageCoverCube_le hQ θ τ ⟨p, k, t⟩) hs_pos.le
        _ = ENNReal.ofReal (u ^ s) := ENNReal.ofReal_rpow_of_pos hu_pos
    have hcard : Fintype.card (∀ i : Fin d, Fin (2 ^ (m - (k.1 i : ℕ)))) =
        2 ^ (∑ i : Fin d, (m - (k.1 i : ℕ))) := by
      rw [Fintype.card_pi]
      simp only [Fintype.card_fin]
      exact Finset.prod_pow_eq_pow_sum _ _ _
    have hcard_real : ((2 ^ (∑ i : Fin d, (m - (k.1 i : ℕ))) : ℕ) : ℝ) =
        (2 : ℝ) ^ ((d : ℝ) * (m : ℝ) - ∑ i : Fin d, ((k.1 i : ℕ) : ℝ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      congr 1
      have hsub_sum : ((∑ i : Fin d, (m - (k.1 i : ℕ)) : ℕ) : ℝ) =
          ∑ i : Fin d, ((m : ℝ) - ((k.1 i : ℕ) : ℝ)) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact Nat.cast_sub (le_maxShell k.1 i)
      rw [hsub_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hus_eq : u ^ s = c₀ * (Q : ℝ) ^ (-s) * (2 : ℝ) ^ (-(s * (m : ℝ))) := by
      have hhalf_m : (1 / 2 : ℝ) ^ m = (2 : ℝ) ^ (-(m : ℝ)) := by
        rw [one_div, inv_pow, Real.rpow_neg two_pos.le, Real.rpow_natCast]
      have hu_eq : u = (2 * Real.sqrt d) * ((Q : ℝ) ^ (-1 : ℝ) * (2 : ℝ) ^ (-(m : ℝ))) := by
        dsimp [u]
        rw [hhalf_m, Real.rpow_neg_one]
        ring
      rw [hu_eq,
        Real.mul_rpow (show 0 ≤ 2 * Real.sqrt d by positivity)
          (mul_nonneg (Real.rpow_nonneg hQ_pos.le _) (Real.rpow_nonneg two_pos.le _)),
        Real.mul_rpow (Real.rpow_nonneg hQ_pos.le _) (Real.rpow_nonneg two_pos.le _),
        ← Real.rpow_mul hQ_pos.le, ← Real.rpow_mul two_pos.le, neg_one_mul,
        show -(m : ℝ) * s = -(s * (m : ℝ)) by ring, ← mul_assoc]
    have hexp_bound : ((d : ℝ) - s) * (m : ℝ) - (∑ i : Fin d, ((k.1 i : ℕ) : ℝ)) ≤
        (d : ℝ) - (s - ((d : ℝ) - 1)) * (K : ℝ) := by
      have h1 : ((d : ℝ) - s) * (m : ℝ) ≤ ((d : ℝ) - s) * (K : ℝ) :=
        mul_le_mul_of_nonneg_left hm_le_K hds_pos.le
      linarith
    have h2_bound : (2 : ℝ) ^ (((d : ℝ) - s) * (m : ℝ) - ∑ i : Fin d, ((k.1 i : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ (d : ℝ) * (Q : ℝ) ^ (-τ * (s - ((d : ℝ) - 1))) := by
      calc (2 : ℝ) ^ (((d : ℝ) - s) * (m : ℝ) - ∑ i : Fin d, ((k.1 i : ℕ) : ℝ))
          ≤ (2 : ℝ) ^ ((d : ℝ) - (s - ((d : ℝ) - 1)) * (K : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hexp_bound
        _ = (2 : ℝ) ^ (d : ℝ) * ((2 : ℝ) ^ (-(K : ℝ))) ^ (s - ((d : ℝ) - 1)) := by
            rw [← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
            congr 1
            ring
        _ ≤ (2 : ℝ) ^ (d : ℝ) * ((Q : ℝ) ^ (-τ)) ^ (s - ((d : ℝ) - 1)) := by
            gcongr
        _ = (2 : ℝ) ^ (d : ℝ) * (Q : ℝ) ^ (-τ * (s - ((d : ℝ) - 1))) := by
            rw [← Real.rpow_mul hQ_pos.le]
    calc (∑ t : ∀ i : Fin d, Fin (2 ^ (m - (k.1 i : ℕ))),
            Metric.ediam (stageCoverCube Q θ τ ⟨p, k, t⟩) ^ s)
        ≤ ∑ _ : ∀ i : Fin d, Fin (2 ^ (m - (k.1 i : ℕ))), ENNReal.ofReal (u ^ s) :=
          Finset.sum_le_sum fun t _ ↦ hterm t
      _ = (Fintype.card (∀ i : Fin d, Fin (2 ^ (m - (k.1 i : ℕ)))) : ℝ≥0∞) *
            ENNReal.ofReal (u ^ s) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ENNReal.ofReal
            (((2 ^ (∑ i : Fin d, (m - (k.1 i : ℕ))) : ℕ) : ℝ) * u ^ s) := by
          rw [hcard, ← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal
            ((2 : ℝ) ^ (d : ℝ) * c₀ * (Q : ℝ) ^ (-s - τ * (s - ((d : ℝ) - 1)))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hcard_real, hus_eq]
          have hmerge : (2 : ℝ) ^ ((d : ℝ) * (m : ℝ) - ∑ i : Fin d, ((k.1 i : ℕ) : ℝ)) *
              (c₀ * (Q : ℝ) ^ (-s) * (2 : ℝ) ^ (-(s * (m : ℝ)))) =
              c₀ * (Q : ℝ) ^ (-s) *
                (2 : ℝ) ^ (((d : ℝ) - s) * (m : ℝ) - ∑ i : Fin d, ((k.1 i : ℕ) : ℝ)) := by
            calc (2 : ℝ) ^ ((d : ℝ) * (m : ℝ) - ∑ i : Fin d, ((k.1 i : ℕ) : ℝ)) *
                  (c₀ * (Q : ℝ) ^ (-s) * (2 : ℝ) ^ (-(s * (m : ℝ))))
                = c₀ * (Q : ℝ) ^ (-s) *
                    ((2 : ℝ) ^ ((d : ℝ) * (m : ℝ) - ∑ i : Fin d, ((k.1 i : ℕ) : ℝ)) *
                      (2 : ℝ) ^ (-(s * (m : ℝ)))) := by ring
              _ = c₀ * (Q : ℝ) ^ (-s) *
                    (2 : ℝ) ^ (((d : ℝ) - s) * (m : ℝ) - ∑ i : Fin d, ((k.1 i : ℕ) : ℝ)) := by
                  rw [← Real.rpow_add two_pos]
                  congr 2
                  ring
          rw [hmerge]
          calc c₀ * (Q : ℝ) ^ (-s) *
                (2 : ℝ) ^ (((d : ℝ) - s) * (m : ℝ) - ∑ i : Fin d, ((k.1 i : ℕ) : ℝ))
              ≤ c₀ * (Q : ℝ) ^ (-s) *
                  ((2 : ℝ) ^ (d : ℝ) * (Q : ℝ) ^ (-τ * (s - ((d : ℝ) - 1)))) :=
                mul_le_mul_of_nonneg_left h2_bound (by positivity)
            _ = (2 : ℝ) ^ (d : ℝ) * c₀ *
                  ((Q : ℝ) ^ (-s) * (Q : ℝ) ^ (-τ * (s - ((d : ℝ) - 1)))) := by ring
            _ = (2 : ℝ) ^ (d : ℝ) * c₀ * (Q : ℝ) ^ (-s - τ * (s - ((d : ℝ) - 1))) := by
                rw [← Real.rpow_add hQ_pos]
                congr 2
                ring
  have hcard_p : (Fintype.card (Fintype.piFinset fun i : Fin d ↦ shiftRangeFinset Q (θ i)) : ℝ) ≤
      (3 : ℝ) ^ d * (Q : ℝ) ^ (d : ℝ) := by
    have hnat : (Fintype.piFinset fun i : Fin d ↦ shiftRangeFinset Q (θ i)).card ≤
        (3 * Q) ^ d := by
      rw [Fintype.card_piFinset]
      calc (∏ i : Fin d, (shiftRangeFinset Q (θ i)).card)
          ≤ ∏ _ : Fin d, (3 * Q) :=
            Finset.prod_le_prod fun i _ ↦ card_shiftRangeFinset_le hQ (θ i)
        _ = (3 * Q) ^ d := by rw [Finset.prod_const, Finset.card_fin]
    rw [Fintype.card_coe, Real.rpow_natCast (Q : ℝ) d, ← mul_pow]
    exact_mod_cast hnat
  have hcard_k : (Fintype.card (validShellFinset d Q τ) : ℝ) ≤
      ((τ + 2) / Real.log 2) ^ d * Real.log (Q : ℝ) ^ d := by
    have hnat : (validShellFinset d Q τ).card ≤ (K + 1) ^ d := by
      calc (validShellFinset d Q τ).card
          ≤ (Finset.univ : Finset (Fin d → Fin (K + 1))).card :=
            Finset.card_filter_le _ _
        _ = (K + 1) ^ d := by simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have hcast : ((validShellFinset d Q τ).card : ℝ) ≤ ((K + 1 : ℕ) : ℝ) ^ d := by
      exact_mod_cast hnat
    rw [Fintype.card_coe, ← mul_pow]
    exact hcast.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hK1_le_log d)
  let B : ℝ := (2 : ℝ) ^ (d : ℝ) * c₀ * (Q : ℝ) ^ (-s - τ * (s - ((d : ℝ) - 1)))
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg two_pos.le _) hc₀_pos.le)
      (Real.rpow_nonneg hQ_pos.le _)
  rw [tsum_fintype, Fintype.sum_sigma]
  simp only [Fintype.sum_sigma]
  calc (∑ p : Fintype.piFinset (fun i : Fin d ↦ shiftRangeFinset Q (θ i)),
          ∑ k : validShellFinset d Q τ,
            ∑ t : ∀ i : Fin d, Fin (2 ^ (maxShell d K k.1 - (k.1 i : ℕ))),
              Metric.ediam (stageCoverCube Q θ τ ⟨p, k, t⟩) ^ s)
      ≤ ∑ _ : Fintype.piFinset (fun i : Fin d ↦ shiftRangeFinset Q (θ i)),
          ∑ _ : validShellFinset d Q τ, ENNReal.ofReal B :=
        Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun k _ ↦ hinner p k
    _ = ENNReal.ofReal
          ((Fintype.card (Fintype.piFinset fun i : Fin d ↦ shiftRangeFinset Q (θ i)) : ℝ) *
            ((Fintype.card (validShellFinset d Q τ) : ℝ) * B)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast]
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal
          ((3 : ℝ) ^ d * (2 : ℝ) ^ (d : ℝ) * c₀ *
            (((τ + 2) / Real.log 2) * (2 * (d : ℝ) / η)) ^ d) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hlog_q := log_pow_mul_rpow_neg_le hd hQ hη_pos
        calc (Fintype.card (Fintype.piFinset fun i : Fin d ↦ shiftRangeFinset Q (θ i)) : ℝ) *
              ((Fintype.card (validShellFinset d Q τ) : ℝ) * B)
            ≤ ((3 : ℝ) ^ d * (Q : ℝ) ^ (d : ℝ)) *
                ((((τ + 2) / Real.log 2) ^ d * Real.log (Q : ℝ) ^ d) * B) := by
              refine mul_le_mul hcard_p (mul_le_mul_of_nonneg_right hcard_k hB_nonneg)
                (by positivity) (by positivity)
          _ = (3 : ℝ) ^ d * (2 : ℝ) ^ (d : ℝ) * c₀ * ((τ + 2) / Real.log 2) ^ d *
                (Real.log (Q : ℝ) ^ d *
                  ((Q : ℝ) ^ (d : ℝ) * (Q : ℝ) ^ (-s - τ * (s - ((d : ℝ) - 1))))) := by
              dsimp [B]
              ring
          _ = (3 : ℝ) ^ d * (2 : ℝ) ^ (d : ℝ) * c₀ * ((τ + 2) / Real.log 2) ^ d *
                (Real.log (Q : ℝ) ^ d * (Q : ℝ) ^ (-η)) := by
              rw [← Real.rpow_add hQ_pos]
              congr 3
              dsimp [η]
              ring
          _ ≤ (3 : ℝ) ^ d * (2 : ℝ) ^ (d : ℝ) * c₀ * ((τ + 2) / Real.log 2) ^ d *
                (2 * (d : ℝ) / η) ^ d :=
              mul_le_mul_of_nonneg_left hlog_q (by positivity)
          _ = (3 : ℝ) ^ d * (2 : ℝ) ^ (d : ℝ) * c₀ *
                (((τ + 2) / Real.log 2) * (2 * (d : ℝ) / η)) ^ d := by
              rw [mul_pow]
              ring

/-- Whenever $d \ge 1$, $\tau > 0$, and $q_j \to \infty$ as $j \to \infty$, the multiplicative
shrinking set $\mathcal{M}_d^{\boldsymbol{\theta}}(\tau)$ has Hausdorff dimension at most
$d - 1 + \frac{1}{\tau + 1}$. -/
theorem dimH_multShrinkingSet_le_of_tendsto_atTop
    {d : ℕ} (hd : 1 ≤ d) {q : ℕ → ℕ} {θ : EuclideanSpace ℝ (Fin d)} {τ : ℝ}
    (hτ : 0 < τ) (hq : Filter.Tendsto q Filter.atTop Filter.atTop) :
    dimH (multShrinkingSet d q θ τ) ≤ ENNReal.ofReal ((d : ℝ) - 1 + 1 / (τ + 1)) := by
  let s₀ : ℝ := (d : ℝ) - 1 + 1 / (τ + 1)
  have hs₀_lt_d : s₀ < (d : ℝ) := by
    have hdiv_lt : 1 / (τ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    dsimp [s₀]
    linarith
  have hfor_s : ∀ s : ℝ, s₀ < s → s < (d : ℝ) →
      dimH (multShrinkingSet d q θ τ) ≤ ENNReal.ofReal s := by
    intro s hs₀ hsd
    have hs_nonneg : 0 ≤ s := by
      have h1 : 0 ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hd)
      have h2 : 0 < 1 / (τ + 1) := one_div_pos.mpr (by linarith)
      dsimp [s₀] at hs₀
      linarith
    have hex_j : ∀ n : ℕ, ∃ j : ℕ, 1 ≤ j ∧ n + 2 ≤ q j := fun n ↦
      ((eventually_ge_atTop 1).and (hq.eventually_ge_atTop (n + 2))).exists
    choose j hj1 hjq using hex_j
    let Q : ℕ → ℕ := fun n ↦ q (j n)
    have hQ2 : ∀ n : ℕ, 2 ≤ Q n := fun n ↦ by have := hjq n; dsimp [Q]; omega
    let r : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (2 * Real.sqrt d / ((n : ℝ) + 2))
    have hr_tend : Tendsto r atTop (𝓝 0) := by
      have hreal : Tendsto (fun n : ℕ ↦ 2 * Real.sqrt d / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
    refine Dynamics.dimH_le_of_forall_ediam_le_tsum hs_nonneg hr_tend
      (fun n idx ↦ stageCoverCube (Q n) θ τ idx) ENNReal.ofReal_ne_top
      (fun n idx ↦ ?_) (fun n ↦ ?_)
      (fun n ↦ tsum_ediam_stageCoverCube_rpow_le hd (hQ2 n) θ hτ hs₀ hsd)
    · have hed := ediam_stageCoverCube_le (hQ2 n) θ τ idx
      refine hed.trans (ENNReal.ofReal_le_ofReal ?_)
      have hpow_le : (1 / 2 : ℝ) ^ maxShell d (dyadicCutoff (Q n) τ) idx.2.1.1 ≤ 1 :=
        pow_le_one₀ (by norm_num) (by norm_num)
      have hQn_ge : (n : ℝ) + 2 ≤ (Q n : ℝ) := by exact_mod_cast hjq n
      have hden_pos : 0 < (n : ℝ) + 2 := by positivity
      calc 2 * Real.sqrt d * (1 / 2 : ℝ) ^ maxShell d (dyadicCutoff (Q n) τ) idx.2.1.1 / (Q n : ℝ)
          ≤ 2 * Real.sqrt d * 1 / (Q n : ℝ) := by gcongr
        _ = 2 * Real.sqrt d / (Q n : ℝ) := by rw [mul_one]
        _ ≤ 2 * Real.sqrt d / ((n : ℝ) + 2) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hQn_ge
    · refine Set.Subset.trans (fun x hx ↦ ?_)
        (stageSet_subset_iUnion_stageCoverCube (hQ2 n) θ hτ)
      rw [mem_multShrinkingSet] at hx
      exact ⟨hx.1, hx.2 (j n) (hj1 n)⟩
  let sSeq : ℕ → ℝ := fun n ↦ s₀ + ((d : ℝ) - s₀) / ((n : ℝ) + 2)
  have hsSeq_tend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (sSeq n)) atTop
      (𝓝 (ENNReal.ofReal s₀)) := by
    have hdiv : Tendsto (fun n : ℕ ↦ ((d : ℝ) - s₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hreal : Tendsto sSeq atTop (𝓝 s₀) := by
      simpa only [add_zero] using tendsto_const_nhds.add hdiv
    exact ENNReal.tendsto_ofReal hreal
  refine ge_of_tendsto hsSeq_tend (Eventually.of_forall fun n ↦ hfor_s (sSeq n) ?_ ?_)
  · dsimp [sSeq]
    have hpos : 0 < ((d : ℝ) - s₀) / ((n : ℝ) + 2) :=
      div_pos (sub_pos.mpr hs₀_lt_d) (by positivity)
    linarith
  · dsimp [sSeq]
    have hlt : ((d : ℝ) - s₀) / ((n : ℝ) + 2) < (d : ℝ) - s₀ :=
      div_lt_self (sub_pos.mpr hs₀_lt_d) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith

/-- Whenever $d \ge 1$, $\tau > 0$, $q_j \ge 1$ for all $j \ge 1$, and
$\tau + 1 < \mathrm{logGrowthLiminf}(q)$, the multiplicative shrinking set
$\mathcal{M}_d^{\boldsymbol{\theta}}(\tau)$ has Hausdorff dimension at most
$d - 1 + \frac{1}{\tau + 1}$. -/
theorem dimH_multShrinkingSet_le
    {d : ℕ} (hd : 1 ≤ d) {q : ℕ → ℕ} {θ : EuclideanSpace ℝ (Fin d)} {τ : ℝ}
    (hτ : 0 < τ) (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j)
    (hh : ((τ + 1 : ℝ) : EReal) < logGrowthLiminf q) :
    dimH (multShrinkingSet d q θ τ) ≤ ENNReal.ofReal ((d : ℝ) - 1 + 1 / (τ + 1)) := by
  have hh1 : (1 : EReal) < logGrowthLiminf q := by
    have hlt : (1 : EReal) < ((τ + 1 : ℝ) : EReal) := by
      exact_mod_cast (show (1 : ℝ) < τ + 1 by linarith)
    exact hlt.trans hh
  exact dimH_multShrinkingSet_le_of_tendsto_atTop hd hτ
    (tendsto_nat_atTop_of_one_lt_logGrowthLiminf hq hh1)

end DyadicHyperbolicCover

end Papers.arxiv_2302_10379
