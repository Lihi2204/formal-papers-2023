module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Functional Donoho-Stark
   Approximate Support Uncertainty Principle", arXiv:2307.01215,
   https://arxiv.org/abs/2307.01215. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.UniformSpace.Defs

import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Disc-Banach Spaces and `p`-Orthonormal Bases for `0 < p < 1`

This file formalizes Definitions 2.10 and 2.11 and the `0 < p < 1` disc-Banach theory from
Section 2 of K. Mahesh Krishna, *Functional Donoho-Stark Approximate Support Uncertainty
Principle* (`arXiv:2307.01215v1`).

## Main definitions

* `Papers.arxiv_2307_01215.discLpNorm`: the `p`-quasi-norm functional
  `‖a‖_p = ∑ j, ‖a j‖ ^ p` on `Fin n → 𝕜` for `0 < p < 1`.
* `Papers.arxiv_2307_01215.DiscNormSpace`: a `𝕜`-vector space equipped with a disc-norm
  satisfying conditions (i)–(iv) of Definition 2.10.
* `Papers.arxiv_2307_01215.DiscBanachSpace`: a disc-Banach space over `𝕜` (Definition 2.10),
  requiring completeness in the metric `d(x, y) = ‖x - y‖`.
* `Papers.arxiv_2307_01215.discLpDiscBanachSpace`: instance construction showing that
  `(Fin n → 𝕜)` with `discLpNorm p` is a disc-Banach space for `0 < p < 1`.
* `Papers.arxiv_2307_01215.discFunctionalNorm`: the supremum norm `sup {‖f x‖ : ‖x‖ ≤ 1}` of
  a `𝕜`-linear functional on a disc-Banach space.
* `Papers.arxiv_2307_01215.DiscPOrthonormalBasis`: a `p`-orthonormal basis of a
  finite-dimensional disc-Banach space (Definition 2.11).

## Main results

* `Papers.arxiv_2307_01215.rpow_add_le_add_rpow`: subadditivity `(x + y) ^ p ≤ x ^ p + y ^ p`
  for `0 ≤ x, y` and `0 < p ≤ 1`.
* `Papers.arxiv_2307_01215.discLpDiscPOrthonormalBasis`: the standard basis of `Fin n → 𝕜` is
  a `p`-orthonormal basis for `discLpDiscBanachSpace` when `0 < p < 1`.
* `Papers.arxiv_2307_01215.no_discPOrthonormalBasis_of_one_lt_p`: no disc-Banach space over `𝕜`
  of positive dimension admits a `p`-orthonormal basis when `1 < p`, demonstrating that the
  `0 < p < 1` parameter regime is essential.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2307_01215

open scoped BigOperators

section RpowSubadditivity

/-- Concave subadditivity of `t ↦ t ^ p` on `[0, ∞)` for `0 < p ≤ 1`:
`(x + y) ^ p ≤ x ^ p + y ^ p`. -/
theorem rpow_add_le_add_rpow {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (x + y) ^ p ≤ x ^ p + y ^ p := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.zero_rpow hp0.ne']
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · simp [Real.zero_rpow hp0.ne']
  have hs : 0 < x + y := add_pos hx_pos hy_pos
  have hx_le : x / (x + y) ≤ 1 := (div_le_one hs).mpr (le_add_of_nonneg_right hy)
  have hy_le : y / (x + y) ≤ 1 := (div_le_one hs).mpr (le_add_of_nonneg_left hx)
  have hxp : x / (x + y) ≤ (x / (x + y)) ^ p := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hx hs.le) hx_le hp0.le hp1
  have hyp : y / (x + y) ≤ (y / (x + y)) ^ p := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hy hs.le) hy_le hp0.le hp1
  have hsum : (1 : ℝ) ≤ (x ^ p + y ^ p) / (x + y) ^ p := by
    calc
      (1 : ℝ) = (x + y) / (x + y) := (div_self hs.ne').symm
      _ = x / (x + y) + y / (x + y) := add_div x y (x + y)
      _ ≤ (x / (x + y)) ^ p + (y / (x + y)) ^ p := add_le_add hxp hyp
      _ = x ^ p / (x + y) ^ p + y ^ p / (x + y) ^ p := by
        rw [Real.div_rpow hx hs.le, Real.div_rpow hy hs.le]
      _ = (x ^ p + y ^ p) / (x + y) ^ p := (add_div _ _ _).symm
  exact (one_le_div (Real.rpow_pos_of_pos hs p)).mp hsum

end RpowSubadditivity

section DiscLpNorm

/-- The `p`-quasi-norm functional `‖a‖_p = ∑ j, ‖a j‖ ^ p` on `Fin n → 𝕜` (Section 2,
`APPROXIMATE.tex:302`), used for `0 < p < 1`. -/
noncomputable def discLpNorm {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (p : ℝ) (a : Fin n → 𝕜) : ℝ :=
  ∑ j : Fin n, ‖a j‖ ^ p

/-- Definitional expansion of `discLpNorm p` as a function. -/
theorem discLpNorm_def {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (p : ℝ) :
    discLpNorm (n := n) (𝕜 := 𝕜) p = fun a ↦ ∑ j : Fin n, ‖a j‖ ^ p := by
  rfl

/-- Evaluation of `discLpNorm p` at a vector `a : Fin n → 𝕜`. -/
@[simp]
theorem discLpNorm_apply {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (p : ℝ) (a : Fin n → 𝕜) :
    discLpNorm p a = ∑ j : Fin n, ‖a j‖ ^ p := by
  rfl

/-- `discLpNorm p a` is always nonnegative. -/
theorem discLpNorm_nonneg {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (p : ℝ) (a : Fin n → 𝕜) :
    0 ≤ discLpNorm p a :=
  Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg (a j)) p

/-- For `0 < p`, `discLpNorm p a = 0` if and only if `a = 0`. -/
theorem discLpNorm_eq_zero_iff {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} (hp0 : 0 < p)
    (a : Fin n → 𝕜) : discLpNorm p a = 0 ↔ a = 0 := by
  rw [discLpNorm_apply, Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ Real.rpow_nonneg (norm_nonneg (a j)) p)]
  simp only [Finset.mem_univ, true_implies, Real.rpow_eq_zero (norm_nonneg _) hp0.ne',
    norm_eq_zero, funext_iff, Pi.zero_apply]

/-- Triangle inequality for `discLpNorm p` when `0 < p ≤ 1`. -/
theorem discLpNorm_add_le {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (a b : Fin n → 𝕜) : discLpNorm p (a + b) ≤ discLpNorm p a + discLpNorm p b := by
  simp only [discLpNorm_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc
    ‖(a + b) j‖ ^ p = ‖a j + b j‖ ^ p := rfl
    _ ≤ (‖a j‖ + ‖b j‖) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_add_le (a j) (b j)) hp0.le
    _ ≤ ‖a j‖ ^ p + ‖b j‖ ^ p :=
      rpow_add_le_add_rpow (norm_nonneg (a j)) (norm_nonneg (b j)) hp0 hp1

/-- Scalar homogeneity of `discLpNorm p`: `discLpNorm p (c • a) = ‖c‖ ^ p * discLpNorm p a`. -/
theorem discLpNorm_smul {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (p : ℝ) (c : 𝕜) (a : Fin n → 𝕜) :
    discLpNorm p (c • a) = ‖c‖ ^ p * discLpNorm p a := by
  simp only [discLpNorm_apply, Pi.smul_apply, norm_smul,
    Real.mul_rpow (norm_nonneg c) (norm_nonneg _), Finset.mul_sum]

end DiscLpNorm

section DiscBanachSpace

/-- A `𝕜`-vector space equipped with a disc-norm `‖·‖ : X → [0, ∞)` satisfying conditions
(i)–(iv) of Definition 2.10 in `APPROXIMATE.tex`. -/
structure DiscNormSpace (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] where
  /-- The disc-norm map `‖·‖ : X → [0, ∞)`. -/
  discNorm : X → ℝ
  /-- Nonnegativity of the disc-norm. -/
  discNorm_nonneg : ∀ x : X, 0 ≤ discNorm x
  /-- Vanishing of the disc-norm at zero. -/
  discNorm_zero : discNorm 0 = 0
  /-- Definiteness (Definition 2.10(i)): `‖x‖ = 0 → x = 0`. -/
  eq_zero_of_discNorm_eq_zero : ∀ x : X, discNorm x = 0 → x = 0
  /-- Triangle inequality (Definition 2.10(ii)): `‖x + y‖ ≤ ‖x‖ + ‖y‖`. -/
  discNorm_add_le : ∀ x y : X, discNorm (x + y) ≤ discNorm x + discNorm y
  /-- Subhomogeneity for scalars of modulus at least `1` (Definition 2.10(iii)). -/
  discNorm_smul_le : ∀ (c : 𝕜) (x : X), 1 ≤ ‖c‖ → discNorm (c • x) ≤ ‖c‖ * discNorm x
  /-- Superhomogeneity for scalars of modulus at most `1` (Definition 2.10(iv)). -/
  le_discNorm_smul : ∀ (c : 𝕜) (x : X), ‖c‖ ≤ 1 → ‖c‖ * discNorm x ≤ discNorm (c • x)

/-- Symmetry `‖-x‖ = ‖x‖` of a disc-norm, deduced from condition (iv) with `c = -1`. -/
theorem DiscNormSpace.discNorm_neg {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (D : DiscNormSpace 𝕜 X) (x : X) : D.discNorm (-x) = D.discNorm x := by
  have hle : ∀ y : X, D.discNorm y ≤ D.discNorm (-y) := by
    intro y
    have h := D.le_discNorm_smul (-1 : 𝕜) y (by simp)
    simpa using h
  exact le_antisymm (by simpa using hle (-x)) (hle x)

/-- The metric space structure `d(x, y) = ‖x - y‖` induced by a disc-norm
(Definition 2.10(v)). -/
@[instance_reducible]
def DiscNormSpace.toMetricSpace {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (D : DiscNormSpace 𝕜 X) : MetricSpace X where
  dist x y := D.discNorm (x - y)
  dist_self x := by
    rw [sub_self]
    exact D.discNorm_zero
  dist_comm x y := by
    rw [← neg_sub y x]
    exact D.discNorm_neg (y - x)
  dist_triangle x y z := by
    have h : x - z = (x - y) + (y - z) := (sub_add_sub_cancel x y z).symm
    rw [h]
    exact D.discNorm_add_le (x - y) (y - z)
  eq_of_dist_eq_zero h := sub_eq_zero.mp (D.eq_zero_of_discNorm_eq_zero _ h)

/-- A disc-Banach space over `𝕜` (Definition 2.10 in `APPROXIMATE.tex`): a `𝕜`-vector space
equipped with a disc-norm that is complete with respect to the metric `d(x, y) = ‖x - y‖`. -/
structure DiscBanachSpace (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] extends
    DiscNormSpace 𝕜 X where
  /-- Completeness with respect to the metric `d(x, y) = ‖x - y‖` (Definition 2.10(v)). -/
  completeSpace : @CompleteSpace X toDiscNormSpace.toMetricSpace.toUniformSpace

/-- The metric space structure `d(x, y) = ‖x - y‖` on a disc-Banach space. -/
@[instance_reducible]
def DiscBanachSpace.toMetricSpace {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (D : DiscBanachSpace 𝕜 X) : MetricSpace X :=
  D.toDiscNormSpace.toMetricSpace

/-- The distance in `D.toMetricSpace` equals `D.discNorm (x - y)`. -/
@[simp]
theorem DiscBanachSpace.dist_eq {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (D : DiscBanachSpace 𝕜 X) (x y : X) :
    @dist X D.toMetricSpace.toDist x y = D.discNorm (x - y) := by
  rfl

/-- The disc-norm structure on `(Fin n → 𝕜)` given by `discLpNorm p` for `0 < p < 1`. -/
noncomputable def discLpDiscNormSpace {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) : DiscNormSpace 𝕜 (Fin n → 𝕜) where
  discNorm := discLpNorm p
  discNorm_nonneg := discLpNorm_nonneg p
  discNorm_zero := by simp [discLpNorm, Real.zero_rpow hp0.ne']
  eq_zero_of_discNorm_eq_zero a ha := (discLpNorm_eq_zero_iff hp0 a).mp ha
  discNorm_add_le := discLpNorm_add_le hp0 hp1.le
  discNorm_smul_le c a hc := by
    rw [discLpNorm_smul]
    have hr : ‖c‖ ^ p ≤ ‖c‖ := by
      simpa using Real.rpow_le_rpow_of_exponent_le hc hp1.le
    exact mul_le_mul_of_nonneg_right hr (discLpNorm_nonneg p a)
  le_discNorm_smul c a hc := by
    rw [discLpNorm_smul]
    have hr : ‖c‖ ≤ ‖c‖ ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg c) hc hp0.le hp1.le
    exact mul_le_mul_of_nonneg_right hr (discLpNorm_nonneg p a)

private theorem cauchySeq_coord_of_discLp {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {u : ℕ → Fin n → 𝕜}
    (hu : @CauchySeq (Fin n → 𝕜) ℕ
      (discLpDiscNormSpace (n := n) (𝕜 := 𝕜) hp0 hp1).toMetricSpace.toUniformSpace _ u)
    (j : Fin n) : CauchySeq (fun k ↦ u k j) := by
  let M := (discLpDiscNormSpace (n := n) (𝕜 := 𝕜) hp0 hp1).toMetricSpace
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (@Metric.cauchySeq_iff (Fin n → 𝕜) ℕ M.toPseudoMetricSpace _ _ u).mp hu
    (ε ^ p) (Real.rpow_pos_of_pos hε p)
  refine ⟨N, fun m hm l hl ↦ ?_⟩
  have hdist : ∑ i : Fin n, ‖u m i - u l i‖ ^ p < ε ^ p := hN m hm l hl
  have hsingle : ‖u m j - u l j‖ ^ p ≤ ∑ i : Fin n, ‖u m i - u l i‖ ^ p :=
    Finset.single_le_sum (f := fun i ↦ ‖u m i - u l i‖ ^ p)
      (fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (Finset.mem_univ j)
  rw [dist_eq_norm]
  exact (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hp0).mp (hsingle.trans_lt hdist)

/-- For `0 < p < 1`, `(Fin n → 𝕜)` equipped with `discLpNorm p` is a disc-Banach space
(Section 2, `APPROXIMATE.tex:300-314`). -/
noncomputable def discLpDiscBanachSpace {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) : DiscBanachSpace 𝕜 (Fin n → 𝕜) where
  toDiscNormSpace := discLpDiscNormSpace (n := n) (𝕜 := 𝕜) hp0 hp1
  completeSpace := by
    let M := (discLpDiscNormSpace (n := n) (𝕜 := 𝕜) hp0 hp1).toMetricSpace
    refine @Metric.complete_of_cauchySeq_tendsto (Fin n → 𝕜) M.toPseudoMetricSpace ?_
    intro u hu
    have hcoord : ∀ j : Fin n, ∃ xj : 𝕜, Filter.Tendsto (fun k ↦ u k j) Filter.atTop (nhds xj) :=
      fun j ↦ cauchySeq_tendsto_of_complete (cauchySeq_coord_of_discLp hp0 hp1 hu j)
    choose a ha using hcoord
    refine ⟨a, ?_⟩
    rw [@Metric.tendsto_atTop (Fin n → 𝕜) ℕ M.toPseudoMetricSpace _ _ u a]
    intro ε hε
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨0, fun k _ ↦ ?_⟩
      change discLpNorm p (u k - a) < ε
      simpa [discLpNorm] using hε
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      let δ : ℝ := (ε / (n : ℝ)) ^ (1 / p)
      have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos hε hn_pos) (1 / p)
      have hN_j : ∀ j : Fin n, ∃ Nj : ℕ, ∀ k ≥ Nj, ‖u k j - a j‖ < δ := by
        intro j
        simpa only [dist_eq_norm] using Metric.tendsto_atTop.mp (ha j) δ hδ
      choose N_j hN_j using hN_j
      refine ⟨Finset.univ.sup N_j, fun k hk ↦ ?_⟩
      change ∑ j : Fin n, ‖u k j - a j‖ ^ p < ε
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)), ‖u k j - a j‖ ^ p < ε / (n : ℝ) := by
        intro j _
        have hlt : ‖u k j - a j‖ < δ :=
          hN_j j k ((Finset.le_sup (Finset.mem_univ j)).trans hk)
        have hrpow : ‖u k j - a j‖ ^ p < δ ^ p :=
          (Real.rpow_lt_rpow_iff (norm_nonneg _) hδ.le hp0).mpr hlt
        have hδp : δ ^ p = ε / (n : ℝ) := by
          dsimp [δ]
          rw [one_div]
          exact Real.rpow_inv_rpow (div_pos hε hn_pos).le hp0.ne'
        rwa [hδp] at hrpow
      have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      calc
        ∑ j : Fin n, ‖u k j - a j‖ ^ p < ∑ _j : Fin n, (ε / (n : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty hne hterm
        _ = (n : ℝ) * (ε / (n : ℝ)) := by simp
        _ = ε := mul_div_cancel₀ ε hn_pos.ne'

end DiscBanachSpace

section DiscPOrthonormalBasis

/-- The disc-functional norm `‖f‖ = sup { ‖f x‖ : ‖x‖ ≤ 1 }` of a `𝕜`-linear functional
`f : X →ₗ[𝕜] 𝕜` on a disc-Banach space `D` over `𝕜`. -/
noncomputable def discFunctionalNorm {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (D : DiscBanachSpace 𝕜 X) (f : X →ₗ[𝕜] 𝕜) : ℝ :=
  sSup { r : ℝ | ∃ x : X, D.discNorm x ≤ 1 ∧ r = ‖f x‖ }

/-- Definitional expansion of `discFunctionalNorm D` as a function. -/
theorem discFunctionalNorm_def {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (D : DiscBanachSpace 𝕜 X) :
    discFunctionalNorm D = fun f ↦ sSup { r : ℝ | ∃ x : X, D.discNorm x ≤ 1 ∧ r = ‖f x‖ } := by
  rfl

/-- Evaluation of `discFunctionalNorm D` at a linear functional `f : X →ₗ[𝕜] 𝕜`. -/
@[simp]
theorem discFunctionalNorm_apply {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (D : DiscBanachSpace 𝕜 X) (f : X →ₗ[𝕜] 𝕜) :
    discFunctionalNorm D f = sSup { r : ℝ | ∃ x : X, D.discNorm x ≤ 1 ∧ r = ‖f x‖ } := by
  rfl

/-- Upper bound on `discFunctionalNorm D f` from a uniform bound on the unit disc. -/
theorem discFunctionalNorm_le_of_forall {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (D : DiscBanachSpace 𝕜 X) (f : X →ₗ[𝕜] 𝕜) {M : ℝ}
    (h : ∀ x : X, D.discNorm x ≤ 1 → ‖f x‖ ≤ M) : discFunctionalNorm D f ≤ M := by
  refine csSup_le ⟨0, ⟨0, by simp [D.discNorm_zero], by simp⟩⟩ ?_
  rintro r ⟨x, hx, rfl⟩
  exact h x hx

/-- Lower bound on `discFunctionalNorm D f` from a vector in the unit disc when the unit-disc
values are bounded above. -/
theorem le_discFunctionalNorm_of_discNorm_le_one {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (D : DiscBanachSpace 𝕜 X) (f : X →ₗ[𝕜] 𝕜)
    (hbdd : BddAbove { r : ℝ | ∃ x : X, D.discNorm x ≤ 1 ∧ r = ‖f x‖ })
    {x : X} (hx : D.discNorm x ≤ 1) : ‖f x‖ ≤ discFunctionalNorm D f :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- A `p`-orthonormal basis `({f_j}_{j=1}^n, {τ_j}_{j=1}^n)` for a finite-dimensional
disc-Banach space `D` over `𝕜` (Definition 2.11 in `APPROXIMATE.tex`), where
`f_j = basis.dualBasis j` are the coordinate functionals associated with `basis`. -/
structure DiscPOrthonormalBasis (n : ℕ) {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (D : DiscBanachSpace 𝕜 X) (p : ℝ) where
  /-- The underlying `𝕜`-basis `{τ_j}_{j=1}^n` of `X`. -/
  basis : Module.Basis (Fin n) 𝕜 X
  /-- Unit disc-functional norm of every coordinate functional `f_j` (Definition 2.11(i)). -/
  norm_coordFunctional : ∀ j : Fin n, discFunctionalNorm D (basis.dualBasis j) = 1
  /-- Unit disc-norm of every basis vector `τ_j` (Definition 2.11(i)). -/
  discNorm_basis : ∀ j : Fin n, D.discNorm (basis j) = 1
  /-- `p`-power expansion of the disc-norm in the basis (Definition 2.11(ii)). -/
  discNorm_sum_basis :
    ∀ a : Fin n → 𝕜, D.discNorm (∑ j : Fin n, a j • basis j) = ∑ j : Fin n, ‖a j‖ ^ p

private theorem discLpNorm_basisFun {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {p : ℝ} (hp0 : 0 < p)
    (j : Fin n) : discLpNorm p (Pi.basisFun 𝕜 (Fin n) j) = 1 := by
  rw [discLpNorm_apply]
  have hsingle : ∀ i : Fin n, ‖(Pi.basisFun 𝕜 (Fin n) j) i‖ ^ p = if i = j then (1 : ℝ) else 0 := by
    intro i
    rw [Pi.basisFun_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij, Real.zero_rpow hp0.ne']
  simp_rw [hsingle]
  simp

/-- For `0 < p < 1`, the canonical basis `Pi.basisFun 𝕜 (Fin n)` is a `p`-orthonormal basis
for `discLpDiscBanachSpace hp0 hp1`. -/
noncomputable def discLpDiscPOrthonormalBasis {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    DiscPOrthonormalBasis n (discLpDiscBanachSpace (n := n) (𝕜 := 𝕜) hp0 hp1) p where
  basis := Pi.basisFun 𝕜 (Fin n)
  norm_coordFunctional j := by
    let D := discLpDiscBanachSpace (n := n) (𝕜 := 𝕜) hp0 hp1
    let f := (Pi.basisFun 𝕜 (Fin n)).dualBasis j
    have h_ub : ∀ a : Fin n → 𝕜, D.discNorm a ≤ 1 → ‖f a‖ ≤ 1 := by
      intro a ha
      have hfa : f a = a j := by
        simp [f]
      rw [hfa]
      have hterm : ‖a j‖ ^ p ≤ 1 := by
        calc
          ‖a j‖ ^ p ≤ ∑ i : Fin n, ‖a i‖ ^ p :=
            Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (Finset.mem_univ j)
          _ = D.discNorm a := rfl
          _ ≤ 1 := ha
      by_contra hnot
      push Not at hnot
      have hgt : (1 : ℝ) < ‖a j‖ ^ p := by
        simpa using Real.rpow_lt_rpow zero_le_one hnot hp0
      linarith
    have hbdd : BddAbove { r : ℝ | ∃ a : Fin n → 𝕜, D.discNorm a ≤ 1 ∧ r = ‖f a‖ } := by
      refine ⟨1, ?_⟩
      rintro r ⟨a, ha, rfl⟩
      exact h_ub a ha
    refine le_antisymm (discFunctionalNorm_le_of_forall D f h_ub) ?_
    have hbasis_norm : D.discNorm (Pi.basisFun 𝕜 (Fin n) j) ≤ 1 :=
      (discLpNorm_basisFun hp0 j).le
    have hval : ‖f (Pi.basisFun 𝕜 (Fin n) j)‖ = 1 := by
      simp [f]
    calc
      (1 : ℝ) = ‖f (Pi.basisFun 𝕜 (Fin n) j)‖ := hval.symm
      _ ≤ discFunctionalNorm D f :=
        le_discFunctionalNorm_of_discNorm_le_one D f hbdd hbasis_norm
  discNorm_basis := discLpNorm_basisFun hp0
  discNorm_sum_basis a := by
    have hsum : (∑ j : Fin n, a j • Pi.basisFun 𝕜 (Fin n) j) = a := by
      ext i
      simp [Pi.basisFun_apply, Pi.single_apply]
    change discLpNorm p (∑ j : Fin n, a j • Pi.basisFun 𝕜 (Fin n) j) = ∑ j : Fin n, ‖a j‖ ^ p
    rw [hsum, discLpNorm_apply]

/-- For `1 < p` and `0 < n`, no disc-Banach space over `𝕜` admits a `p`-orthonormal basis in the
sense of Definition 2.11 (demonstrating that the `0 < p < 1` regime is essential). -/
theorem no_discPOrthonormalBasis_of_one_lt_p {n : ℕ} {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X]
    [Module 𝕜 X] (D : DiscBanachSpace 𝕜 X) {p : ℝ} (hp : 1 < p) (hn : 0 < n) :
    IsEmpty (DiscPOrthonormalBasis n D p) := by
  refine ⟨fun B ↦ ?_⟩
  let j₀ : Fin n := ⟨0, hn⟩
  let a : Fin n → 𝕜 := Pi.single j₀ (2 : 𝕜)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hsum_vec : (∑ j : Fin n, a j • B.basis j) = (2 : 𝕜) • B.basis j₀ := by
    rw [Finset.sum_eq_single j₀]
    · simp [a]
    · intro j _ hj
      simp [a, Pi.single_eq_of_ne hj]
    · intro hmem
      exact absurd (Finset.mem_univ j₀) hmem
  have hsum_pow : (∑ j : Fin n, ‖a j‖ ^ p) = (2 : ℝ) ^ p := by
    rw [Finset.sum_eq_single j₀]
    · simp [a]
    · intro j _ hj
      simp [a, Pi.single_eq_of_ne hj, Real.zero_rpow hp0.ne']
    · intro hmem
      exact absurd (Finset.mem_univ j₀) hmem
  have heq : D.discNorm ((2 : 𝕜) • B.basis j₀) = (2 : ℝ) ^ p := by
    have h := B.discNorm_sum_basis a
    rwa [hsum_vec, hsum_pow] at h
  have hle : D.discNorm ((2 : 𝕜) • B.basis j₀) ≤ 2 := by
    have h1 : (1 : ℝ) ≤ ‖(2 : 𝕜)‖ := by norm_num
    calc
      D.discNorm ((2 : 𝕜) • B.basis j₀) ≤ ‖(2 : 𝕜)‖ * D.discNorm (B.basis j₀) :=
        D.discNorm_smul_le (2 : 𝕜) (B.basis j₀) h1
      _ = 2 * 1 := by rw [B.discNorm_basis j₀]; norm_num
      _ = 2 := mul_one 2
  have h2p : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (1 : ℝ) := by
    simpa [heq] using hle
  have hp_le : p ≤ 1 := (Real.rpow_le_rpow_left_iff one_lt_two).mp h2p
  linarith

end DiscPOrthonormalBasis

end Papers.arxiv_2307_01215
