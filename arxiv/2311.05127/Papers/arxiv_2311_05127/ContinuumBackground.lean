module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Paige Bright, Ben Lund, and Thang Pham, "On a radial projection conjecture and pinned directions
   in finite spaces", arXiv:2311.05127 (v2), https://arxiv.org/abs/2311.05127. Original paper
   copyright (c) 2023-2025 Paige Bright, Ben Lund, and Thang Pham, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.MeasureTheory.RadialProjection.Basic

import PaperLib.MeasureTheory.RadialProjection.OrponenShmerkinWang

/-!
# Continuum Euclidean Radial Projection Background (`arXiv:2311.05127v2`)

This module formalizes the motivational continuum Euclidean radial projection analogs of Theorems
1.1 and 1.2 by Orponen–Shmerkin–Wang (`[OSW]`, cited in passing in Section 1.2 "Main ideas" of
Paige Bright, Ben Lund, and Thang Pham, *On a radial projection conjecture and pinned directions in
finite spaces*, `arXiv:2311.05127v2`, `Arxiv_2025__1_.tex`), together with the earlier continuum
radial projection bounds of Liu (`[liu]`, listed in the bibliography) and Mattila–Orponen.

For a center $y \in \mathbb{R}^d$ and subset $E \subseteq \mathbb{R}^d$, the Euclidean radial
projection $\pi^y(x) = \|x - y\|^{-1}(x - y)$ (`EuclideanSpace.radialProj y x`) maps
$E \setminus \{y\}$ onto the spherical direction set $\pi^y(E) \subseteq S^{d - 1}$
(`EuclideanSpace.radialProjSet y E`). We establish:

- equivalence between ambient Euclidean and unit-sphere $(d - 1)$-dimensional Hausdorff visibility
  exceptional sets and between real-valued and `ℝ≥0∞`-valued strict radial dimension-drop
  conditions on `EuclideanSpace ℝ (Fin d)` (proved under standard Lean axioms);
- Mattila and Orponen's $(d - 1)$-dimensional Hausdorff visibility bound in `ℝ≥0∞` and `ℝ`
  (proved under standard Lean axioms);
- Liu's small-set radial projection dimension bound in `ℝ≥0∞` and `ℝ`;
- Orponen, Shmerkin, and Wang's resolution of the Liu–Orponen small-set radial projection
  conjecture for $\dim_H(E) \in (k - 1, k]$ with $k \in \{0, 1, \dots, d - 1\}$ (continuum analog
  of Theorem 1.1);
- Orponen, Shmerkin, and Wang's large-set sub-threshold radial projection bound for
  $\dim_H(E) > d - 1$ and $s \le d - 1$ (continuum analog of Theorem 1.2), together with
  unconditional emptiness in Lean under standard axioms whenever $d - 1 + s - \dim_H(E) \le 0$;
- concrete intended-domain sharpness and non-vacuity witnesses on the horizontal coordinate plane
  $E = \{x \in \mathbb{R}^3 : x_2 = 0\}$ ($d = 3$, $k = 2$) and the closed unit disk in
  $\mathbb{R}^2$ ($d = 2$, $s = 1$).

The continuum radial projection bounds of Mattila–Orponen (2016), Liu (2020), and
Orponen–Shmerkin–Wang (2024) instantiate the canonical Euclidean pillars exported by
`PaperLib.MeasureTheory.RadialProjection.OrponenShmerkinWang`.

## Main declarations

- `Papers.arxiv_2311_05127.toReal_dimH_radialProjSet_lt_toReal_dimH_iff`,
  `Papers.arxiv_2311_05127.setOf_toReal_dimH_radialProjSet_lt_eq`,
  `Papers.arxiv_2311_05127.setOf_hausdorffMeasure_image_radialProj_eq_zero`:
  real-to-extended-real equivalence for strict radial dimension drop and ambient-versus-spherical
  visibility exceptional sets.
- `Papers.arxiv_2311_05127.dimH_radialProj_hausdorffMeasure_zero_le_conti_one`,
  `Papers.arxiv_2311_05127.toReal_dimH_radialProj_hausdorffMeasure_zero_le_conti_one`,
  `Papers.arxiv_2311_05127.toReal_dimH_image_radialProj_hausdorffMeasure_zero_le_conti_one`:
  Mattila–Orponen radial visibility bound in `ℝ≥0∞` and `ℝ` (spherical and ambient image forms).
- `Papers.arxiv_2311_05127.dimH_radialProj_lt_self_le_conti_two`,
  `Papers.arxiv_2311_05127.toReal_dimH_radialProj_lt_self_le_conti_two`: Liu's small-set radial
  projection exceptional-set bound in `ℝ≥0∞` and `ℝ`.
- `Papers.arxiv_2311_05127.dimH_radialProj_lt_self_le_of_mem_Ioc`,
  `Papers.arxiv_2311_05127.toReal_dimH_radialProj_lt_self_le_of_mem_Ioc`,
  `Papers.arxiv_2311_05127.toReal_dimH_radialProj_lt_self_le_of_mem_Icc`: Orponen–Shmerkin–Wang
  small-set radial projection theorem for $\dim_H(E) \in (k - 1, k]$.
- `Papers.arxiv_2311_05127.dimH_radialProj_lt_ofReal_le_conj12`,
  `Papers.arxiv_2311_05127.toReal_dimH_radialProj_lt_le_max_conj12`,
  `Papers.arxiv_2311_05127.toReal_dimH_radialProj_lt_le_conj12`,
  `Papers.arxiv_2311_05127.radialProj_lt_eq_empty_of_nonpos_conj12`: Orponen–Shmerkin–Wang
  large-set sub-threshold radial projection theorem in `ℝ≥0∞` and `ℝ`, plus emptiness for
  nonpositive target exponents.
- `Papers.arxiv_2311_05127.borel_plane_radialProj_conjec_eq`,
  `Papers.arxiv_2311_05127.exists_borel_plane_radialProj_conjec_witness`,
  `Papers.arxiv_2311_05127.exists_borel_closedBall_radialProj_conj12_witness`: non-degenerate
  intended-domain witnesses in $\mathbb{R}^3$ and $\mathbb{R}^2$.

## Source correspondence

- `Arxiv_2025__1_.tex` (`arXiv:2311.05127v2`):
  - Continuous analogs of Theorems 1.1 and 1.2 (cited in Section 1.2 "Main ideas") proved by
    T. Orponen, P. Shmerkin, and H. Wang, *Geom. Funct. Anal.* 34(1) (2024), 164–201 (cited as
    `[OSW]`): `dimH_radialProj_lt_self_le_of_mem_Ioc`,
    `toReal_dimH_radialProj_lt_self_le_of_mem_Ioc`,
    `toReal_dimH_radialProj_lt_self_le_of_mem_Icc`, `dimH_radialProj_lt_ofReal_le_conj12`,
    `toReal_dimH_radialProj_lt_le_max_conj12`, `toReal_dimH_radialProj_lt_le_conj12`,
    `radialProj_lt_eq_empty_of_nonpos_conj12`, `borel_plane_radialProj_conjec_eq`,
    `exists_borel_plane_radialProj_conjec_witness`,
    `exists_borel_closedBall_radialProj_conj12_witness`.
  - Earlier continuum radial projection background bounds by B. Liu, *Rev. Mat. Iberoam.* 37(4)
    (2020), 1307–1319 (listed in the bibliography as `[liu]`) and P. Mattila and T. Orponen,
    *Proc. Amer. Math. Soc.* 144(8) (2016), 3419–3430:
    `dimH_radialProj_hausdorffMeasure_zero_le_conti_one`,
    `toReal_dimH_radialProj_hausdorffMeasure_zero_le_conti_one`,
    `toReal_dimH_image_radialProj_hausdorffMeasure_zero_le_conti_one`,
    `dimH_radialProj_lt_self_le_conti_two`, `toReal_dimH_radialProj_lt_self_le_conti_two`.
-/

public section

namespace Papers.arxiv_2311_05127

open MeasureTheory Set
open scoped ENNReal

/-! ### Real-valued Hausdorff dimension and ambient-image comparison lemmas -/

/-- Because both `EuclideanSpace.radialProjSet y E` and `E` have finite Hausdorff dimension in
`EuclideanSpace ℝ (Fin d)`, strict inequality between their real-valued Hausdorff dimensions is
equivalent to strict inequality in `ℝ≥0∞`. -/
theorem toReal_dimH_radialProjSet_lt_toReal_dimH_iff {d : ℕ}
    (y : EuclideanSpace ℝ (Fin d)) (E : Set (EuclideanSpace ℝ (Fin d))) :
    (dimH (EuclideanSpace.radialProjSet y E)).toReal < (dimH E).toReal ↔
      dimH (EuclideanSpace.radialProjSet y E) < dimH E :=
  ENNReal.toReal_lt_toReal (dimH_radialProjSet_lt_top y E).ne (dimH_euclidean_lt_top E).ne

/-- Equality of the real-valued and `ℝ≥0∞`-valued strict radial dimension-drop exceptional sets for
any subset `E` of `EuclideanSpace ℝ (Fin d)`. -/
theorem setOf_toReal_dimH_radialProjSet_lt_eq {d : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    {y : EuclideanSpace ℝ (Fin d) |
      (dimH (EuclideanSpace.radialProjSet y E)).toReal < (dimH E).toReal} =
    {y : EuclideanSpace ℝ (Fin d) |
      dimH (EuclideanSpace.radialProjSet y E) < dimH E} := by
  ext y
  exact toReal_dimH_radialProjSet_lt_toReal_dimH_iff y E

/-- For `1 ≤ d`, the set of centers `y` in `EuclideanSpace ℝ (Fin d)` from which the ambient radial
projection image `EuclideanSpace.radialProj y '' (E \ {y})` has `(d - 1)`-dimensional Hausdorff
measure zero coincides with the spherical exceptional set for `EuclideanSpace.radialProjSet y E`. -/
theorem setOf_hausdorffMeasure_image_radialProj_eq_zero {d : ℕ} (hd : 1 ≤ d)
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    {y : EuclideanSpace ℝ (Fin d) |
      μH[(d : ℝ) - 1] (EuclideanSpace.radialProj y '' (E \ {y})) = 0} =
    {y : EuclideanSpace ℝ (Fin d) |
      μH[(d : ℝ) - 1] (EuclideanSpace.radialProjSet y E) = 0} := by
  have hs : 0 ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hd)
  ext y
  simp only [mem_ofPred_eq, ← EuclideanSpace.image_coe_radialProjSet,
    hausdorffMeasure_image_coe_radialProjSet hs y E]

/-! ### Mattila–Orponen radial visibility bound -/

/-- **Mattila–Orponen continuum radial visibility bound** (`ℝ≥0∞` form). For any Borel subset `E`
of `EuclideanSpace ℝ (Fin d)` satisfying `ENNReal.ofReal ((d : ℝ) - 1) < dimH E`, the set of
centers `y` from which `EuclideanSpace.radialProjSet y E` has `(d - 1)`-dimensional Hausdorff
measure zero has Hausdorff dimension at most `ENNReal.ofReal (2 * ((d : ℝ) - 1) - (dimH E).toReal)`.
-/
theorem dimH_radialProj_hausdorffMeasure_zero_le_conti_one {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hBorel : MeasurableSet E)
    (hdim : ENNReal.ofReal ((d : ℝ) - 1) < dimH E) :
    dimH {y : EuclideanSpace ℝ (Fin d) |
        μH[(d : ℝ) - 1] (EuclideanSpace.radialProjSet y E) = 0} ≤
      ENNReal.ofReal (2 * ((d : ℝ) - 1) - (dimH E).toReal) :=
  mattila_orponen_radialProj_hausdorffMeasure_zero hBorel hdim

/-- **Mattila–Orponen continuum radial visibility bound** (real-valued form). In ambient dimension
`2 ≤ d`, if `E` is a Borel subset of `EuclideanSpace ℝ (Fin d)` satisfying
`(d : ℝ) - 1 < (dimH E).toReal`, then the `(d - 1)`-dimensional Hausdorff visibility exceptional
set has real Hausdorff dimension at most `2 * ((d : ℝ) - 1) - (dimH E).toReal`. -/
theorem toReal_dimH_radialProj_hausdorffMeasure_zero_le_conti_one {d : ℕ} (hd : 2 ≤ d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hBorel : MeasurableSet E)
    (hdim : (d : ℝ) - 1 < (dimH E).toReal) :
    (dimH {y : EuclideanSpace ℝ (Fin d) |
        μH[(d : ℝ) - 1] (EuclideanSpace.radialProjSet y E) = 0}).toReal ≤
      2 * ((d : ℝ) - 1) - (dimH E).toReal := by
  have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : 0 < (dimH E).toReal := by linarith
  have hdim_enn : ENNReal.ofReal ((d : ℝ) - 1) < dimH E := by
    calc ENNReal.ofReal ((d : ℝ) - 1)
        < ENNReal.ofReal (dimH E).toReal := (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hdim
      _ = dimH E := ENNReal.ofReal_toReal (dimH_euclidean_lt_top E).ne
  have hE_le : (dimH E).toReal ≤ d := by
    simpa only [ENNReal.toReal_natCast] using
      ENNReal.toReal_mono (ENNReal.natCast_ne_top d) (dimH_euclidean_le E)
  have hnonneg : 0 ≤ 2 * ((d : ℝ) - 1) - (dimH E).toReal := by linarith
  simpa only [ENNReal.toReal_ofReal hnonneg] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (dimH_radialProj_hausdorffMeasure_zero_le_conti_one hBorel hdim_enn)

/-- Ambient Euclidean image form of the Mattila–Orponen radial visibility bound: for `2 ≤ d` and
any Borel subset `E` of `EuclideanSpace ℝ (Fin d)` with `(d : ℝ) - 1 < (dimH E).toReal`, the set of
centers `y` with `μH[(d : ℝ) - 1] (EuclideanSpace.radialProj y '' (E \ {y})) = 0` has real Hausdorff
dimension at most `2 * ((d : ℝ) - 1) - (dimH E).toReal`. -/
theorem toReal_dimH_image_radialProj_hausdorffMeasure_zero_le_conti_one {d : ℕ} (hd : 2 ≤ d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hBorel : MeasurableSet E)
    (hdim : (d : ℝ) - 1 < (dimH E).toReal) :
    (dimH {y : EuclideanSpace ℝ (Fin d) |
        μH[(d : ℝ) - 1] (EuclideanSpace.radialProj y '' (E \ {y})) = 0}).toReal ≤
      2 * ((d : ℝ) - 1) - (dimH E).toReal := by
  rw [setOf_hausdorffMeasure_image_radialProj_eq_zero (by omega) E]
  exact toReal_dimH_radialProj_hausdorffMeasure_zero_le_conti_one hd hBorel hdim

/-! ### Liu's small-set radial projection bound -/

/-- **Liu's continuum small-set radial projection bound** (`ℝ≥0∞` form). For `1 ≤ d` and any Borel
subset `E` of `EuclideanSpace ℝ (Fin d)` satisfying `(dimH E).toReal ≤ (d : ℝ) - 1`, the strict
dimension-drop exceptional set `{y | dimH (EuclideanSpace.radialProjSet y E) < dimH E}` has
Hausdorff dimension at most
`ENNReal.ofReal (min (2 * ((d : ℝ) - 1) - (dimH E).toReal) ((dimH E).toReal + 1))`. -/
theorem dimH_radialProj_lt_self_le_conti_two {d : ℕ} (hd : 1 ≤ d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hBorel : MeasurableSet E)
    (hdim : (dimH E).toReal ≤ (d : ℝ) - 1) :
    dimH {y : EuclideanSpace ℝ (Fin d) |
        dimH (EuclideanSpace.radialProjSet y E) < dimH E} ≤
      ENNReal.ofReal (min (2 * ((d : ℝ) - 1) - (dimH E).toReal) ((dimH E).toReal + 1)) :=
  liu_radialProj_dimH_le hd hBorel hdim

/-- **Liu's continuum small-set radial projection bound** (real-valued form). For `1 ≤ d` and any
Borel subset `E` of `EuclideanSpace ℝ (Fin d)` satisfying `(dimH E).toReal ≤ (d : ℝ) - 1`, the set
of centers `y` with `(dimH (EuclideanSpace.radialProjSet y E)).toReal < (dimH E).toReal` has real
Hausdorff dimension at most `min (2 * ((d : ℝ) - 1) - (dimH E).toReal) ((dimH E).toReal + 1)`. -/
theorem toReal_dimH_radialProj_lt_self_le_conti_two {d : ℕ} (hd : 1 ≤ d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hBorel : MeasurableSet E)
    (hdim : (dimH E).toReal ≤ (d : ℝ) - 1) :
    (dimH {y : EuclideanSpace ℝ (Fin d) |
        (dimH (EuclideanSpace.radialProjSet y E)).toReal < (dimH E).toReal}).toReal ≤
      min (2 * ((d : ℝ) - 1) - (dimH E).toReal) ((dimH E).toReal + 1) := by
  rw [setOf_toReal_dimH_radialProjSet_lt_eq]
  exact toReal_liu_radialProj_dimH_le hd hBorel hdim

/-! ### Orponen–Shmerkin–Wang small-set radial projection theorem -/

/-- **Orponen–Shmerkin–Wang small-set radial projection theorem** (`ℝ≥0∞` form). For integers
`k < d` and any Borel subset `E` of `EuclideanSpace ℝ (Fin d)` with
`(dimH E).toReal ∈ Set.Ioc ((k : ℝ) - 1) (k : ℝ)`, the strict dimension-drop exceptional set
`{y | dimH (EuclideanSpace.radialProjSet y E) < dimH E}` has Hausdorff dimension at most `k`. -/
theorem dimH_radialProj_lt_self_le_of_mem_Ioc {d k : ℕ} (hk : k < d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hBorel : MeasurableSet E)
    (hdim : (dimH E).toReal ∈ Set.Ioc ((k : ℝ) - 1) (k : ℝ)) :
    dimH {y : EuclideanSpace ℝ (Fin d) |
        dimH (EuclideanSpace.radialProjSet y E) < dimH E} ≤ k :=
  orponen_shmerkin_wang_radialProj_small hk hBorel hdim.1 hdim.2

/-- **Orponen–Shmerkin–Wang small-set radial projection theorem** (real-valued form). For integers
`k < d` and any Borel subset `E` of `EuclideanSpace ℝ (Fin d)` with
`(dimH E).toReal ∈ Set.Ioc ((k : ℝ) - 1) (k : ℝ)`, the set of centers `y` satisfying
`(dimH (EuclideanSpace.radialProjSet y E)).toReal < (dimH E).toReal` has real Hausdorff dimension
at most `k`. -/
theorem toReal_dimH_radialProj_lt_self_le_of_mem_Ioc {d k : ℕ} (hk : k < d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hBorel : MeasurableSet E)
    (hdim : (dimH E).toReal ∈ Set.Ioc ((k : ℝ) - 1) (k : ℝ)) :
    (dimH {y : EuclideanSpace ℝ (Fin d) |
        (dimH (EuclideanSpace.radialProjSet y E)).toReal < (dimH E).toReal}).toReal ≤ k := by
  rw [setOf_toReal_dimH_radialProjSet_lt_eq]
  exact toReal_dimH_radialProj_lt_self_le hk hBorel hdim.1 hdim.2

/-- Discrete-interval formulation of the Orponen–Shmerkin–Wang small-set radial projection bound:
for `1 ≤ d`, `k ∈ Finset.Icc 0 (d - 1)`, and any Borel subset `E` of `EuclideanSpace ℝ (Fin d)` with
`(dimH E).toReal ∈ Set.Ioc ((k : ℝ) - 1) (k : ℝ)`, the set of centers `y` with
`(dimH (EuclideanSpace.radialProjSet y E)).toReal < (dimH E).toReal` has real Hausdorff dimension
at most `k`. -/
theorem toReal_dimH_radialProj_lt_self_le_of_mem_Icc {d k : ℕ} (hd : 1 ≤ d)
    (hk : k ∈ Finset.Icc 0 (d - 1)) {E : Set (EuclideanSpace ℝ (Fin d))}
    (hBorel : MeasurableSet E)
    (hdim : (dimH E).toReal ∈ Set.Ioc ((k : ℝ) - 1) (k : ℝ)) :
    (dimH {y : EuclideanSpace ℝ (Fin d) |
        (dimH (EuclideanSpace.radialProjSet y E)).toReal < (dimH E).toReal}).toReal ≤ k := by
  have hk_le : k ≤ d - 1 := (Finset.mem_Icc.mp hk).2
  exact toReal_dimH_radialProj_lt_self_le_of_mem_Ioc (Nat.lt_of_le_pred hd hk_le) hBorel hdim

/-! ### Orponen–Shmerkin–Wang large-set sub-threshold radial projection theorem -/

/-- **Orponen–Shmerkin–Wang large-set radial projection theorem** (`ℝ≥0∞` form). For `1 ≤ d`, any
Borel subset `E` of `EuclideanSpace ℝ (Fin d)` satisfying `(d : ℝ) - 1 < (dimH E).toReal`, and any
real threshold `s ≤ (d : ℝ) - 1`, the sub-threshold exceptional set
`{y | (dimH (EuclideanSpace.radialProjSet y E)).toReal < s}` has Hausdorff dimension at most
`ENNReal.ofReal ((d : ℝ) - 1 + s - (dimH E).toReal)`. -/
theorem dimH_radialProj_lt_ofReal_le_conj12 {d : ℕ} (hd : 1 ≤ d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hBorel : MeasurableSet E)
    (hdim : (d : ℝ) - 1 < (dimH E).toReal) {s : ℝ} (hs : s ≤ (d : ℝ) - 1) :
    dimH {y : EuclideanSpace ℝ (Fin d) |
        (dimH (EuclideanSpace.radialProjSet y E)).toReal < s} ≤
      ENNReal.ofReal ((d : ℝ) - 1 + s - (dimH E).toReal) := by
  have hd_real : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : 0 < (dimH E).toReal := by linarith
  have hdim_enn : ENNReal.ofReal ((d : ℝ) - 1) < dimH E := by
    calc ENNReal.ofReal ((d : ℝ) - 1)
        < ENNReal.ofReal (dimH E).toReal := (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hdim
      _ = dimH E := ENNReal.ofReal_toReal (dimH_euclidean_lt_top E).ne
  have hset : {y : EuclideanSpace ℝ (Fin d) |
      (dimH (EuclideanSpace.radialProjSet y E)).toReal < s} =
      {y : EuclideanSpace ℝ (Fin d) |
        dimH (EuclideanSpace.radialProjSet y E) < ENNReal.ofReal s} := by
    ext y
    simp only [mem_ofPred_eq, dimH_radialProjSet_lt_ofReal_iff]
  rw [hset]
  exact orponen_shmerkin_wang_radialProj_large hBorel hdim_enn hs

/-- Clamped real-valued form of the Orponen–Shmerkin–Wang large-set radial projection bound: for
`1 ≤ d`, any Borel subset `E` of `EuclideanSpace ℝ (Fin d)` satisfying
`(d : ℝ) - 1 < (dimH E).toReal`, and any real threshold `s ≤ (d : ℝ) - 1`, the sub-threshold
exceptional set `{y | (dimH (EuclideanSpace.radialProjSet y E)).toReal < s}` has real Hausdorff
dimension at most `max 0 ((d : ℝ) - 1 + s - (dimH E).toReal)`. -/
theorem toReal_dimH_radialProj_lt_le_max_conj12 {d : ℕ} (hd : 1 ≤ d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hBorel : MeasurableSet E)
    (hdim : (d : ℝ) - 1 < (dimH E).toReal) {s : ℝ} (hs : s ≤ (d : ℝ) - 1) :
    (dimH {y : EuclideanSpace ℝ (Fin d) |
        (dimH (EuclideanSpace.radialProjSet y E)).toReal < s}).toReal ≤
      max 0 ((d : ℝ) - 1 + s - (dimH E).toReal) :=
  toReal_dimH_radialProj_lt_le_max hd hBorel hdim hs

/-- Unclamped real-valued form of the Orponen–Shmerkin–Wang large-set radial projection bound in the
nonnegative-exponent regime: for any Borel subset `E` of `EuclideanSpace ℝ (Fin d)` satisfying
`(d : ℝ) - 1 < (dimH E).toReal` and any real threshold `s ≤ (d : ℝ) - 1` with
`0 ≤ (d : ℝ) - 1 + s - (dimH E).toReal`, the sub-threshold exceptional set
`{y | (dimH (EuclideanSpace.radialProjSet y E)).toReal < s}` has real Hausdorff dimension at most
`(d : ℝ) - 1 + s - (dimH E).toReal`. -/
theorem toReal_dimH_radialProj_lt_le_conj12 {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hBorel : MeasurableSet E)
    (hdim : (d : ℝ) - 1 < (dimH E).toReal) {s : ℝ} (hs : s ≤ (d : ℝ) - 1)
    (hnonneg : 0 ≤ (d : ℝ) - 1 + s - (dimH E).toReal) :
    (dimH {y : EuclideanSpace ℝ (Fin d) |
        (dimH (EuclideanSpace.radialProjSet y E)).toReal < s}).toReal ≤
      (d : ℝ) - 1 + s - (dimH E).toReal :=
  toReal_dimH_radialProj_lt_le hBorel hdim hs hnonneg

/-- Unconditional emptiness of the real-valued sub-threshold radial projection exceptional set when
the target bound `(d : ℝ) - 1 + s - (dimH E).toReal` is nonpositive (`s ≤ (d : ℝ) - 1`), proved in
standard Lean axioms from the universal radial cone dimension inequality. -/
theorem radialProj_lt_eq_empty_of_nonpos_conj12 {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ} (hs : s ≤ (d : ℝ) - 1)
    (hnonpos : (d : ℝ) - 1 + s - (dimH E).toReal ≤ 0) :
    {y : EuclideanSpace ℝ (Fin d) |
      (dimH (EuclideanSpace.radialProjSet y E)).toReal < s} = ∅ := by
  have hset : {y : EuclideanSpace ℝ (Fin d) |
      (dimH (EuclideanSpace.radialProjSet y E)).toReal < s} =
      {y : EuclideanSpace ℝ (Fin d) |
        dimH (EuclideanSpace.radialProjSet y E) < ENNReal.ofReal s} := by
    ext y
    simp only [mem_ofPred_eq, dimH_radialProjSet_lt_ofReal_iff]
  rw [hset]
  exact radialProj_large_exceptional_eq_empty_of_nonpos hs hnonpos

/-! ### Non-degenerate intended-domain sharpness and non-vacuity witnesses -/

/-- Exact attainment of the small-set radial projection bound on the horizontal coordinate plane
`E = {x | x 2 = 0}` in `EuclideanSpace ℝ (Fin 3)` (`d = 3`, `k = 2`): `E` is Borel measurable with
`(dimH E).toReal = 2 ∈ (1, 2]`, and its strict dimension-drop exceptional set has Hausdorff
dimension equal to `2`. -/
theorem borel_plane_radialProj_conjec_eq :
    let E : Set (EuclideanSpace ℝ (Fin 3)) := {x | x 2 = 0}
    MeasurableSet E ∧
      (dimH E).toReal ∈ Set.Ioc ((2 : ℝ) - 1) 2 ∧
      dimH {y : EuclideanSpace ℝ (Fin 3) |
        dimH (EuclideanSpace.radialProjSet y E) < dimH E} = 2 ∧
      (dimH {y : EuclideanSpace ℝ (Fin 3) |
        dimH (EuclideanSpace.radialProjSet y E) < dimH E}).toReal = 2 := by
  intro E
  let E₀ : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, 2 ≤ i.val → x i = 0}
  have hE_eq : E = E₀ := by
    ext x
    simp only [E, E₀, mem_ofPred_eq]
    constructor
    · intro hx i hi
      have hi2 : i = 2 := Fin.ext (by omega)
      rw [hi2, hx]
    · intro hx
      exact hx 2 le_rfl
  obtain ⟨hmeas₀, hdim₀, _⟩ :=
    le_dimH_radialProj_exceptional_coordSubspace (d := 3) (k := 2) (by decide) (by decide)
  have hexc₀ : dimH {y : EuclideanSpace ℝ (Fin 3) |
      dimH (EuclideanSpace.radialProjSet y E₀) < dimH E₀} = (2 : ℕ) :=
    dimH_radialProj_exceptional_coordSubspace_eq (d := 3) (k := 2) (by decide) (by decide)
  rw [hE_eq]
  have htoRealE₀ : (dimH E₀).toReal = 2 := by
    rw [hdim₀]
    norm_num
  have hexc₂ : dimH {y : EuclideanSpace ℝ (Fin 3) |
      dimH (EuclideanSpace.radialProjSet y E₀) < dimH E₀} = 2 := by
    simpa using hexc₀
  refine ⟨hmeas₀, ?_, hexc₂, ?_⟩
  · rw [htoRealE₀]
    exact ⟨by norm_num, le_rfl⟩
  · rw [hexc₂]
    norm_num

/-- Non-degenerate intended-domain witness in `EuclideanSpace ℝ (Fin 3)` (`d = 3`, `k = 2`)
verifying simultaneously `k < 3`, Borel measurability of `E = {x | x 2 = 0}`,
`(dimH E).toReal ∈ Set.Ioc ((2 : ℝ) - 1) 2`, and exact equality
`(dimH {y | dimH (EuclideanSpace.radialProjSet y E) < dimH E}).toReal = 2`. -/
theorem exists_borel_plane_radialProj_conjec_witness :
    ∃ E : Set (EuclideanSpace ℝ (Fin 3)),
      E = {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0} ∧
      (2 : ℕ) < 3 ∧
      MeasurableSet E ∧
      (dimH E).toReal ∈ Set.Ioc ((2 : ℝ) - 1) 2 ∧
      (dimH {y : EuclideanSpace ℝ (Fin 3) |
        dimH (EuclideanSpace.radialProjSet y E) < dimH E}).toReal = 2 := by
  obtain ⟨hmeas, hIoc, _, htoReal⟩ := borel_plane_radialProj_conjec_eq
  exact ⟨{x : EuclideanSpace ℝ (Fin 3) | x 2 = 0}, rfl, by decide, hmeas, hIoc, htoReal⟩

/-- Non-degenerate intended-domain witness in `EuclideanSpace ℝ (Fin 2)` (`d = 2`, `s = 1`) for the
large-set radial projection regime: the closed unit disk `E = Metric.closedBall 0 1` is compact and
Borel measurable with `(dimH E).toReal = 2 > 2 - 1`, and its sub-threshold exceptional set at
`s = 1` has Hausdorff dimension `0 = 2 - 1 + 1 - (dimH E).toReal`. -/
theorem exists_borel_closedBall_radialProj_conj12_witness :
    ∃ E : Set (EuclideanSpace ℝ (Fin 2)),
      E = Metric.closedBall 0 1 ∧
      MeasurableSet E ∧
      (2 : ℝ) - 1 < (dimH E).toReal ∧
      (dimH {y : EuclideanSpace ℝ (Fin 2) |
        (dimH (EuclideanSpace.radialProjSet y E)).toReal < 1}).toReal = 0 := by
  let E : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  have hmeas : MeasurableSet E := Metric.isClosed_closedBall.measurableSet
  have hne_int : (interior E).Nonempty :=
    ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self zero_lt_one)⟩
  have hdimE : (dimH E).toReal = 2 := by
    rw [Real.dimH_of_nonempty_interior hne_int, finrank_euclideanSpace_fin]
    norm_num
  have hgt : ((2 : ℕ) : ℝ) - 1 < (dimH E).toReal := by norm_num [hdimE]
  have hle : (dimH {y : EuclideanSpace ℝ (Fin 2) |
      (dimH (EuclideanSpace.radialProjSet y E)).toReal < 1}).toReal ≤
      ((2 : ℕ) : ℝ) - 1 + 1 - (dimH E).toReal :=
    toReal_dimH_radialProj_lt_le_conj12 (d := 2) hmeas hgt (by norm_num) (by norm_num [hdimE])
  have heq : (dimH {y : EuclideanSpace ℝ (Fin 2) |
      (dimH (EuclideanSpace.radialProjSet y E)).toReal < 1}).toReal = 0 :=
    le_antisymm (hle.trans_eq (by norm_num [hdimE])) ENNReal.toReal_nonneg
  exact ⟨E, rfl, hmeas, by norm_num [hdimE], heq⟩

end Papers.arxiv_2311_05127
