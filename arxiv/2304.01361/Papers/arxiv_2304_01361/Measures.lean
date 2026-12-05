module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang-Jian Zhao, "Orlicz
   log-Aleksandrov-Fenchel inequality", arXiv:2304.01361 (v1), https://arxiv.org/abs/2304.01361.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.MixedVolume.MixedAreaMeasure
public import PaperLib.Geometry.Convex.PolarSection

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Orlicz Functions, Mixed Volume Measures, and Orlicz Multiple Mixed Volume Measures

Formalizes the admissible Orlicz function class $\Phi$, support-function positivity and
continuity on $S^{n-1}$ for convex bodies containing the origin in their interior, the Orlicz
multiple mixed volume $V_\varphi$ (Definition 3.1), the mixed volume measure $dv$ and its
probability normalization $d\bar{V}$ (Definition 4.1), and the Orlicz multiple mixed volume
measure $dv_\varphi$ and its probability normalization $d\bar{V}_\varphi$ (Definition 4.2) of
Chang-Jian Zhao (`arXiv:2304.01361v1`).

## Main declarations

- `Papers.«arxiv-2304.01361».IsOrliczFunction`: admissible Orlicz functions $\varphi \in \Phi$ on
  $[0, \infty)$, with `nonneg`, `strictMonoOn`, `monotoneOn`, `continuousOn_Ioi`,
  `isOrliczFunction_id`, and `isOrliczFunction_rpow`.
- `Papers.«arxiv-2304.01361».orliczMultipleMixedVolume`,
  `Papers.«arxiv-2304.01361».orliczMixedQuermassintegral`,
  `Papers.«arxiv-2304.01361».orliczMixedVolume`: Definition 3.1 ($V_\varphi$, $W_{\varphi, i}$,
  $V_\varphi(K, L)$) and specialization/positivity theorems.
- `Papers.«arxiv-2304.01361».mixedVolumeMeasure`,
  `Papers.«arxiv-2304.01361».normalizedMixedVolumeMeasure`: Definition 4.1 ($dv$ and $d\bar{V}$),
  finiteness, total mass, probability normalization, and integral identities.
- `Papers.«arxiv-2304.01361».orliczMultipleMixedVolumeMeasure`,
  `Papers.«arxiv-2304.01361».normalizedOrliczMultipleMixedVolumeMeasure`: Definition 4.2
  ($dv_\varphi$ and $d\bar{V}_\varphi$), finiteness, total mass, probability normalization,
  diagonal specialization ($K_n = L_n$), and Radon--Nikodym integral bridge identities.

## Source correspondence

Compiled source: `main.tex` (`arXiv:2304.01361v1`).
- Section 1 (`main.tex:100-115`), equations `(1.5)`--`(1.7)`.
- Section 3, Definition 3.1 (`main.tex:232-241`), equation `(3.1)`.
- Section 4, Definition 4.1 (`main.tex:289-294`), equations `(4.2)`--`(4.3)`.
- Section 4, Definition 4.2 (`main.tex:301-310`), equations `(4.5)`--`(4.7)`.
- Section 4, Proof of Theorem 4.3 (`main.tex:317-323`), equation `(4.10)`.

## Formalization notes

See `Papers/arxiv-2304.01361/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Convex ConvexBody Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2304_01361

/-! ### Section 1: Admissible Orlicz functions $\varphi \in \Phi$ -/

/-- An admissible Orlicz function $\varphi \in \Phi$: a convex function
$\varphi : [0, \infty) \to [0, \infty)$ satisfying $\varphi(0) = 0$, $\varphi(1) = 1$, and
$\varphi(t) > 0$ for all $t > 0$. Convexity and $\varphi(0) = 0$ together with positivity on
$(0, \infty)$ imply that $\varphi$ is strictly increasing on $[0, \infty)$ and continuous on
$(0, \infty)$. -/
structure IsOrliczFunction (φ : ℝ → ℝ) : Prop where
  convexOn : ConvexOn ℝ (Set.Ici 0) φ
  map_zero : φ 0 = 0
  map_one : φ 1 = 1
  pos_of_pos : ∀ {t : ℝ}, 0 < t → 0 < φ t

namespace IsOrliczFunction

/-- Every admissible Orlicz function takes nonnegative values on $[0, \infty)$. -/
theorem nonneg {φ : ℝ → ℝ} (hφ : IsOrliczFunction φ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ φ t := by
  rcases ht.eq_or_lt with rfl | hpos
  · exact hφ.map_zero.ge
  · exact (hφ.pos_of_pos hpos).le

/-- Every admissible Orlicz function is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn {φ : ℝ → ℝ} (hφ : IsOrliczFunction φ) : StrictMonoOn φ (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases hx.eq_or_lt with rfl | hxpos
  · rw [hφ.map_zero]
    exact hφ.pos_of_pos hxy
  · have hypos : 0 < y := hxpos.trans hxy
    let θ : ℝ := x / y
    have hθ0 : 0 ≤ θ := div_nonneg hxpos.le hypos.le
    have hθ1 : θ < 1 := (div_lt_one hypos).mpr hxy
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1.le
    have hcomb : (1 - θ) * 0 + θ * y = x := by
      dsimp [θ]
      rw [mul_zero, zero_add, div_mul_cancel₀ _ hypos.ne']
    have hconv := hφ.convexOn.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hy h1θ hθ0 (by ring)
    simp only [smul_eq_mul] at hconv
    rw [hcomb, hφ.map_zero, mul_zero, zero_add] at hconv
    exact hconv.trans_lt (mul_lt_of_lt_one_left (hφ.pos_of_pos hypos) hθ1)

/-- Every admissible Orlicz function is monotone nondecreasing on $[0, \infty)$. -/
theorem monotoneOn {φ : ℝ → ℝ} (hφ : IsOrliczFunction φ) : MonotoneOn φ (Set.Ici 0) :=
  hφ.strictMonoOn.monotoneOn

/-- Every admissible Orlicz function is continuous on $(0, \infty)$. -/
theorem continuousOn_Ioi {φ : ℝ → ℝ} (hφ : IsOrliczFunction φ) : ContinuousOn φ (Set.Ioi 0) := by
  simpa only [interior_Ici] using hφ.convexOn.continuousOn_interior

/-- Every admissible Orlicz function is continuous on $[0, \infty)$, including right-continuity
at $0$ (by convexity, $0 \le \varphi(t) \le t$ for $t \in [0, 1]$). -/
theorem continuousOn_Ici {φ : ℝ → ℝ} (hφ : IsOrliczFunction φ) : ContinuousOn φ (Set.Ici 0) := by
  intro x hx
  rcases hx.eq_or_lt with rfl | hxpos
  · rw [ContinuousWithinAt, hφ.map_zero]
    have hmem : Set.Ico (0 : ℝ) 1 ∈ 𝓝[Set.Ici 0] (0 : ℝ) :=
      inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds zero_lt_one)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (continuousWithinAt_id (s := Set.Ici (0 : ℝ)) (x := 0)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact hφ.nonneg ht
    · filter_upwards [hmem] with t ht
      have hconv := hφ.convexOn.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
        (zero_le_one : (1 : ℝ) ∈ Set.Ici 0) (sub_nonneg.mpr ht.2.le) ht.1 (by ring)
      simp only [smul_eq_mul, hφ.map_zero, hφ.map_one, mul_zero, zero_add, mul_one] at hconv
      exact hconv
  · exact ((hφ.continuousOn_Ioi x hxpos).continuousAt
      (isOpen_Ioi.mem_nhds hxpos)).continuousWithinAt

end IsOrliczFunction

/-- The identity function $t \mapsto t$ is an admissible Orlicz function. -/
theorem isOrliczFunction_id : IsOrliczFunction id where
  convexOn := convexOn_id (convex_Ici 0)
  map_zero := rfl
  map_one := rfl
  pos_of_pos ht := ht

/-- For every real exponent $p \ge 1$, the power function $t \mapsto t^p$ is an admissible
Orlicz function. -/
theorem isOrliczFunction_rpow {p : ℝ} (hp : 1 ≤ p) : IsOrliczFunction (fun t : ℝ ↦ t ^ p) where
  convexOn := convexOn_rpow hp
  map_zero := Real.zero_rpow (by linarith)
  map_one := Real.one_rpow p
  pos_of_pos ht := Real.rpow_pos_of_pos ht p

/-! ### Section 2: Support-function positivity and continuity on $S^{n-1}$ -/

section SupportOnSphere

/-- If a convex body $K$ in a real inner product space contains $0$ in its interior, then its
inner support function is strictly positive at every unit vector $u \in S^{n-1}$. -/
theorem innerSupportFun_pos_of_zero_mem_interior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ConvexBody E} (h0 : (0 : E) ∈ interior (K : Set E))
    (u : Metric.sphere (0 : E) 1) : 0 < K.innerSupportFun u.1 := by
  obtain ⟨r, hr, hrK⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hmem : r • u.1 ∈ (K : Set E) := hrK (by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le,
      norm_eq_of_mem_sphere u, mul_one])
  have hle := K.inner_le_innerSupportFun u.1 hmem
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow,
    mul_one] at hle
  exact hr.trans_le hle

/-- If $0 \in \mathrm{int}(K)$, then $0 \le h_K(u)$ for every $u \in S^{n-1}$. -/
theorem innerSupportFun_nonneg_of_zero_mem_interior {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ConvexBody E} (h0 : (0 : E) ∈ interior (K : Set E))
    (u : Metric.sphere (0 : E) 1) : 0 ≤ K.innerSupportFun u.1 :=
  (innerSupportFun_pos_of_zero_mem_interior h0 u).le

/-- Continuity of `u ↦ K.innerSupportFun u.1` on the unit sphere $S^{n-1}$. -/
theorem continuous_sphere_innerSupportFun {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Continuous
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ K.innerSupportFun u.1) := by
  rw [← innerSupportFunOnSphere_def]
  exact (innerSupportFunOnSphere K).continuous

/-- For a convex body $K \subset \mathbb{R}^n$ containing $0$ in its interior, $h_K$ is bounded
above and away from zero on $S^{n-1}$ by positive constants $0 < r \le R$. -/
theorem exists_bounds_innerSupportFun_sphere {n : ℕ} (hn : 1 ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ r R : ℝ, 0 < r ∧ r ≤ R ∧
      ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        K.innerSupportFun u.1 ∈ Set.Icc r R := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  have hS_ne : (Set.univ : Set S).Nonempty := by
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      (Module.finrank_pos_iff (R := ℝ)).mp (by simpa using (Nat.pos_of_ne_zero (by omega)))
    obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty
      (x := (0 : EuclideanSpace ℝ (Fin n))) (r := 1)).mpr zero_le_one
    exact ⟨⟨u, hu⟩, Set.mem_univ _⟩
  have : CompactSpace S :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
  obtain ⟨umin, _, hmin⟩ :=
    isCompact_univ.exists_isMinOn hS_ne (continuous_sphere_innerSupportFun K).continuousOn
  obtain ⟨umax, _, hmax⟩ :=
    isCompact_univ.exists_isMaxOn hS_ne (continuous_sphere_innerSupportFun K).continuousOn
  refine ⟨K.innerSupportFun umin.1, K.innerSupportFun umax.1,
    innerSupportFun_pos_of_zero_mem_interior h0 umin,
    hmin (Set.mem_univ umax), fun u ↦ ⟨hmin (Set.mem_univ u), hmax (Set.mem_univ u)⟩⟩

/-- Positivity of the support-function ratio $h_K(u) / h_L(u)$ on $S^{n-1}$ when both bodies
contain $0$ in their interior. -/
theorem innerSupportFun_div_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K L : ConvexBody E} (h0K : (0 : E) ∈ interior (K : Set E))
    (h0L : (0 : E) ∈ interior (L : Set E)) (u : Metric.sphere (0 : E) 1) :
    0 < K.innerSupportFun u.1 / L.innerSupportFun u.1 :=
  div_pos (innerSupportFun_pos_of_zero_mem_interior h0K u)
    (innerSupportFun_pos_of_zero_mem_interior h0L u)

/-- Continuity of the support-function ratio $u \mapsto h_K(u) / h_L(u)$ on $S^{n-1}$ when
$0 \in \mathrm{int}(L)$. -/
theorem continuous_sphere_innerSupportFun_div {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    {L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n)))) :
    Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      K.innerSupportFun u.1 / L.innerSupportFun u.1) :=
  (continuous_sphere_innerSupportFun K).div (continuous_sphere_innerSupportFun L)
    fun u ↦ (innerSupportFun_pos_of_zero_mem_interior h0L u).ne'

/-- Continuity of $u \mapsto \varphi(h_K(u) / h_L(u))$ on $S^{n-1}$ for $\varphi \in \Phi$ and
bodies $K, L$ containing $0$ in their interior. -/
theorem continuous_sphere_orlicz_ratio {n : ℕ} {φ : ℝ → ℝ} (hφ : IsOrliczFunction φ)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n)))) :
    Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      φ (K.innerSupportFun u.1 / L.innerSupportFun u.1)) :=
  hφ.continuousOn_Ioi.comp_continuous (continuous_sphere_innerSupportFun_div K h0L)
    fun u ↦ innerSupportFun_div_pos h0K h0L u

/-- If $0 \in K$, then $0 \le h_K(u)$ for every $u \in E$. -/
theorem innerSupportFun_nonneg_of_zero_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ConvexBody E} (h0 : (0 : E) ∈ K) (u : E) :
    0 ≤ K.innerSupportFun u := by
  have hle := K.inner_le_innerSupportFun u h0
  simpa using hle

/-- Nonnegativity of $h_K(u) / h_L(u)$ on $S^{n-1}$ when $0 \in K$ and $0 \in \mathrm{int}(L)$. -/
theorem innerSupportFun_div_nonneg_of_zero_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K L : ConvexBody E} (h0K : (0 : E) ∈ K)
    (h0L : (0 : E) ∈ interior (L : Set E)) (u : Metric.sphere (0 : E) 1) :
    0 ≤ K.innerSupportFun u.1 / L.innerSupportFun u.1 :=
  div_nonneg (innerSupportFun_nonneg_of_zero_mem h0K u.1)
    (innerSupportFun_pos_of_zero_mem_interior h0L u).le

/-- Continuity of $u \mapsto \varphi(h_K(u) / h_L(u))$ on $S^{n-1}$ for $\varphi \in \Phi$ when
$0 \in K$ and $0 \in \mathrm{int}(L)$. -/
theorem continuous_sphere_orlicz_ratio_of_zero_mem {n : ℕ} {φ : ℝ → ℝ} (hφ : IsOrliczFunction φ)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))} (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K)
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n)))) :
    Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      φ (K.innerSupportFun u.1 / L.innerSupportFun u.1)) :=
  hφ.continuousOn_Ici.comp_continuous (continuous_sphere_innerSupportFun_div K h0L)
    fun u ↦ innerSupportFun_div_nonneg_of_zero_mem h0K h0L u

end SupportOnSphere

/-! ### Section 3: Orlicz multiple mixed volume (Definition 3.1) -/

section OrliczMultipleMixedVolume

/-- **Orlicz multiple mixed volume** (Definition 3.1, eq. `(3.1)`): for $\varphi : \mathbb{R} \to
\mathbb{R}$, an `(n - 1)`-tuple of convex bodies $C = (K_1, \dots, K_{n-1})$, and convex bodies
$K_n, L_n$ in $\mathbb{R}^n$,
$$V_\varphi(K_1, \dots, K_{n-1}, K_n, L_n)
  = \frac{1}{n} \int_{S^{n-1}} \varphi\left(\frac{h_{L_n}(u)}{h_{K_n}(u)}\right)
    h_{K_n}(u)\, dS(K_1, \dots, K_{n-1}; u).$$ -/
@[expose] def orliczMultipleMixedVolume {n : ℕ} (φ : ℝ → ℝ)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (n : ℝ)⁻¹ * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    φ (L.innerSupportFun u.1 / K.innerSupportFun u.1) * K.innerSupportFun u.1
      ∂mixedAreaMeasure C

/-- Definitional unfolding of `orliczMultipleMixedVolume`. -/
theorem orliczMultipleMixedVolume_def {n : ℕ} (φ : ℝ → ℝ)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    orliczMultipleMixedVolume φ C K L =
      (n : ℝ)⁻¹ * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        φ (L.innerSupportFun u.1 / K.innerSupportFun u.1) * K.innerSupportFun u.1
          ∂mixedAreaMeasure C := rfl

/-- The $i$-th Orlicz mixed quermassintegral $W_{\varphi, i}(K, L)$, obtained from
`orliczMultipleMixedVolume` by setting $n - i - 1$ copies of $K$ and $i$ copies of the unit
ball $B$ in the area-measure tuple (Section 3, `main.tex:236-238`). -/
@[expose] def orliczMixedQuermassintegral {n : ℕ} (φ : ℝ → ℝ) (i : ℕ)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) : ℝ :=
  orliczMultipleMixedVolume φ
    (fun j : Fin (n - 1) ↦ if j.1 < n - i - 1 then K else unitBall n) K L

/-- Definitional unfolding of `orliczMixedQuermassintegral`. -/
theorem orliczMixedQuermassintegral_def {n : ℕ} (φ : ℝ → ℝ) (i : ℕ)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    orliczMixedQuermassintegral φ i K L =
      orliczMultipleMixedVolume φ
        (fun j : Fin (n - 1) ↦ if j.1 < n - i - 1 then K else unitBall n) K L := rfl

/-- In terms of `ConvexBody.areaMeasure`, `orliczMixedQuermassintegral φ i K L` integrates
$\varphi(h_L / h_K) h_K$ against $S_{n - i - 1}(K, \cdot)$. -/
theorem orliczMixedQuermassintegral_eq_integral_areaMeasure {n : ℕ} (φ : ℝ → ℝ) (i : ℕ)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    orliczMixedQuermassintegral φ i K L =
      (n : ℝ)⁻¹ * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        φ (L.innerSupportFun u.1 / K.innerSupportFun u.1) * K.innerSupportFun u.1
          ∂areaMeasure (n - i - 1) K := by
  rw [orliczMixedQuermassintegral_def, orliczMultipleMixedVolume_def, areaMeasure_def]

/-- The Orlicz mixed volume $V_\varphi(K, L)$ (Section 3, `main.tex:240-241`), obtained when all
first $n - 1$ bodies equal $K$. -/
@[expose] def orliczMixedVolume {n : ℕ} (φ : ℝ → ℝ)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) : ℝ :=
  orliczMultipleMixedVolume φ (fun _ : Fin (n - 1) ↦ K) K L

/-- Definitional unfolding of `orliczMixedVolume`. -/
theorem orliczMixedVolume_def {n : ℕ} (φ : ℝ → ℝ)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    orliczMixedVolume φ K L =
      orliczMultipleMixedVolume φ (fun _ : Fin (n - 1) ↦ K) K L := rfl

/-- Diagonal specialization (`main.tex:238-240`): when $L = K$ and $0 \in \mathrm{int}(K)$ with
$\varphi(1) = 1$, $V_\varphi(C, K, K)$ reduces to the classical mixed volume $V(K, C)$. -/
theorem orliczMultipleMixedVolume_self {n : ℕ} (hn : 1 ≤ n) {φ : ℝ → ℝ} (hφ1 : φ 1 = 1)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    orliczMultipleMixedVolume φ C K K = mixedVolume (consBody K C) := by
  rw [orliczMultipleMixedVolume_def, mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn K C]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  have hpos := (innerSupportFun_pos_of_zero_mem_interior h0K u).ne'
  rw [div_self hpos, hφ1, one_mul]

/-- Strict positivity of `orliczMultipleMixedVolume φ C K L` when $1 \le n$, $\varphi \in \Phi$,
and all bodies contain the origin in their interior. -/
theorem orliczMultipleMixedVolume_pos {n : ℕ} (hn : 1 ≤ n) {φ : ℝ → ℝ} (hφ : IsOrliczFunction φ)
    {C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hC : ∀ j, (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (C j : Set (EuclideanSpace ℝ (Fin n))))
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n)))) :
    0 < orliczMultipleMixedVolume φ C K L := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let μ := mixedAreaMeasure C
  have hμ_pos : 0 < μ.real Set.univ :=
    mixedAreaMeasure_real_univ_pos_of_nonempty_interior hn fun j ↦ ⟨0, hC j⟩
  have hμ_ne : NeZero μ := ⟨fun h0 ↦ by simp [μ, h0] at hμ_pos⟩
  let g : S → ℝ := fun u ↦
    φ (L.innerSupportFun u.1 / K.innerSupportFun u.1) * K.innerSupportFun u.1
  have hg_cont : Continuous g :=
    (continuous_sphere_orlicz_ratio hφ h0L h0K).mul (continuous_sphere_innerSupportFun K)
  have hg_pos : ∀ u : S, 0 < g u := fun u ↦
    mul_pos (hφ.pos_of_pos (innerSupportFun_div_pos h0L h0K u))
      (innerSupportFun_pos_of_zero_mem_interior h0K u)
  have hg_int : Integrable g μ :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_pos : 0 < ∫ u : S, g u ∂μ :=
    (integral_pos_iff_support_of_nonneg (fun u ↦ (hg_pos u).le) hg_int).mpr (by
      rw [Function.support_eq_univ fun u ↦ (hg_pos u).ne']
      exact Measure.measure_univ_pos.mpr hμ_ne.out)
  rw [orliczMultipleMixedVolume_def]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn)) hint_pos

end OrliczMultipleMixedVolume

/-! ### Section 4: Mixed volume measure and Orlicz multiple mixed volume measure
(Definitions 4.1 & 4.2) -/

section MixedVolumeMeasures

/-- **Mixed volume measure** (Definition 4.1, eq. `(4.2)`):
$$dv(L_1, \dots, L_{n-1}, L_n) = \frac{1}{n} h_{L_n} \, dS(L_1, \dots, L_{n-1}; \cdot).$$ -/
@[expose] def mixedVolumeMeasure {n : ℕ}
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  (mixedAreaMeasure C).withDensity fun u ↦
    ENNReal.ofReal ((n : ℝ)⁻¹ * L.innerSupportFun u.1)

/-- Definitional unfolding of `mixedVolumeMeasure`. -/
theorem mixedVolumeMeasure_def {n : ℕ}
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolumeMeasure C L =
      (mixedAreaMeasure C).withDensity fun u ↦
        ENNReal.ofReal ((n : ℝ)⁻¹ * L.innerSupportFun u.1) := rfl

/-- `mixedVolumeMeasure C L` is a finite measure on $S^{n-1}$. -/
instance instIsFiniteMeasureMixedVolumeMeasure {n : ℕ}
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    IsFiniteMeasure (mixedVolumeMeasure C L) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  have hcont : Continuous (fun u : S ↦ (n : ℝ)⁻¹ * L.innerSupportFun u.1) :=
    continuous_const.mul (continuous_sphere_innerSupportFun L)
  have hint : Integrable (fun u : S ↦ (n : ℝ)⁻¹ * L.innerSupportFun u.1) (mixedAreaMeasure C) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [mixedVolumeMeasure_def]
  exact isFiniteMeasure_withDensity_ofReal hint.2

/-- Integration against `mixedVolumeMeasure C L` when $0 \in \mathrm{int}(L)$. -/
theorem integral_mixedVolumeMeasure {n : ℕ}
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    {L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n))))
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    ∫ u, f u ∂mixedVolumeMeasure C L =
      ∫ u, ((n : ℝ)⁻¹ * L.innerSupportFun u.1) * f u ∂mixedAreaMeasure C := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let w : S → ℝ := fun u ↦ (n : ℝ)⁻¹ * L.innerSupportFun u.1
  have hw_cont : Continuous w := continuous_const.mul (continuous_sphere_innerSupportFun L)
  have hw_nn : ∀ u : S, 0 ≤ w u := fun u ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (innerSupportFun_nonneg_of_zero_mem_interior h0L u)
  change ∫ u, f u ∂(mixedAreaMeasure C).withDensity (ENNReal.ofReal ∘ w) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (ENNReal.measurable_ofReal.comp hw_cont.measurable)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only [Function.comp]
  rw [ENNReal.toReal_ofReal (hw_nn u), smul_eq_mul]

/-- The total mass of `mixedVolumeMeasure C L` equals the classical mixed volume $V(L, C)$. -/
theorem mixedVolumeMeasure_real_univ {n : ℕ} (hn : 1 ≤ n)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    {L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n)))) :
    (mixedVolumeMeasure C L).real Set.univ = mixedVolume (consBody L C) := by
  have h1 : (mixedVolumeMeasure C L).real Set.univ =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (1 : ℝ) ∂mixedVolumeMeasure C L := by
    simp [Measure.real]
  rw [h1, integral_mixedVolumeMeasure C h0L]
  simp_rw [mul_one]
  rw [integral_const_mul, mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn L C]

/-- **Mixed volume probability measure** (Definition 4.1, eq. `(4.3)`):
$$d\bar{V}(L_1, \dots, L_n) = \frac{1}{V(L_1, \dots, L_n)} dv(L_1, \dots, L_n).$$ -/
@[expose] def normalizedMixedVolumeMeasure {n : ℕ}
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ENNReal.ofReal ((mixedVolume (consBody L C))⁻¹) • mixedVolumeMeasure C L

/-- Definitional unfolding of `normalizedMixedVolumeMeasure`. -/
theorem normalizedMixedVolumeMeasure_def {n : ℕ}
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    normalizedMixedVolumeMeasure C L =
      ENNReal.ofReal ((mixedVolume (consBody L C))⁻¹) • mixedVolumeMeasure C L := rfl

/-- When $1 \le n$ and $L_1, \dots, L_n$ contain $0$ in their interior,
`normalizedMixedVolumeMeasure C L` is a probability measure on $S^{n-1}$. -/
theorem isProbabilityMeasure_normalizedMixedVolumeMeasure {n : ℕ} (hn : 1 ≤ n)
    {C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hC : ∀ j, (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (C j : Set (EuclideanSpace ℝ (Fin n))))
    {L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n)))) :
    IsProbabilityMeasure (normalizedMixedVolumeMeasure C L) := by
  have hv_pos : 0 < mixedVolume (consBody L C) := by
    refine mixedVolume_pos_of_nonempty_interior fun r ↦ ?_
    rcases r with ⟨_ | m, hm⟩
    · simp only [consBody_def, ↓reduceDIte]; exact ⟨0, h0L⟩
    · simp only [consBody_def, Nat.succ_ne_zero, ↓reduceDIte]; exact ⟨0, hC _⟩
  rw [isProbabilityMeasure_iff_real, normalizedMixedVolumeMeasure_def, Measure.real,
    smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hv_pos.le), ← Measure.real,
    mixedVolumeMeasure_real_univ hn C h0L, inv_mul_cancel₀ hv_pos.ne']

/-- Integration against `normalizedMixedVolumeMeasure C L` when all bodies contain $0$ in their
interior. -/
theorem integral_normalizedMixedVolumeMeasure {n : ℕ}
    {C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hC : ∀ j, (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (C j : Set (EuclideanSpace ℝ (Fin n))))
    {L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n))))
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    ∫ u, f u ∂normalizedMixedVolumeMeasure C L =
      (mixedVolume (consBody L C))⁻¹ * ∫ u, f u ∂mixedVolumeMeasure C L := by
  have hv_pos : 0 < mixedVolume (consBody L C) := by
    refine mixedVolume_pos_of_nonempty_interior fun r ↦ ?_
    rcases r with ⟨_ | m, hm⟩
    · simp only [consBody_def, ↓reduceDIte]; exact ⟨0, h0L⟩
    · simp only [consBody_def, Nat.succ_ne_zero, ↓reduceDIte]; exact ⟨0, hC _⟩
  rw [normalizedMixedVolumeMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hv_pos.le), smul_eq_mul]

/-- **Orlicz multiple mixed volume measure** (Definition 4.2, eq. `(4.5)`):
$$dv_\varphi(L_1, \dots, L_{n-1}, K_n, L_n)
  = \frac{1}{n} \varphi\left(\frac{h_{K_n}}{h_{L_n}}\right) h_{L_n}
    \, dS(L_1, \dots, L_{n-1}; \cdot).$$ -/
@[expose] def orliczMultipleMixedVolumeMeasure {n : ℕ} (φ : ℝ → ℝ)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  (mixedAreaMeasure C).withDensity fun u ↦
    ENNReal.ofReal ((n : ℝ)⁻¹ * φ (K.innerSupportFun u.1 / L.innerSupportFun u.1) *
      L.innerSupportFun u.1)

/-- Definitional unfolding of `orliczMultipleMixedVolumeMeasure`. -/
theorem orliczMultipleMixedVolumeMeasure_def {n : ℕ} (φ : ℝ → ℝ)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    orliczMultipleMixedVolumeMeasure φ C K L =
      (mixedAreaMeasure C).withDensity fun u ↦
        ENNReal.ofReal ((n : ℝ)⁻¹ * φ (K.innerSupportFun u.1 / L.innerSupportFun u.1) *
          L.innerSupportFun u.1) := rfl

/-- `orliczMultipleMixedVolumeMeasure φ C K L` is a finite measure when $\varphi \in \Phi$ and
$0 \in \mathrm{int}(K) \cap \mathrm{int}(L)$. -/
theorem isFiniteMeasure_orliczMultipleMixedVolumeMeasure {n : ℕ} {φ : ℝ → ℝ}
    (hφ : IsOrliczFunction φ)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n)))) :
    IsFiniteMeasure (orliczMultipleMixedVolumeMeasure φ C K L) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  have hcont : Continuous (fun u : S ↦
      (n : ℝ)⁻¹ * φ (K.innerSupportFun u.1 / L.innerSupportFun u.1) * L.innerSupportFun u.1) :=
    (continuous_const.mul (continuous_sphere_orlicz_ratio hφ h0K h0L)).mul
      (continuous_sphere_innerSupportFun L)
  have hint : Integrable (fun u : S ↦
      (n : ℝ)⁻¹ * φ (K.innerSupportFun u.1 / L.innerSupportFun u.1) * L.innerSupportFun u.1)
      (mixedAreaMeasure C) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [orliczMultipleMixedVolumeMeasure_def]
  exact isFiniteMeasure_withDensity_ofReal hint.2

/-- Integration against `orliczMultipleMixedVolumeMeasure φ C K L`. -/
theorem integral_orliczMultipleMixedVolumeMeasure {n : ℕ} {φ : ℝ → ℝ} (hφ : IsOrliczFunction φ)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n))))
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    ∫ u, f u ∂orliczMultipleMixedVolumeMeasure φ C K L =
      ∫ u, ((n : ℝ)⁻¹ * φ (K.innerSupportFun u.1 / L.innerSupportFun u.1) *
        L.innerSupportFun u.1) * f u ∂mixedAreaMeasure C := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let w : S → ℝ := fun u ↦
    (n : ℝ)⁻¹ * φ (K.innerSupportFun u.1 / L.innerSupportFun u.1) * L.innerSupportFun u.1
  have hw_cont : Continuous w :=
    (continuous_const.mul (continuous_sphere_orlicz_ratio hφ h0K h0L)).mul
      (continuous_sphere_innerSupportFun L)
  have hw_nn : ∀ u : S, 0 ≤ w u := fun u ↦
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (hφ.nonneg (innerSupportFun_div_pos h0K h0L u).le))
      (innerSupportFun_nonneg_of_zero_mem_interior h0L u)
  change ∫ u, f u ∂(mixedAreaMeasure C).withDensity (ENNReal.ofReal ∘ w) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (ENNReal.measurable_ofReal.comp hw_cont.measurable)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only [Function.comp]
  rw [ENNReal.toReal_ofReal (hw_nn u), smul_eq_mul]

/-- The total mass of `orliczMultipleMixedVolumeMeasure φ C K L` equals the Orlicz multiple mixed
volume $V_\varphi(L_1, \dots, L_{n-1}, L_n, K_n)$. -/
theorem orliczMultipleMixedVolumeMeasure_real_univ {n : ℕ} {φ : ℝ → ℝ} (hφ : IsOrliczFunction φ)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n)))) :
    (orliczMultipleMixedVolumeMeasure φ C K L).real Set.univ =
      orliczMultipleMixedVolume φ C L K := by
  have : IsFiniteMeasure (orliczMultipleMixedVolumeMeasure φ C K L) :=
    isFiniteMeasure_orliczMultipleMixedVolumeMeasure hφ C h0K h0L
  have h1 : (orliczMultipleMixedVolumeMeasure φ C K L).real Set.univ =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (1 : ℝ) ∂orliczMultipleMixedVolumeMeasure φ C K L := by
    simp [Measure.real]
  rw [h1, integral_orliczMultipleMixedVolumeMeasure hφ C h0K h0L, orliczMultipleMixedVolume_def]
  simp_rw [mul_one, mul_assoc]
  rw [integral_const_mul]

/-- **Orlicz multiple mixed volume probability measure** (Definition 4.2, eq. `(4.6)`):
$$d\bar{V}_\varphi(L_1, \dots, L_{n-1}, K_n, L_n)
  = \frac{1}{V_\varphi(L_1, \dots, L_{n-1}, K_n, L_n)}
    dv_\varphi(L_1, \dots, L_{n-1}, K_n, L_n).$$ -/
@[expose] def normalizedOrliczMultipleMixedVolumeMeasure {n : ℕ} (φ : ℝ → ℝ)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ENNReal.ofReal ((orliczMultipleMixedVolume φ C L K)⁻¹) •
    orliczMultipleMixedVolumeMeasure φ C K L

/-- Definitional unfolding of `normalizedOrliczMultipleMixedVolumeMeasure`. -/
theorem normalizedOrliczMultipleMixedVolumeMeasure_def {n : ℕ} (φ : ℝ → ℝ)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    normalizedOrliczMultipleMixedVolumeMeasure φ C K L =
      ENNReal.ofReal ((orliczMultipleMixedVolume φ C L K)⁻¹) •
        orliczMultipleMixedVolumeMeasure φ C K L := rfl

/-- When $1 \le n$, $\varphi \in \Phi$, and all bodies contain $0$ in their interior,
`normalizedOrliczMultipleMixedVolumeMeasure φ C K L` is a probability measure on $S^{n-1}$. -/
theorem isProbabilityMeasure_normalizedOrliczMultipleMixedVolumeMeasure {n : ℕ} (hn : 1 ≤ n)
    {φ : ℝ → ℝ} (hφ : IsOrliczFunction φ)
    {C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hC : ∀ j, (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (C j : Set (EuclideanSpace ℝ (Fin n))))
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n)))) :
    IsProbabilityMeasure (normalizedOrliczMultipleMixedVolumeMeasure φ C K L) := by
  have : IsFiniteMeasure (orliczMultipleMixedVolumeMeasure φ C K L) :=
    isFiniteMeasure_orliczMultipleMixedVolumeMeasure hφ C h0K h0L
  have hv_pos : 0 < orliczMultipleMixedVolume φ C L K :=
    orliczMultipleMixedVolume_pos hn hφ hC h0L h0K
  rw [isProbabilityMeasure_iff_real, normalizedOrliczMultipleMixedVolumeMeasure_def,
    Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hv_pos.le), ← Measure.real,
    orliczMultipleMixedVolumeMeasure_real_univ hφ C h0K h0L, inv_mul_cancel₀ hv_pos.ne']

/-- Integration against `normalizedOrliczMultipleMixedVolumeMeasure φ C K L`. -/
theorem integral_normalizedOrliczMultipleMixedVolumeMeasure {n : ℕ} (hn : 1 ≤ n)
    {φ : ℝ → ℝ} (hφ : IsOrliczFunction φ)
    {C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hC : ∀ j, (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (C j : Set (EuclideanSpace ℝ (Fin n))))
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n))))
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    ∫ u, f u ∂normalizedOrliczMultipleMixedVolumeMeasure φ C K L =
      (orliczMultipleMixedVolume φ C L K)⁻¹ *
        ∫ u, f u ∂orliczMultipleMixedVolumeMeasure φ C K L := by
  have hv_pos : 0 < orliczMultipleMixedVolume φ C L K :=
    orliczMultipleMixedVolume_pos hn hφ hC h0L h0K
  rw [normalizedOrliczMultipleMixedVolumeMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hv_pos.le), smul_eq_mul]

/-- Diagonal specialization (eq. `(4.7)`): when $K_n = L_n$ and $0 \in \mathrm{int}(L_n)$ with
$\varphi(1) = 1$, $dv_\varphi(L_1, \dots, L_n, L_n) = dv(L_1, \dots, L_n)$. -/
theorem orliczMultipleMixedVolumeMeasure_self {n : ℕ} {φ : ℝ → ℝ} (hφ1 : φ 1 = 1)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    {L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n)))) :
    orliczMultipleMixedVolumeMeasure φ C L L = mixedVolumeMeasure C L := by
  rw [orliczMultipleMixedVolumeMeasure_def, mixedVolumeMeasure_def]
  congr 1; funext u
  have hpos := (innerSupportFun_pos_of_zero_mem_interior h0L u).ne'
  rw [div_self hpos, hφ1, mul_one]

/-- Radon--Nikodym identity (eq. `(4.10)`): integrating $f(u)$ against $dv_\varphi(C, K, L)$
equals integrating $\varphi(h_K(u)/h_L(u)) f(u)$ against $dv(C, L)$. -/
theorem integral_orliczMultipleMixedVolumeMeasure_eq_mixedVolumeMeasure {n : ℕ}
    {φ : ℝ → ℝ} (hφ : IsOrliczFunction φ)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin n))))
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    ∫ u, f u ∂orliczMultipleMixedVolumeMeasure φ C K L =
      ∫ u, φ (K.innerSupportFun u.1 / L.innerSupportFun u.1) * f u ∂mixedVolumeMeasure C L := by
  rw [integral_orliczMultipleMixedVolumeMeasure hφ C h0K h0L,
    integral_mixedVolumeMeasure C h0L]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  ring

end MixedVolumeMeasures

end Papers.arxiv_2304_01361
