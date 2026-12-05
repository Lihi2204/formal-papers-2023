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

public import Papers.arxiv_2304_01361.OrliczMinkowski
public import PaperLib.Geometry.Convex.LpMinkowski.SurfaceArea

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Analysis.Convex.Measure

/-!
# $L_p$-Mixed Quermassintegrals, $L_p$ Area Measures, and $L_p$-Minkowski Inequalities

Formalizes the $L_p$ area measure $S_{p, i}(K, \cdot)$, the $L_p$-mixed quermassintegral
$W_{p, i}(K, L)$, the $L_p$-mixed volume $V_p(K, L)$, and the two $L_p$-Minkowski
specializations of Chang-Jian Zhao (`arXiv:2304.01361v1`, Section 2.2 equations `(2.6)`--`(2.8)`,
`(2.10)` and Section 3 `main.tex:267-274`, second equations `(3.3)` and `(3.4)`), together with
their strict-convexity (`1 < p`) equality characterizations:

1. **Lutwak's $L_p$ area measure bridge** (`lpAreaMeasure`,
   `lpAreaMeasure_zero_eq_lpSurfaceAreaMeasure`,
   `lpMixedQuermassintegral_eq_inv_mul_integral_lpAreaMeasure`,
   `lpMixedVolume_eq_inv_mul_integral_lpSurfaceAreaMeasure`, `main.tex:200-213`, `(2.6)`--`(2.7)`,
   `(2.10)`):
   $$\frac{dS_{p, i}(K, \cdot)}{dS_i(K, \cdot)} = h_K^{1 - p}, \qquad
     S_{p, 0}(K, \cdot) = S_p(K, \cdot),$$
   $$W_{p, i}(K, L) = \frac{1}{n} \int_{S^{n-1}} h_L(u)^p \, dS_{p, i}(K, u), \qquad
     V_p(K, L) = \frac{1}{n} \int_{S^{n-1}} h_L(u)^p \, dS_p(K, u).$$
2. **Lutwak's $L_p$-Minkowski inequality for mixed $p$-quermassintegrals**
   (`lp_quermassintegral_minkowski_inequality`, `lp_quermassintegral_minkowski_inequality_eq_iff`,
   `main.tex:215-217`, `main.tex:267-271`):
   $$W_{p, i}(K, L)^{n - i} \ge W_i(K)^{n - i - p} W_i(L)^p.$$
3. **Firey's $L_p$-Minkowski inequality** (`lp_minkowski_inequality`,
   `lp_minkowski_inequality_eq_iff`, `lp_minkowski_inequality_eq_iff_or_eq_zero`,
   `main.tex:271-274`):
   $$V_p(K, L) \ge V(K)^{(n - p) / n} V(L)^{p / n},$$
   including the full `main.tex:274` equality characterization (`(∃ c, 0 < c ∧ L = c • K) ∨ L = 0`)
   when $0 \in L$ without assuming $\mathrm{int}(L) \neq \emptyset$.

## Source correspondence

Compiled source: `main.tex` (`arXiv:2304.01361v1`).
- Section 2.2 (`main.tex:200-217`, `main.tex:222-225`), equations `(2.6)`--`(2.8)` and `(2.10)`.
- Section 3 (`main.tex:267-274`), second equations `(3.3)` and `(3.4)`.

## Formalization notes

In `main.tex:270`, the index range prints $0 \le i \le n$ rather than $0 \le i < n$ (as in
`main.tex:166, 194, 262`), and `main.tex:217` prints "homothetic" rather than positive dilates;
under the standing convex-body hypothesis $\mathrm{int}(L) \neq \emptyset$ (`main.tex:131-132`),
the degenerate case $L = \{0\}$ is excluded and equality holds iff $L = c K$ for some $c > 0$,
while dropping $\mathrm{int}(L) \neq \emptyset$ recovers `(∃ c, 0 < c ∧ L = c • K) ∨ L = 0` in
`lp_minkowski_inequality_eq_iff_or_eq_zero` (`main.tex:274`).
See `Papers/arxiv-2304.01361/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Convex ConvexBody Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2304_01361

/-! ### Section 3 (continued): $L_p$-mixed quermassintegrals and $L_p$-Minkowski inequalities -/

section LpMinkowski

/-- **$L_p$ area measure** (`main.tex:205`, eq. `(2.7)`):
$$\frac{dS_{p, i}(K, \cdot)}{dS_i(K, \cdot)} = h_K^{1 - p},$$
where $S_i(K, \cdot) = \text{`areaMeasure (n - i - 1) K`}$. -/
@[expose] def lpAreaMeasure {n : ℕ} (p : ℝ) (i : ℕ)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  (areaMeasure (n - i - 1) K).withDensity fun u ↦
    ENNReal.ofReal (K.innerSupportFun u.1 ^ (1 - p))

/-- Definitional unfolding of `lpAreaMeasure`. -/
theorem lpAreaMeasure_def {n : ℕ} (p : ℝ) (i : ℕ)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    lpAreaMeasure p i K =
      (areaMeasure (n - i - 1) K).withDensity fun u ↦
        ENNReal.ofReal (K.innerSupportFun u.1 ^ (1 - p)) := rfl

/-- When $i = 0$, $1 \le n$, and $0 \in \mathrm{int}(K)$, the $L_p$ area measure
$S_{p, 0}(K, \cdot)$ coincides with `Convex.lpSurfaceAreaMeasure p K` (`main.tex:212-213`). -/
theorem lpAreaMeasure_zero_eq_lpSurfaceAreaMeasure {n : ℕ} (hn : 1 ≤ n) (p : ℝ)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    lpAreaMeasure p 0 K = Convex.lpSurfaceAreaMeasure p K := by
  rw [lpAreaMeasure_def, Nat.sub_zero, ← Convex.lpSurfaceAreaMeasure_one_eq_areaMeasure hn K h0K,
    ← Convex.lpSurfaceAreaMeasure_eq_withDensity_one p K h0K]

/-- **Mixed $p$-quermassintegral** (`main.tex:200-205`, eqs. `(2.6)`--`(2.7)`):
$$W_{p, i}(K, L) = \frac{1}{n} \int_{S^{n-1}} \left(\frac{h_L(u)}{h_K(u)}\right)^p h_K(u)
  \, dS_i(K, u) = W_{\varphi, i}(K, L)$$
with $\varphi(t) = t^p$, where $S_i(K, \cdot) = \text{`areaMeasure (n - i - 1) K`}$. -/
@[expose] def lpMixedQuermassintegral {n : ℕ} (p : ℝ) (i : ℕ)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) : ℝ :=
  orliczMixedQuermassintegral (fun t : ℝ ↦ t ^ p) i K L

/-- Definitional unfolding of `lpMixedQuermassintegral`. -/
theorem lpMixedQuermassintegral_def {n : ℕ} (p : ℝ) (i : ℕ)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    lpMixedQuermassintegral p i K L =
      orliczMixedQuermassintegral (fun t : ℝ ↦ t ^ p) i K L := rfl

/-- Integral representation of `lpMixedQuermassintegral` against `lpAreaMeasure`
(`main.tex:201`, eq. `(2.6)`):
$$W_{p, i}(K, L) = \frac{1}{n} \int_{S^{n-1}} h_L(u)^p \, dS_{p, i}(K, u).$$ -/
theorem lpMixedQuermassintegral_eq_inv_mul_integral_lpAreaMeasure {n i : ℕ} (p : ℝ)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L) :
    lpMixedQuermassintegral p i K L =
      (n : ℝ)⁻¹ * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        L.innerSupportFun u.1 ^ p ∂lpAreaMeasure p i K := by
  have hd_cont : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      K.innerSupportFun u.1 ^ (1 - p)) :=
    (continuous_sphere_innerSupportFun K).rpow_const fun u ↦
      Or.inl (innerSupportFun_pos_of_zero_mem_interior h0K u).ne'
  rw [lpMixedQuermassintegral_def, orliczMixedQuermassintegral_eq_integral_areaMeasure,
    lpAreaMeasure_def, integral_withDensity_eq_integral_toReal_smul
      hd_cont.measurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  have hK_pos : 0 < K.innerSupportFun u.1 := innerSupportFun_pos_of_zero_mem_interior h0K u
  have hL_nn : 0 ≤ L.innerSupportFun u.1 := innerSupportFun_nonneg_of_zero_mem h0L u.1
  rw [smul_eq_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hK_pos.le _),
    Real.div_rpow hL_nn hK_pos.le, div_eq_mul_inv, ← Real.rpow_neg hK_pos.le,
    mul_assoc, ← Real.rpow_add_one hK_pos.ne', show (-p + 1 : ℝ) = 1 - p by ring, mul_comm]

/-- **$L_p$-mixed volume** (`main.tex:222-225`, eq. `(2.10)`):
$$V_p(K, L) = \frac{1}{n} \int_{S^{n-1}} \left(\frac{h_L(u)}{h_K(u)}\right)^p h_K(u)
  \, dS(K, u) = V_\varphi(K, L)$$
with $\varphi(t) = t^p$. -/
@[expose] def lpMixedVolume {n : ℕ} (p : ℝ)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) : ℝ :=
  orliczMixedVolume (fun t : ℝ ↦ t ^ p) K L

/-- Definitional unfolding of `lpMixedVolume`. -/
theorem lpMixedVolume_def {n : ℕ} (p : ℝ)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    lpMixedVolume p K L = orliczMixedVolume (fun t : ℝ ↦ t ^ p) K L := rfl

/-- Integral representation of `lpMixedVolume` against `Convex.lpSurfaceAreaMeasure`
(`main.tex:225`, eq. `(2.10)`):
$$V_p(K, L) = \frac{1}{n} \int_{S^{n-1}} h_L(u)^p \, dS_p(K, u).$$ -/
theorem lpMixedVolume_eq_inv_mul_integral_lpSurfaceAreaMeasure {n : ℕ} (hn : 1 ≤ n) (p : ℝ)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L) :
    lpMixedVolume p K L =
      (n : ℝ)⁻¹ * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        L.innerSupportFun u.1 ^ p ∂Convex.lpSurfaceAreaMeasure p K := by
  have hlp_eq : lpMixedQuermassintegral p 0 K L = lpMixedVolume p K L := by
    rw [lpMixedQuermassintegral_def, lpMixedVolume_def, orliczMixedQuermassintegral_def,
      orliczMixedVolume_def]
    congr 1; funext j
    simp [j.2]
  rw [← hlp_eq, lpMixedQuermassintegral_eq_inv_mul_integral_lpAreaMeasure p h0K h0L,
    lpAreaMeasure_zero_eq_lpSurfaceAreaMeasure hn p h0K]

private lemma lpMixedQuermassintegral_nonneg {n i : ℕ} (p : ℝ)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L) :
    0 ≤ lpMixedQuermassintegral p i K L := by
  rw [lpMixedQuermassintegral_def, orliczMixedQuermassintegral_eq_integral_areaMeasure]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (integral_nonneg fun u ↦ ?_)
  exact mul_nonneg (Real.rpow_nonneg (innerSupportFun_div_nonneg_of_zero_mem h0L h0K u) p)
    (innerSupportFun_nonneg_of_zero_mem_interior h0K u)

/-- **Lutwak's $L_p$-Minkowski inequality for mixed $p$-quermassintegrals**
(`main.tex:267-270`, second eq. `(3.3)` and Section 2.2 eq. `(2.8)`): for $1 \le n$, $i < n$,
$1 \le p$, $0 \in \mathrm{int}(K)$, and $0 \in L$,
$$W_{p, i}(K, L)^{n - i} \ge W_i(K)^{n - i - p} W_i(L)^p.$$ -/
theorem lp_quermassintegral_minkowski_inequality {n i : ℕ} (hn : 1 ≤ n) (hi : i < n)
    {p : ℝ} (hp : 1 ≤ p)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L) :
    quermassintegralMixed i K ^ (((n - i : ℕ) : ℝ) - p) *
      quermassintegralMixed i L ^ p ≤
      lpMixedQuermassintegral p i K L ^ (n - i) := by
  let m : ℕ := n - i
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hwiK_pos : 0 < quermassintegralMixed i K :=
    quermassintegralMixed_pos_of_nonempty_interior i ⟨0, h0K⟩
  have hwiL_nn : 0 ≤ quermassintegralMixed i L := quermassintegralMixed_nonneg i L
  have horl := orlicz_quermassintegral_minkowski_inequality hn hi (isOrliczFunction_rpow hp) h0K h0L
  change quermassintegralMixed i K *
      ((quermassintegralMixed i L / quermassintegralMixed i K) ^ ((1 : ℝ) / (m : ℝ))) ^ p ≤
      lpMixedQuermassintegral p i K L at horl
  have hlhs_eq : quermassintegralMixed i K *
      ((quermassintegralMixed i L / quermassintegralMixed i K) ^ ((1 : ℝ) / (m : ℝ))) ^ p =
      quermassintegralMixed i K ^ ((1 : ℝ) - p / (m : ℝ)) *
        quermassintegralMixed i L ^ (p / (m : ℝ)) := by
    rw [← Real.rpow_mul (div_nonneg hwiL_nn hwiK_pos.le),
      Real.div_rpow hwiL_nn hwiK_pos.le, one_div_mul_eq_div,
      Real.rpow_sub hwiK_pos, Real.rpow_one]
    have hpow_pos : 0 < quermassintegralMixed i K ^ (p / (m : ℝ)) :=
      Real.rpow_pos_of_pos hwiK_pos _
    field_simp [hpow_pos.ne']
  rw [hlhs_eq] at horl
  have hpow := pow_le_pow_left₀
    (mul_nonneg (Real.rpow_nonneg hwiK_pos.le _) (Real.rpow_nonneg hwiL_nn _)) horl m
  have hlhs_pow : (quermassintegralMixed i K ^ ((1 : ℝ) - p / (m : ℝ)) *
      quermassintegralMixed i L ^ (p / (m : ℝ))) ^ m =
      quermassintegralMixed i K ^ ((m : ℝ) - p) * quermassintegralMixed i L ^ p := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hwiK_pos.le, ← Real.rpow_mul hwiL_nn]
    congr 2
    · field_simp [hm_ne]
    · field_simp [hm_ne]
  rwa [hlhs_pow] at hpow

/-- **Equality characterization in Lutwak's $L_p$-Minkowski inequality for mixed
$p$-quermassintegrals** (`main.tex:270-271` and `main.tex:216-217`): for $1 \le n$, $i < n$,
$1 < p$, $0 \in \mathrm{int}(K)$, $0 \in L$, and $\mathrm{int}(L)$ nonempty, equality holds in
`lp_quermassintegral_minkowski_inequality` if and only if $L = c K$ for some $c > 0$. -/
theorem lp_quermassintegral_minkowski_inequality_eq_iff {n i : ℕ} (hn : 1 ≤ n) (hi : i < n)
    {p : ℝ} (hp : 1 < p)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L)
    (hL_int : (interior (L : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    (quermassintegralMixed i K ^ (((n - i : ℕ) : ℝ) - p) *
      quermassintegralMixed i L ^ p =
      lpMixedQuermassintegral p i K L ^ (n - i)) ↔
      ∃ c : ℝ, 0 < c ∧ L = c • K := by
  let m : ℕ := n - i
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hwiK_pos : 0 < quermassintegralMixed i K :=
    quermassintegralMixed_pos_of_nonempty_interior i ⟨0, h0K⟩
  have hwiL_nn : 0 ≤ quermassintegralMixed i L := quermassintegralMixed_nonneg i L
  have hlhs_pow : (quermassintegralMixed i K *
      ((quermassintegralMixed i L / quermassintegralMixed i K) ^
        ((1 : ℝ) / (m : ℝ))) ^ p) ^ m =
      quermassintegralMixed i K ^ ((m : ℝ) - p) * quermassintegralMixed i L ^ p := by
    have hlhs_eq : quermassintegralMixed i K *
        ((quermassintegralMixed i L / quermassintegralMixed i K) ^ ((1 : ℝ) / (m : ℝ))) ^ p =
        quermassintegralMixed i K ^ ((1 : ℝ) - p / (m : ℝ)) *
          quermassintegralMixed i L ^ (p / (m : ℝ)) := by
      rw [← Real.rpow_mul (div_nonneg hwiL_nn hwiK_pos.le),
        Real.div_rpow hwiL_nn hwiK_pos.le, one_div_mul_eq_div,
        Real.rpow_sub hwiK_pos, Real.rpow_one]
      have hpow_pos : 0 < quermassintegralMixed i K ^ (p / (m : ℝ)) :=
        Real.rpow_pos_of_pos hwiK_pos _
      field_simp [hpow_pos.ne']
    rw [hlhs_eq, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hwiK_pos.le, ← Real.rpow_mul hwiL_nn]
    congr 2
    · field_simp [hm_ne]
    · field_simp [hm_ne]
  have heq_iff := orlicz_quermassintegral_minkowski_inequality_eq_iff hn hi
    (isOrliczFunction_rpow hp.le) (strictConvexOn_rpow hp) h0K h0L hL_int
  change (quermassintegralMixed i K *
      ((quermassintegralMixed i L / quermassintegralMixed i K) ^ ((1 : ℝ) / (m : ℝ))) ^ p =
      lpMixedQuermassintegral p i K L) ↔ ∃ c : ℝ, 0 < c ∧ L = c • K at heq_iff
  rw [← heq_iff]
  have h1_nn : 0 ≤ quermassintegralMixed i K *
      ((quermassintegralMixed i L / quermassintegralMixed i K) ^ ((1 : ℝ) / (m : ℝ))) ^ p :=
    mul_nonneg hwiK_pos.le (Real.rpow_nonneg (Real.rpow_nonneg
      (div_nonneg hwiL_nn hwiK_pos.le) _) _)
  have h2_nn : 0 ≤ lpMixedQuermassintegral p i K L :=
    lpMixedQuermassintegral_nonneg p h0K h0L
  change quermassintegralMixed i K ^ ((m : ℝ) - p) * quermassintegralMixed i L ^ p =
      lpMixedQuermassintegral p i K L ^ m ↔ _
  rw [← hlhs_pow, ← Real.rpow_natCast _ m, ← Real.rpow_natCast _ m,
    Real.rpow_left_inj h1_nn h2_nn hm_ne]

/-- **Firey's $L_p$-Minkowski inequality** (`main.tex:271-274`, second eq. `(3.4)`):
for $1 \le n$, $1 \le p$, $0 \in \mathrm{int}(K)$, and $0 \in L$,
$$V_p(K, L) \ge V(K)^{(n - p) / n} V(L)^{p / n}.$$ -/
theorem lp_minkowski_inequality {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real (K : Set (EuclideanSpace ℝ (Fin n))) ^
        (((n : ℝ) - p) / (n : ℝ)) *
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real (L : Set (EuclideanSpace ℝ (Fin n))) ^
        (p / (n : ℝ)) ≤
      lpMixedVolume p K L := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hq := lp_quermassintegral_minkowski_inequality (i := 0) hn hn hp h0K h0L
  rw [quermassintegralMixed_zero hn K, quermassintegralMixed_zero hn L, Nat.sub_zero] at hq
  have hlp_eq : lpMixedQuermassintegral p 0 K L = lpMixedVolume p K L := by
    rw [lpMixedQuermassintegral_def, lpMixedVolume_def, orliczMixedQuermassintegral_def,
      orliczMixedVolume_def]
    congr 1; funext j
    simp [j.2]
  rw [hlp_eq] at hq
  have hvK_nn : 0 ≤ (volume : Measure (EuclideanSpace ℝ (Fin n))).real (K : Set _) :=
    ENNReal.toReal_nonneg
  have hvL_nn : 0 ≤ (volume : Measure (EuclideanSpace ℝ (Fin n))).real (L : Set _) :=
    ENNReal.toReal_nonneg
  have hrpow := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg hvK_nn _) (Real.rpow_nonneg hvL_nn _))
    hq (one_div_nonneg.mpr hn_pos.le)
  have hlhs_rpow : ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (K : Set _) ^
      ((n : ℝ) - p) *
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real (L : Set _) ^ p) ^
      ((1 : ℝ) / (n : ℝ)) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real (K : Set _) ^
        (((n : ℝ) - p) / (n : ℝ)) *
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real (L : Set _) ^
        (p / (n : ℝ)) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hvK_nn _) (Real.rpow_nonneg hvL_nn _),
      ← Real.rpow_mul hvK_nn, ← Real.rpow_mul hvL_nn]
    congr 2
    · ring
    · ring
  have hlp_nn : 0 ≤ lpMixedVolume p K L := by
    rw [← hlp_eq]
    exact lpMixedQuermassintegral_nonneg p h0K h0L
  have hrhs_rpow : (lpMixedVolume p K L ^ n) ^ ((1 : ℝ) / (n : ℝ)) = lpMixedVolume p K L := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlp_nn, mul_one_div_cancel hn_ne, Real.rpow_one]
  rwa [hlhs_rpow, hrhs_rpow] at hrpow

/-- **Equality characterization in Firey's $L_p$-Minkowski inequality** (`main.tex:274`):
for $1 \le n$, $1 < p$, $0 \in \mathrm{int}(K)$, $0 \in L$, and $\mathrm{int}(L)$ nonempty,
equality holds in `lp_minkowski_inequality` if and only if $L = c K$ for some $c > 0$. -/
theorem lp_minkowski_inequality_eq_iff {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L)
    (hL_int : (interior (L : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (K : Set (EuclideanSpace ℝ (Fin n))) ^
        (((n : ℝ) - p) / (n : ℝ)) *
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real (L : Set (EuclideanSpace ℝ (Fin n))) ^
        (p / (n : ℝ)) =
      lpMixedVolume p K L) ↔
      ∃ c : ℝ, 0 < c ∧ L = c • K := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hq := lp_quermassintegral_minkowski_inequality_eq_iff (i := 0) hn hn hp h0K h0L hL_int
  rw [quermassintegralMixed_zero hn K, quermassintegralMixed_zero hn L, Nat.sub_zero] at hq
  have hlp_eq : lpMixedQuermassintegral p 0 K L = lpMixedVolume p K L := by
    rw [lpMixedQuermassintegral_def, lpMixedVolume_def, orliczMixedQuermassintegral_def,
      orliczMixedVolume_def]
    congr 1; funext j
    simp [j.2]
  rw [hlp_eq] at hq
  have hvK_nn : 0 ≤ (volume : Measure (EuclideanSpace ℝ (Fin n))).real (K : Set _) :=
    ENNReal.toReal_nonneg
  have hvL_nn : 0 ≤ (volume : Measure (EuclideanSpace ℝ (Fin n))).real (L : Set _) :=
    ENNReal.toReal_nonneg
  have hlp_nn : 0 ≤ lpMixedVolume p K L := by
    rw [← hlp_eq]
    exact lpMixedQuermassintegral_nonneg p h0K h0L
  have hlhs_pow : ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (K : Set _) ^
      (((n : ℝ) - p) / (n : ℝ)) *
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real (L : Set _) ^
      (p / (n : ℝ))) ^ n =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real (K : Set _) ^ ((n : ℝ) - p) *
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real (L : Set _) ^ p := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hvK_nn, ← Real.rpow_mul hvL_nn]
    congr 2
    · field_simp [hn_ne]
    · field_simp [hn_ne]
  rw [← hq, ← hlhs_pow, ← Real.rpow_natCast _ n, ← Real.rpow_natCast _ n]
  exact (Real.rpow_left_inj
    (mul_nonneg (Real.rpow_nonneg hvK_nn _) (Real.rpow_nonneg hvL_nn _))
    hlp_nn hn_ne).symm

private lemma eq_zero_of_lpMixedVolume_eq_zero {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L)
    (heq : lpMixedVolume p K L = 0) :
    L = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlp_eq : lpMixedQuermassintegral p 0 K L = lpMixedVolume p K L := by
    rw [lpMixedQuermassintegral_def, lpMixedVolume_def, orliczMixedQuermassintegral_def,
      orliczMixedVolume_def]
    congr 1; funext j
    simp [j.2]
  rw [← hlp_eq, lpMixedQuermassintegral_def, orliczMixedQuermassintegral_eq_integral_areaMeasure,
    Nat.sub_zero] at heq
  have hint0 : ∫ u : S, (L.innerSupportFun u.1 / K.innerSupportFun u.1) ^ p *
      K.innerSupportFun u.1 ∂areaMeasure (n - 1) K = 0 :=
    (mul_eq_zero.mp heq).resolve_left (inv_ne_zero hn_pos.ne')
  have hg_cont : Continuous (fun u : S ↦
      (L.innerSupportFun u.1 / K.innerSupportFun u.1) ^ p * K.innerSupportFun u.1) :=
    ((continuous_sphere_innerSupportFun_div L h0K).rpow_const fun _ ↦ Or.inr hp.le).mul
      (continuous_sphere_innerSupportFun K)
  have hg_nn : ∀ u : S,
      0 ≤ (L.innerSupportFun u.1 / K.innerSupportFun u.1) ^ p * K.innerSupportFun u.1 :=
    fun u ↦ mul_nonneg (Real.rpow_nonneg (innerSupportFun_div_nonneg_of_zero_mem h0L h0K u) p)
      (innerSupportFun_nonneg_of_zero_mem_interior h0K u)
  have hae0 : ∀ᵐ u : S ∂areaMeasure (n - 1) K, L.innerSupportFun u.1 = 0 := by
    have hae_prod := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hg_nn)
      (hg_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).mp hint0
    refine hae_prod.mono fun u hu ↦ ?_
    have hK_pos : 0 < K.innerSupportFun u.1 := innerSupportFun_pos_of_zero_mem_interior h0K u
    have hrpow0 : (L.innerSupportFun u.1 / K.innerSupportFun u.1) ^ p = 0 :=
      (mul_eq_zero.mp hu).resolve_right hK_pos.ne'
    have hdiv0 : L.innerSupportFun u.1 / K.innerSupportFun u.1 = 0 :=
      (Real.rpow_eq_zero (innerSupportFun_div_nonneg_of_zero_mem h0L h0K u) hp.ne').mp hrpow0
    exact (div_eq_zero_iff.mp hdiv0).resolve_right hK_pos.ne'
  by_contra hL_ne
  have hx_ex : ∃ x ∈ (L : Set E), x ≠ 0 := by
    by_contra h_all
    push Not at h_all
    apply hL_ne
    refine SetLike.coe_injective ?_
    ext y
    rw [coe_zero, Set.mem_zero]
    exact ⟨fun hy ↦ h_all y hy, fun hy ↦ hy ▸ h0L⟩
  obtain ⟨x, hxL, hx_ne⟩ := hx_ex
  have hae_inner_le : ∀ᵐ u : S ∂areaMeasure (n - 1) K, ⟪x, u.1⟫ ≤ 0 := by
    refine hae0.mono fun u hu ↦ ?_
    calc ⟪x, u.1⟫ ≤ L.innerSupportFun u.1 := L.inner_le_innerSupportFun u.1 hxL
      _ = 0 := hu
  have hint_inner0 : ∫ u : S, ⟪x, u.1⟫ ∂areaMeasure (n - 1) K = 0 := by
    rw [areaMeasure_def]
    exact integral_inner_mixedAreaMeasure_eq_zero _ x
  have hinner_cont : Continuous (fun u : S ↦ ⟪x, u.1⟫) :=
    continuous_const.inner continuous_subtype_val
  have hae_inner0 : ∀ᵐ u : S ∂areaMeasure (n - 1) K, ⟪x, u.1⟫ = 0 := by
    have hneg_ae : 0 ≤ᵐ[areaMeasure (n - 1) K] fun u : S ↦ -⟪x, u.1⟫ :=
      hae_inner_le.mono fun u hu ↦ neg_nonneg.mpr hu
    have hint_neg : ∫ u : S, -⟪x, u.1⟫ ∂areaMeasure (n - 1) K = 0 := by
      rw [integral_neg, hint_inner0, neg_zero]
    have hneg0 := (integral_eq_zero_iff_of_nonneg_ae hneg_ae
      (hinner_cont.neg.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).mp hint_neg
    exact hneg0.mono fun u hu ↦ neg_eq_zero.mp hu
  rcases Nat.eq_or_lt_of_le hn with hn1 | hn2
  · have hn_sub : n - 1 = 0 := by omega
    rw [hn_sub, areaMeasure_zero hn K] at hae_inner0
    have : Measure.IsOpenPosMeasure (volume : Measure E).toSphere := isOpenPosMeasure_toSphere hn
    have hfun0 : (fun u : S ↦ ⟪x, u.1⟫) = 0 :=
      (hinner_cont.ae_eq_iff_eq _ continuous_const).mp hae_inner0
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    let u₀ : S := ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne'])⟩
    have hu₀ : ⟪x, u₀.1⟫ = 0 := congrFun hfun0 u₀
    dsimp only [u₀] at hu₀
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hu₀
    have hpos_val : 0 < ‖x‖⁻¹ * ‖x‖ ^ 2 := mul_pos (inv_pos.mpr hx_pos) (sq_pos_of_pos hx_pos)
    linarith
  · have hx0 : x = 0 := eq_zero_of_ae_inner_areaMeasure_eq_zero hn2 le_rfl h0K hae_inner0
    exact hx_ne hx0

/-- **Full equality characterization in Firey's $L_p$-Minkowski inequality** (`main.tex:274`):
for $1 \le n$, $1 < p$, $0 \in \mathrm{int}(K)$, and $0 \in L$ (without assuming nonempty interior
of $L$), equality holds in `lp_minkowski_inequality` if and only if $L = c K$ for some $c > 0$ or
$L = \{0\}$. -/
theorem lp_minkowski_inequality_eq_iff_or_eq_zero {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 < p)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L) :
    ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (K : Set (EuclideanSpace ℝ (Fin n))) ^
        (((n : ℝ) - p) / (n : ℝ)) *
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real (L : Set (EuclideanSpace ℝ (Fin n))) ^
        (p / (n : ℝ)) =
      lpMixedVolume p K L) ↔
      (∃ c : ℝ, 0 < c ∧ L = c • K) ∨ L = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp_pos : 0 < p := zero_lt_one.trans hp
  by_cases hL_int : (interior (L : Set E)).Nonempty
  · constructor
    · intro heq
      exact Or.inl ((lp_minkowski_inequality_eq_iff hn hp h0K h0L hL_int).mp heq)
    · rintro (hc | rfl)
      · exact (lp_minkowski_inequality_eq_iff hn hp h0K h0L hL_int).mpr hc
      · exfalso
        obtain ⟨x, hx⟩ := hL_int
        have hx0 : x = 0 := by
          change x ∈ interior ((0 : ConvexBody E) : Set E) at hx
          rw [coe_zero] at hx
          exact Set.mem_singleton_iff.mp (interior_subset hx)
        rw [hx0] at hx
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
        have hpos : 0 < r / 2 := half_pos hr
        let y : E := (r / 2) • EuclideanSpace.single ⟨0, hn⟩ 1
        have hy_ball : y ∈ Metric.ball (0 : E) r := by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hpos.le,
            PiLp.norm_single, norm_one, mul_one]
          linarith
        have hy0 : y ∈ ((0 : ConvexBody E) : Set E) := hball hy_ball
        rw [coe_zero, Set.mem_zero] at hy0
        have hy_norm : ‖y‖ = r / 2 := by
          rw [norm_smul, Real.norm_of_nonneg hpos.le, PiLp.norm_single, norm_one, mul_one]
        rw [hy0, norm_zero] at hy_norm
        linarith
  · have hL_vol0 : (volume : Measure E).real (L : Set E) = 0 := by
      have hvol_zero : (volume : Measure E) (L : Set E) = 0 :=
        (L.convex.addHaar_eq_zero_iff_interior_eq_empty (μ := volume)).mpr
          (Set.not_nonempty_iff_eq_empty.mp hL_int)
      simp [Measure.real, hvol_zero]
    have hpn : p / (n : ℝ) ≠ 0 := (div_pos hp_pos hn_pos).ne'
    have hlhs0 : (volume : Measure E).real (K : Set E) ^ (((n : ℝ) - p) / (n : ℝ)) *
        (volume : Measure E).real (L : Set E) ^ (p / (n : ℝ)) = 0 := by
      rw [hL_vol0, Real.zero_rpow hpn, mul_zero]
    constructor
    · intro heq
      rw [hlhs0] at heq
      exact Or.inr (eq_zero_of_lpMixedVolume_eq_zero hn hp_pos h0K h0L heq.symm)
    · rintro (⟨c, hc, rfl⟩ | rfl)
      · exfalso
        exact hL_int ⟨0, zero_mem_interior_smul h0K hc⟩
      · rw [hlhs0]
        symm
        have hlp_eq : lpMixedQuermassintegral p 0 K (0 : ConvexBody E) =
            lpMixedVolume p K (0 : ConvexBody E) := by
          rw [lpMixedQuermassintegral_def, lpMixedVolume_def, orliczMixedQuermassintegral_def,
            orliczMixedVolume_def]
          congr 1; funext j
          simp [j.2]
        rw [← hlp_eq, lpMixedQuermassintegral_def,
          orliczMixedQuermassintegral_eq_integral_areaMeasure]
        have hzero_int : ∫ u : Metric.sphere (0 : E) 1,
            ((0 : ConvexBody E).innerSupportFun u.1 / K.innerSupportFun u.1) ^ p *
              K.innerSupportFun u.1 ∂areaMeasure (n - 0 - 1) K = 0 := by
          have hfn : (fun u : Metric.sphere (0 : E) 1 ↦
              ((0 : ConvexBody E).innerSupportFun u.1 / K.innerSupportFun u.1) ^ p *
                K.innerSupportFun u.1) = fun _ ↦ 0 := by
            funext u
            simp [innerSupportFun_eq_supportFun_toDual, Real.zero_rpow hp_pos.ne']
          rw [hfn, integral_zero]
        rw [hzero_int, mul_zero]

end LpMinkowski

end Papers.arxiv_2304_01361
