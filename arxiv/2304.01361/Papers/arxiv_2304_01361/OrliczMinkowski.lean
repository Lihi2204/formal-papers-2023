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

public import Papers.arxiv_2304_01361.AreaMeasureSupport
public import Papers.arxiv_2304_01361.OrliczAleksandrovFenchel

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalities

/-!
# Orlicz--Minkowski Inequalities

Formalizes the Orlicz--Minkowski inequalities `(3.3)` and `(3.4)` of Chang-Jian Zhao
(`arXiv:2304.01361v1`, Section 3, `main.tex:251-267`), including exact strict-convexity equality
characterizations (the $L_p$-Minkowski specializations live in
`Papers.«arxiv-2304.01361».LpMinkowski`):

1. **Orlicz--Minkowski inequality for quermassintegrals**
   (`orlicz_quermassintegral_minkowski_inequality`, `main.tex:260-265`, eq. `(3.4)`):
   $$W_{\varphi, i}(K, L) \ge W_i(K) \cdot
   \varphi\left(\left(\frac{W_i(L)}{W_i(K)}\right)^{\frac{1}{n-i}}\right),$$
   for $1 \le n$, $i < n$, $\varphi \in \Phi$, $0 \in \mathrm{int}(K)$, and $0 \in L$.
2. **Equality characterization in `(3.4)`**
   (`orlicz_quermassintegral_minkowski_inequality_eq_iff`, `main.tex:265-266`): when $\varphi$ is
   strictly convex on $[0, \infty)$ and $\mathrm{int}(L)$ is nonempty, equality holds if and only
   if $L = c K$ for some $c > 0$.
3. **Orlicz--Minkowski inequality for volumes** (`orlicz_minkowski_inequality` and
   `orlicz_minkowski_inequality_eq_iff`, `main.tex:251-259`, eq. `(3.3)`): the $i = 0$
   specialization for $V_\varphi(K, L)$ and $V(K), V(L)$.

## Source correspondence

Compiled source: `main.tex` (`arXiv:2304.01361v1`).
- Section 3 (`main.tex:251-267`), equations `(3.3)` and `(3.4)`.

## Formalization notes

In `main.tex:258-259` and `main.tex:265-266`, the equality condition for `(3.3)` and `(3.4)`
prints "homothetic" ($L = x + c K$) rather than positive dilation ($L = c K$ with $c > 0$); see
`Papers/arxiv-2304.01361/README.md` (`## Formalization Notes`) and
`Papers/arxiv-2304.01361/ErrataCounterexamples.lean`.
-/

public section

noncomputable section

open Convex ConvexBody Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2304_01361

/-! ### Private auxiliary helpers for support-function bounds and quermassintegrals -/

section Helpers

private lemma exists_upper_bound_innerSupportFun_sphere {n : ℕ} (hn : 1 ≤ n)
    (L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    ∃ R : ℝ, 0 < R ∧
      ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, L.innerSupportFun u.1 ≤ R := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  have hS_ne : (Set.univ : Set S).Nonempty := by
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      (Module.finrank_pos_iff (R := ℝ)).mp (by simpa using (Nat.pos_of_ne_zero (by omega)))
    obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty
      (x := (0 : EuclideanSpace ℝ (Fin n))) (r := 1)).mpr zero_le_one
    exact ⟨⟨u, hu⟩, Set.mem_univ _⟩
  have : CompactSpace S :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
  obtain ⟨umax, _, hmax⟩ :=
    isCompact_univ.exists_isMaxOn hS_ne (continuous_sphere_innerSupportFun L).continuousOn
  refine ⟨max (L.innerSupportFun umax.1) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun u ↦ (hmax (Set.mem_univ u)).trans (le_max_left _ _)⟩

private lemma consBody_quermass_self_k {n i : ℕ} (hn : 1 ≤ n) (hi : i < n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (consBody K (fun j : Fin (n - 1) ↦ if j.1 < n - i - 1 then K else unitBall n)) =
      quermassintegralMixed i K := by
  let C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
    fun j ↦ if j.1 < n - i - 1 then K else unitBall n
  rw [quermassintegralMixed_def]
  congr 1; funext r
  rcases r with ⟨_ | m, hm⟩
  · rw [consBody_zero hm]
    dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ by omega)]
  · rw [consBody_add_one K C ⟨m, by omega⟩]
    dsimp only [C]
    split_ifs <;> first | rfl | omega

private lemma consBody_quermass_mixed_k {n i : ℕ} (hn : 1 ≤ n) (hi : i < n)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (consBody L (fun j : Fin (n - 1) ↦ if j.1 < n - i - 1 then K else unitBall n)) =
      mixedQuermassintegral i K L := by
  let p0 : Fin n := ⟨0, by omega⟩
  let pk : Fin n := ⟨n - i - 1, by omega⟩
  let C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
    fun j ↦ if j.1 < n - i - 1 then K else unitBall n
  rw [← mixedVolume_comp_perm (consBody L C) (Equiv.swap p0 pk), mixedQuermassintegral_def]
  congr 1; funext r
  have h_cons : ∀ q : Fin n,
      consBody L C q = if q.1 = 0 then L else if q.1 - 1 < n - i - 1 then K else unitBall n := by
    intro q
    rcases q with ⟨_ | m, hm⟩
    · rw [consBody_zero hm]; rfl
    · rw [consBody_add_one L C ⟨m, by omega⟩]; rfl
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  by_cases h1 : r = p0
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), h_cons, h1]
    dsimp [p0, pk]
    split_ifs <;> first | rfl | omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
    by_cases h2 : r = pk
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), h_cons, h2]
      dsimp [p0, pk]
      split_ifs <;> first | rfl | omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2), h_cons]
      have hr0 : r.1 ≠ 0 := fun h ↦ h1 (Fin.ext h)
      have hrk : r.1 ≠ n - i - 1 := fun h ↦ h2 (Fin.ext h)
      split_ifs <;> first | rfl | omega

private lemma mixedQuermassintegral_le_of_zero_mem {n i : ℕ} (hn : 1 ≤ n) (hi : i < n)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    quermassintegralMixed i L ≤
      mixedQuermassintegral i K L ^ (n - i) / quermassintegralMixed i K ^ (n - i - 1) := by
  let m : ℕ := n - i
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hmn : m ≤ n := by dsimp [m]; omega
  have hwiK_pos : 0 < quermassintegralMixed i K :=
    quermassintegralMixed_pos_of_nonempty_interior i ⟨0, h0K⟩
  rcases Nat.eq_or_lt_of_le hm1 with hm_eq | hm2
  · have hi_eq : i = n - 1 := by dsimp [m] at hm_eq; omega
    have hmq_eq : mixedQuermassintegral i K L = quermassintegralMixed i L := by
      rw [mixedQuermassintegral_def, quermassintegralMixed_def]
      congr 1; funext r
      split_ifs <;> first | rfl | omega
    have hsub0 : n - i - 1 = 0 := by omega
    have hsub1 : n - i = 1 := by omega
    rw [hsub0, hsub1, pow_zero, pow_one, div_one, hmq_eq]
  · have hgen := quermassintegralMixed_genMinkowski (n := n) (i := m) hm2 hmn K L
    rw [show n - m = i by dsimp [m]; omega] at hgen
    exact (le_div_iff₀' (pow_pos hwiK_pos (m - 1))).mpr hgen

private lemma quermassintegralMixed_div_rpow_le_mixedQuermassintegral_div
    {n i : ℕ} (hn : 1 ≤ n) (hi : i < n)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    (quermassintegralMixed i L / quermassintegralMixed i K) ^ ((1 : ℝ) / ((n - i : ℕ) : ℝ)) ≤
      mixedQuermassintegral i K L / quermassintegralMixed i K := by
  let m : ℕ := n - i
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hwiK_pos : 0 < quermassintegralMixed i K :=
    quermassintegralMixed_pos_of_nonempty_interior i ⟨0, h0K⟩
  have hwiL_nn : 0 ≤ quermassintegralMixed i L := quermassintegralMixed_nonneg i L
  have hmq_nn : 0 ≤ mixedQuermassintegral i K L := mixedQuermassintegral_nonneg i K L
  have hle_div := mixedQuermassintegral_le_of_zero_mem hn hi h0K (L := L)
  have hpow_le : quermassintegralMixed i L / quermassintegralMixed i K ≤
      (mixedQuermassintegral i K L / quermassintegralMixed i K) ^ m := by
    rw [div_pow, div_le_div_iff₀ hwiK_pos (pow_pos hwiK_pos m)]
    calc quermassintegralMixed i L * quermassintegralMixed i K ^ m
        ≤ (mixedQuermassintegral i K L ^ m / quermassintegralMixed i K ^ (m - 1)) *
            quermassintegralMixed i K ^ m :=
          mul_le_mul_of_nonneg_right hle_div (pow_nonneg hwiK_pos.le m)
      _ = mixedQuermassintegral i K L ^ m * quermassintegralMixed i K := by
          have hne : quermassintegralMixed i K ≠ 0 := hwiK_pos.ne'
          conv_lhs =>
            rhs
            rw [← Nat.sub_add_cancel hm1, pow_succ]
          field_simp [hne]
  have hrpow := Real.rpow_le_rpow (div_nonneg hwiL_nn hwiK_pos.le) hpow_le
    (one_div_nonneg.mpr hm_pos.le)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hmq_nn hwiK_pos.le),
    mul_one_div_cancel hm_pos.ne', Real.rpow_one] at hrpow

private lemma eq_smul_of_ae_div_eq_and_quermass_eq {n i : ℕ} (hn : 1 ≤ n) (hi : i < n)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (hL_int : (interior (L : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    {c : ℝ} (hc : 0 < c)
    (hae : (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      L.innerSupportFun u.1 / K.innerSupportFun u.1) =ᵐ[areaMeasure (n - i - 1) K]
        Function.const _ c)
    (h_ratio : (quermassintegralMixed i L / quermassintegralMixed i K) ^
        ((1 : ℝ) / ((n - i : ℕ) : ℝ)) = c) :
    L = c • K := by
  let m : ℕ := n - i
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  rcases Nat.eq_or_lt_of_le hm1 with hm_eq | hm2
  · have hi_eq : i = n - 1 := by dsimp [m] at hm_eq; omega
    have hsub_zero : n - i - 1 = 0 := by omega
    rw [hsub_zero] at hae
    exact eq_smul_of_ae_div_eq_areaMeasure_zero hn h0K hc.le hae
  · have hn2 : 2 ≤ n := by omega
    have hmn : m ≤ n := by dsimp [m]; omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hwiK_pos : 0 < quermassintegralMixed i K :=
      quermassintegralMixed_pos_of_nonempty_interior i ⟨0, h0K⟩
    have hwiL_pos : 0 < quermassintegralMixed i L :=
      quermassintegralMixed_pos_of_nonempty_interior i hL_int
    have hmq_eq : mixedQuermassintegral i K L = c * quermassintegralMixed i K := by
      have h1 := mixedQuermassintegral_eq_inv_mul_integral_areaMeasure (n := n) (i := m)
        hm1 hmn K L
      have h2 := mixedQuermassintegral_eq_inv_mul_integral_areaMeasure (n := n) (i := m)
        hm1 hmn K K
      have hsub1 : n - m = i := Nat.sub_sub_self (Nat.le_of_lt hi)
      have hsub2 : m - 1 = n - i - 1 := rfl
      rw [hsub1, hsub2] at h1 h2
      rw [mixedQuermassintegral_self] at h2
      rw [h1, h2]
      have hcongr : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          L.innerSupportFun u.1 ∂areaMeasure (n - i - 1) K =
          c * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            K.innerSupportFun u.1 ∂areaMeasure (n - i - 1) K := by
        rw [← integral_const_mul]
        refine integral_congr_ae (hae.mono fun u hu ↦ ?_)
        dsimp only [Function.const] at hu
        exact (div_eq_iff (innerSupportFun_pos_of_zero_mem_interior h0K u).ne').mp hu
      rw [hcongr]; ring
    have hwiL_eq : quermassintegralMixed i L = c ^ m * quermassintegralMixed i K := by
      have hpow : ((quermassintegralMixed i L / quermassintegralMixed i K) ^
          ((1 : ℝ) / (m : ℝ))) ^ m = c ^ m := congrArg (· ^ m) h_ratio
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hwiL_pos hwiK_pos).le,
        one_div_mul_cancel hm_pos.ne', Real.rpow_one] at hpow
      exact (div_eq_iff hwiK_pos.ne').mp hpow
    have hgen_eq : mixedQuermassintegral (n - m) K L ^ m =
        quermassintegralMixed (n - m) K ^ (m - 1) * quermassintegralMixed (n - m) L := by
      rw [show n - m = i by dsimp [m]; omega, hmq_eq, hwiL_eq, mul_pow]
      have hpow_split : quermassintegralMixed i K ^ m =
          quermassintegralMixed i K ^ (m - 1) * quermassintegralMixed i K := by
        rw [← pow_succ, Nat.sub_add_cancel hm1]
      rw [hpow_split]; ring
    obtain ⟨a0, x0, ha0_pos, hK_body'⟩ := isHomotheticSet_coe_iff.mp
      ((quermassintegralMixed_genMinkowski_eq_iff hm2 hmn ⟨0, h0K⟩ hL_int).mp hgen_eq)
    let a : ℝ := a0⁻¹
    let x : EuclideanSpace ℝ (Fin n) := (-a0⁻¹) • x0
    have ha_pos : 0 < a := inv_pos.mpr ha0_pos
    have hL_body' : L = x +ᵥ a • K := by
      rw [eq_iff_innerSupportFun_eq]
      ext u
      rw [innerSupportFun_vadd, innerSupportFun_smul ha_pos.le, hK_body',
        innerSupportFun_vadd, innerSupportFun_smul ha0_pos.le]
      dsimp only [x, a]
      rw [inner_smul_left, RCLike.conj_to_real]
      have hne : a0 ≠ 0 := ha0_pos.ne'
      field_simp [hne]
      ring
    let C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
      fun j ↦ if j.1 < n - i - 1 then K else unitBall n
    have harea_eq : mixedAreaMeasure C = areaMeasure (n - i - 1) K := by
      rw [areaMeasure_def]
    have hae_inner : ∀ᵐ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
        ∂areaMeasure (n - i - 1) K,
        ⟪x, u.1⟫ = (c - a) * K.innerSupportFun u.1 := by
      refine hae.mono fun u hu ↦ ?_
      dsimp only [Function.const] at hu
      have hKu_pos := (innerSupportFun_pos_of_zero_mem_interior h0K u).ne'
      have hLu : L.innerSupportFun u.1 = ⟪x, u.1⟫ + a * K.innerSupportFun u.1 := by
        rw [hL_body', innerSupportFun_vadd, innerSupportFun_smul ha_pos.le]
      rw [div_eq_iff hKu_pos, hLu] at hu
      linarith
    have hint_zero : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        ⟪x, u.1⟫ ∂areaMeasure (n - i - 1) K = 0 := by
      rw [areaMeasure_def]
      exact integral_inner_mixedAreaMeasure_eq_zero _ x
    have hint_rhs : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (c - a) * K.innerSupportFun u.1 ∂areaMeasure (n - i - 1) K =
        (c - a) * ((n : ℝ) * quermassintegralMixed i K) := by
      rw [integral_const_mul, ← harea_eq]
      have hmv := mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn K C
      rw [consBody_quermass_self_k hn hi K] at hmv
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hint_K : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          K.innerSupportFun u.1 ∂mixedAreaMeasure C =
          (n : ℝ) * quermassintegralMixed i K := by
        rw [hmv]; field_simp [hn_ne]
      rw [hint_K]
    rw [integral_congr_ae hae_inner, hint_rhs] at hint_zero
    have hprod_ne : (n : ℝ) * quermassintegralMixed i K ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hwiK_pos.ne'
    have hca : c - a = 0 := (mul_eq_zero.mp hint_zero).resolve_right hprod_ne
    have hac : a = c := by linarith
    have hae_x0 : ∀ᵐ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
        ∂areaMeasure (n - i - 1) K, ⟪x, u.1⟫ = 0 := by
      refine hae_inner.mono fun u hu ↦ ?_
      rw [hu, hca, zero_mul]
    have hx0 : x = 0 :=
      eq_zero_of_ae_inner_areaMeasure_eq_zero hn2 (by omega : n - i - 1 ≤ n - 1) h0K hae_x0
    rw [hL_body', hx0, hac, zero_vadd]

end Helpers

/-! ### Section 3: Orlicz--Minkowski inequalities `(3.3)` and `(3.4)` -/

section OrliczMinkowski

/-- **Orlicz--Minkowski inequality for quermassintegrals** (`main.tex:260-265`, eq. `(3.4)`):
for $1 \le n$, $i < n$, $\varphi \in \Phi$, a convex body $K \subset \mathbb{R}^n$ containing the
origin in its interior, and a convex body $L \subset \mathbb{R}^n$ containing the origin,
$$W_{\varphi, i}(K, L) \ge W_i(K) \cdot
  \varphi\left(\left(\frac{W_i(L)}{W_i(K)}\right)^{\frac{1}{n-i}}\right).$$ -/
theorem orlicz_quermassintegral_minkowski_inequality {n i : ℕ} (hn : 1 ≤ n) (hi : i < n)
    {φ : ℝ → ℝ} (hφ : IsOrliczFunction φ)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L) :
    quermassintegralMixed i K *
      φ ((quermassintegralMixed i L / quermassintegralMixed i K) ^
        ((1 : ℝ) / ((n - i : ℕ) : ℝ))) ≤
      orliczMixedQuermassintegral φ i K L := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
    fun j ↦ if j.1 < n - i - 1 then K else unitBall n
  have hC : ∀ j, (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (C j : Set _) := fun j ↦ by
    dsimp only [C]; split_ifs
    · exact h0K
    · exact zero_mem_interior_unitBall n
  let μ := normalizedMixedVolumeMeasure C K
  have : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedMixedVolumeMeasure hn hC h0K
  let g : S → ℝ := fun u ↦ L.innerSupportFun u.1 / K.innerSupportFun u.1
  have hg_cont : Continuous g := continuous_sphere_innerSupportFun_div L h0K
  obtain ⟨R, hR_pos, hR_bnd⟩ := exists_upper_bound_innerSupportFun_sphere hn L
  obtain ⟨rK, RK, hrK_pos, hrK_le, hK_bnd⟩ := exists_bounds_innerSupportFun_sphere hn h0K
  let b : ℝ := R / rK
  have hb_nn : 0 ≤ b := div_nonneg hR_pos.le hrK_pos.le
  have hg_mem : ∀ u : S, g u ∈ Set.Icc (0 : ℝ) b := fun u ↦
    ⟨innerSupportFun_div_nonneg_of_zero_mem h0L h0K u,
     div_le_div₀ hR_pos.le (hR_bnd u) hrK_pos (hK_bnd u).1⟩
  have hconv_0b : ConvexOn ℝ (Set.Icc (0 : ℝ) b) φ :=
    ⟨convex_Icc 0 b, fun x hx y hy u v hu hv huv ↦ hφ.convexOn.2 hx.1 hy.1 hu hv huv⟩
  have hcont_0b : ContinuousOn φ (Set.Icc (0 : ℝ) b) :=
    hφ.continuousOn_Ici.mono (fun _ hx ↦ hx.1)
  have hg_int : Integrable g μ :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hφg_cont : Continuous (φ ∘ g) := continuous_sphere_orlicz_ratio_of_zero_mem hφ h0L h0K
  have hφg_int : Integrable (φ ∘ g) μ :=
    hφg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hjensen := hconv_0b.map_integral_le hcont_0b isClosed_Icc (ae_of_all _ hg_mem)
    hg_int hφg_int
  have hwiK_pos : 0 < quermassintegralMixed i K :=
    quermassintegralMixed_pos_of_nonempty_interior i ⟨0, h0K⟩
  have hint_g : ∫ u : S, g u ∂μ =
      mixedQuermassintegral i K L / quermassintegralMixed i K := by
    dsimp only [μ, g]
    rw [integral_normalizedMixedVolumeMeasure hC h0K, integral_mixedVolumeMeasure C h0K,
      consBody_quermass_self_k hn hi K]
    have hsimp : ∫ u : S,
        ((n : ℝ)⁻¹ * K.innerSupportFun u.1) * (L.innerSupportFun u.1 / K.innerSupportFun u.1)
        ∂mixedAreaMeasure C = mixedQuermassintegral i K L := by
      rw [← consBody_quermass_mixed_k hn hi K L,
        mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn L C]
      have hcongr : ∫ u : S,
          ((n : ℝ)⁻¹ * K.innerSupportFun u.1) * (L.innerSupportFun u.1 / K.innerSupportFun u.1)
          ∂mixedAreaMeasure C =
          ∫ u : S, (n : ℝ)⁻¹ * L.innerSupportFun u.1 ∂mixedAreaMeasure C := by
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        have hpos := (innerSupportFun_pos_of_zero_mem_interior h0K u).ne'
        field_simp [hpos]
      rw [hcongr, integral_const_mul]
    rw [hsimp, div_eq_inv_mul, mul_comm]
  have hint_φg : ∫ u : S, (φ ∘ g) u ∂μ =
      (quermassintegralMixed i K)⁻¹ * orliczMixedQuermassintegral φ i K L := by
    dsimp only [μ, Function.comp, g]
    rw [integral_normalizedMixedVolumeMeasure hC h0K, integral_mixedVolumeMeasure C h0K,
      consBody_quermass_self_k hn hi K, orliczMixedQuermassintegral_def,
      orliczMultipleMixedVolume_def]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    ring
  dsimp only [Function.comp] at hjensen hint_φg
  rw [hint_g, hint_φg] at hjensen
  have h_ratio_le := quermassintegralMixed_div_rpow_le_mixedQuermassintegral_div hn hi h0K (L := L)
  have h_ratio_nn : 0 ≤ (quermassintegralMixed i L / quermassintegralMixed i K) ^
      ((1 : ℝ) / ((n - i : ℕ) : ℝ)) :=
    Real.rpow_nonneg (div_nonneg (quermassintegralMixed_nonneg i L) hwiK_pos.le) _
  have h_top_nn : 0 ≤ mixedQuermassintegral i K L / quermassintegralMixed i K :=
    le_trans h_ratio_nn h_ratio_le
  have hφ_mono := hφ.monotoneOn h_ratio_nn h_top_nn h_ratio_le
  have h_le : φ ((quermassintegralMixed i L / quermassintegralMixed i K) ^
      ((1 : ℝ) / ((n - i : ℕ) : ℝ))) ≤
      (quermassintegralMixed i K)⁻¹ * orliczMixedQuermassintegral φ i K L :=
    hφ_mono.trans hjensen
  calc quermassintegralMixed i K *
        φ ((quermassintegralMixed i L / quermassintegralMixed i K) ^
          ((1 : ℝ) / ((n - i : ℕ) : ℝ)))
      ≤ quermassintegralMixed i K *
          ((quermassintegralMixed i K)⁻¹ * orliczMixedQuermassintegral φ i K L) :=
        mul_le_mul_of_nonneg_left h_le hwiK_pos.le
    _ = orliczMixedQuermassintegral φ i K L := mul_inv_cancel_left₀ hwiK_pos.ne' _

/-- **Equality characterization in the Orlicz--Minkowski inequality for quermassintegrals**
(`main.tex:265-266`): under the hypotheses of `orlicz_quermassintegral_minkowski_inequality`, if
$\varphi$ is strictly convex on $[0, \infty)$ and $\mathrm{int}(L)$ is nonempty, equality holds in
`(3.4)` if and only if $L = c K$ for some $c > 0$. -/
theorem orlicz_quermassintegral_minkowski_inequality_eq_iff {n i : ℕ} (hn : 1 ≤ n) (hi : i < n)
    {φ : ℝ → ℝ} (hφ : IsOrliczFunction φ) (hφ_strict : StrictConvexOn ℝ (Set.Ici 0) φ)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L)
    (hL_int : (interior (L : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    (quermassintegralMixed i K *
      φ ((quermassintegralMixed i L / quermassintegralMixed i K) ^
        ((1 : ℝ) / ((n - i : ℕ) : ℝ))) =
      orliczMixedQuermassintegral φ i K L) ↔
      ∃ c : ℝ, 0 < c ∧ L = c • K := by
  have hwiK_pos : 0 < quermassintegralMixed i K :=
    quermassintegralMixed_pos_of_nonempty_interior i ⟨0, h0K⟩
  have hwiL_pos : 0 < quermassintegralMixed i L :=
    quermassintegralMixed_pos_of_nonempty_interior i hL_int
  have hmq_pos : 0 < mixedQuermassintegral i K L :=
    mixedQuermassintegral_pos_of_nonempty_interior i ⟨0, h0K⟩ hL_int
  constructor
  · intro heq
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
    let C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
      fun j ↦ if j.1 < n - i - 1 then K else unitBall n
    have hC : ∀ j, (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (C j : Set _) := fun j ↦ by
      dsimp only [C]; split_ifs
      · exact h0K
      · exact zero_mem_interior_unitBall n
    let μ := normalizedMixedVolumeMeasure C K
    have : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedMixedVolumeMeasure hn hC h0K
    let g : S → ℝ := fun u ↦ L.innerSupportFun u.1 / K.innerSupportFun u.1
    have hg_cont : Continuous g := continuous_sphere_innerSupportFun_div L h0K
    have hg_mem : ∀ u : S, g u ∈ Set.Ici (0 : ℝ) := fun u ↦
      innerSupportFun_div_nonneg_of_zero_mem h0L h0K u
    have hg_int : Integrable g μ :=
      hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hφg_cont : Continuous (φ ∘ g) := continuous_sphere_orlicz_ratio_of_zero_mem hφ h0L h0K
    have hφg_int : Integrable (φ ∘ g) μ :=
      hφg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hjensen := hφ_strict.ae_eq_const_or_map_average_lt hφ.continuousOn_Ici isClosed_Ici
      (ae_of_all _ hg_mem) hg_int hφg_int
    rw [average_eq_integral (μ := μ), average_eq_integral (μ := μ)] at hjensen
    have hint_g : ∫ u : S, g u ∂μ =
        mixedQuermassintegral i K L / quermassintegralMixed i K := by
      dsimp only [μ, g]
      rw [integral_normalizedMixedVolumeMeasure hC h0K, integral_mixedVolumeMeasure C h0K,
        consBody_quermass_self_k hn hi K]
      have hsimp : ∫ u : S,
          ((n : ℝ)⁻¹ * K.innerSupportFun u.1) * (L.innerSupportFun u.1 / K.innerSupportFun u.1)
          ∂mixedAreaMeasure C = mixedQuermassintegral i K L := by
        rw [← consBody_quermass_mixed_k hn hi K L,
          mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn L C]
        have hcongr : ∫ u : S,
            ((n : ℝ)⁻¹ * K.innerSupportFun u.1) *
              (L.innerSupportFun u.1 / K.innerSupportFun u.1) ∂mixedAreaMeasure C =
            ∫ u : S, (n : ℝ)⁻¹ * L.innerSupportFun u.1 ∂mixedAreaMeasure C := by
          refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
          have hpos := (innerSupportFun_pos_of_zero_mem_interior h0K u).ne'
          field_simp [hpos]
        rw [hcongr, integral_const_mul]
      rw [hsimp, div_eq_inv_mul, mul_comm]
    have hint_φg : ∫ u : S, (φ ∘ g) u ∂μ =
        (quermassintegralMixed i K)⁻¹ * orliczMixedQuermassintegral φ i K L := by
      dsimp only [μ, Function.comp, g]
      rw [integral_normalizedMixedVolumeMeasure hC h0K, integral_mixedVolumeMeasure C h0K,
        consBody_quermass_self_k hn hi K, orliczMixedQuermassintegral_def,
        orliczMultipleMixedVolume_def]
      congr 1
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      ring
    have h_ratio_le := quermassintegralMixed_div_rpow_le_mixedQuermassintegral_div hn hi h0K (L :=
      L)
    have h_ratio_pos : 0 < (quermassintegralMixed i L / quermassintegralMixed i K) ^
        ((1 : ℝ) / ((n - i : ℕ) : ℝ)) :=
      Real.rpow_pos_of_pos (div_pos hwiL_pos hwiK_pos) _
    have h_top_pos : 0 < mixedQuermassintegral i K L / quermassintegralMixed i K :=
      div_pos hmq_pos hwiK_pos
    have h_eq_div : φ ((quermassintegralMixed i L / quermassintegralMixed i K) ^
        ((1 : ℝ) / ((n - i : ℕ) : ℝ))) =
        (quermassintegralMixed i K)⁻¹ * orliczMixedQuermassintegral φ i K L := by
      rw [← heq, inv_mul_cancel_left₀ hwiK_pos.ne']
    have hae_μ : g =ᵐ[μ] Function.const S (∫ u : S, g u ∂μ) := by
      rcases hjensen with hae | hlt
      · exact hae
      · exfalso
        have hφ_mono := hφ.monotoneOn h_ratio_pos.le h_top_pos.le h_ratio_le
        change φ (∫ u : S, g u ∂μ) < ∫ u : S, φ (g u) ∂μ at hlt
        rw [hint_g] at hlt
        have hint_φg' : ∫ u : S, φ (g u) ∂μ =
            (quermassintegralMixed i K)⁻¹ * orliczMixedQuermassintegral φ i K L := hint_φg
        rw [hint_φg'] at hlt
        linarith
    have h_ratio_eq : (quermassintegralMixed i L / quermassintegralMixed i K) ^
        ((1 : ℝ) / ((n - i : ℕ) : ℝ)) =
        mixedQuermassintegral i K L / quermassintegralMixed i K := by
      have hφ_le_int : φ (∫ u : S, g u ∂μ) ≤ ∫ u : S, φ (g u) ∂μ := by
        have hcongr : (fun u : S ↦ φ (g u)) =ᵐ[μ] fun _ ↦ φ (∫ u : S, g u ∂μ) :=
          hae_μ.mono fun u hu ↦ by simp [Function.const, hu]
        rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
      rw [hint_g] at hφ_le_int
      have hint_φg' : ∫ u : S, φ (g u) ∂μ =
          (quermassintegralMixed i K)⁻¹ * orliczMixedQuermassintegral φ i K L := hint_φg
      rw [hint_φg'] at hφ_le_int
      have hφ_eq : φ ((quermassintegralMixed i L / quermassintegralMixed i K) ^
          ((1 : ℝ) / ((n - i : ℕ) : ℝ))) =
          φ (mixedQuermassintegral i K L / quermassintegralMixed i K) := by
        apply le_antisymm (hφ.monotoneOn h_ratio_pos.le h_top_pos.le h_ratio_le)
        linarith
      exact hφ.strictMonoOn.injOn h_ratio_pos.le h_top_pos.le hφ_eq
    let c : ℝ := mixedQuermassintegral i K L / quermassintegralMixed i K
    have hc_pos : 0 < c := h_top_pos
    have hae_area : g =ᵐ[areaMeasure (n - i - 1) K] Function.const S c := by
      change ∀ᵐ u ∂μ, g u = Function.const S (∫ v : S, g v ∂μ) u at hae_μ
      rw [hint_g] at hae_μ
      change ∀ᵐ u ∂areaMeasure (n - i - 1) K, g u = Function.const S c u
      rw [ae_iff] at hae_μ ⊢
      let Eset : Set S := {u | ¬ g u = Function.const S c u}
      have hE_meas : MeasurableSet Eset :=
        (isClosed_eq hg_cont continuous_const).isOpen_compl.measurableSet
      have hμE : μ Eset = 0 := hae_μ
      let w : S → ℝ := fun u ↦
        (quermassintegralMixed i K)⁻¹ * ((n : ℝ)⁻¹ * K.innerSupportFun u.1)
      have hw_pos : ∀ u : S, 0 < w u := fun u ↦
        mul_pos (inv_pos.mpr hwiK_pos) (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))
          (innerSupportFun_pos_of_zero_mem_interior h0K u))
      have hw_cont : Continuous w :=
        continuous_const.mul (continuous_const.mul (continuous_sphere_innerSupportFun K))
      have harea_eq : mixedAreaMeasure C = areaMeasure (n - i - 1) K := by
        rw [areaMeasure_def]
      have hset_int : ∫ u in Eset, w u ∂areaMeasure (n - i - 1) K = 0 := by
        have h1 : ∫ u in Eset, w u ∂areaMeasure (n - i - 1) K =
            ∫ u, Eset.indicator w u ∂mixedAreaMeasure C := by
          rw [← harea_eq, integral_indicator hE_meas]
        have h2 : ∫ u, Eset.indicator w u ∂mixedAreaMeasure C =
            ∫ u, Eset.indicator (fun _ ↦ (1 : ℝ)) u ∂μ := by
          dsimp only [μ]
          rw [integral_normalizedMixedVolumeMeasure hC h0K, integral_mixedVolumeMeasure C h0K,
            consBody_quermass_self_k hn hi K, ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
          by_cases hu : u ∈ Eset <;> simp [hu, w]
        have h3 : ∫ u, Eset.indicator (fun _ ↦ (1 : ℝ)) u ∂μ = 0 := by
          rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one]
          simp only [Measure.real, hμE, ENNReal.toReal_zero]
        linarith
      have h_eq_zero : ∀ᵐ u ∂(areaMeasure (n - i - 1) K).restrict Eset, w u = 0 :=
        (setIntegral_eq_zero_iff_of_nonneg_ae
          (ae_of_all _ fun u ↦ (hw_pos u).le)
          (hw_cont.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).integrableOn).mp hset_int
      rw [ae_restrict_iff' hE_meas, ae_iff] at h_eq_zero
      have hsub_null : Eset ⊆ {u | ¬ (u ∈ Eset → w u = 0)} := fun u hu h ↦
        (hw_pos u).ne' (h hu)
      exact measure_mono_null hsub_null h_eq_zero
    exact ⟨c, hc_pos, eq_smul_of_ae_div_eq_and_quermass_eq hn hi h0K hL_int hc_pos hae_area
      h_ratio_eq⟩
  · rintro ⟨c, hc_pos, rfl⟩
    have hm_ne : ((n - i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [quermassintegralMixed_smul (Nat.le_of_lt hi) hc_pos.le,
      mul_div_cancel_right₀ _ hwiK_pos.ne', ← Real.rpow_natCast,
      ← Real.rpow_mul hc_pos.le, mul_one_div_cancel hm_ne, Real.rpow_one]
    rw [orliczMixedQuermassintegral_eq_integral_areaMeasure]
    have hcongr : ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        φ ((c • K).innerSupportFun u.1 / K.innerSupportFun u.1) * K.innerSupportFun u.1
        ∂areaMeasure (n - i - 1) K =
        φ c * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          K.innerSupportFun u.1 ∂areaMeasure (n - i - 1) K := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only
      rw [innerSupportFun_smul hc_pos.le,
        mul_div_cancel_right₀ _ (innerSupportFun_pos_of_zero_mem_interior h0K u).ne']
    have hint_K : (n : ℝ)⁻¹ * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        K.innerSupportFun u.1 ∂areaMeasure (n - i - 1) K = quermassintegralMixed i K := by
      have hm1 : 1 ≤ n - i := by omega
      have h := mixedQuermassintegral_eq_inv_mul_integral_areaMeasure (n := n) (i := n - i)
        hm1 (Nat.sub_le n i) K K
      rw [Nat.sub_sub_self (Nat.le_of_lt hi), mixedQuermassintegral_self] at h
      exact h.symm
    rw [hcongr]
    calc quermassintegralMixed i K * φ c
        = φ c * quermassintegralMixed i K := mul_comm _ _
      _ = φ c * ((n : ℝ)⁻¹ * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            K.innerSupportFun u.1 ∂areaMeasure (n - i - 1) K) := by rw [hint_K]
      _ = (n : ℝ)⁻¹ * (φ c * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            K.innerSupportFun u.1 ∂areaMeasure (n - i - 1) K) := by ring

/-- **Orlicz--Minkowski inequality for volumes** (`main.tex:251-258`, eq. `(3.3)`,
Gardner--Hug--Weil): for $1 \le n$, $\varphi \in \Phi$, a convex body $K \subset \mathbb{R}^n$
containing the origin in its interior, and a convex body $L \subset \mathbb{R}^n$ containing the
origin,
$$V_\varphi(K, L) \ge V(K) \cdot
  \varphi\left(\left(\frac{V(L)}{V(K)}\right)^{1/n}\right).$$ -/
theorem orlicz_minkowski_inequality {n : ℕ} (hn : 1 ≤ n)
    {φ : ℝ → ℝ} (hφ : IsOrliczFunction φ)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real (K : Set (EuclideanSpace ℝ (Fin n))) *
      φ (((volume : Measure (EuclideanSpace ℝ (Fin n))).real (L : Set (EuclideanSpace ℝ (Fin n))) /
        (volume : Measure (EuclideanSpace ℝ (Fin n))).real (K : Set (EuclideanSpace ℝ (Fin n)))) ^
        ((1 : ℝ) / (n : ℝ))) ≤
      orliczMixedVolume φ K L := by
  have h := orlicz_quermassintegral_minkowski_inequality (i := 0) hn hn hφ h0K h0L
  rw [quermassintegralMixed_zero hn K, quermassintegralMixed_zero hn L, Nat.sub_zero] at h
  have horl : orliczMixedQuermassintegral φ 0 K L = orliczMixedVolume φ K L := by
    rw [orliczMixedQuermassintegral_def, orliczMixedVolume_def]
    congr 1; funext j
    simp [j.2]
  rwa [horl] at h

/-- **Equality characterization in the Orlicz--Minkowski inequality for volumes**
(`main.tex:258-259`): under the hypotheses of `orlicz_minkowski_inequality`, if $\varphi$ is
strictly convex on $[0, \infty)$ and $\mathrm{int}(L)$ is nonempty, equality holds in `(3.3)` if
and only if $L = c K$ for some $c > 0$. -/
theorem orlicz_minkowski_inequality_eq_iff {n : ℕ} (hn : 1 ≤ n)
    {φ : ℝ → ℝ} (hφ : IsOrliczFunction φ) (hφ_strict : StrictConvexOn ℝ (Set.Ici 0) φ)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (h0L : (0 : EuclideanSpace ℝ (Fin n)) ∈ L)
    (hL_int : (interior (L : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    ((volume : Measure (EuclideanSpace ℝ (Fin n))).real (K : Set (EuclideanSpace ℝ (Fin n))) *
      φ (((volume : Measure (EuclideanSpace ℝ (Fin n))).real (L : Set (EuclideanSpace ℝ (Fin n))) /
        (volume : Measure (EuclideanSpace ℝ (Fin n))).real (K : Set (EuclideanSpace ℝ (Fin n)))) ^
        ((1 : ℝ) / (n : ℝ))) =
      orliczMixedVolume φ K L) ↔
      ∃ c : ℝ, 0 < c ∧ L = c • K := by
  have h := orlicz_quermassintegral_minkowski_inequality_eq_iff (i := 0) hn hn hφ hφ_strict
    h0K h0L hL_int
  rw [quermassintegralMixed_zero hn K, quermassintegralMixed_zero hn L, Nat.sub_zero] at h
  have horl : orliczMixedQuermassintegral φ 0 K L = orliczMixedVolume φ K L := by
    rw [orliczMixedQuermassintegral_def, orliczMixedVolume_def]
    congr 1; funext j
    simp [j.2]
  rwa [horl] at h

end OrliczMinkowski

end Papers.arxiv_2304_01361

