module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Connes, Caterina Consani,
   "Riemann-Roch for the ring $\mathbb Z$", arXiv:2306.00456, https://arxiv.org/abs/2306.00456,
   DOI: https://doi.org/10.5802/crmath.543. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2306_00456.FirstCohomologyDim
public import Papers.arxiv_2306_00456.ZeroCohomologyDim
public import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Riemann-Roch Formula for $\overline{\mathrm{Spec}\,\mathbb{Z}}$ over $\mathbb{S}$ (Sections 1 & 5)

Formalizes Sections 1 and 5 (`\label{rrspzbintro}`, `\eqref{rrforq}`,
`\eqref{rrforq1}`, Figure 1 `graphrr1.pdf`) of Connes and Consani, *Riemann--Roch for the ring
$\mathbb{Z}$* (`arXiv:2306.00456`, lines 169--181 and 339--361):

- **Right-continuous ceiling function $\lceil x \rceil'$**: defines `rightContCeil x`, which equals
  $\lfloor x \rfloor + 1$ for $x \ge 0$ (agreeing with $\lceil x \rceil$ on non-integer $x > 0$) and
  $\lfloor x \rfloor$ for $x < 0$ (agreeing with $-\lceil -x \rceil$ on non-integer $x < 0$), and
  proves its right continuity on $\mathbb{R}$.
- **Main Riemann-Roch theorem**: proves that for every
  Arakelov divisor $D$ on $\overline{\mathrm{Spec}\,\mathbb{Z}}$,
  $$\dim_{\mathbb{S}} H^0_{\mathbb{S}}(D) - \dim_{\mathbb{S}} H^1_{\mathbb{S}}(D)
    = \lceil \deg_2 D \rceil' + 1.$$
- **Canonical divisor $K = -2\{2\}$ (`RRZ.tex` line 180)**: constructs the finite place $\{2\}$ of
  $\overline{\mathrm{Spec}\,\mathbb{Z}}$, defines $K = -2\{2\}$, and verifies
  $\deg_2(K) = -2$, $\dim_{\mathbb{S}} H^0_{\mathbb{S}}(K) = 0$,
  $\dim_{\mathbb{S}} H^1_{\mathbb{S}}(K) = 1$, and Euler characteristic $-1$.
-/

@[expose] public section

namespace Papers.arxiv_2306_00456

open IsDedekindDomain NumberField

/-! ### Section 1: The Right-Continuous Ceiling Function $\lceil x \rceil'$ -/

section RightContCeil

/-- The right-continuous step function $\lceil x \rceil'$ (`RRZ.tex` lines 174 & 346, Figure 1),
which agrees with $\lceil x \rceil = \lfloor x \rfloor + 1$ for non-integer $x > 0$, with
$-\lceil -x \rceil = \lfloor x \rfloor$ for non-integer $x < 0$, and is right-continuous at all
integers. -/
noncomputable def rightContCeil (x : ℝ) : ℤ :=
  if 0 ≤ x then strictCeil x else ⌊x⌋

lemma rightContCeil_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    rightContCeil x = strictCeil x :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

lemma rightContCeil_of_neg {x : ℝ} (hx : x < 0) :
    rightContCeil x = ⌊x⌋ :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)

/-- For non-integer $x > 0$, $\lceil x \rceil'$ agrees with $\lceil x \rceil$. -/
theorem rightContCeil_eq_ceil_of_pos_not_int {x : ℝ} (hx : 0 < x) (hnot : ∀ n : ℤ, x ≠ n) :
    rightContCeil x = ⌈x⌉ := by
  rw [rightContCeil_of_nonneg hx.le, strictCeil_def]
  have hfl_lt : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (fun h ↦ hnot ⌊x⌋ h.symm)
  refine (Int.ceil_eq_iff.mpr ⟨?_, ?_⟩).symm
  · push_cast; linarith
  · exact_mod_cast (Int.lt_floor_add_one x).le

/-- For non-integer $x < 0$, $\lceil x \rceil'$ agrees with $-\lceil -x \rceil$. -/
theorem rightContCeil_eq_neg_ceil_neg_of_neg_not_int {x : ℝ} (hx : x < 0) :
    rightContCeil x = -⌈-x⌉ := by
  rw [rightContCeil_of_neg hx, Int.ceil_neg, neg_neg]

/-- On each half-open interval $[-m-1, -m)$ with $m \in \mathbb{N}$, $\lceil x \rceil' = -m-1$. -/
theorem rightContCeil_eq_neg_succ_of_mem_Ico {x : ℝ} {m : ℕ}
    (hlow : (-(m : ℝ) - 1) ≤ x) (hhigh : x < -(m : ℝ)) :
    rightContCeil x = -(m : ℤ) - 1 := by
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have hx_neg : x < 0 := by linarith
  rw [rightContCeil_of_neg hx_neg]
  refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
  · push_cast; linarith
  · push_cast; linarith

/-- On each non-negative half-open interval $[n, n+1)$ with $n \in \mathbb{N}$,
$\lceil x \rceil' = n + 1$. -/
theorem rightContCeil_eq_succ_of_mem_Ico {x : ℝ} {n : ℕ}
    (hlow : (n : ℝ) ≤ x) (hhigh : x < (n : ℝ) + 1) :
    rightContCeil x = (n : ℤ) + 1 := by
  have hx_nonneg : 0 ≤ x := (Nat.cast_nonneg n).trans hlow
  rw [rightContCeil_of_nonneg hx_nonneg, strictCeil_def]
  have hfl : ⌊x⌋ = (n : ℤ) := by
    refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
    · exact_mod_cast hlow
    · exact_mod_cast hhigh
  rw [hfl]

/-- The function $x \mapsto \lceil x \rceil'$ is right-continuous at every $a \in \mathbb{R}$
(`RRZ.tex` lines 174 & 346). -/
theorem rightContCeil_continuousWithinAt_Ici (a : ℝ) :
    ContinuousWithinAt (fun x : ℝ ↦ (rightContCeil x : ℝ)) (Set.Ici a) a := by
  have hconst : ∀ x ∈ Set.Ico a ((⌊a⌋ : ℝ) + 1), rightContCeil x = rightContCeil a := by
    intro x hx
    have hfl_x : ⌊x⌋ = ⌊a⌋ := by
      refine Int.floor_eq_iff.mpr ⟨?_, hx.2⟩
      exact (Int.floor_le a).trans hx.1
    by_cases ha : 0 ≤ a
    · have hx0 : 0 ≤ x := ha.trans hx.1
      rw [rightContCeil_of_nonneg hx0, rightContCeil_of_nonneg ha,
        strictCeil_def, strictCeil_def, hfl_x]
    · push Not at ha
      have hfl_lt : ⌊a⌋ < (0 : ℤ) := Int.floor_lt.mpr (by exact_mod_cast ha)
      have hx_neg : x < 0 := by
        have h1 : ((⌊a⌋ : ℝ) + 1) ≤ 0 := by exact_mod_cast (by omega : ⌊a⌋ + 1 ≤ 0)
        exact hx.2.trans_le h1
      rw [rightContCeil_of_neg hx_neg, rightContCeil_of_neg ha, hfl_x]
  have hnhds : Set.Ico a ((⌊a⌋ : ℝ) + 1) ∈ nhdsWithin a (Set.Ici a) :=
    Ico_mem_nhdsGE (Int.lt_floor_add_one a)
  refine ContinuousWithinAt.congr_of_eventuallyEq continuousWithinAt_const ?_ rfl
  exact Filter.eventuallyEq_of_mem hnhds fun x hx ↦ by rw [hconst x hx]

/-- Uniqueness of the right-continuous step function $\lceil x \rceil'$: any right-continuous
integer-valued function agreeing with $\lceil x \rceil$ on non-integer $x > 0$ and with
$-\lceil -x \rceil$ on non-integer $x < 0$ equals `rightContCeil`. -/
theorem rightContCeil_unique (f : ℝ → ℤ)
    (hcont : ∀ a : ℝ, ContinuousWithinAt (fun x : ℝ ↦ (f x : ℝ)) (Set.Ici a) a)
    (hpos : ∀ x : ℝ, 0 < x → (∀ n : ℤ, x ≠ n) → f x = ⌈x⌉)
    (hneg : ∀ x : ℝ, x < 0 → (∀ n : ℤ, x ≠ n) → f x = -⌈-x⌉)
    (a : ℝ) : f a = rightContCeil a := by
  have hf_mem := (hcont a).preimage_mem_nhdsWithin
    (Metric.ball_mem_nhds ((f a : ℝ)) (by norm_num : (0 : ℝ) < 1 / 2))
  have hg_mem := (rightContCeil_continuousWithinAt_Ici a).preimage_mem_nhdsWithin
    (Metric.ball_mem_nhds ((rightContCeil a : ℝ)) (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨u₁, hu₁, hsub₁⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hf_mem
  obtain ⟨u₂, hu₂, hsub₂⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hg_mem
  have hδ₁ : 0 < u₁ - a := sub_pos.mpr hu₁
  have hδ₂ : 0 < u₂ - a := sub_pos.mpr hu₂
  let r : ℝ := min (min (u₁ - a) (u₂ - a)) (min (if a < 0 then (-a) / 2 else 1 / 2) (1 / 2))
  have hr_pos : 0 < r := by
    refine lt_min (lt_min hδ₁ hδ₂) (lt_min ?_ (by norm_num))
    split_ifs with ha
    · linarith
    · norm_num
  have hr_le₁ : r ≤ u₁ - a := (min_le_left _ _).trans (min_le_left _ _)
  have hr_le₂ : r ≤ u₂ - a := (min_le_left _ _).trans (min_le_right _ _)
  have hr_le_half : r ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let x₁ : ℝ := a + r / 3
  let x₂ : ℝ := a + r / 2
  have hx₁_mem₁ : x₁ ∈ Set.Ico a u₁ := ⟨by dsimp only [x₁]; linarith, by dsimp only [x₁]; linarith⟩
  have hx₁_mem₂ : x₁ ∈ Set.Ico a u₂ := ⟨by dsimp only [x₁]; linarith, by dsimp only [x₁]; linarith⟩
  have hx₂_mem₁ : x₂ ∈ Set.Ico a u₁ := ⟨by dsimp only [x₂]; linarith, by dsimp only [x₂]; linarith⟩
  have hx₂_mem₂ : x₂ ∈ Set.Ico a u₂ := ⟨by dsimp only [x₂]; linarith, by dsimp only [x₂]; linarith⟩
  have hagree : ∀ x ∈ Set.Ico a u₁, x ∈ Set.Ico a u₂ →
      (∀ n : ℤ, x ≠ n) → (a < 0 → x < 0) → f a = rightContCeil a := by
    intro x hx₁ hx₂ hnot hneg_lt
    have hfx_ball : dist (f x : ℝ) (f a : ℝ) < 1 / 2 := Metric.mem_ball.mp (hsub₁ hx₁)
    have hgx_ball : dist (rightContCeil x : ℝ) (rightContCeil a : ℝ) < 1 / 2 :=
      Metric.mem_ball.mp (hsub₂ hx₂)
    have hfx_eq : f x = f a := by
      rw [Real.dist_eq, abs_lt] at hfx_ball
      rcases lt_trichotomy (f x) (f a) with h | h | h
      · have : (f x : ℝ) + 1 ≤ f a := by exact_mod_cast Int.add_one_le_iff.mpr h
        linarith
      · exact h
      · have : (f a : ℝ) + 1 ≤ f x := by exact_mod_cast Int.add_one_le_iff.mpr h
        linarith
    have hgx_eq : rightContCeil x = rightContCeil a := by
      rw [Real.dist_eq, abs_lt] at hgx_ball
      rcases lt_trichotomy (rightContCeil x) (rightContCeil a) with h | h | h
      · have : (rightContCeil x : ℝ) + 1 ≤ rightContCeil a := by
          exact_mod_cast Int.add_one_le_iff.mpr h
        linarith
      · exact h
      · have : (rightContCeil a : ℝ) + 1 ≤ rightContCeil x := by
          exact_mod_cast Int.add_one_le_iff.mpr h
        linarith
    have hfg : f x = rightContCeil x := by
      by_cases ha : a < 0
      · have hx_neg : x < 0 := hneg_lt ha
        rw [hneg x hx_neg hnot, rightContCeil_eq_neg_ceil_neg_of_neg_not_int hx_neg]
      · have ha0 : 0 ≤ a := le_of_not_gt ha
        have hx_pos : 0 < x := by
          by_contra hx0
          have hx_zero : x = 0 := le_antisymm (not_lt.mp hx0) (ha0.trans hx₁.1)
          exact hnot 0 (by simp [hx_zero])
        rw [hpos x hx_pos hnot, rightContCeil_eq_ceil_of_pos_not_int hx_pos hnot]
    rw [← hfx_eq, ← hgx_eq, hfg]
  have hx₁_neg : a < 0 → x₁ < 0 := by
    intro ha
    have hr_neg : r ≤ (-a) / 2 := by
      have h : r ≤ min (if a < 0 then (-a) / 2 else 1 / 2) (1 / 2) := min_le_right _ _
      have h' : r ≤ if a < 0 then (-a) / 2 else 1 / 2 := h.trans (min_le_left _ _)
      simpa [ha] using h'
    dsimp only [x₁]; linarith
  have hx₂_neg : a < 0 → x₂ < 0 := by
    intro ha
    have hr_neg : r ≤ (-a) / 2 := by
      have h : r ≤ min (if a < 0 then (-a) / 2 else 1 / 2) (1 / 2) := min_le_right _ _
      have h' : r ≤ if a < 0 then (-a) / 2 else 1 / 2 := h.trans (min_le_left _ _)
      simpa [ha] using h'
    dsimp only [x₂]; linarith
  by_cases hnot₁ : ∀ n : ℤ, x₁ ≠ n
  · exact hagree x₁ hx₁_mem₁ hx₁_mem₂ hnot₁ hx₁_neg
  · push Not at hnot₁
    obtain ⟨n₁, hn₁⟩ := hnot₁
    have hnot₂ : ∀ n : ℤ, x₂ ≠ n := by
      intro n₂ hn₂
      have hdiff : x₂ - x₁ = r / 6 := by dsimp only [x₁, x₂]; ring
      have hdiff_pos : 0 < x₂ - x₁ := by linarith
      have hdiff_lt : x₂ - x₁ < 1 := by linarith
      have hsub_eq : (n₂ : ℝ) - (n₁ : ℝ) = x₂ - x₁ := by rw [hn₁, hn₂]
      have hn_lt : n₁ < n₂ := by
        exact_mod_cast (by linarith : (n₁ : ℝ) < (n₂ : ℝ))
      have hn_le : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) := by
        exact_mod_cast (by omega : n₁ + 1 ≤ n₂)
      linarith
    exact hagree x₂ hx₂_mem₁ hx₂_mem₂ hnot₂ hx₂_neg

end RightContCeil

/-! ### Section 2: The Main Riemann-Roch Theorem -/

section MainTheorem

/-- **Riemann-Roch formula for $\overline{\mathrm{Spec}\,\mathbb{Z}}$ over $\mathbb{S}$**
(Connes--Consani `arXiv:2306.00456`, Theorem 1.1 `\label{rrspzbintro}` / `\eqref{rrforq}` and
Theorem 5.1 `\label{rrspzb}` / `\eqref{rrforq1}`): for every Arakelov divisor $D$ on
$\overline{\mathrm{Spec}\,\mathbb{Z}}$,
$$\dim_{\mathbb{S}} H^0_{\mathbb{S}}(D) - \dim_{\mathbb{S}} H^1_{\mathbb{S}}(D)
  = \lceil \deg_2 D \rceil' + 1.$$ -/
theorem riemannRoch (D : NumberField.ArakelovDivisor ℚ) :
    ((sDim (H0SSpace D)).toNat : ℤ) - ((sDim (H1SSpace D)).toNat : ℤ) =
      rightContCeil (deg₂ D) + 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hD : 0 ≤ D.degree
  · have hdeg2 : 0 ≤ deg₂ D := div_nonneg hD hlog2.le
    have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp D.degree :=
      (by norm_num : (1 / 2 : ℝ) ≤ 1).trans (Real.one_le_exp hD)
    have hh1 : sDim (H1SSpace D) = 0 := by
      rw [sDim_H1SSpace_eq_unitCircle]
      exact sDim_unitCircleSModule_of_half_le (Real.exp_pos D.degree).le hexp_ge
    rw [hh1, ENat.toNat_zero, Nat.cast_zero, sub_zero,
      sDim_H0SSpace_toNat_of_nonneg D hD, rightContCeil_of_nonneg hdeg2]
  · push Not at hD
    have hdeg2 : deg₂ D < 0 := div_neg_of_neg_of_pos hD hlog2
    have hh0 : sDim (H0SSpace D) = 0 := sDim_H0SSpace_of_neg D hD
    have hfl_lt : ⌊deg₂ D⌋ < (0 : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hdeg2)
    let m : ℕ := (-⌊deg₂ D⌋ - 1).toNat
    have hm_cast : (m : ℤ) = -⌊deg₂ D⌋ - 1 := Int.toNat_of_nonneg (by omega)
    have hm_low : (-(m : ℝ) - 1) ≤ deg₂ D := by
      have heq : (-(m : ℝ) - 1) = (⌊deg₂ D⌋ : ℝ) := by
        exact_mod_cast (by omega : -(m : ℤ) - 1 = ⌊deg₂ D⌋)
      rw [heq]
      exact Int.floor_le (deg₂ D)
    have hm_high : deg₂ D < -(m : ℝ) := by
      have heq : (-(m : ℝ)) = (⌊deg₂ D⌋ : ℝ) + 1 := by
        exact_mod_cast (by omega : -(m : ℤ) = ⌊deg₂ D⌋ + 1)
      rw [heq]
      exact Int.lt_floor_add_one (deg₂ D)
    have hh1 : sDim (H1SSpace D) = m := by
      rw [sDim_H1SSpace_eq_unitCircle]
      rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
      · have hneg_log2 : -Real.log 2 ≤ D.degree := by
          have hm_low0 : (-1 : ℝ) ≤ deg₂ D := by
            have h0 : (-(0 : ℕ) - 1 : ℝ) ≤ deg₂ D := hm0 ▸ hm_low
            simp only [Nat.cast_zero, neg_zero, zero_sub] at h0
            exact h0
          have h1 : (-1 : ℝ) ≤ D.degree / Real.log 2 := by
            rw [← deg₂_def]; exact hm_low0
          have h2 := (le_div_iff₀ hlog2).mp h1
          linarith
        have hexp_half : (1 / 2 : ℝ) ≤ Real.exp D.degree := by
          calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
                rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
            _ ≤ Real.exp D.degree := Real.exp_le_exp.mpr hneg_log2
        rw [sDim_unitCircleSModule_of_half_le (Real.exp_pos D.degree).le hexp_half, hm0,
          Nat.cast_zero]
      · have hexp_eq : Real.exp D.degree = (2 : ℝ) ^ (deg₂ D) := by
          rw [deg₂_def, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
            mul_div_cancel₀ _ hlog2.ne']
        have hlow : (2 : ℝ) ^ (-(m : ℤ) - 1) ≤ Real.exp D.degree := by
          rw [hexp_eq, ← Real.rpow_intCast (2 : ℝ)]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
          push_cast; linarith
        have hhigh : Real.exp D.degree < (2 : ℝ) ^ (-(m : ℤ)) := by
          rw [hexp_eq, ← Real.rpow_intCast (2 : ℝ)]
          refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) ?_
          push_cast; linarith
        exact sDim_unitCircleSModule_of_dyadic_bounds (Real.exp_pos D.degree).le hm_pos hlow hhigh
    have hceil : rightContCeil (deg₂ D) = -(m : ℤ) - 1 :=
      rightContCeil_eq_neg_succ_of_mem_Ico hm_low hm_high
    rw [hh0, hh1, ENat.toNat_zero, Nat.cast_zero, ENat.toNat_natCast, hceil]
    omega

/-- `WithTop ℤ` formulation of the Riemann-Roch theorem without `.toNat` truncation. -/
theorem riemannRoch_withTop (D : NumberField.ArakelovDivisor ℚ) :
    WithTop.map Int.ofNat (sDim (H0SSpace D)) =
      WithTop.map Int.ofNat (sDim (H1SSpace D)) +
        ((rightContCeil (deg₂ D) + 1 : ℤ) : WithTop ℤ) := by
  have h0 : sDim (H0SSpace D) = ↑(sDim (H0SSpace D)).toNat :=
    (ENat.natCast_toNat (sDim_H0SSpace_ne_top D)).symm
  have h1 : sDim (H1SSpace D) = ↑(sDim (H1SSpace D)).toNat :=
    (ENat.natCast_toNat (sDim_H1SSpace_ne_top D)).symm
  have hm0 : WithTop.map Int.ofNat (sDim (H0SSpace D)) =
      (((sDim (H0SSpace D)).toNat : ℤ) : WithTop ℤ) := by
    rw [h0]
    exact WithTop.map_coe Int.ofNat _
  have hm1 : WithTop.map Int.ofNat (sDim (H1SSpace D)) =
      (((sDim (H1SSpace D)).toNat : ℤ) : WithTop ℤ) := by
    rw [h1]
    exact WithTop.map_coe Int.ofNat _
  have hrr := riemannRoch D
  rw [hm0, hm1, ← WithTop.coe_add, WithTop.coe_eq_coe]
  omega

/-- Subtracted form of the Riemann-Roch formula matching Figure 1 (`graphrr1.pdf`, `RRZ.tex` line
360): $\dim_{\mathbb{S}} H^0_{\mathbb{S}}(D) - \dim_{\mathbb{S}} H^1_{\mathbb{S}}(D) - 1
= \lceil \deg_2 D \rceil'$. -/
theorem riemannRoch_sub_one (D : NumberField.ArakelovDivisor ℚ) :
    ((sDim (H0SSpace D)).toNat : ℤ) - ((sDim (H1SSpace D)).toNat : ℤ) - 1 =
      rightContCeil (deg₂ D) := by
  have hrr := riemannRoch D
  omega

/-- Non-negative degree refinement of Theorem 5.1: for $\deg D \ge 0$,
$\dim_{\mathbb{S}} H^1_{\mathbb{S}}(D) = 0$ and
$\dim_{\mathbb{S}} H^0_{\mathbb{S}}(D) = \lceil \deg_2 D \rceil' + 1$. -/
theorem riemannRoch_of_deg_nonneg (D : NumberField.ArakelovDivisor ℚ) (hD : 0 ≤ D.degree) :
    sDim (H1SSpace D) = 0 ∧
      ((sDim (H0SSpace D)).toNat : ℤ) = rightContCeil (deg₂ D) + 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdeg2 : 0 ≤ deg₂ D := div_nonneg hD hlog2.le
  have hh1 : sDim (H1SSpace D) = 0 := by
    rw [sDim_H1SSpace_eq_unitCircle]
    exact sDim_unitCircleSModule_of_half_le (Real.exp_pos D.degree).le
      ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans (Real.one_le_exp hD))
  refine ⟨hh1, ?_⟩
  rw [sDim_H0SSpace_toNat_of_nonneg D hD, rightContCeil_of_nonneg hdeg2]

/-- Negative degree refinement of Theorem 5.1: for $\deg D < 0$,
$\dim_{\mathbb{S}} H^0_{\mathbb{S}}(D) = 0$ and
$\dim_{\mathbb{S}} H^1_{\mathbb{S}}(D) = -(\lceil \deg_2 D \rceil' + 1)$. -/
theorem riemannRoch_of_deg_neg (D : NumberField.ArakelovDivisor ℚ) (hD : D.degree < 0) :
    sDim (H0SSpace D) = 0 ∧
      ((sDim (H1SSpace D)).toNat : ℤ) = -(rightContCeil (deg₂ D) + 1) := by
  have hh0 : sDim (H0SSpace D) = 0 := sDim_H0SSpace_of_neg D hD
  have hrr := riemannRoch D
  rw [hh0, ENat.toNat_zero, Nat.cast_zero, zero_sub] at hrr
  exact ⟨hh0, neg_eq_iff_eq_neg.mp hrr⟩

end MainTheorem

/-! ### Section 3: The Canonical Divisor $K = -2\{2\}$ and Non-Vacuity Witnesses -/

section CanonicalDivisor

/-- The finite place $\{2\} \in \mathrm{Spec}\,\mathbb{Z}$ corresponding to the prime $2$. -/
noncomputable def primeTwoPlace : HeightOneSpectrum (𝓞 ℚ) :=
  Classical.choose (Rat.HeightOneSpectrum.exists_absNorm_eq Nat.prime_two)

lemma absNorm_primeTwoPlace : Ideal.absNorm primeTwoPlace.asIdeal = 2 :=
  Classical.choose_spec (Rat.HeightOneSpectrum.exists_absNorm_eq Nat.prime_two)

/-- The ideal corresponding to `primeTwoPlace` is the principal ideal
$(2) \subset \mathcal{O}_{\mathbb{Q}}$. -/
theorem primeTwoPlace_asIdeal :
    primeTwoPlace.asIdeal = Ideal.span {(2 : 𝓞 ℚ)} := by
  rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self primeTwoPlace.asIdeal,
    absNorm_primeTwoPlace]
  norm_num

/-- Any height-one prime of $\mathcal{O}_{\mathbb{Q}}$ of absolute norm $2$ equals
`primeTwoPlace`. -/
theorem eq_primeTwoPlace_of_absNorm_eq_two {p : HeightOneSpectrum (𝓞 ℚ)}
    (hp : Ideal.absNorm p.asIdeal = 2) : p = primeTwoPlace := by
  refine IsDedekindDomain.HeightOneSpectrum.ext ?_
  rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self p.asIdeal, hp,
    primeTwoPlace_asIdeal]
  norm_num

/-- The canonical Arakelov divisor $K = -2\{2\}$ on $\overline{\mathrm{Spec}\,\mathbb{Z}}$
(`RRZ.tex` line 180). -/
noncomputable def canonicalDivisorZZ : NumberField.ArakelovDivisor ℚ :=
  ArakelovDivisor.ofFinite (Finsupp.single primeTwoPlace (-2))

/-- The Arakelov degree of $K = -2\{2\}$ is $-2 \log 2$. -/
theorem degree_canonicalDivisorZZ : canonicalDivisorZZ.degree = -2 * Real.log 2 := by
  rw [canonicalDivisorZZ, ArakelovDivisor.degree_ofFinite,
    Finsupp.sum_single_index (by simp), absNorm_primeTwoPlace]
  push_cast
  ring

/-- The base-$2$ degree of the canonical divisor $K = -2\{2\}$ is $\deg_2(K) = -2$
(`RRZ.tex` line 180). -/
theorem deg₂_canonicalDivisorZZ : deg₂ canonicalDivisorZZ = -2 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [deg₂_def, degree_canonicalDivisorZZ, mul_div_cancel_right₀ _ hlog2]

/-- Explicit cohomology and Riemann-Roch evaluation at the canonical divisor $K = -2\{2\}$:
$\dim_{\mathbb{S}} H^0_{\mathbb{S}}(K) = 0$, $\dim_{\mathbb{S}} H^1_{\mathbb{S}}(K) = 1$, and
$\dim_{\mathbb{S}} H^0_{\mathbb{S}}(K) - \dim_{\mathbb{S}} H^1_{\mathbb{S}}(K) = -1$. -/
theorem riemannRoch_canonicalDivisorZZ :
    sDim (H0SSpace canonicalDivisorZZ) = 0 ∧
      sDim (H1SSpace canonicalDivisorZZ) = 1 ∧
      ((sDim (H0SSpace canonicalDivisorZZ)).toNat : ℤ) -
        ((sDim (H1SSpace canonicalDivisorZZ)).toNat : ℤ) = -1 := by
  have hdeg_neg : canonicalDivisorZZ.degree < 0 := by
    rw [degree_canonicalDivisorZZ]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hh0 : sDim (H0SSpace canonicalDivisorZZ) = 0 := sDim_H0SSpace_of_neg _ hdeg_neg
  have hexp_eq : Real.exp canonicalDivisorZZ.degree = (1 / 4 : ℝ) := by
    rw [degree_canonicalDivisorZZ,
      show (-2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (-2 : ℤ)) by
        rw [Real.log_zpow]; push_cast; ring,
      Real.exp_log (by positivity)]
    norm_num
  have hh1 : sDim (H1SSpace canonicalDivisorZZ) = 1 := by
    rw [sDim_H1SSpace_eq_unitCircle]
    have hlow : (2 : ℝ) ^ (-(1 : ℤ) - 1) ≤ Real.exp canonicalDivisorZZ.degree := by
      rw [hexp_eq]; norm_num
    have hhigh : Real.exp canonicalDivisorZZ.degree < (2 : ℝ) ^ (-(1 : ℤ)) := by
      rw [hexp_eq]; norm_num
    exact sDim_unitCircleSModule_of_dyadic_bounds (Real.exp_pos _).le le_rfl hlow hhigh
  have hrr := riemannRoch canonicalDivisorZZ
  rw [deg₂_canonicalDivisorZZ] at hrr
  have hceil : rightContCeil (-2) = -2 := by
    rw [rightContCeil_of_neg (by norm_num)]
    exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [hceil] at hrr
  exact ⟨hh0, hh1, by linarith⟩

/-- Non-vacuity witness at positive integral degree: for $D = \{2\}$, $\deg_2 D = 1$,
$\dim_{\mathbb{S}} H^0_{\mathbb{S}}(\{2\}) = 3$, and
$\dim_{\mathbb{S}} H^1_{\mathbb{S}}(\{2\}) = 0$. -/
theorem riemannRoch_primeTwoDivisor :
    let D : NumberField.ArakelovDivisor ℚ :=
      ArakelovDivisor.ofFinite (Finsupp.single primeTwoPlace 1)
    deg₂ D = 1 ∧ sDim (H0SSpace D) = 3 ∧ sDim (H1SSpace D) = 0 := by
  dsimp only
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdeg :
      (ArakelovDivisor.ofFinite (Finsupp.single primeTwoPlace (1 : ℤ))).degree =
        Real.log 2 := by
    rw [ArakelovDivisor.degree_ofFinite, Finsupp.sum_single_index (by simp), absNorm_primeTwoPlace]
    push_cast; ring
  have hdeg2 : deg₂ (ArakelovDivisor.ofFinite (Finsupp.single primeTwoPlace (1 : ℤ))) = 1 := by
    rw [deg₂_def, hdeg, div_self hlog2.ne']
  obtain ⟨hh1, hh0_nat⟩ := riemannRoch_of_deg_nonneg _ (hdeg ▸ hlog2.le)
  rw [hdeg2] at hh0_nat
  have hceil : rightContCeil 1 = 2 := by
    rw [rightContCeil_of_nonneg zero_le_one, strictCeil_def]
    have hfl : (⌊(1 : ℝ)⌋ : ℤ) = 1 := Int.floor_one
    omega
  rw [hceil] at hh0_nat
  have hh0_ne_top :
      sDim (H0SSpace (ArakelovDivisor.ofFinite (Finsupp.single primeTwoPlace 1))) ≠ ⊤ := by
    rw [sDim_H0SSpace_of_nonneg _ (hdeg ▸ hlog2.le)]
    exact ENat.natCast_ne_top _
  have hh0 :
      sDim (H0SSpace (ArakelovDivisor.ofFinite (Finsupp.single primeTwoPlace 1))) = 3 := by
    rw [← ENat.natCast_toNat hh0_ne_top]
    exact_mod_cast hh0_nat
  exact ⟨hdeg2, hh0, hh1⟩

end CanonicalDivisor

end Papers.arxiv_2306_00456
