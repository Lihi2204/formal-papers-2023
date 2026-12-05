module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Kuznetsova, "Uniform stability of
   recovering the Sturm-Liouville operators with frozen argument", arXiv:2304.02090,
   https://arxiv.org/abs/2304.02090v1, DOI: https://doi.org/10.1007/s00025-023-01945-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2304_02090.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Trigonometric Modes: Orthogonality, Reflection Isometry, and Sine Parseval

Orthogonality, $L_2(0, \pi; \mathbb{C})$ reflection isometry $u = \pi - t$, and Dirichlet sine
Parseval identity in Lean with standard Lean axioms for Maria Kuznetsova, *Uniform stability of
recovering the Sturm-Liouville operators with frozen argument* (`arXiv:2304.02090v1`,
`main.tex`).

## Main declarations

* **Orthogonality and $L_2(0, \pi)$ norms**:
  `Papers.arxiv_2304_02090.integral_trigMode_mul_trigMode_eq_zero`,
  `Papers.arxiv_2304_02090.integral_trigMode_sq`.
* **Isometric reflection on $L_2(0, \pi; \mathbb{C})$**:
  `Papers.arxiv_2304_02090.measurePreserving_reflectPi`,
  `Papers.arxiv_2304_02090.reflectPiPotential`,
  `Papers.arxiv_2304_02090.coeFn_reflectPiPotential_ae`,
  `Papers.arxiv_2304_02090.potentialCoeff_one_zero_eq_reflectPiPotential`.
* **Interval extension helpers and Dirichlet sine Parseval**:
  `Papers.arxiv_2304_02090.hasSum_sine_parseval`,
  `Papers.arxiv_2304_02090.hasSum_potentialCoeff_sq_zero_zero`.

## Source correspondence

* `main.tex` (`arXiv:2304.02090v1`):
  - Section 3, orthogonal basis normalization (`lines 202–203`):
    `integral_trigMode_mul_trigMode_eq_zero`, `integral_trigMode_sq`,
    `hasSum_potentialCoeff_sq_zero_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_02090

open Filter MeasureTheory Set
open scoped ENNReal Interval Topology lp

/-! ### 1. Orthogonality and $L_2(0, \pi)$ norms of $\{\varphi_\alpha(z_n t)\}$ -/

private lemma integral_cos_int_mul_pi {k : ℤ} (hk : k ≠ 0) :
    (∫ t in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * t)) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have h := intervalIntegral.integral_comp_mul_left (fun t : ℝ ↦ Real.cos t) hk'
    (a := 0) (b := Real.pi)
  rw [mul_zero, integral_cos, Real.sin_zero, sub_zero, Real.sin_int_mul_pi, smul_zero] at h
  exact h

private lemma asympNode_sub_eq_int (α β : Fin 2) (m n : ℕ+) :
    asympNode α β m - asympNode α β n = (((m : ℕ) : ℤ) - ((n : ℕ) : ℤ) : ℤ) := by
  rw [asympNode_def, asympNode_def]; push_cast; ring

private lemma asympNode_add_eq_int (α β : Fin 2) (m n : ℕ+) :
    asympNode α β m + asympNode α β n =
      ((((m : ℕ) : ℤ) + ((n : ℕ) : ℤ) - ((α : ℕ) : ℤ) - ((β : ℕ) : ℤ) : ℤ) : ℝ) := by
  rw [asympNode_def, asympNode_def]; push_cast; ring

/-- Distinct modes $\varphi_\alpha(z_m t)$ and $\varphi_\alpha(z_n t)$ ($m \ne n$) are orthogonal
on $(0, \pi)$ for every pair of boundary orders $\alpha, \beta \in \{0, 1\}$. -/
theorem integral_trigMode_mul_trigMode_eq_zero (α β : Fin 2) {m n : ℕ+} (hmn : m ≠ n) :
    (∫ t in (0 : ℝ)..Real.pi,
      trigMode α ((asympNode α β m * t : ℝ) : ℂ) *
        trigMode α ((asympNode α β n * t : ℝ) : ℂ)) = 0 := by
  have hmn_nat : (m : ℕ) ≠ (n : ℕ) := fun h ↦ hmn (PNat.eq h)
  have hm_pos : 1 ≤ (m : ℕ) := m.pos
  have hn_pos : 1 ≤ (n : ℕ) := n.pos
  have hα_lt : (α : ℕ) < 2 := α.isLt
  have hβ_lt : (β : ℕ) < 2 := β.isLt
  let k₁ : ℤ := ((m : ℕ) : ℤ) - ((n : ℕ) : ℤ)
  let k₂ : ℤ := ((m : ℕ) : ℤ) + ((n : ℕ) : ℤ) - ((α : ℕ) : ℤ) - ((β : ℕ) : ℤ)
  have hk₁ : k₁ ≠ 0 := by omega
  have hk₂ : k₂ ≠ 0 := by omega
  have hsub : asympNode α β m - asympNode α β n = (k₁ : ℝ) := asympNode_sub_eq_int α β m n
  have hadd : asympNode α β m + asympNode α β n = (k₂ : ℝ) := asympNode_add_eq_int α β m n
  have hi₁ : IntervalIntegrable (fun t : ℝ ↦ Real.cos ((k₁ : ℝ) * t)) volume 0 Real.pi :=
    (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun t : ℝ ↦ Real.cos ((k₂ : ℝ) * t)) volume 0 Real.pi :=
    (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable _ _
  rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl
  · have hreal : (∫ t in (0 : ℝ)..Real.pi,
        Real.sin (asympNode 0 β m * t) * Real.sin (asympNode 0 β n * t)) = 0 := by
      have htrig : ∀ t : ℝ, Real.sin (asympNode 0 β m * t) * Real.sin (asympNode 0 β n * t) =
          (Real.cos ((k₁ : ℝ) * t) - Real.cos ((k₂ : ℝ) * t)) / 2 := fun t ↦ by
        have hc₁ := Real.cos_sub (asympNode 0 β m * t) (asympNode 0 β n * t)
        have hc₂ := Real.cos_add (asympNode 0 β m * t) (asympNode 0 β n * t)
        rw [← sub_mul, hsub] at hc₁; rw [← add_mul, hadd] at hc₂; linarith
      simp_rw [htrig, intervalIntegral.integral_div]
      rw [intervalIntegral.integral_sub hi₁ hi₂, integral_cos_int_mul_pi hk₁,
        integral_cos_int_mul_pi hk₂, sub_self, zero_div]
    have hcast : (fun t : ℝ ↦ trigMode 0 ((asympNode 0 β m * t : ℝ) : ℂ) *
        trigMode 0 ((asympNode 0 β n * t : ℝ) : ℂ)) = fun t : ℝ ↦
        ((Real.sin (asympNode 0 β m * t) * Real.sin (asympNode 0 β n * t) : ℝ) : ℂ) := by
      ext t; rw [trigMode_zero, trigMode_zero, ← Complex.ofReal_sin, ← Complex.ofReal_sin,
        Complex.ofReal_mul]
    rw [hcast, intervalIntegral.integral_ofReal, hreal, Complex.ofReal_zero]
  · have hreal : (∫ t in (0 : ℝ)..Real.pi,
        Real.cos (asympNode 1 β m * t) * Real.cos (asympNode 1 β n * t)) = 0 := by
      have htrig : ∀ t : ℝ, Real.cos (asympNode 1 β m * t) * Real.cos (asympNode 1 β n * t) =
          (Real.cos ((k₁ : ℝ) * t) + Real.cos ((k₂ : ℝ) * t)) / 2 := fun t ↦ by
        have hc₁ := Real.cos_sub (asympNode 1 β m * t) (asympNode 1 β n * t)
        have hc₂ := Real.cos_add (asympNode 1 β m * t) (asympNode 1 β n * t)
        rw [← sub_mul, hsub] at hc₁; rw [← add_mul, hadd] at hc₂; linarith
      simp_rw [htrig, intervalIntegral.integral_div]
      rw [intervalIntegral.integral_add hi₁ hi₂, integral_cos_int_mul_pi hk₁,
        integral_cos_int_mul_pi hk₂, add_zero, zero_div]
    have hcast : (fun t : ℝ ↦ trigMode 1 ((asympNode 1 β m * t : ℝ) : ℂ) *
        trigMode 1 ((asympNode 1 β n * t : ℝ) : ℂ)) = fun t : ℝ ↦
        ((Real.cos (asympNode 1 β m * t) * Real.cos (asympNode 1 β n * t) : ℝ) : ℂ) := by
      ext t; rw [trigMode_one, trigMode_one, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
        Complex.ofReal_mul]
    rw [hcast, intervalIntegral.integral_ofReal, hreal, Complex.ofReal_zero]

/-- Squared-mode integral $\int_0^\pi \varphi_\alpha(z_n t)^2\,dt$, equal to $\pi$ when
$\alpha = \beta = 1$ and $n = 1$, and $\pi / 2$ in all other cases. -/
theorem integral_trigMode_sq (α β : Fin 2) (n : ℕ+) :
    (∫ t in (0 : ℝ)..Real.pi, (trigMode α ((asympNode α β n * t : ℝ) : ℂ)) ^ 2) =
      if α = 1 ∧ β = 1 ∧ n = 1 then (Real.pi : ℂ) else (Real.pi / 2 : ℂ) := by
  by_cases h111 : α = 1 ∧ β = 1 ∧ n = 1
  · rcases h111 with ⟨rfl, rfl, rfl⟩; simp
  · simp only [h111, ↓reduceIte]
    have hn_pos : 1 ≤ (n : ℕ) := n.pos
    have hα_lt : (α : ℕ) < 2 := α.isLt
    have hβ_lt : (β : ℕ) < 2 := β.isLt
    have hnot_vals : ¬ ((α : ℕ) = 1 ∧ (β : ℕ) = 1 ∧ (n : ℕ) = 1) := by
      rintro ⟨hα1, hβ1, hn1⟩; exact h111 ⟨Fin.ext hα1, Fin.ext hβ1, PNat.eq hn1⟩
    let k : ℤ := ((n : ℕ) : ℤ) + ((n : ℕ) : ℤ) - ((α : ℕ) : ℤ) - ((β : ℕ) : ℤ)
    have hk : k ≠ 0 := by omega
    have h2z : 2 * asympNode α β n = (k : ℝ) := by
      have h := asympNode_add_eq_int α β n n; linarith
    have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 Real.pi :=
      continuous_const.intervalIntegrable _ _
    have hik : IntervalIntegrable (fun t : ℝ ↦ Real.cos ((k : ℝ) * t)) volume 0 Real.pi :=
      (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable _ _
    rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl
    · have hreal : (∫ t in (0 : ℝ)..Real.pi, Real.sin (asympNode 0 β n * t) ^ 2) =
          Real.pi / 2 := by
        have htrig : ∀ t : ℝ, Real.sin (asympNode 0 β n * t) ^ 2 =
            (1 - Real.cos ((k : ℝ) * t)) / 2 := fun t ↦ by
          have hc := Real.cos_two_mul (asympNode 0 β n * t)
          have hsq := Real.sin_sq_add_cos_sq (asympNode 0 β n * t)
          rw [← mul_assoc, h2z] at hc; linarith
        simp_rw [htrig, intervalIntegral.integral_div]
        rw [intervalIntegral.integral_sub hi1 hik, intervalIntegral.integral_const, smul_eq_mul,
          sub_zero, mul_one, integral_cos_int_mul_pi hk, sub_zero]
      have hcast : (fun t : ℝ ↦ trigMode 0 ((asympNode 0 β n * t : ℝ) : ℂ) ^ 2) =
          fun t : ℝ ↦ ((Real.sin (asympNode 0 β n * t) ^ 2 : ℝ) : ℂ) := by
        ext t; rw [trigMode_zero, ← Complex.ofReal_sin, Complex.ofReal_pow]
      rw [hcast, intervalIntegral.integral_ofReal, hreal, Complex.ofReal_div, Complex.ofReal_ofNat]
    · have hreal : (∫ t in (0 : ℝ)..Real.pi, Real.cos (asympNode 1 β n * t) ^ 2) =
          Real.pi / 2 := by
        have htrig : ∀ t : ℝ, Real.cos (asympNode 1 β n * t) ^ 2 =
            (1 + Real.cos ((k : ℝ) * t)) / 2 := fun t ↦ by
          have hc := Real.cos_two_mul (asympNode 1 β n * t)
          rw [← mul_assoc, h2z] at hc; linarith
        simp_rw [htrig, intervalIntegral.integral_div]
        rw [intervalIntegral.integral_add hi1 hik, intervalIntegral.integral_const, smul_eq_mul,
          sub_zero, mul_one, integral_cos_int_mul_pi hk, add_zero]
      have hcast : (fun t : ℝ ↦ trigMode 1 ((asympNode 1 β n * t : ℝ) : ℂ) ^ 2) =
          fun t : ℝ ↦ ((Real.cos (asympNode 1 β n * t) ^ 2 : ℝ) : ℂ) := by
        ext t; rw [trigMode_one, ← Complex.ofReal_cos, Complex.ofReal_pow]
      rw [hcast, intervalIntegral.integral_ofReal, hreal, Complex.ofReal_div, Complex.ofReal_ofNat]

/-! ### 2. Isometric reflection $u = \pi - t$ on $L_2(0, \pi; \mathbb{C})$ -/

/-- Reflection $t \mapsto \pi - t$ preserves Lebesgue measure restricted to $(0, \pi)$. -/
theorem measurePreserving_reflectPi :
    MeasurePreserving (fun t : ℝ ↦ Real.pi - t)
      (volume.restrict (Ioo (0 : ℝ) Real.pi))
      (volume.restrict (Ioo (0 : ℝ) Real.pi)) := by
  have h := ((volume : Measure ℝ).measurePreserving_sub_left Real.pi).restrict_preimage
    (measurableSet_Ioo (a := (0 : ℝ)) (b := Real.pi))
  rwa [Set.preimage_const_sub_Ioo, sub_self, sub_zero] at h

private lemma reflectPi_compMeasurePreserving_involutive (q : PotentialL2) :
    Lp.compMeasurePreserving (fun t : ℝ ↦ Real.pi - t) measurePreserving_reflectPi
      (Lp.compMeasurePreserving (fun t : ℝ ↦ Real.pi - t) measurePreserving_reflectPi q) = q := by
  rw [← Lp.compMeasurePreserving_comp_apply]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving q
    (measurePreserving_reflectPi.comp measurePreserving_reflectPi)] with t ht
  rw [ht]; simp

/-- Isometric linear involution $q(t) \mapsto q(\pi - t)$ on `PotentialL2`. -/
noncomputable def reflectPiPotential : PotentialL2 ≃ₗᵢ[ℂ] PotentialL2 :=
  LinearIsometryEquiv.ofLinearIsometry
    (Lp.compMeasurePreservingₗᵢ ℂ (fun t : ℝ ↦ Real.pi - t) measurePreserving_reflectPi)
    (Lp.compMeasurePreservingₗ ℂ (fun t : ℝ ↦ Real.pi - t) measurePreserving_reflectPi)
    (LinearMap.ext reflectPi_compMeasurePreserving_involutive)
    (LinearMap.ext reflectPi_compMeasurePreserving_involutive)

theorem reflectPiPotential_def (q : PotentialL2) :
    reflectPiPotential q =
      Lp.compMeasurePreserving (fun t : ℝ ↦ Real.pi - t) measurePreserving_reflectPi q := by
  rfl

@[simp, grind =]
theorem reflectPiPotential_symm : reflectPiPotential.symm = reflectPiPotential := by
  ext q; rfl

@[simp, grind =]
theorem reflectPiPotential_apply_reflectPiPotential (q : PotentialL2) :
    reflectPiPotential (reflectPiPotential q) = q :=
  reflectPi_compMeasurePreserving_involutive q

/-- Almost-everywhere representative of `reflectPiPotential q` on `(0, π)`. -/
theorem coeFn_reflectPiPotential_ae (q : PotentialL2) :
    (reflectPiPotential q : ℝ → ℂ) =ᵐ[volume.restrict (Ioo (0 : ℝ) Real.pi)]
      fun t ↦ (q : ℝ → ℂ) (Real.pi - t) :=
  Lp.coeFn_compMeasurePreserving q measurePreserving_reflectPi

/-- Relation between the $(\alpha, \beta) = (1, 0)$ Fourier coefficients of $q$ and the
$(\alpha, \beta) = (0, 1)$ Fourier coefficients of `reflectPiPotential q` via $u = \pi - t$. -/
theorem potentialCoeff_one_zero_eq_reflectPiPotential (q : PotentialL2) (n : ℕ+) :
    potentialCoeff q 1 0 n =
      (-1 : ℂ) ^ ((n : ℕ) - 1) * potentialCoeff (reflectPiPotential q) 0 1 n := by
  rw [potentialCoeff_def, potentialCoeff_def]
  have hae_Ioo := (ae_restrict_iff' measurableSet_Ioo).mp (coeFn_reflectPiPotential_ae q)
  have hpi : ∀ᵐ u ∂volume, u ≠ Real.pi := by simp [ae_iff]
  have hcongr : (∫ u in (0 : ℝ)..Real.pi,
      (reflectPiPotential q : ℝ → ℂ) u * trigMode 0 ((asympNode 0 1 n * u : ℝ) : ℂ)) =
      ∫ u in (0 : ℝ)..Real.pi,
        (q : ℝ → ℂ) (Real.pi - u) * trigMode 0 ((asympNode 0 1 n * u : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_Ioo, hpi] with u hu hupi hm
    rw [uIoc_of_le Real.pi_pos.le] at hm
    rw [hu ⟨hm.1, lt_of_le_of_ne hm.2 hupi⟩]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ (q : ℝ → ℂ) t * trigMode 0 ((asympNode 0 1 n * (Real.pi - t) : ℝ) : ℂ))
    (a := 0) (b := Real.pi) Real.pi
  simp only [sub_self, sub_zero, sub_sub_cancel] at hsub
  rw [hcongr, hsub, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  let k : ℕ := (n : ℕ) - 1
  have hnk : (n : ℕ) = k + 1 := (Nat.sub_add_cancel n.pos).symm
  have hz01 : asympNode 0 1 n = (k : ℝ) + 1 / 2 := by
    rw [asympNode_zero_one, hnk]; push_cast; ring
  have hz10 : asympNode 1 0 n = (k : ℝ) + 1 / 2 := by
    rw [asympNode_one_zero, hnk]; push_cast; ring
  have htrig_real : Real.cos (asympNode 1 0 n * t) =
      (-1 : ℝ) ^ k * Real.sin (asympNode 0 1 n * (Real.pi - t)) := by
    rw [hz01, hz10]
    have harg : ((k : ℝ) + 1 / 2) * (Real.pi - t) =
        (Real.pi / 2 - ((k : ℝ) + 1 / 2) * t) + (k : ℝ) * Real.pi := by ring
    rw [harg, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two_sub, ← mul_assoc, ← mul_pow]
    norm_num
  have htrig_cplx : trigMode 1 ((asympNode 1 0 n * t : ℝ) : ℂ) =
      (-1 : ℂ) ^ k * trigMode 0 ((asympNode 0 1 n * (Real.pi - t) : ℝ) : ℂ) := by
    rw [trigMode_one, trigMode_zero, ← Complex.ofReal_cos, ← Complex.ofReal_sin, htrig_real]
    push_cast; rfl
  rw [htrig_cplx]; ring

/-! ### 3. Extension helpers and Dirichlet sine Parseval identity -/

/-- Squared $L_2(0, \pi; \mathbb{C})$ norm expressed as an interval integral. -/
theorem norm_sq_potentialL2_eq_intervalIntegral (q : PotentialL2) :
    ‖q‖ ^ 2 = ∫ t in (0 : ℝ)..Real.pi, ‖(q : ℝ → ℂ) t‖ ^ 2 := by
  have hpt : (fun a : ℝ ↦ inner ℂ ((q : ℝ → ℂ) a) ((q : ℝ → ℂ) a)) =
      fun a : ℝ ↦ RCLike.ofReal (K := ℂ) (‖(q : ℝ → ℂ) a‖ ^ 2) :=
    funext fun a ↦ by simp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) q, L2.inner_def, hpt, integral_ofReal, RCLike.ofReal_re,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]

/-- Equivalence of `MemLp` on `(0, π)` and `(0, π]` for `q : PotentialL2`. -/
theorem memLp_Ioc_potentialL2 (q : PotentialL2) :
    MemLp (q : ℝ → ℂ) 2 (volume.restrict (Ioc (0 : ℝ) Real.pi)) := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact memLp_potentialL2 q

/-- Even-pairing fold on `ℤ`: $\sum_{n=1}^\infty 2 c(n) = S - c(0)$ from `HasSum c S`. -/
theorem hasSum_pnat_two_mul_of_even {c : ℤ → ℝ} {S : ℝ}
    (hsum : HasSum c S) (heven : ∀ m : ℤ, c (-m) = c m) :
    HasSum (fun n : ℕ+ ↦ 2 * c (n : ℕ)) (S - c 0) := by
  have hpair : HasSum (fun n : ℕ ↦ 2 * c n) (S + c 0) :=
    hsum.nat_add_neg.congr_fun fun n ↦ by rw [heven, two_mul]
  rw [hasSum_pnat_iff (f := fun n : ℕ ↦ 2 * c n)]
  have h0eq : (S - c 0) + 2 * c ((0 : ℕ) : ℤ) = S + c 0 := by push_cast; ring
  rwa [h0eq]

/-- Splitting a bounded interval integral at an interior point `m ∈ [a, b]`. -/
theorem intervalIntegrable_split {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) (hInt : IntervalIntegrable f volume a b) :
    IntervalIntegrable f volume a m ∧ IntervalIntegrable f volume m b := by
  have hab : a ≤ b := ham.trans hmb
  refine ⟨hInt.mono_set ?_, hInt.mono_set ?_⟩
  · rw [uIcc_of_le ham, uIcc_of_le hab]; exact Icc_subset_Icc_right hmb
  · rw [uIcc_of_le hmb, uIcc_of_le hab]; exact Icc_subset_Icc_left ham

/-- Signed reflection extension of a function on `(0, L]` to `(-L, L]`. -/
noncomputable def signedExtZero (s : ℂ) (f : ℝ → ℂ) : ℝ → ℂ := by
  classical exact (Ioi (0 : ℝ)).piecewise f fun x ↦ s * f (-x)

private lemma signedExtZero_of_pos (s : ℂ) (f : ℝ → ℂ) {x : ℝ} (hx : 0 < x) :
    signedExtZero s f x = f x := by
  classical exact Set.piecewise_eq_of_mem _ _ _ hx

private lemma signedExtZero_of_nonpos (s : ℂ) (f : ℝ → ℂ) {x : ℝ} (hx : x ≤ 0) :
    signedExtZero s f x = s * f (-x) := by
  classical exact Set.piecewise_eq_of_notMem _ _ _ (not_lt.mpr hx)

/-- `MemLp 2` preservation under `signedExtZero`. -/
theorem memLp_signedExtZero (s : ℂ) {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) :
    MemLp (signedExtZero s f) 2 (volume.restrict (Ioc (-L) L)) := by
  classical
  have hset1 : Ioi (0 : ℝ) ∩ Ioc (-L) L = Ioc 0 L := by
    ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    exact ⟨fun hx ↦ ⟨hx.1, hx.2.2⟩, fun hx ↦ ⟨hx.1, by linarith [hx.1], hx.2⟩⟩
  have hset2 : (Ioi (0 : ℝ))ᶜ ∩ Ioc (-L) L = Ioc (-L) 0 := by
    ext x; simp only [mem_inter_iff, mem_compl_iff, mem_Ioi, not_lt, mem_Ioc]
    exact ⟨fun hx ↦ ⟨hx.2.1, hx.1⟩, fun hx ↦ ⟨hx.2, hx.1, by linarith [hx.2]⟩⟩
  refine MemLp.piecewise measurableSet_Ioi.nullMeasurableSet ?_ ?_
  · rw [Measure.restrict_restrict measurableSet_Ioi, hset1]; exact hf
  · rw [Measure.restrict_restrict measurableSet_Ioi.compl, hset2]
    have hmp : MeasurePreserving (fun x : ℝ ↦ -x) (volume.restrict (Ioc (-L) 0))
        (volume.restrict (Ico 0 L)) := by
      have h := ((volume : Measure ℝ).measurePreserving_sub_left (0 : ℝ)).restrict_preimage
        (measurableSet_Ico (a := (0 : ℝ)) (b := L))
      rw [Set.preimage_const_sub_Ico, zero_sub, sub_zero] at h
      simpa [zero_sub] using h
    have hf' : MemLp f 2 (volume.restrict (Ico 0 L)) := by
      rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc]
    exact (hf'.comp_measurePreserving hmp).const_mul s

/-- Norm-squared doubling identity on `(-L, L)` for `signedExtZero`. -/
theorem integral_norm_sq_signedExtZero {s : ℂ} (hs : ‖s‖ = 1) {L : ℝ} (hL : 0 < L)
    {f : ℝ → ℂ} (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) :
    (∫ x in (-L)..L, ‖signedExtZero s f x‖ ^ 2) = 2 * ∫ x in (0 : ℝ)..L, ‖f x‖ ^ 2 := by
  have hExt := memLp_signedExtZero s hL hf
  have hInt : IntervalIntegrable (fun x : ℝ ↦ ‖signedExtZero s f x‖ ^ 2) volume (-L) L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
      (hExt.integrable_norm_pow' (p := 2))
  obtain ⟨hIntL, hIntR⟩ := intervalIntegrable_split (by linarith) hL.le hInt
  rw [← intervalIntegral.integral_add_adjacent_intervals hIntL hIntR]
  have hleft : (∫ x in (-L)..0, ‖signedExtZero s f x‖ ^ 2) = ∫ y in (0 : ℝ)..L, ‖f y‖ ^ 2 := by
    have hcongr : (∫ x in (-L)..0, ‖signedExtZero s f x‖ ^ 2) = ∫ x in (-L)..0, ‖f (-x)‖ ^ 2 :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le (by linarith)] at hx
        rw [signedExtZero_of_nonpos s f hx.2, norm_mul, hs, one_mul]
    rw [hcongr]
    simpa using intervalIntegral.integral_comp_neg (fun y : ℝ ↦ ‖f y‖ ^ 2) (a := -L) (b := 0)
  have hright : (∫ x in (0 : ℝ)..L, ‖signedExtZero s f x‖ ^ 2) = ∫ y in (0 : ℝ)..L, ‖f y‖ ^ 2 :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ by
      rw [uIoc_of_le hL.le] at hx; rw [signedExtZero_of_pos s f hx.1])
  rw [hleft, hright, two_mul]

/-- Folding `∫_{-L}^L F(x) signedExtZero s f x dx` onto `(0, L)`. -/
theorem integral_mul_signedExtZero (s : ℂ) {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) {F : ℝ → ℂ} (hFc : Continuous F) :
    (∫ x in (-L)..L, F x * signedExtZero s f x) =
      ∫ y in (0 : ℝ)..L, f y * (F y + s * F (-y)) := by
  have hExt := memLp_signedExtZero s hL hf
  have hfin : IsFiniteMeasure (volume.restrict (Ioc (-L) L)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  have hExt_int : IntervalIntegrable (signedExtZero s f) volume (-L) L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr (hExt.integrable one_le_two)
  obtain ⟨hProdL, hProdR⟩ := intervalIntegrable_split (by linarith) hL.le
    (hExt_int.continuousOn_mul hFc.continuousOn)
  have hfinR : IsFiniteMeasure (volume.restrict (Ioc 0 L)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  have hf_int : IntervalIntegrable f volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mpr (hf.integrable one_le_two)
  have hleft : (∫ x in (-L)..0, F x * signedExtZero s f x) =
      ∫ y in (0 : ℝ)..L, f y * (s * F (-y)) := by
    have hcongr : (∫ x in (-L)..0, F x * signedExtZero s f x) =
        ∫ x in (-L)..0, f (-x) * (s * F (- -x)) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le (by linarith)] at hx; rw [signedExtZero_of_nonpos s f hx.2, neg_neg]; ring
    rw [hcongr]
    simpa using intervalIntegral.integral_comp_neg
      (fun y : ℝ ↦ f y * (s * F (-y))) (a := -L) (b := 0)
  have hright : (∫ x in (0 : ℝ)..L, F x * signedExtZero s f x) =
      ∫ y in (0 : ℝ)..L, f y * F y :=
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ by
      rw [uIoc_of_le hL.le] at hx; rw [signedExtZero_of_pos s f hx.1, mul_comm])
  have hi1 : IntervalIntegrable (fun y : ℝ ↦ f y * (s * F (-y))) volume 0 L :=
    hf_int.mul_continuousOn (continuous_const.mul (hFc.comp continuous_neg)).continuousOn
  have hi2 : IntervalIntegrable (fun y : ℝ ↦ f y * F y) volume 0 L :=
    hf_int.mul_continuousOn hFc.continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals hProdL hProdR, hleft, hright,
    ← intervalIntegral.integral_add hi1 hi2]
  exact intervalIntegral.integral_congr fun y _ ↦ by ring

/-- Symmetric trigonometric pairing on `AddCircle (L - -L)`. -/
theorem fourier_signed_pair_zero {L : ℝ} (hL : 0 < L) (m : ℤ) (y : ℝ) :
    fourier (-m) (y : AddCircle (L - -L)) - fourier (-m) ((-y : ℝ) : AddCircle (L - -L)) =
      -2 * Complex.I * Complex.sin ((m : ℂ) * Real.pi * y / L) ∧
    fourier (-m) (y : AddCircle (L - -L)) + fourier (-m) ((-y : ℝ) : AddCircle (L - -L)) =
      2 * Complex.cos ((m : ℂ) * Real.pi * y / L) := by
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  set Y : ℂ := (m : ℂ) * Real.pi * y / L
  have harg1 : 2 * ↑Real.pi * Complex.I * ↑(-m) * ↑y / ↑(L - -L) = -Y * Complex.I := by
    simp only [Y]; push_cast; field_simp [hLc]; ring
  have harg2 : 2 * ↑Real.pi * Complex.I * ↑(-m) * ↑(-y) / ↑(L - -L) = Y * Complex.I := by
    simp only [Y]; push_cast; field_simp [hLc]; ring
  rw [fourier_coe_apply, fourier_coe_apply, harg1, harg2]
  refine ⟨?_, ?_⟩
  · rw [Complex.sin]; ring_nf; rw [Complex.I_sq]; ring
  · rw [Complex.cos]; ring

/-- Sine Parseval identity on `(0, L)` for `L > 0`. -/
theorem hasSum_sine_parseval {L : ℝ} (hL : 0 < L) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc 0 L))) :
    HasSum (fun n : ℕ+ ↦
      (2 / L) * ‖∫ y in (0 : ℝ)..L, f y * Complex.sin ((n : ℕ) * Real.pi * y / L)‖ ^ 2)
      (∫ y in (0 : ℝ)..L, ‖f y‖ ^ 2) := by
  have hnegL : -L < L := by linarith
  have hExt := memLp_signedExtZero (-1) hL hf
  have hParseval := hasSum_sq_fourierCoeffOn hnegL hExt
  have hcoeff : ∀ m : ℤ, fourierCoeffOn hnegL (signedExtZero (-1) f) m =
      (-Complex.I / L) * ∫ y in (0 : ℝ)..L, f y * Complex.sin ((m : ℂ) * Real.pi * y / L) := by
    intro m
    simp only [fourierCoeffOn_eq_integral, smul_eq_mul, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_one]
    rw [integral_mul_signedExtZero (-1) hL hf
      (F := fun x : ℝ ↦ fourier (-m) (x : AddCircle (L - -L)))
      ((fourier (-m)).continuous.comp (AddCircle.continuous_mk' _))]
    have hpt : (fun y : ℝ ↦ f y * (fourier (-m) (y : AddCircle (L - -L)) +
        (-1 : ℂ) * fourier (-m) ((-y : ℝ) : AddCircle (L - -L)))) =
        fun y : ℝ ↦ (-2 * Complex.I) * (f y * Complex.sin ((m : ℂ) * Real.pi * y / L)) := by
      ext y
      have hsub := (fourier_signed_pair_zero hL m y).1
      calc f y * (fourier (-m) (y : AddCircle (L - -L)) +
              (-1 : ℂ) * fourier (-m) ((-y : ℝ) : AddCircle (L - -L)))
          = f y * (fourier (-m) (y : AddCircle (L - -L)) -
              fourier (-m) ((-y : ℝ) : AddCircle (L - -L))) := by ring
        _ = f y * (-2 * Complex.I * Complex.sin ((m : ℂ) * Real.pi * y / L)) := by rw [hsub]
        _ = (-2 * Complex.I) * (f y * Complex.sin ((m : ℂ) * Real.pi * y / L)) := by ring
    rw [hpt, intervalIntegral.integral_const_mul]
    have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    push_cast; field_simp [hLc]; ring
  let c : ℤ → ℝ := fun m ↦ ‖fourierCoeffOn hnegL (signedExtZero (-1) f) m‖ ^ 2
  have hc_val : ∀ m : ℤ,
      c m = L⁻¹ ^ 2 * ‖∫ y in (0 : ℝ)..L, f y * Complex.sin ((m : ℂ) * Real.pi * y / L)‖ ^ 2 := by
    intro m; dsimp only [c]
    rw [hcoeff m, norm_mul, mul_pow, norm_div, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg hL.le, one_div]
  have hc0 : c 0 = 0 := by simp [hc_val]
  have hc_even : ∀ m : ℤ, c (-m) = c m := fun m ↦ by
    rw [hc_val, hc_val]; congr 2
    have hneg : (∫ y in (0 : ℝ)..L, f y * Complex.sin (((-m : ℤ) : ℂ) * Real.pi * y / L)) =
        -(∫ y in (0 : ℝ)..L, f y * Complex.sin ((m : ℂ) * Real.pi * y / L)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      have harg : ((-m : ℤ) : ℂ) * Real.pi * y / L = -((m : ℂ) * Real.pi * y / L) := by
        push_cast; ring
      rw [harg, Complex.sin_neg, mul_neg]
    rw [hneg, norm_neg]
  have hRHS : (L - -L)⁻¹ • (∫ x in (-L)..L, ‖signedExtZero (-1) f x‖ ^ 2) =
      L⁻¹ * ∫ y in (0 : ℝ)..L, ‖f y‖ ^ 2 := by
    rw [smul_eq_mul, integral_norm_sq_signedExtZero (by simp) hL hf]
    field_simp [hL.ne']; ring
  rw [hRHS] at hParseval
  have hpnat := hasSum_pnat_two_mul_of_even (c := c) hParseval hc_even
  rw [hc0, sub_zero] at hpnat
  have hmul := hpnat.mul_left L
  rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  rw [hc_val (n : ℕ)]
  simp only [Int.cast_natCast]
  set A := ‖∫ y in (0 : ℝ)..L, f y * Complex.sin (((n : ℕ) : ℂ) * Real.pi * y / L)‖ ^ 2
  field_simp [hL.ne']

/-- Dirichlet sine Parseval identity on `PotentialL2` for $(\alpha, \beta) = (0, 0)$. -/
theorem hasSum_potentialCoeff_sq_zero_zero (q : PotentialL2) :
    HasSum (fun n : ℕ+ ↦ (2 / Real.pi) * ‖potentialCoeff q 0 0 n‖ ^ 2) (‖q‖ ^ 2) := by
  have h := hasSum_sine_parseval Real.pi_pos (memLp_Ioc_potentialL2 q)
  rw [← norm_sq_potentialL2_eq_intervalIntegral q] at h
  refine h.congr_fun fun n ↦ ?_
  congr 3
  rw [potentialCoeff_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [asympNode_zero_zero, trigMode_zero]; congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]

end Papers.arxiv_2304_02090
end
