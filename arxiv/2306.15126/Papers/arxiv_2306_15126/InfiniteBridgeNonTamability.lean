module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Arathoon, Matthew D. Kvalheim,
   "Koopman Embedding and Super-Linearization Counterexamples with Isolated Equilibria",
   arXiv:2306.15126, https://arxiv.org/abs/2306.15126. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15126.PolynomialTamingExamples

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Card

/-!
# Non-Tamability of `Σ^∞ ∩ {y = 0}` by Polynomials (Remark 4)

Formalizes Remark 4 (`bridge.tex` lines 309–311) of Arathoon–Kvalheim (`arXiv:2306.15126v1`):

1. **Cross-section curve `bridgeInfSliceZero`**: parameterizes the `y = 0` cross-section
   `γ(t) = (bridgeEmbedInf ![t, 0] 0, bridgeEmbedInf ![t, 0] 2)` of the countably infinite stacked
   bridge surface `Σ^∞`.
2. **Odd-integer crossings (`bridgeInfSliceZero_odd`, `hasDerivAt_bridgeInfSliceZero_odd`)**: at
   every odd integer `t = 2m + 1` (`m ∈ ℕ`), `γ(2m + 1) = (0, -(m + 1))` lies on the `x = 0`
   axis, the vertical tangent vanishes (`z'(2m + 1) = 0`), and the horizontal velocity alternates
   sign: `x'(2m + 1) = (-1)^m (π / 2) √(1 / 2)`.
3. **Failure of polynomial taming (`not_exists_polyTaming_bridgeInfSliceZero`)**: no bivariate
   polynomial `p ∈ ℝ[x, z]` has everywhere-nonzero derivative along `γ(t)`, because `p_x(0, z)`
   would have to alternate sign at `z = -(m + 1)` for all `m ∈ ℕ`, yielding infinitely many
   distinct real roots of a nonzero univariate polynomial.
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff BigOperators

namespace Papers.arxiv_2306_15126

/-! ### 1. The `y = 0` cross-section of `Σ^∞` and its odd-integer crossings -/

section InfiniteSliceCurve

/-- Parameterization `t ↦ (bridgeEmbedInf ![t, 0] 0, bridgeEmbedInf ![t, 0] 2)` of the cross-section
`Σ^∞ ∩ {y = 0}` in the `xz`-plane (Remark 4). -/
noncomputable def bridgeInfSliceZero (t : ℝ) : Fin 2 → ℝ :=
  ![bridgeEmbedInf ![t, 0] 0, bridgeEmbedInf ![t, 0] 2]

lemma bridgeInfSliceZero_apply_zero (t : ℝ) :
    bridgeInfSliceZero t 0 = bridgeWaveInf t * Real.sqrt (1 / 2) := by
  change bridgeEmbedInf ![t, 0] 0 = _
  rw [bridgeEmbedInf_apply_zero]
  norm_num

lemma bridgeInfSliceZero_apply_one (t : ℝ) :
    bridgeInfSliceZero t 1 = bridgeHeightInf t 0 := rfl

lemma contDiff_bridgeInfSliceZero : ContDiff ℝ ∞ bridgeInfSliceZero := by
  have harg : ContDiff ℝ ∞ (fun t : ℝ ↦ (![t, 0] : Fin 2 → ℝ)) :=
    contDiff_pi.mpr fun i ↦ by fin_cases i <;> [exact contDiff_id; exact contDiff_const]
  have h0 : ContDiff ℝ ∞ (fun t : ℝ ↦ bridgeEmbedInf ![t, 0] 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff.comp
      (contDiff_bridgeEmbedInf.comp harg)
  have h2 : ContDiff ℝ ∞ (fun t : ℝ ↦ bridgeEmbedInf ![t, 0] 2) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).contDiff.comp
      (contDiff_bridgeEmbedInf.comp harg)
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact h0
  · exact h2

private lemma sin_pi_div_two_mul_odd (m : ℕ) :
    Real.sin ((Real.pi / 2) * (2 * (m : ℝ) + 1)) = (-1 : ℝ) ^ m := by
  have harg : (Real.pi / 2) * (2 * (m : ℝ) + 1) = Real.pi / 2 + (m : ℝ) * Real.pi := by ring
  rw [harg, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]

private lemma cos_pi_div_two_mul_odd (m : ℕ) :
    Real.cos ((Real.pi / 2) * (2 * (m : ℝ) + 1)) = 0 := by
  have harg : (Real.pi / 2) * (2 * (m : ℝ) + 1) = Real.pi / 2 + (m : ℝ) * Real.pi := by ring
  rw [harg, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]

lemma bridgeInfSliceZero_odd (m : ℕ) :
    bridgeInfSliceZero (2 * (m : ℝ) + 1) = ![0, -((m : ℝ) + 1)] := by
  have h0 : bridgeInfSliceZero (2 * (m : ℝ) + 1) 0 = 0 := by
    rw [bridgeInfSliceZero_apply_zero]
    let l := m + 3
    have hl : 2 ≤ l := by omega
    have hle : 2 * (m : ℝ) + 1 ≤ 2 * (l : ℝ) - 3 := by
      dsimp [l]; push_cast; linarith
    have hge : (-1 : ℝ) ≤ 2 * (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [bridgeWaveInf_eq_bridgeWave hle, bridgeWave_eq_neg_cos hl hge hle,
      cos_pi_div_two_mul_odd]
    simp
  have h1 : bridgeInfSliceZero (2 * (m : ℝ) + 1) 1 = -((m : ℝ) + 1) := by
    rw [bridgeInfSliceZero_apply_one]
    have hle : 2 * (m : ℝ) + 1 ≤ 2 * ((m + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
    rw [bridgeHeightInf_eq_neg_sum (N := m + 1) hle]
    have hsum : ∑ k ∈ Finset.range (m + 1), cellDrop k (2 * (m : ℝ) + 1) 0 = (m : ℝ) + 1 := by
      have hterm : ∀ k ∈ Finset.range (m + 1), cellDrop k (2 * (m : ℝ) + 1) 0 = 1 := by
        intro k hk
        rw [Finset.mem_range] at hk
        have hk_cast : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
        exact cellDrop_of_ge (by linarith)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      push_cast
      ring
    change -∑ k ∈ Finset.range (m + 1), cellDrop k (2 * (m : ℝ) + 1) 0 = -((m : ℝ) + 1)
    rw [hsum]
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma hasDerivAt_bridgeInfSliceZero_zero_odd (m : ℕ) :
    HasDerivAt (fun t : ℝ ↦ bridgeInfSliceZero t 0)
      (((-1 : ℝ) ^ m) * ((Real.pi / 2) * Real.sqrt (1 / 2))) (2 * (m : ℝ) + 1) := by
  let l := m + 3
  have hl : 2 ≤ l := by omega
  have hev : (fun t : ℝ ↦ bridgeInfSliceZero t 0) =ᶠ[𝓝 (2 * (m : ℝ) + 1)]
      fun t : ℝ ↦ (-Real.cos ((Real.pi / 2) * t)) * Real.sqrt (1 / 2) := by
    have hopen : IsOpen (Ioo (-1 : ℝ) (2 * (l : ℝ) - 3)) := isOpen_Ioo
    have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    have hmem : 2 * (m : ℝ) + 1 ∈ Ioo (-1 : ℝ) (2 * (l : ℝ) - 3) := by
      refine ⟨by linarith, ?_⟩
      dsimp [l]; push_cast; linarith
    filter_upwards [hopen.mem_nhds hmem] with t ht
    rw [bridgeInfSliceZero_apply_zero, bridgeWaveInf_eq_bridgeWave ht.2.le,
      bridgeWave_eq_neg_cos hl ht.1.le ht.2.le]
  have hd : HasDerivAt (fun t : ℝ ↦ (-Real.cos ((Real.pi / 2) * t)) * Real.sqrt (1 / 2))
      (((-1 : ℝ) ^ m) * ((Real.pi / 2) * Real.sqrt (1 / 2))) (2 * (m : ℝ) + 1) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (Real.pi / 2) * t) (Real.pi / 2) (2 * (m : ℝ) + 1) := by
      simpa using (hasDerivAt_id (2 * (m : ℝ) + 1)).const_mul (Real.pi / 2)
    have hcos := ((Real.hasDerivAt_cos ((Real.pi / 2) * (2 * (m : ℝ) + 1))).comp
      (2 * (m : ℝ) + 1) h1).neg
    convert hcos.mul_const (Real.sqrt (1 / 2)) using 1
    · funext t; simp [Function.comp_apply]
    · rw [sin_pi_div_two_mul_odd]
      ring
  exact hd.congr_of_eventuallyEq hev

lemma hasDerivAt_bridgeInfSliceZero_one_odd (m : ℕ) :
    HasDerivAt (fun t : ℝ ↦ bridgeInfSliceZero t 1) 0 (2 * (m : ℝ) + 1) := by
  have hev : (fun t : ℝ ↦ bridgeInfSliceZero t 1) =ᶠ[𝓝 (2 * (m : ℝ) + 1)]
      fun t : ℝ ↦ -∑ k ∈ Finset.range (m + 2), cellDrop k t 0 := by
    have hopen : IsOpen (Iio (2 * ((m + 2 : ℕ) : ℝ) - 1)) := isOpen_Iio
    have hmem : 2 * (m : ℝ) + 1 ∈ Iio (2 * ((m + 2 : ℕ) : ℝ) - 1) := by
      change 2 * (m : ℝ) + 1 < 2 * ((m + 2 : ℕ) : ℝ) - 1
      push_cast; linarith
    filter_upwards [hopen.mem_nhds hmem] with t ht
    rw [bridgeInfSliceZero_apply_one, bridgeHeightInf_eq_neg_sum (N := m + 2) ht.le]
  have hsum_d : HasDerivAt (fun t : ℝ ↦ ∑ k ∈ Finset.range (m + 2), cellDrop k t 0)
      0 (2 * (m : ℝ) + 1) := by
    have hterm : ∀ k ∈ Finset.range (m + 2),
        HasDerivAt (cellDrop k · 0) 0 (2 * (m : ℝ) + 1) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hd_zero : deriv (cellDrop k · 0) (2 * (m : ℝ) + 1) = 0 := by
        rw [deriv_cellDrop_eq]
        split_ifs with hor
        · rfl
        · exfalso
          apply hor
          rcases le_or_gt k m with hle | hgt
          · have hk_cast : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hle
            exact Or.inr (by linarith)
          · have hk_cast : ((m + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega)
            push_cast at hk_cast
            exact Or.inl (by linarith)
      have hd_at : HasDerivAt (cellDrop k · 0)
          (deriv (cellDrop k · 0) (2 * (m : ℝ) + 1)) (2 * (m : ℝ) + 1) :=
        (((contDiff_cellDrop k).comp (contDiff_id.prodMk contDiff_const)).differentiable
          (by decide) (2 * (m : ℝ) + 1)).hasDerivAt
      rwa [hd_zero] at hd_at
    convert HasDerivAt.sum hterm using 1
    · funext t; simp [Finset.sum_apply]
    · simp
  convert hsum_d.neg.congr_of_eventuallyEq hev using 1
  ring

end InfiniteSliceCurve

/-! ### 2. Polynomial non-tamability of `Σ^∞ ∩ {y = 0}` (Remark 4) -/

section NonTamability

private lemma hasDerivAt_eval_fin2_curve (p : MvPolynomial (Fin 2) ℝ)
    (c : ℝ → (Fin 2 → ℝ)) (s d₀ d₁ : ℝ)
    (hc₀ : HasDerivAt (fun t ↦ c t 0) d₀ s)
    (hc₁ : HasDerivAt (fun t ↦ c t 1) d₁ s) :
    HasDerivAt (fun t ↦ MvPolynomial.eval (c t) p)
      (MvPolynomial.eval (c s) (MvPolynomial.pderiv 0 p) * d₀ +
        MvPolynomial.eval (c s) (MvPolynomial.pderiv 1 p) * d₁) s := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, zero_mul, add_zero]
    exact hasDerivAt_const s a
  | add p q ihp ihq =>
    simp only [map_add]
    convert ihp.add ihq using 1
    ring
  | mul_X p i ihp =>
    have hxi : HasDerivAt (fun t ↦ c t i) (if i = 0 then d₀ else d₁) s := by
      fin_cases i
      · exact hc₀
      · exact hc₁
    have hmul : HasDerivAt (fun t ↦ MvPolynomial.eval (c t) (p * MvPolynomial.X i))
        ((MvPolynomial.eval (c s) (MvPolynomial.pderiv 0 p) * d₀ +
          MvPolynomial.eval (c s) (MvPolynomial.pderiv 1 p) * d₁) * c s i +
          MvPolynomial.eval (c s) p * (if i = 0 then d₀ else d₁)) s := by
      convert ihp.mul hxi using 1
      funext t
      simp [map_mul, MvPolynomial.eval_X]
    convert hmul using 1
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul,
      MvPolynomial.eval_X, Pi.single_apply]
    fin_cases i <;> simp <;> ring

private noncomputable def evalXAxisPoly (q : MvPolynomial (Fin 2) ℝ) : Polynomial ℝ :=
  MvPolynomial.eval₂ Polynomial.C ![0, Polynomial.X] q

private lemma eval_evalXAxisPoly (q : MvPolynomial (Fin 2) ℝ) (z : ℝ) :
    Polynomial.eval z (evalXAxisPoly q) = MvPolynomial.eval ![0, z] q := by
  dsimp only [evalXAxisPoly]
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp [MvPolynomial.eval₂_C, Polynomial.eval_C, MvPolynomial.eval_C]
  | add p r ihp ihr =>
    simp [map_add, Polynomial.eval_add, ihp, ihr]
  | mul_X p i ihp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul, ihp, map_mul,
      MvPolynomial.eval_X]
    fin_cases i <;> simp

private lemma contDiff_eval_bridgeInfSliceZero (q : MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ ∞ (fun s ↦ MvPolynomial.eval (bridgeInfSliceZero s) q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact contDiff_const
  | add q r ihq ihr =>
    have heq : (fun s ↦ MvPolynomial.eval (bridgeInfSliceZero s) (q + r)) =
        (fun s ↦ MvPolynomial.eval (bridgeInfSliceZero s) q) +
          (fun s ↦ MvPolynomial.eval (bridgeInfSliceZero s) r) := by
      funext s; simp [map_add]
    rw [heq]
    exact ihq.add ihr
  | mul_X q i ihq =>
    have heq : (fun s ↦ MvPolynomial.eval (bridgeInfSliceZero s) (q * MvPolynomial.X i)) =
        (fun s ↦ MvPolynomial.eval (bridgeInfSliceZero s) q) *
          (fun s ↦ bridgeInfSliceZero s i) := by
      funext s; simp [map_mul, MvPolynomial.eval_X]
    have hxi : ContDiff ℝ ∞ (fun s ↦ bridgeInfSliceZero s i) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).contDiff.comp
        contDiff_bridgeInfSliceZero
    rw [heq]
    exact ihq.mul hxi

/-- **Remark 4 (`bridge.tex` lines 309–311)**: there is no bivariate polynomial `p ∈ ℝ[x, z]`
whose derivative along the `y = 0` cross-section `γ(t) = bridgeInfSliceZero t` of `Σ^∞` is
nowhere zero. -/
theorem not_exists_polyTaming_bridgeInfSliceZero :
    ¬ ∃ p : MvPolynomial (Fin 2) ℝ,
      ∀ t : ℝ, deriv (fun s ↦ MvPolynomial.eval (bridgeInfSliceZero s) p) t ≠ 0 := by
  rintro ⟨p, hne⟩
  let g : ℝ → ℝ := fun s ↦ MvPolynomial.eval (bridgeInfSliceZero s) p
  have hcont_dg : Continuous (deriv g) :=
    (contDiff_eval_bridgeInfSliceZero p).continuous_deriv (by decide : (1 : ℕ∞) ≤ ∞)
  let c₀ : ℝ := (Real.pi / 2) * Real.sqrt (1 / 2)
  have hc₀_pos : 0 < c₀ := by positivity
  let P₀ : Polynomial ℝ := evalXAxisPoly (MvPolynomial.pderiv 0 p)
  have hderiv_odd : ∀ m : ℕ,
      deriv g (2 * (m : ℝ) + 1) =
        Polynomial.eval (-((m : ℝ) + 1)) P₀ * ((-1 : ℝ) ^ m * c₀) := by
    intro m
    have hd := hasDerivAt_eval_fin2_curve p bridgeInfSliceZero (2 * (m : ℝ) + 1)
      (((-1 : ℝ) ^ m) * c₀) 0
      (hasDerivAt_bridgeInfSliceZero_zero_odd m)
      (hasDerivAt_bridgeInfSliceZero_one_odd m)
    rw [hd.deriv, bridgeInfSliceZero_odd, ← eval_evalXAxisPoly]
    dsimp only [P₀]
    ring
  have hP₀_ne : P₀ ≠ 0 := by
    intro h0
    have h0' := hderiv_odd 0
    rw [h0, Polynomial.eval_zero, zero_mul] at h0'
    exact hne 1 (by simpa [g] using h0')
  have hsame_sign : ∀ t₁ t₂ : ℝ, 0 < deriv g t₁ * deriv g t₂ := by
    intro t₁ t₂
    by_contra hle
    push Not at hle
    rcases le_total t₁ t₂ with ht | ht
    · rcases mul_nonpos_iff.mp hle with ⟨h2, h1⟩ | ⟨h1, h2⟩
      · obtain ⟨t₀, _, ht₀⟩ :=
          intermediate_value_Icc' ht hcont_dg.continuousOn ⟨h1, h2⟩
        exact hne t₀ ht₀
      · obtain ⟨t₀, _, ht₀⟩ :=
          intermediate_value_Icc ht hcont_dg.continuousOn ⟨h1, h2⟩
        exact hne t₀ ht₀
    · rcases mul_nonpos_iff.mp (mul_comm (deriv g t₁) (deriv g t₂) ▸ hle) with
        ⟨h2, h1⟩ | ⟨h1, h2⟩
      · obtain ⟨t₀, _, ht₀⟩ :=
          intermediate_value_Icc' ht hcont_dg.continuousOn ⟨h1, h2⟩
        exact hne t₀ ht₀
      · obtain ⟨t₀, _, ht₀⟩ :=
          intermediate_value_Icc ht hcont_dg.continuousOn ⟨h1, h2⟩
        exact hne t₀ ht₀
  have hroot_exists : ∀ m : ℕ, ∃ r : ℝ,
      r ∈ Ioo (-((m + 1 : ℕ) : ℝ) - 1) (-((m : ℝ) + 1)) ∧ r ∈ P₀.roots := by
    intro m
    have hprod := hsame_sign (2 * (m : ℝ) + 1) (2 * ((m + 1 : ℕ) : ℝ) + 1)
    rw [hderiv_odd m, hderiv_odd (m + 1)] at hprod
    have hpow_sq : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have heval_eq : -(((m + 1 : ℕ) : ℝ) + 1) = -((m + 1 : ℕ) : ℝ) - 1 := by ring
    rw [heval_eq] at hprod
    have hfactor :
        (Polynomial.eval (-((m : ℝ) + 1)) P₀ * ((-1 : ℝ) ^ m * c₀)) *
          (Polynomial.eval (-((m + 1 : ℕ) : ℝ) - 1) P₀ * ((-1 : ℝ) ^ (m + 1) * c₀)) =
        -(Polynomial.eval (-((m : ℝ) + 1)) P₀ *
          Polynomial.eval (-((m + 1 : ℕ) : ℝ) - 1) P₀) * c₀ ^ 2 := by
      rw [pow_succ]
      calc (Polynomial.eval (-((m : ℝ) + 1)) P₀ * ((-1 : ℝ) ^ m * c₀)) *
              (Polynomial.eval (-((m + 1 : ℕ) : ℝ) - 1) P₀ * (((-1 : ℝ) ^ m * -1) * c₀))
          = -(Polynomial.eval (-((m : ℝ) + 1)) P₀ *
              Polynomial.eval (-((m + 1 : ℕ) : ℝ) - 1) P₀) * ((-1 : ℝ) ^ m) ^ 2 * c₀ ^ 2 := by
            ring
        _ = -(Polynomial.eval (-((m : ℝ) + 1)) P₀ *
              Polynomial.eval (-((m + 1 : ℕ) : ℝ) - 1) P₀) * c₀ ^ 2 := by
            rw [hpow_sq, mul_one]
    rw [hfactor] at hprod
    have hopp : Polynomial.eval (-((m : ℝ) + 1)) P₀ *
        Polynomial.eval (-((m + 1 : ℕ) : ℝ) - 1) P₀ < 0 := by
      nlinarith [sq_pos_of_pos hc₀_pos]
    have hle_ab : -((m + 1 : ℕ) : ℝ) - 1 ≤ -((m : ℝ) + 1) := by push_cast; linarith
    have hne_a : Polynomial.eval (-((m + 1 : ℕ) : ℝ) - 1) P₀ ≠ 0 := by
      intro hz; rw [hz, mul_zero] at hopp; exact lt_irrefl 0 hopp
    have hne_b : Polynomial.eval (-((m : ℝ) + 1)) P₀ ≠ 0 := by
      intro hz; rw [hz, zero_mul] at hopp; exact lt_irrefl 0 hopp
    obtain ⟨r, hr_mem, hr_root⟩ : ∃ r ∈ Icc (-((m + 1 : ℕ) : ℝ) - 1) (-((m : ℝ) + 1)),
        Polynomial.eval r P₀ = 0 := by
      rcases mul_neg_iff.mp hopp with ⟨hb_pos, ha_neg⟩ | ⟨hb_neg, ha_pos⟩
      · exact intermediate_value_Icc hle_ab P₀.continuous.continuousOn ⟨ha_neg.le, hb_pos.le⟩
      · exact intermediate_value_Icc' hle_ab P₀.continuous.continuousOn ⟨hb_neg.le, ha_pos.le⟩
    have hr_ioo : r ∈ Ioo (-((m + 1 : ℕ) : ℝ) - 1) (-((m : ℝ) + 1)) := by
      refine ⟨lt_of_le_of_ne hr_mem.1 ?_, lt_of_le_of_ne hr_mem.2 ?_⟩
      · intro heq; rw [heq] at hne_a; exact hne_a hr_root
      · intro heq; rw [← heq] at hne_b; exact hne_b hr_root
    exact ⟨r, hr_ioo, (Polynomial.mem_roots hP₀_ne).mpr hr_root⟩
  choose r hr_ioo hr_mem using hroot_exists
  have hr_inj : Function.Injective r := by
    intro m₁ m₂ heq
    by_contra hne_m
    rcases lt_or_gt_of_ne hne_m with hlt | hgt
    · have h1 := (hr_ioo m₁).1
      have h2 := (hr_ioo m₂).2
      have hm_le : ((m₁ + 1 : ℕ) : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
    · have h1 := (hr_ioo m₂).1
      have h2 := (hr_ioo m₁).2
      have hm_le : ((m₂ + 1 : ℕ) : ℝ) ≤ (m₁ : ℝ) := Nat.cast_le.mpr (by omega)
      linarith
  have hinf : (P₀.roots.toFinset : Set ℝ).Infinite :=
    Set.infinite_of_injective_forall_mem hr_inj fun m ↦ Multiset.mem_toFinset.mpr (hr_mem m)
  exact hinf (Finset.finite_toSet _)

end NonTamability

end Papers.arxiv_2306_15126
