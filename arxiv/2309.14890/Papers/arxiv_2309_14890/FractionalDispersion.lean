module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Farmakis, Jing Kang, Peter J. Olver,
   Changzheng Qu, Zihan Yin, "New Revival Phenomena for Bidirectional Dispersive Hyperbolic
   Equations", arXiv:2309.14890, https://arxiv.org/abs/2309.14890, DOI:
   https://doi.org/10.1007/s00332-025-10136-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalPrimitiveEquations.PeriodicMultiplier
public import Papers.arxiv_2309_14890.NonPolynomialDispersion
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Non-Integral Dispersion Exponents and Three-Halves Equation (Section 3.4, Part 2)

Formalizes Section 3.4 Case 2 and the nonlocal three-halves equation of `arXiv:2309.14890`
(`fkoqy.tex:1077-1133`):
1. Unconditional velocity estimate (`nonInt_II_diff_norm_le`) comparing `nonPolyII ω g t x` against
   `nonIntModelII α g t x` for any exponent $\alpha \ge 2$, any dispersion relation with
   $c |k|^\alpha \le |\omega(k)|$ ($c > 0$), and every bounded-variation $g$ on $[0, 2\pi]$.
2. Counterexample refuting the intermediate logarithmic comparison in `fkoqy.tex:1086`
   (`fkoqy_1086_counterexample`).
3. Three-halves dispersion relation $\omega(k) = \pm |k|^{3/2}$ for $u_{tt} = \mathcal{H}[u_{xxx}]$
   (`\label{th-eq}`, Equation `(3.31)`, `threeHalvesDispersion`,
   `threeHalvesSymbol_mul_horizDeriv_cube`, `threeHalves_unitCircle_symbol`,
   `threeHalves_planeWave_relation`), bridged to
   `FractionalPrimitiveEquations.hilbertTransformSymbol`, `horizDerivSymbol`, and
   `fracLaplacianSymbol`.

## Source notes

1. In the unnumbered display at `fkoqy.tex:1086`, $|k|^{\lfloor \alpha \rfloor + 1} - |k|^\alpha
   \not\lesssim |k|^{\alpha'} \ln |k|$ for any $\alpha' < \lfloor \alpha \rfloor + 1$
   (`fkoqy_1086_counterexample`). We prove the direct unconditional estimate
   `nonInt_II_diff_norm_le` (`O(\sum_{k \ne 0} |k|^{-3})`) without intermediate logarithmic bounds.
   All declarations are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2309_14890

noncomputable section

open Filter Topology MeasureTheory
open scoped Real

/-! ### 0. Shared Summability Helpers -/

private lemma natAbs_cast_eq_abs_fd (k : ℤ) : (k.natAbs : ℝ) = |(k : ℝ)| := by
  rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]

private lemma norm_cexp_I_mul_fd (k : ℤ) (x : ℝ) :
    ‖Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖ = 1 := by
  rw [show Complex.I * (k : ℂ) * (x : ℂ) = (((k : ℝ) * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma summable_inv_natAbs_pow_fd {m : ℕ} (hm : 2 ≤ m) :
    Summable (fun k : ℤ ↦ if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ m) := by
  refine (Real.summable_one_div_int_pow.mpr one_lt_two).of_nonneg_of_le
    (fun k ↦ by split_ifs <;> positivity) fun k ↦ ?_
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    have hk1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk
    rw [natAbs_cast_eq_abs_fd]
    calc
      1 / |(k : ℝ)| ^ m ≤ 1 / |(k : ℝ)| ^ 2 :=
        one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by rwa [← natAbs_cast_eq_abs_fd]) hm)
      _ = 1 / (k : ℝ) ^ 2 := by rw [sq_abs]

private lemma summable_fourier_div_bound_fd {a : ℤ → ℂ} {C : ℝ}
    (ha : ∀ k : ℤ, k ≠ 0 → ‖a k‖ ≤ C / (k.natAbs : ℝ)) {m : ℕ} (hm : 1 ≤ m)
    {d : ℤ → ℝ} {c : ℝ} (hc : 0 < c) (K : ℕ)
    (hd : ∀ k : ℤ, K ≤ k.natAbs → c * (k.natAbs : ℝ) ^ m ≤ |d k|)
    (s : ℤ → ℝ) (hs : ∀ k : ℤ, |s k| ≤ 1) (x : ℝ) :
    Summable (fun k : ℤ ↦ if k = 0 ∨ d k = 0 then (0 : ℂ) else
      a k * (s k : ℂ) / (d k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) := by
  let K' : ℕ := max K 1
  let B : ℝ := max (max C 0 / c)
    ((Finset.Icc (-(K' : ℤ)) K').sup' ⟨0, by simp⟩ fun k ↦
      if k = 0 ∨ d k = 0 then 0 else (‖a k‖ / |d k|) * (k.natAbs : ℝ) ^ (m + 1))
  have hB : 0 ≤ B := le_trans (by positivity) (le_max_left _ _)
  refine Summable.of_norm_bounded ((summable_inv_natAbs_pow_fd (m := 2) le_rfl).mul_left B)
    fun k ↦ ?_
  by_cases h0 : k = 0 ∨ d k = 0
  · simp only [h0, ↓reduceIte, norm_zero]
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte, mul_zero, le_rfl]
    · simp only [hk, ↓reduceIte]; positivity
  · push Not at h0
    have hk : k ≠ 0 := h0.1
    have hdk : d k ≠ 0 := h0.2
    simp only [hk, hdk, or_self, ↓reduceIte, norm_mul, norm_div, Complex.norm_real,
      Real.norm_eq_abs, norm_cexp_I_mul_fd, mul_one]
    have hk1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk
    have hnum : ‖a k‖ * |s k| / |d k| ≤ ‖a k‖ / |d k| :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (hs k)) (abs_nonneg _)
    have hbd_k : ‖a k‖ / |d k| ≤ B / (k.natAbs : ℝ) ^ (m + 1) := by
      by_cases hkK : K' ≤ k.natAbs
      · have hd_le := hd k (le_trans (le_max_left _ _) hkK)
        have hd_pos : 0 < |d k| := abs_pos.mpr hdk
        have ha_le : ‖a k‖ ≤ max C 0 / (k.natAbs : ℝ) :=
          (ha k hk).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
        calc
          ‖a k‖ / |d k| ≤ (max C 0 / (k.natAbs : ℝ)) / (c * (k.natAbs : ℝ) ^ m) :=
            div_le_div₀ (by positivity) ha_le (by positivity) hd_le
          _ = (max C 0 / c) / (k.natAbs : ℝ) ^ (m + 1) := by rw [pow_succ']; ring
          _ ≤ B / (k.natAbs : ℝ) ^ (m + 1) :=
            div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
      · have hmem : k ∈ Finset.Icc (-(K' : ℤ)) K' := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hsup := Finset.le_sup' (f := fun j : ℤ ↦
          if j = 0 ∨ d j = 0 then 0 else (‖a j‖ / |d j|) * (j.natAbs : ℝ) ^ (m + 1)) hmem
        simp only [hk, hdk, or_self, ↓reduceIte] at hsup
        have hsupB : (‖a k‖ / |d k|) * (k.natAbs : ℝ) ^ (m + 1) ≤ B := hsup.trans (le_max_right _ _)
        exact (le_div_iff₀ (by positivity)).mpr hsupB
    calc
      ‖a k‖ * |s k| / |d k| ≤ B / (k.natAbs : ℝ) ^ (m + 1) := hnum.trans hbd_k
      _ ≤ B / (k.natAbs : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left hB (by positivity) (pow_le_pow_right₀ hk1 (by omega : 2 ≤ m + 1))
      _ = B * (1 / (k.natAbs : ℝ) ^ 2) := by rw [mul_one_div]

/-! ### 1. Section 3.4 Case 2: Non-Integral Dispersion Exponent -/

/-- Model velocity series $\sum_{k \neq 0} \frac{\widehat{g}(k)}{|k|^{\lfloor \alpha \rfloor + 1}}
\sin(|k|^\alpha t) e^{i k x}$ for non-integral $\alpha \ge 2$ (`fkoqy.tex:1085, 1094`). -/
def nonIntModelII (α : ℝ) (g : ℝ → ℂ) (t x : ℝ) : ℂ :=
  ∑' k : ℤ, if k = 0 then 0 else
    periodicFourierCoeff g k * (Real.sin (|(k : ℝ)| ^ α * t) : ℂ) /
        ((|(k : ℝ)| ^ ((Nat.floor α + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))

theorem nonIntModelII_def :
    nonIntModelII = fun (α : ℝ) (g : ℝ → ℂ) (t x : ℝ) ↦
      ∑' k : ℤ, if k = 0 then 0 else
        periodicFourierCoeff g k * (Real.sin (|(k : ℝ)| ^ α * t) : ℂ) /
            ((|(k : ℝ)| ^ ((Nat.floor α + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by rfl

@[simp]
theorem nonIntModelII_apply (α : ℝ) (g : ℝ → ℂ) (t x : ℝ) :
    nonIntModelII α g t x = ∑' k : ℤ, if k = 0 then 0 else
      periodicFourierCoeff g k * (Real.sin (|(k : ℝ)| ^ α * t) : ℂ) /
          ((|(k : ℝ)| ^ ((Nat.floor α + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by rfl

theorem summable_nonIntModelII_term {α : ℝ} (hα : 2 ≤ α) {g : ℝ → ℂ}
    (hbv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) (t x : ℝ) :
    Summable (fun k : ℤ ↦ if k = 0 then (0 : ℂ) else
      periodicFourierCoeff g k * (Real.sin (|(k : ℝ)| ^ α * t) : ℂ) /
          ((|(k : ℝ)| ^ ((Nat.floor α + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) := by
  obtain ⟨Cg, _, hCg⟩ := periodicFourierCoeff_le_div_natAbs hbv
  let N : ℕ := Nat.floor α + 1
  have hN : 2 ≤ N := by
    have hf : 2 ≤ Nat.floor α := Nat.le_floor (by norm_num; linarith)
    omega
  let d : ℤ → ℝ := fun k ↦ |(k : ℝ)| ^ N
  have hd_zero (k : ℤ) : k = 0 ∨ d k = 0 ↔ k = 0 := by
    refine ⟨fun h ↦ h.elim id fun hd0 ↦ ?_, Or.inl⟩
    by_contra hk0
    exact (pow_ne_zero N (abs_ne_zero.mpr (Int.cast_ne_zero.mpr hk0))) hd0
  have hrew : (fun k : ℤ ↦ if k = 0 then (0 : ℂ) else
      periodicFourierCoeff g k * (Real.sin (|(k : ℝ)| ^ α * t) : ℂ) /
          ((|(k : ℝ)| ^ ((Nat.floor α + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      fun k : ℤ ↦ if k = 0 ∨ d k = 0 then (0 : ℂ) else
        periodicFourierCoeff g k * (Real.sin (|(k : ℝ)| ^ α * t) : ℂ) / (d k : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
    ext k; simp_rw [hd_zero k]
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte, d, N, Real.rpow_natCast]
  rw [hrew]
  exact summable_fourier_div_bound_fd hCg (by omega : 1 ≤ N) one_pos 0
    (fun k _ ↦ by dsimp [d]; rw [abs_pow, abs_abs, ← natAbs_cast_eq_abs_fd, one_mul])
    (fun k ↦ Real.sin (|(k : ℝ)| ^ α * t)) (fun k ↦ Real.abs_sin_le_one _) x

/-- **Valid unconditional Case-2 velocity estimate (`fkoqy.tex:1085-1096`)**: for any exponent
$\alpha \ge 2$, any dispersion frequency $\omega(k)$ satisfying $c |k|^\alpha \le |\omega(k)|$ for
large $|k|$ ($c > 0$), and *every* bounded-variation $g$ on $[0, 2\pi]$ (with no additional Fourier
decay assumption), both `nonPolyII ω g t x` and `nonIntModelII α g t x` are unconditionally
summable and their difference is bounded uniformly in $t, x$ by $C \sum_{k \neq 0} |k|^{-3}$. -/
theorem nonInt_II_diff_norm_le {α : ℝ} (hα : 2 ≤ α) {ω : ℤ → ℝ} {c : ℝ} (hc : 0 < c) {K : ℕ}
    (hω : ∀ k : ℤ, K ≤ k.natAbs → c * |(k : ℝ)| ^ α ≤ |ω k|)
    {g : ℝ → ℂ} (hbv : BoundedVariationOn g (Set.Icc 0 (2 * Real.pi))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x : ℝ,
      Summable (fun k : ℤ ↦ if k = 0 ∨ ω k = 0 then (0 : ℂ) else
        periodicFourierCoeff g k * (Real.sin (ω k * t) : ℂ) / ((ω k : ℝ) : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) ∧
      ‖nonPolyII ω g t x - nonIntModelII α g t x‖ ≤
        C * ∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ 3 := by
  obtain ⟨Cg, hCg, hbd_g⟩ := periodicFourierCoeff_le_div_natAbs hbv
  let K' : ℕ := max K 1
  have hω_lin : ∀ k : ℤ, K' ≤ k.natAbs → c * (k.natAbs : ℝ) ^ 1 ≤ |ω k| := by
    intro k hkK'
    have hk0 : k ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
    have hk1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk0
    calc
      c * (k.natAbs : ℝ) ^ 1 = c * |(k : ℝ)| ^ (1 : ℝ) := by
        rw [pow_one, Real.rpow_one, natAbs_cast_eq_abs_fd]
      _ ≤ c * |(k : ℝ)| ^ α := by
        gcongr
        · rwa [← natAbs_cast_eq_abs_fd]
        · linarith
      _ ≤ |ω k| := hω k (le_trans (le_max_left _ _) hkK')
  let N : ℕ := Nat.floor α + 1
  have hN2 : 2 ≤ N := by
    have hf : 2 ≤ Nat.floor α := Nat.le_floor (by norm_num; linarith)
    omega
  let finTerm : ℤ → ℝ := fun k ↦
    (if k = 0 ∨ ω k = 0 then 0 else ‖periodicFourierCoeff g k‖ / |ω k|) *
      (k.natAbs : ℝ) ^ 3
  let C₁ : ℝ := max (Cg / c) ((Finset.Icc (-(K' : ℤ)) K').sup' ⟨0, by simp⟩ finTerm)
  have hC₁ : 0 ≤ C₁ := le_trans (by positivity) (le_max_left _ _)
  let C : ℝ := C₁ + Cg
  have hC : 0 ≤ C := add_nonneg hC₁ hCg
  refine ⟨C, hC, fun t x ↦ ?_⟩
  have hs1 := summable_fourier_div_bound_fd hbd_g le_rfl hc K' hω_lin
    (fun k ↦ Real.sin (ω k * t)) (fun k ↦ Real.abs_sin_le_one _) x
  have hs2 := summable_nonIntModelII_term hα hbv t x
  refine ⟨hs1, ?_⟩
  rw [nonPolyII_apply, nonIntModelII_apply, ← hs1.tsum_sub hs2]
  have hterm (k : ℤ) :
      ‖(if k = 0 ∨ ω k = 0 then (0 : ℂ) else
          periodicFourierCoeff g k * (Real.sin (ω k * t) : ℂ) / ((ω k : ℝ) : ℂ) *
            Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) -
        (if k = 0 then (0 : ℂ) else
          periodicFourierCoeff g k * (Real.sin (|(k : ℝ)| ^ α * t) : ℂ) /
              ((|(k : ℝ)| ^ ((Nat.floor α + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))‖ ≤
        C * (if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ 3) := by
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      have hkn_pos : (0 : ℝ) < (k.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hk)
      have hk1 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk
      have hbd1 :
          ‖if False ∨ ω k = 0 then (0 : ℂ) else
            periodicFourierCoeff g k * (Real.sin (ω k * t) : ℂ) / ((ω k : ℝ) : ℂ) *
              Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖ ≤
            C₁ * (1 / (k.natAbs : ℝ) ^ 3) := by
        by_cases hkK' : K' ≤ k.natAbs
        · have hω_bd : c * (k.natAbs : ℝ) ^ 2 ≤ |ω k| := by
            calc
              c * (k.natAbs : ℝ) ^ 2 = c * |(k : ℝ)| ^ (2 : ℝ) := by
                rw [natAbs_cast_eq_abs_fd, Real.rpow_two]
              _ ≤ c * |(k : ℝ)| ^ α := by
                gcongr
                rwa [← natAbs_cast_eq_abs_fd]
              _ ≤ |ω k| := hω k (le_trans (le_max_left _ _) hkK')
          have hω_ne : ω k ≠ 0 := by
            intro h0; rw [h0, abs_zero] at hω_bd
            linarith [mul_pos hc (sq_pos_of_pos hkn_pos)]
          simp only [hω_ne, or_self, ↓reduceIte, norm_mul, norm_div, Complex.norm_real,
            Real.norm_eq_abs, norm_cexp_I_mul_fd, mul_one]
          have hsin := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (ω k * t))
            (norm_nonneg (periodicFourierCoeff g k))
          calc
            ‖periodicFourierCoeff g k‖ * |Real.sin (ω k * t)| / |ω k|
              ≤ ‖periodicFourierCoeff g k‖ * 1 / |ω k| :=
                div_le_div_of_nonneg_right hsin (abs_nonneg _)
            _ ≤ (Cg / (k.natAbs : ℝ)) / (c * (k.natAbs : ℝ) ^ 2) := by
                rw [mul_one]
                exact div_le_div₀ (by positivity) (hbd_g k hk) (by positivity) hω_bd
            _ = (Cg / c) * (1 / (k.natAbs : ℝ) ^ 3) := by ring
            _ ≤ C₁ * (1 / (k.natAbs : ℝ) ^ 3) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        · have hmem : k ∈ Finset.Icc (-(K' : ℤ)) K' := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hsup := Finset.le_sup' (f := finTerm) hmem
          by_cases hωk : ω k = 0
          · simp only [hωk, or_true, ↓reduceIte, norm_zero]
            exact mul_nonneg hC₁ (by positivity)
          · simp only [hωk, or_self, ↓reduceIte, norm_mul, norm_div, Complex.norm_real,
              Real.norm_eq_abs, norm_cexp_I_mul_fd, mul_one]
            simp only [finTerm, hk, hωk, or_self, ↓reduceIte] at hsup
            have hsin := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (ω k * t))
              (norm_nonneg (periodicFourierCoeff g k))
            calc
              ‖periodicFourierCoeff g k‖ * |Real.sin (ω k * t)| / |ω k|
                ≤ ‖periodicFourierCoeff g k‖ / |ω k| := by
                  simpa using div_le_div_of_nonneg_right hsin (abs_nonneg _)
              _ = (‖periodicFourierCoeff g k‖ / |ω k| * (k.natAbs : ℝ) ^ 3) *
                    (1 / (k.natAbs : ℝ) ^ 3) := by
                  field_simp [hkn_pos.ne']
              _ ≤ C₁ * (1 / (k.natAbs : ℝ) ^ 3) :=
                  mul_le_mul_of_nonneg_right (hsup.trans (le_max_right _ _)) (by positivity)
      have hbd2 :
          ‖periodicFourierCoeff g k * (Real.sin (|(k : ℝ)| ^ α * t) : ℂ) /
              ((|(k : ℝ)| ^ ((Nat.floor α + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖ ≤
            Cg * (1 / (k.natAbs : ℝ) ^ 3) := by
        rw [norm_mul, norm_div, norm_mul, norm_cexp_I_mul_fd, mul_one, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_natCast,
          abs_of_nonneg (pow_nonneg (abs_nonneg (k : ℝ)) _), ← natAbs_cast_eq_abs_fd]
        have hpow_ge : (k.natAbs : ℝ) ^ 2 ≤ (k.natAbs : ℝ) ^ (Nat.floor α + 1) :=
          pow_le_pow_right₀ hk1 hN2
        have hsin := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ((k.natAbs : ℝ) ^ α * t))
          (norm_nonneg (periodicFourierCoeff g k))
        calc
          ‖periodicFourierCoeff g k‖ * |Real.sin ((k.natAbs : ℝ) ^ α * t)| /
              (k.natAbs : ℝ) ^ (Nat.floor α + 1)
            ≤ ‖periodicFourierCoeff g k‖ * 1 / (k.natAbs : ℝ) ^ (Nat.floor α + 1) :=
              div_le_div_of_nonneg_right hsin (by positivity)
          _ ≤ (Cg / (k.natAbs : ℝ)) / (k.natAbs : ℝ) ^ 2 := by
              rw [mul_one]
              exact div_le_div₀ (by positivity) (hbd_g k hk) (by positivity) hpow_ge
          _ = Cg * (1 / (k.natAbs : ℝ) ^ 3) := by ring
      calc
        ‖(if False ∨ ω k = 0 then (0 : ℂ) else
            periodicFourierCoeff g k * (Real.sin (ω k * t) : ℂ) / ((ω k : ℝ) : ℂ) *
              Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) -
            periodicFourierCoeff g k * (Real.sin (|(k : ℝ)| ^ α * t) : ℂ) /
                ((|(k : ℝ)| ^ ((Nat.floor α + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖
          ≤ ‖if False ∨ ω k = 0 then (0 : ℂ) else
                periodicFourierCoeff g k * (Real.sin (ω k * t) : ℂ) / ((ω k : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖ +
              ‖periodicFourierCoeff g k * (Real.sin (|(k : ℝ)| ^ α * t) : ℂ) /
                  ((|(k : ℝ)| ^ ((Nat.floor α + 1 : ℕ) : ℝ) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))‖ := norm_sub_le _ _
        _ ≤ C₁ * (1 / (k.natAbs : ℝ) ^ 3) + Cg * (1 / (k.natAbs : ℝ) ^ 3) :=
            add_le_add hbd1 hbd2
        _ = C * (1 / (k.natAbs : ℝ) ^ 3) := by dsimp [C]; ring
  have hs_rhs := (summable_inv_natAbs_pow_fd (m := 3) (by decide)).mul_left C
  calc
    ‖∑' k : ℤ, _‖ ≤ ∑' k : ℤ, ‖_‖ := norm_tsum_le_tsum_norm (hs1.sub hs2).norm
    _ ≤ ∑' k : ℤ, C * (if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ 3) :=
        (hs1.sub hs2).norm.tsum_le_tsum hterm hs_rhs
    _ = C * ∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k.natAbs : ℝ) ^ 3 := tsum_mul_left

/-- **Refutation of printed inequality `fkoqy.tex:1086`**: for every $\alpha \ge 2$ with
$\alpha \notin \mathbb{Z}$ and every $\alpha' < \lfloor \alpha \rfloor + 1$,
$\frac{k^{\lfloor \alpha \rfloor + 1} - k^\alpha}{k^\alpha k^{\lfloor \alpha \rfloor + 1}}
\not\lesssim \frac{k^{\alpha'} \ln k}{k^\alpha k^{\lfloor \alpha \rfloor + 1}}$
as $k \to \infty$. -/
theorem fkoqy_1086_counterexample {α α' : ℝ} (_hα2 : 2 ≤ α) (_hα_notInt : ∀ m : ℤ, α ≠ m)
    (hα' : α' < (Nat.floor α : ℝ) + 1) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 2 ≤ k →
      ((k : ℝ) ^ (Nat.floor α + 1) - (k : ℝ) ^ α) /
          ((k : ℝ) ^ α * (k : ℝ) ^ (Nat.floor α + 1)) ≤
        C * ((k : ℝ) ^ α' * Real.log (k : ℝ)) /
          ((k : ℝ) ^ α * (k : ℝ) ^ (Nat.floor α + 1)) := by
  rintro ⟨C, _, hk⟩
  let N : ℕ := Nat.floor α + 1
  have hN_cast : (N : ℝ) = (Nat.floor α : ℝ) + 1 := by simp [N]
  have hα_lt : α < (N : ℝ) := by rw [hN_cast]; exact Nat.lt_floor_add_one α
  have hα'_lt : α' < (N : ℝ) := by rw [hN_cast]; exact hα'
  have hratio (k : ℕ) (hk2 : 2 ≤ k) :
      1 - (k : ℝ) ^ (α - (N : ℝ)) ≤ C * (Real.log (k : ℝ) * (k : ℝ) ^ (α' - (N : ℝ))) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hden_pos : 0 < (k : ℝ) ^ α * (k : ℝ) ^ N :=
      mul_pos (Real.rpow_pos_of_pos hk_pos α) (pow_pos hk_pos N)
    have h1 : (k : ℝ) ^ N - (k : ℝ) ^ α ≤ C * ((k : ℝ) ^ α' * Real.log (k : ℝ)) :=
      (div_le_div_iff_of_pos_right hden_pos).mp (hk k hk2)
    have hN_pos : 0 < (k : ℝ) ^ N := pow_pos hk_pos N
    have h2 : ((k : ℝ) ^ N - (k : ℝ) ^ α) / (k : ℝ) ^ N ≤
        (C * ((k : ℝ) ^ α' * Real.log (k : ℝ))) / (k : ℝ) ^ N :=
      div_le_div_of_nonneg_right h1 hN_pos.le
    have hlhs : ((k : ℝ) ^ N - (k : ℝ) ^ α) / (k : ℝ) ^ N = 1 - (k : ℝ) ^ (α - (N : ℝ)) := by
      rw [sub_div, div_self hN_pos.ne', ← Real.rpow_natCast (k : ℝ) N,
        ← Real.rpow_sub hk_pos α (N : ℝ)]
    have hrhs : (C * ((k : ℝ) ^ α' * Real.log (k : ℝ))) / (k : ℝ) ^ N =
        C * (Real.log (k : ℝ) * (k : ℝ) ^ (α' - (N : ℝ))) := by
      rw [← Real.rpow_natCast (k : ℝ) N]
      calc
        C * ((k : ℝ) ^ α' * Real.log (k : ℝ)) / (k : ℝ) ^ (N : ℝ)
          = C * (Real.log (k : ℝ) * ((k : ℝ) ^ α' / (k : ℝ) ^ (N : ℝ))) := by ring
        _ = C * (Real.log (k : ℝ) * (k : ℝ) ^ (α' - (N : ℝ))) := by
            rw [← Real.rpow_sub hk_pos α' (N : ℝ)]
    rwa [hlhs, hrhs] at h2
  have htend_lhs :
      Tendsto (fun k : ℕ ↦ 1 - (k : ℝ) ^ (α - (N : ℝ))) atTop (𝓝 1) := by
    have hneg : 0 < -((α - (N : ℝ))) := by linarith
    have h0 : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (α - (N : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_neg] using
        (tendsto_rpow_neg_atTop hneg).comp tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub h0
  have htend_rhs :
      Tendsto (fun k : ℕ ↦ C * (Real.log (k : ℝ) * (k : ℝ) ^ (α' - (N : ℝ)))) atTop (𝓝 0) := by
    let ε : ℝ := ((N : ℝ) - α') / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have h_nonneg : ∀ᶠ k : ℕ in atTop,
        0 ≤ Real.log (k : ℝ) * (k : ℝ) ^ (α' - (N : ℝ)) := by
      refine eventually_atTop.mpr ⟨2, fun k hk2 ↦ ?_⟩
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      exact mul_nonneg (Real.log_nonneg hk1) (Real.rpow_nonneg (by linarith) _)
    have h_ub : ∀ᶠ k : ℕ in atTop,
        Real.log (k : ℝ) * (k : ℝ) ^ (α' - (N : ℝ)) ≤ ε⁻¹ * (k : ℝ) ^ (-ε) := by
      refine eventually_atTop.mpr ⟨2, fun k hk2 ↦ ?_⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hlog : Real.log (k : ℝ) ≤ (k : ℝ) ^ ε / ε := by
        have h1 : Real.log ((k : ℝ) ^ ε) ≤ (k : ℝ) ^ ε - 1 :=
          Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hk_pos ε)
        have h2 : Real.log ((k : ℝ) ^ ε) = ε * Real.log (k : ℝ) := Real.log_rpow hk_pos ε
        exact (le_div_iff₀ hε).mpr (by linarith)
      have hrpow_nonneg : 0 ≤ (k : ℝ) ^ (α' - (N : ℝ)) := Real.rpow_nonneg hk_pos.le _
      calc
        Real.log (k : ℝ) * (k : ℝ) ^ (α' - (N : ℝ))
          ≤ ((k : ℝ) ^ ε / ε) * (k : ℝ) ^ (α' - (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hlog hrpow_nonneg
        _ = ε⁻¹ * ((k : ℝ) ^ ε * (k : ℝ) ^ (α' - (N : ℝ))) := by ring
        _ = ε⁻¹ * (k : ℝ) ^ (-ε) := by
            rw [← Real.rpow_add hk_pos]
            congr 2
            dsimp [ε]; ring
    have h_eps0 : Tendsto (fun k : ℕ ↦ ε⁻¹ * (k : ℝ) ^ (-ε)) atTop (𝓝 0) := by
      have h0 := (tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop
      simpa using h0.const_mul ε⁻¹
    have h_prod0 :
        Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) * (k : ℝ) ^ (α' - (N : ℝ))) atTop (𝓝 0) :=
      squeeze_zero' h_nonneg h_ub h_eps0
    simpa using h_prod0.const_mul C
  have h10 : (1 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto htend_lhs htend_rhs (eventually_atTop.mpr ⟨2, hratio⟩)
  norm_num at h10

/-- Three-halves dispersion frequency $\omega(k) = |k|^{3/2}$ for the nonlocal bidirectional
equation $u_{tt} = \mathcal{H}[u_{xxx}]$. -/
def threeHalvesDispersion (k : ℤ) : ℝ :=
  |(k : ℝ)| ^ (3 / 2 : ℝ)

theorem threeHalvesDispersion_def :
    threeHalvesDispersion = fun (k : ℤ) ↦ |(k : ℝ)| ^ (3 / 2 : ℝ) := by
  rfl

@[simp]
theorem threeHalvesDispersion_apply (k : ℤ) :
    threeHalvesDispersion k = |(k : ℝ)| ^ (3 / 2 : ℝ) := by
  rfl

theorem threeHalvesDispersion_sq (k : ℤ) :
    threeHalvesDispersion k ^ 2 = |(k : ℝ)| ^ 3 := by
  rw [threeHalvesDispersion_apply, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
  norm_num

/-- Fourier symbol identity for $u_{tt} = \mathcal{H}[u_{xxx}]$: combining the periodic Hilbert
transform multiplier `FractionalPrimitiveEquations.hilbertTransformSymbol k` with third-order
spatial differentiation $(i k)^3$ yields $-|k|^3 = -(\omega(k))^2$ for all $k \in \mathbb{Z}$. -/
theorem threeHalvesSymbol_mul_horizDeriv_cube (k : ℤ) :
    FractionalPrimitiveEquations.hilbertTransformSymbol k * (Complex.I * (k : ℂ)) ^ 3 =
      -((threeHalvesDispersion k ^ 2 : ℝ) : ℂ) := by
  rw [threeHalvesDispersion_sq, FractionalPrimitiveEquations.hilbertTransformSymbol_apply]
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · have hk_not_pos : ¬ (0 < k) := not_lt.mpr hk_neg.le
    simp only [hk_not_pos, hk_neg, ↓reduceIte]
    have habs : |(k : ℝ)| = -(k : ℝ) := abs_of_neg (Int.cast_lt_zero.mpr hk_neg)
    rw [habs]
    push_cast
    calc
      Complex.I * (Complex.I * (k : ℂ)) ^ 3 = (Complex.I ^ 2) ^ 2 * (k : ℂ) ^ 3 := by ring
      _ = -(-(k : ℂ)) ^ 3 := by rw [Complex.I_sq]; ring
  · simp
  · simp only [hk_pos, ↓reduceIte]
    have habs : |(k : ℝ)| = (k : ℝ) := abs_of_pos (Int.cast_pos.mpr hk_pos)
    rw [habs]
    push_cast
    calc
      -Complex.I * (Complex.I * (k : ℂ)) ^ 3 = -(Complex.I ^ 2) ^ 2 * (k : ℂ) ^ 3 := by ring
      _ = -(k : ℂ) ^ 3 := by rw [Complex.I_sq]; ring

/-- **Unit-circle fractional Laplacian bridge for $u_{tt} = \mathcal{H}[u_{xxx}]$**:
on `UnitAddCircle` (`FractionalPrimitiveEquations`),
`hilbertTransformSymbol k * horizDerivSymbol k ^ 3`
equals `-(fracLaplacianSymbol (3 / 2) k ^ 2 : ℂ)`. -/
theorem threeHalves_unitCircle_symbol (k : ℤ) :
    FractionalPrimitiveEquations.hilbertTransformSymbol k *
        FractionalPrimitiveEquations.horizDerivSymbol k ^ 3 =
      -((FractionalPrimitiveEquations.fracLaplacianSymbol (3 / 2) k ^ 2 : ℝ) : ℂ) := by
  rw [FractionalPrimitiveEquations.horizDerivSymbol_apply,
    FractionalPrimitiveEquations.fracLaplacianSymbol_apply,
    ← Real.rpow_two, ← Real.rpow_mul (by positivity)]
  have h1 : FractionalPrimitiveEquations.hilbertTransformSymbol k *
      (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) ^ 3 =
      (2 * (Real.pi : ℂ)) ^ 3 *
        (FractionalPrimitiveEquations.hilbertTransformSymbol k * (Complex.I * (k : ℂ)) ^ 3) := by
    ring
  rw [h1, threeHalvesSymbol_mul_horizDeriv_cube, threeHalvesDispersion_sq]
  have hexp : (3 / 2 : ℝ) * 2 = (3 : ℕ) := by norm_num
  rw [hexp, Real.rpow_natCast, mul_pow]
  push_cast
  ring

/-- **Dispersion relation $\omega(k) = \pm |k|^{3/2}$ for plane-wave solutions of
$u_{tt} = \mathcal{H}[u_{xxx}]$ (`fkoqy.tex:1124-1127`)**: whenever $\omega = \pm |k|^{3/2}$,
the temporal symbol $-\omega^2$ equals the spatial symbol of $\mathcal{H} \circ \partial_x^3$. -/
theorem threeHalves_planeWave_relation (k : ℤ) (ω : ℝ)
    (hω : ω = threeHalvesDispersion k ∨ ω = -threeHalvesDispersion k) (t x : ℝ) :
    (-(ω : ℂ) ^ 2) * Complex.exp (Complex.I * ((k : ℂ) * (x : ℂ) - (ω : ℂ) * (t : ℂ))) =
      FractionalPrimitiveEquations.hilbertTransformSymbol k * (Complex.I * (k : ℂ)) ^ 3 *
        Complex.exp (Complex.I * ((k : ℂ) * (x : ℂ) - (ω : ℂ) * (t : ℂ))) := by
  have hsq : ω ^ 2 = threeHalvesDispersion k ^ 2 := by
    rcases hω with rfl | rfl <;> ring
  rw [threeHalvesSymbol_mul_horizDeriv_cube, ← Complex.ofReal_pow, hsq]

end

end Papers.arxiv_2309_14890
