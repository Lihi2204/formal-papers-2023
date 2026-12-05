module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janos Pintz, "A remark on density theorems
   for Riemann's zeta-function", arXiv:2310.04544, https://arxiv.org/abs/2310.04544. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04544.Defs
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DirichletPower

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExponentialSum.KusminLandau
import PaperLib.NumberTheory.LFunctions.HardyLittlewoodZeta
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Perron Contour Shift, Large-`N` Partial Summation, and Generalized Divisor Bounds

Formalizes the analytic number-theoretic tools of Section 3 of János Pintz,
*"A remark on density theorems for Riemann's zeta-function"* (`arXiv:2310.04544v1`):

- Generalized divisor function bound `\eqref{eq:3.5}` (`iterDivCount_le_rpow`,
  `sum_iterDivCount_sq_div_le`).
- Remark `\eqref{eq:3.6}` (`norm_sum_Ioc_cpow_neg_le_of_ge`): partial-summation bound for
  `∑_{n ∈ I(N)} n^{-s}` when `N ≥ T`.
- Lemma 1 (`\label{lem:1}`, `\eqref{eq:3.2}`–`\eqref{eq:3.4}`): dashed Perron sum
  `perronWeightedSum`, smoothed Perron representation (`sum_Ioc_cpow_neg_eq_smoothed_perron`),
  and vertical contour shift to `Re w = α_{ℓ - 1} - σ₀` (`perron_contour_bound_of_ge_rpow`
  for `ℓ ≥ 1` and `perron_contour_bound_ell_zero` for `ℓ = 0`).
-/

open scoped Real Topology
open Complex Filter MeasureTheory Set

namespace Papers.arxiv_2310_04544

/-! ### Section 1: Generalized Divisor Function Bounds (`\eqref{eq:3.5}`) -/

/-- Generalized divisor function bound `\eqref{eq:3.5}`: for every `k ≥ 1` and `ε > 0`,
there exists `C > 0` such that `τ_k(n) ≤ C * n ^ ε` for all `n ≥ 1`. -/
public theorem iterDivCount_le_rpow {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (RiemannZeta.iterDivCount k n : ℝ) ≤ C * (n : ℝ) ^ ε := by
  induction k, hk using Nat.le_induction generalizing ε with
  | base =>
    refine ⟨1, zero_lt_one, fun n hn ↦ ?_⟩
    rw [RiemannZeta.iterDivCount_one, ite_eq_right (by omega), Nat.cast_one, one_mul]
    exact Real.one_le_rpow (by exact_mod_cast hn) hε.le
  | succ m hm ih =>
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨C₁, hC₁, hih⟩ := ih hε2
    obtain ⟨C₂, hC₂, hdiv⟩ := TauCeti.exists_pos_card_divisors_le_rpow hε2
    refine ⟨C₁ * C₂, by positivity, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    change ((∑ d ∈ n.divisors, RiemannZeta.iterDivCount m d : ℕ) : ℝ) ≤ _
    rw [Nat.cast_sum]
    calc ∑ d ∈ n.divisors, (RiemannZeta.iterDivCount m d : ℝ)
        ≤ ∑ _d ∈ n.divisors, C₁ * (n : ℝ) ^ (ε / 2) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
          have hd_le : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.divisor_le hd)
          exact (hih d hd_pos).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hd_le hε2.le) hC₁.le)
      _ = (n.divisors.card : ℝ) * (C₁ * (n : ℝ) ^ (ε / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C₂ * (n : ℝ) ^ (ε / 2)) * (C₁ * (n : ℝ) ^ (ε / 2)) :=
          mul_le_mul_of_nonneg_right (hdiv n) (by positivity)
      _ = (C₁ * C₂) * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) := by ring
      _ = (C₁ * C₂) * (n : ℝ) ^ ε := by rw [← Real.rpow_add hn_pos, add_halves]

/-- Dyadic weighted second moment of `τ_k(n)` used in `\eqref{eq:3.15}`:
`∑ n ∈ Finset.Ioc M (2 * M), (τ_k(n)) ^ 2 / n ≤ C * M ^ ε` for `M ≥ 1` and `k ≥ 1`. -/
public theorem sum_iterDivCount_sq_div_le {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M →
      ∑ n ∈ Finset.Ioc M (2 * M),
        ((RiemannZeta.iterDivCount k n : ℝ) ^ 2 / (n : ℝ)) ≤ C * (M : ℝ) ^ ε := by
  obtain ⟨C₀, hC₀, htau⟩ := iterDivCount_le_rpow hk (half_pos hε)
  refine ⟨C₀ ^ 2 * (2 : ℝ) ^ ε, by positivity, fun M hM ↦ ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  calc ∑ n ∈ Finset.Ioc M (2 * M), ((RiemannZeta.iterDivCount k n : ℝ) ^ 2 / (n : ℝ))
      ≤ ∑ _n ∈ Finset.Ioc M (2 * M), (C₀ ^ 2 * (2 : ℝ) ^ ε * (M : ℝ) ^ ε) / (M : ℝ) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        obtain ⟨hMn, hn2M⟩ := Finset.mem_Ioc.mp hn
        have hn1 : 1 ≤ n := by omega
        have h1 : (RiemannZeta.iterDivCount k n : ℝ) ^ 2 ≤ C₀ ^ 2 * (n : ℝ) ^ ε := by
          calc (RiemannZeta.iterDivCount k n : ℝ) ^ 2
              ≤ (C₀ * (n : ℝ) ^ (ε / 2)) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) (htau n hn1) 2
            _ = C₀ ^ 2 * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2)) := by ring
            _ = C₀ ^ 2 * (n : ℝ) ^ ε := by
                rw [← Real.rpow_add (Nat.cast_pos.mpr hn1), add_halves]
        have hn_le : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hn2M
        have h2 : (n : ℝ) ^ ε ≤ (2 : ℝ) ^ ε * (M : ℝ) ^ ε := by
          calc (n : ℝ) ^ ε ≤ (2 * (M : ℝ)) ^ ε := Real.rpow_le_rpow (by positivity) hn_le hε.le
            _ = (2 : ℝ) ^ ε * (M : ℝ) ^ ε := Real.mul_rpow zero_le_two hM_pos.le
        have hnum : (RiemannZeta.iterDivCount k n : ℝ) ^ 2 ≤
            C₀ ^ 2 * (2 : ℝ) ^ ε * (M : ℝ) ^ ε := by
          calc (RiemannZeta.iterDivCount k n : ℝ) ^ 2 ≤ C₀ ^ 2 * (n : ℝ) ^ ε := h1
            _ ≤ C₀ ^ 2 * ((2 : ℝ) ^ ε * (M : ℝ) ^ ε) := by gcongr
            _ = C₀ ^ 2 * (2 : ℝ) ^ ε * (M : ℝ) ^ ε := by ring
        exact div_le_div₀ (by positivity) hnum hM_pos (by exact_mod_cast hMn.le)
    _ = ((Finset.Ioc M (2 * M)).card : ℝ) *
          ((C₀ ^ 2 * (2 : ℝ) ^ ε * (M : ℝ) ^ ε) / (M : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) * ((C₀ ^ 2 * (2 : ℝ) ^ ε * (M : ℝ) ^ ε) / (M : ℝ)) := by
        have hcard : ((Finset.Ioc M (2 * M)).card : ℝ) ≤ (M : ℝ) := by
          rw [Nat.card_Ioc]; exact_mod_cast (by omega : 2 * M - M ≤ M)
        gcongr
    _ = C₀ ^ 2 * (2 : ℝ) ^ ε * (M : ℝ) ^ ε := mul_div_cancel₀ _ hM_pos.ne'

/-! ### Section 2: Remark `\eqref{eq:3.6}` for `N ≥ T` -/

private lemma log_diff_mvt_bounds {x : ℝ} (hx : 1 ≤ x) :
    1 / (x + 1) ≤ Real.log (x + 1) - Real.log x ∧ Real.log (x + 1) - Real.log x ≤ 1 / x := by
  have hxpos : 0 < x := by linarith
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope Real.log (fun y ↦ y⁻¹)
    (by linarith : x < x + 1)
    (fun y hy ↦ (Real.continuousAt_log (by linarith [hy.1])).continuousWithinAt)
    (fun y hy ↦ Real.hasDerivAt_log (by linarith [hy.1]))
  rw [add_sub_cancel_left, div_one] at hξ_eq
  rw [← hξ_eq]
  exact ⟨(one_div_le_one_div_of_le (by linarith [hξ.1]) hξ.2.le).trans_eq (one_div _),
    (one_div _).symm.trans_le (one_div_le_one_div_of_le hxpos hξ.1.le)⟩

private lemma log_diff_antitone :
    AntitoneOn (fun x : ℝ ↦ Real.log (x + 1) - Real.log x) (Set.Ici 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 1)
    (fun x hx ↦ ((Real.continuousAt_log (by dsimp; have : (1 : ℝ) ≤ x := hx; linarith)).comp
      (continuous_id.add continuous_const).continuousAt).sub
      (Real.continuousAt_log (by have : (1 : ℝ) ≤ x := hx; linarith)) |>.continuousWithinAt)
    (fun x hx ↦ by
      rw [interior_Ici] at hx
      have h1 : HasDerivAt (fun y ↦ Real.log (y + 1)) ((x + 1)⁻¹ * 1) x :=
        (Real.hasDerivAt_log (by linarith [show (1 : ℝ) < x from hx])).comp x
          ((hasDerivAt_id x).add_const 1)
      have h2 : HasDerivAt Real.log x⁻¹ x :=
        Real.hasDerivAt_log (by linarith [show (1 : ℝ) < x from hx])
      exact (h1.sub h2).differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx1 : (1 : ℝ) < x := hx
  have hd := ((Real.hasDerivAt_log (by linarith : x + 1 ≠ 0)).comp x
    ((hasDerivAt_id x).add_const 1)).sub (Real.hasDerivAt_log (by linarith : x ≠ 0))
  have hd_eq : (fun y ↦ Real.log (y + 1) - Real.log y) =
      (Real.log ∘ fun x ↦ id x + 1) - Real.log := rfl
  rw [hd_eq, hd.deriv, mul_one, inv_sub_inv (by linarith) (by linarith)]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

private lemma norm_sum_Ioc_cpow_neg_I_kusmin_le {M N : ℕ} (hM : 1 ≤ M)
    (hN2M : N ≤ 2 * M) {t : ℝ} (ht : 1 ≤ |t|) (hMt : |t| ≤ (M : ℝ)) :
    ‖∑ n ∈ Finset.Ioc M N, (n : ℂ) ^ (-(t : ℂ) * I)‖ ≤ 30 * (M : ℝ) / |t| := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have htpos : 0 < |t| := by linarith
  have h2pi_pos : 0 < 2 * π := by positivity
  have hpi4 : π < 4 := Real.pi_lt_four
  have hpi2 : 2 < π := by linarith [Real.pi_gt_three]
  set f : ℕ → ℝ := fun n ↦ -(t / (2 * π)) * Real.log n
  have hconv : ∑ n ∈ Finset.Ioc M N, (n : ℂ) ^ (-(t : ℂ) * I) =
      ∑ n ∈ Finset.Ioc M N, CircleMethod.stdExp (f n) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hnne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [CircleMethod.stdExp_def, Complex.cpow_def_of_ne_zero hnne,
      ← Complex.ofReal_natCast, ← Complex.ofReal_log hnpos.le]
    dsimp only [f]
    congr 1; push_cast; field_simp [hpi_ne]
  rw [hconv]
  set θ : ℝ := |t| / (4 * π * (M : ℝ))
  have hθ_pos : 0 < θ := by positivity
  have hθ_le : θ ≤ 1 / 2 := by
    dsimp only [θ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hdiff_eq : ∀ m : ℕ, f (m + 1) - f m =
      -(t / (2 * π)) * (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) := fun m ↦ by
    dsimp only [f]; push_cast; ring
  have hkl : ‖∑ n ∈ Finset.Ioc M N, CircleMethod.stdExp (f n)‖ ≤ 1 + 1 / θ := by
    rcases le_or_gt 0 t with ht0 | ht0
    · have habs_t : |t| = t := abs_of_nonneg ht0
      have hc_nonpos : -(t / (2 * π)) ≤ 0 := by linarith [div_nonneg ht0 h2pi_pos.le]
      refine CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau (k := -1) hθ_pos hθ_le
        (fun n hn ↦ ?_) (Or.inl fun a ha b hb hab ↦ ?_)
      · obtain ⟨hMn1, hnN⟩ := Finset.mem_Ico.mp hn
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        obtain ⟨hlo, hhi⟩ := log_diff_mvt_bounds hn1
        have hn_ge_M : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
        have hn1_le_2M : (n : ℝ) + 1 ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 2 * M)
        have hinv_lo : 1 / (2 * (M : ℝ)) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) hn1_le_2M
        have hinv_hi : 1 / (n : ℝ) ≤ 1 / (M : ℝ) := one_div_le_one_div_of_le hMpos hn_ge_M
        have hneg_hi : -(t / (2 * π)) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) ≤ -θ := by
          have h1 : (t / (2 * π)) * (1 / (2 * (M : ℝ))) ≤
              (t / (2 * π)) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (hinv_lo.trans hlo) (by positivity)
          have h2 : (t / (2 * π)) * (1 / (2 * (M : ℝ))) = θ := by dsimp only [θ]; rw [habs_t]; ring
          linarith
        have hneg_lo : -(1 / 4 : ℝ) ≤
            -(t / (2 * π)) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) := by
          have h1 : (t / (2 * π)) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) ≤
              (t / (2 * π)) * (1 / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (hhi.trans hinv_hi) (by positivity)
          have h2 : (t / (2 * π)) * (1 / (M : ℝ)) ≤ 1 / 4 := by
            rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          linarith
        rw [hdiff_eq n]; push_cast; exact ⟨by linarith, by linarith⟩
      · simp only [Finset.mem_Ico] at ha hb
        have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
        have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
        rw [hdiff_eq a, hdiff_eq b]
        exact mul_le_mul_of_nonpos_left (log_diff_antitone ha1 hb1 (Nat.cast_le.mpr hab)) hc_nonpos
    · have habs_t : |t| = -t := abs_of_neg ht0
      have hc_nonneg : 0 ≤ -(t / (2 * π)) := by linarith [div_neg_of_neg_of_pos ht0 h2pi_pos]
      refine CircleMethod.norm_sum_Ioc_stdExp_le_kusminLandau (k := 0) hθ_pos hθ_le
        (fun n hn ↦ ?_) (Or.inr fun a ha b hb hab ↦ ?_)
      · obtain ⟨hMn1, hnN⟩ := Finset.mem_Ico.mp hn
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        obtain ⟨hlo, hhi⟩ := log_diff_mvt_bounds hn1
        have hn_ge_M : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
        have hn1_le_2M : (n : ℝ) + 1 ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 2 * M)
        have hinv_lo : 1 / (2 * (M : ℝ)) ≤ 1 / ((n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) hn1_le_2M
        have hinv_hi : 1 / (n : ℝ) ≤ 1 / (M : ℝ) := one_div_le_one_div_of_le hMpos hn_ge_M
        have hpos_lo : θ ≤ -(t / (2 * π)) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) := by
          have h1 : (|t| / (2 * π)) * (1 / (2 * (M : ℝ))) ≤
              (|t| / (2 * π)) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (hinv_lo.trans hlo) (by positivity)
          have h2 : (|t| / (2 * π)) * (1 / (2 * (M : ℝ))) = θ := by dsimp only [θ]; ring
          have h3 : -(t / (2 * π)) = |t| / (2 * π) := by rw [habs_t]; ring
          rw [h3]; linarith
        have hpos_hi : -(t / (2 * π)) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) ≤ 1 / 4 := by
          have h1 : (|t| / (2 * π)) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) ≤
              (|t| / (2 * π)) * (1 / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (hhi.trans hinv_hi) (by positivity)
          have h2 : (|t| / (2 * π)) * (1 / (M : ℝ)) ≤ 1 / 4 := by
            rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
          have h3 : -(t / (2 * π)) = |t| / (2 * π) := by rw [habs_t]; ring
          rw [h3]; linarith
        rw [hdiff_eq n]; push_cast; exact ⟨by linarith, by linarith⟩
      · simp only [Finset.mem_Ico] at ha hb
        have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
        have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
        rw [hdiff_eq a, hdiff_eq b]
        exact mul_le_mul_of_nonneg_left (log_diff_antitone ha1 hb1 (Nat.cast_le.mpr hab)) hc_nonneg
  refine hkl.trans ?_
  dsimp only [θ]
  rw [one_div_div]
  have h1 : 1 ≤ (M : ℝ) / |t| := by rw [le_div_iff₀ htpos]; linarith
  have h2 : 4 * π * (M : ℝ) / |t| ≤ 16 * ((M : ℝ) / |t|) := by
    calc 4 * π * (M : ℝ) / |t| = (4 * π) * ((M : ℝ) / |t|) := by ring
      _ ≤ 16 * ((M : ℝ) / |t|) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h3 : 30 * (M : ℝ) / |t| = 30 * ((M : ℝ) / |t|) := by ring
  linarith [h1, h2, h3]

private lemma cpow_neg_eq_rpow_mul_cpow_neg_I (s : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℂ) ^ (-s) = (((n : ℝ) ^ (-s.re) : ℝ) : ℂ) * ((n : ℂ) ^ (-(s.im : ℂ) * I)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : -s = (-s.re : ℂ) + (-(s.im : ℂ) * I) := by
    apply Complex.ext <;> simp
  rw [hexp, Complex.cpow_add _ _ hnne, ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
    Complex.ofReal_cpow hnpos.le]

private lemma sum_Ioc_cpow_neg_abel_identity (M N : ℕ) (hMN : M ≤ N) (s : ℂ) :
    ∑ n ∈ Finset.Ioc M N, (n : ℂ) ^ (-s) =
      (∑ n ∈ Finset.Ioc M N, (n : ℂ) ^ (-(s.im : ℂ) * I)) *
        (((N + 1 : ℝ) ^ (-s.re) : ℝ) : ℂ) +
      ∑ k ∈ Finset.Ioc M N,
        (∑ n ∈ Finset.Ioc M k, (n : ℂ) ^ (-(s.im : ℂ) * I)) *
          ((((k : ℝ) ^ (-s.re) - (k + 1 : ℝ) ^ (-s.re) : ℝ) : ℂ)) := by
  induction N, hMN using Nat.le_induction with
  | base => simp
  | succ k hMk ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), ih,
      Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega)]
    set S_k : ℂ := ∑ n ∈ Finset.Ioc M k, (n : ℂ) ^ (-(s.im : ℂ) * I)
    set a_k1 : ℂ := ((k + 1 : ℕ) : ℂ) ^ (-(s.im : ℂ) * I)
    have hSk1 : ∑ n ∈ Finset.Ioc M (k + 1), (n : ℂ) ^ (-(s.im : ℂ) * I) = S_k + a_k1 :=
      Finset.sum_Ioc_succ_top (by omega) _
    have hterm : ((k + 1 : ℕ) : ℂ) ^ (-s) = (((k + 1 : ℝ) ^ (-s.re) : ℝ) : ℂ) * a_k1 := by
      simpa [a_k1] using cpow_neg_eq_rpow_mul_cpow_neg_I s (by omega : 1 ≤ k + 1)
    have hk1_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_add_one k
    have hk2_cast : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
    rw [hterm, hSk1, hk1_cast, hk2_cast, Complex.ofReal_sub]
    ring

private lemma norm_sum_Ioc_cpow_neg_le_abel {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N)
    {s : ℂ} (hre : 0 ≤ s.re) {B : ℝ} (hB : 0 ≤ B)
    (hpartial : ∀ k ∈ Finset.Ioc M N,
      ‖∑ n ∈ Finset.Ioc M k, (n : ℂ) ^ (-(s.im : ℂ) * I)‖ ≤ B) :
    ‖∑ n ∈ Finset.Ioc M N, (n : ℂ) ^ (-s)‖ ≤ B * (M : ℝ) ^ (-s.re) := by
  have htelescope :
      ∑ k ∈ Finset.Ioc M N, ((k : ℝ) ^ (-s.re) - (k + 1 : ℝ) ^ (-s.re)) =
        (M + 1 : ℝ) ^ (-s.re) - (N + 1 : ℝ) ^ (-s.re) := by
    clear hpartial
    induction N, hMN using Nat.le_induction with
    | base => simp
    | succ m hMm ih =>
      rw [Finset.sum_Ioc_succ_top (by omega), ih]
      have hm1_cast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_add_one m
      have hm2_cast : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
      rw [hm1_cast, hm2_cast]
      ring
  rcases eq_or_lt_of_le hMN with rfl | hlt
  · simp only [le_refl, Finset.Ioc_eq_empty_of_le, Finset.sum_empty, norm_zero]
    positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [sum_Ioc_cpow_neg_abel_identity M N hMN s]
  have hdiff_nonneg : ∀ k ∈ Finset.Ioc M N, 0 ≤ (k : ℝ) ^ (-s.re) - (k + 1 : ℝ) ^ (-s.re) := by
    intro k hk
    have hk_gt : M < k := (Finset.mem_Ioc.mp hk).1
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : (k + 1 : ℝ) ^ (-s.re) ≤ (k : ℝ) ^ (-s.re) :=
      Real.rpow_le_rpow_of_nonpos hkpos (by linarith) (by linarith)
    linarith
  have hsum_bd :
      ‖∑ k ∈ Finset.Ioc M N,
          (∑ n ∈ Finset.Ioc M k, (n : ℂ) ^ (-(s.im : ℂ) * I)) *
            ((((k : ℝ) ^ (-s.re) - (k + 1 : ℝ) ^ (-s.re) : ℝ) : ℂ))‖ ≤
        B * ((M + 1 : ℝ) ^ (-s.re) - (N + 1 : ℝ) ^ (-s.re)) := by
    calc _ ≤ ∑ k ∈ Finset.Ioc M N,
            ‖(∑ n ∈ Finset.Ioc M k, (n : ℂ) ^ (-(s.im : ℂ) * I)) *
              ((((k : ℝ) ^ (-s.re) - (k + 1 : ℝ) ^ (-s.re) : ℝ) : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ioc M N, B * ((k : ℝ) ^ (-s.re) - (k + 1 : ℝ) ^ (-s.re)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hdiff_nonneg k hk)]
            exact mul_le_mul_of_nonneg_right (hpartial k hk) (hdiff_nonneg k hk)
      _ = B * ((M + 1 : ℝ) ^ (-s.re) - (N + 1 : ℝ) ^ (-s.re)) := by
            rw [← Finset.mul_sum, htelescope]
  have hlast_bd :
      ‖(∑ n ∈ Finset.Ioc M N, (n : ℂ) ^ (-(s.im : ℂ) * I)) *
          (((N + 1 : ℝ) ^ (-s.re) : ℝ) : ℂ)‖ ≤ B * (N + 1 : ℝ) ^ (-s.re) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    exact mul_le_mul_of_nonneg_right (hpartial N (Finset.right_mem_Ioc.mpr hlt))
      (Real.rpow_nonneg (by positivity) _)
  have hM1_le : (M + 1 : ℝ) ^ (-s.re) ≤ (M : ℝ) ^ (-s.re) :=
    Real.rpow_le_rpow_of_nonpos hMpos (by linarith) (by linarith)
  calc ‖_‖ ≤ ‖(∑ n ∈ Finset.Ioc M N, (n : ℂ) ^ (-(s.im : ℂ) * I)) *
            (((N + 1 : ℝ) ^ (-s.re) : ℝ) : ℂ)‖ +
          ‖∑ k ∈ Finset.Ioc M N,
            (∑ n ∈ Finset.Ioc M k, (n : ℂ) ^ (-(s.im : ℂ) * I)) *
              ((((k : ℝ) ^ (-s.re) - (k + 1 : ℝ) ^ (-s.re) : ℝ) : ℂ))‖ := norm_add_le _ _
    _ ≤ B * (N + 1 : ℝ) ^ (-s.re) +
          B * ((M + 1 : ℝ) ^ (-s.re) - (N + 1 : ℝ) ^ (-s.re)) := add_le_add hlast_bd hsum_bd
    _ = B * (M + 1 : ℝ) ^ (-s.re) := by ring
    _ ≤ B * (M : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_left hM1_le hB

/-- Remark `\eqref{eq:3.6}`: when `N ≥ T`, `1 ≤ |t| ≤ T`, `0 ≤ σ₀ ≤ 1`, and
`N ≤ M₁ ≤ M₂ ≤ 2 * N`, Abel summation and Kusmin--Landau yield
`‖∑ n ∈ Finset.Ioc M₁ M₂, n ^ (-s)‖ ≤ 60 * N ^ (1 - σ₀) / |t|`. -/
public theorem norm_sum_Ioc_cpow_neg_le_of_ge {N M₁ M₂ : ℕ} (hN : 1 ≤ N)
    (hNM₁ : N ≤ M₁) (hM₁M₂ : M₁ ≤ M₂) (hM₂ : M₂ ≤ 2 * N)
    {s : ℂ} (hσ₀ : 0 ≤ s.re) (hσ₁ : s.re ≤ 1)
    {T : ℝ} (ht_lo : 1 ≤ |s.im|) (ht_hi : |s.im| ≤ T) (hNT : T ≤ (N : ℝ)) :
    ‖∑ n ∈ Finset.Ioc M₁ M₂, (n : ℂ) ^ (-s)‖ ≤ 60 * (N : ℝ) ^ (1 - s.re) / |s.im| := by
  have ht_pos : 0 < |s.im| := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hM₁_1 : 1 ≤ M₁ := by omega
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁_1
  have hM₁_ge_t : |s.im| ≤ (M₁ : ℝ) := by
    have h1 : (N : ℝ) ≤ (M₁ : ℝ) := Nat.cast_le.mpr hNM₁
    linarith
  have habel := norm_sum_Ioc_cpow_neg_le_abel hM₁_1 hM₁M₂ hσ₀
    (B := 30 * (M₁ : ℝ) / |s.im|) (by positivity) fun m hm ↦ by
      obtain ⟨hMm, hmM₂⟩ := Finset.mem_Ioc.mp hm
      exact norm_sum_Ioc_cpow_neg_I_kusmin_le hM₁_1 (hmM₂.trans (by omega)) ht_lo hM₁_ge_t
  have hM₁_le_2N : (M₁ : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : M₁ ≤ 2 * N)
  have hM₁_pow : (M₁ : ℝ) ^ (1 - s.re) ≤ 2 * (N : ℝ) ^ (1 - s.re) := by
    calc (M₁ : ℝ) ^ (1 - s.re)
        ≤ (2 * (N : ℝ)) ^ (1 - s.re) := Real.rpow_le_rpow (by positivity) hM₁_le_2N (by linarith)
      _ = (2 : ℝ) ^ (1 - s.re) * (N : ℝ) ^ (1 - s.re) := Real.mul_rpow zero_le_two hN_pos.le
      _ ≤ 2 * (N : ℝ) ^ (1 - s.re) := by
          have h2 : (2 : ℝ) ^ (1 - s.re) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
          rw [Real.rpow_one] at h2
          exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hN_pos.le _)
  calc ‖∑ n ∈ Finset.Ioc M₁ M₂, (n : ℂ) ^ (-s)‖
      ≤ (30 * (M₁ : ℝ) / |s.im|) * (M₁ : ℝ) ^ (-s.re) := habel
    _ = 30 * ((M₁ : ℝ) ^ (1 : ℝ) * (M₁ : ℝ) ^ (-s.re)) / |s.im| := by
        rw [Real.rpow_one]; ring
    _ = 30 * (M₁ : ℝ) ^ (1 - s.re) / |s.im| := by
        rw [← Real.rpow_add hM₁_pos, sub_eq_add_neg]
    _ ≤ 30 * (2 * (N : ℝ) ^ (1 - s.re)) / |s.im| := by gcongr
    _ = 60 * (N : ℝ) ^ (1 - s.re) / |s.im| := by ring

/-! ### Section 3: Lemma 1 — Dashed Perron Sum (`\label{lem:1}`, `\eqref{eq:3.2}`) -/

/-- Pintz's dashed sum `∑'_{n ∈ [N₁, N₂]} n^{-s}` (`\eqref{eq:3.2}`), where boundary integer
terms `n = N₁` or `n = N₂` carry weight `1 / 2` (and degenerate `[m, m]` carries weight `0`). -/
public noncomputable def perronWeightedSum (N₁ N₂ : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc ⌈N₁⌉₊ ⌊N₂⌋₊,
    ((if (n : ℝ) = N₂ then (1 / 2 : ℂ) else 1) -
      (if (n : ℝ) = N₁ then (1 / 2 : ℂ) else 0)) * (n : ℂ) ^ (-s)

/-- Definitional expansion of `perronWeightedSum`. -/
public theorem perronWeightedSum_def (N₁ N₂ : ℝ) (s : ℂ) :
    perronWeightedSum N₁ N₂ s =
      ∑ n ∈ Finset.Icc ⌈N₁⌉₊ ⌊N₂⌋₊,
        ((if (n : ℝ) = N₂ then (1 / 2 : ℂ) else 1) -
          (if (n : ℝ) = N₁ then (1 / 2 : ℂ) else 0)) * (n : ℂ) ^ (-s) := by
  rfl

/-- For `N₁ < N₂`, `perronWeightedSum N₁ N₂ s` gives weight `1 / 2` to integer endpoints
`n = N₁` or `n = N₂` and weight `1` strictly inside `(N₁, N₂)` (`\eqref{eq:3.2}`). -/
public theorem perronWeightedSum_of_lt {N₁ N₂ : ℝ} (h : N₁ < N₂) (s : ℂ) :
    perronWeightedSum N₁ N₂ s =
      ∑ n ∈ Finset.Icc ⌈N₁⌉₊ ⌊N₂⌋₊,
        (if (n : ℝ) = N₁ ∨ (n : ℝ) = N₂ then (1 / 2 : ℂ) else 1) * (n : ℂ) ^ (-s) := by
  rw [perronWeightedSum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 1
  by_cases h1 : (n : ℝ) = N₁ <;> by_cases h2 : (n : ℝ) = N₂
  · exfalso; linarith
  · rw [ite_eq_right h2, ite_eq_left h1, ite_eq_left (Or.inl h1)]; ring
  · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left (Or.inr h2), sub_zero]
  · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right (not_or.mpr ⟨h1, h2⟩), sub_zero]

/-- At distinct integer endpoints `1 ≤ M₁ < M₂`, `perronWeightedSum M₁ M₂ s` equals
`(1 / 2) * M₁^{-s} + ∑_{M₁ < n < M₂} n^{-s} + (1 / 2) * M₂^{-s}` (`\eqref{eq:3.2}`). -/
public theorem perronWeightedSum_natCast {M₁ M₂ : ℕ} (_hM₁ : 1 ≤ M₁) (h : M₁ < M₂) (s : ℂ) :
    perronWeightedSum (M₁ : ℝ) (M₂ : ℝ) s =
      (1 / 2 : ℂ) * (M₁ : ℂ) ^ (-s) +
        (∑ n ∈ Finset.Ioo M₁ M₂, (n : ℂ) ^ (-s)) +
        (1 / 2 : ℂ) * (M₂ : ℂ) ^ (-s) := by
  rw [perronWeightedSum_of_lt (Nat.cast_lt.mpr h), Nat.ceil_natCast, Nat.floor_natCast]
  have h1 : Finset.Icc M₁ M₂ = insert M₁ (Finset.Ioc M₁ M₂) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
  have h2 : Finset.Ioc M₁ M₂ = insert M₂ (Finset.Ioo M₁ M₂) := by
    ext n; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp)]
  have hmid : ∑ x ∈ Finset.Ioo M₁ M₂,
      (if (x : ℝ) = (M₁ : ℝ) ∨ (x : ℝ) = (M₂ : ℝ) then (1 / 2 : ℂ) else 1) * (x : ℂ) ^ (-s) =
      ∑ x ∈ Finset.Ioo M₁ M₂, (x : ℂ) ^ (-s) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_Ioo] at hx
    have hne1 : (x : ℝ) ≠ (M₁ : ℝ) := Nat.cast_injective.ne (by omega)
    have hne2 : (x : ℝ) ≠ (M₂ : ℝ) := Nat.cast_injective.ne (by omega)
    rw [ite_eq_right (not_or.mpr ⟨hne1, hne2⟩), one_mul]
  rw [hmid, ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl)]
  ring

/-- At half-integer endpoints `N₁ = M₁ + 1/2` and `N₂ = M₂ + 1/2` (`1 ≤ M₁ ≤ M₂`),
`perronWeightedSum` equals the standard sum over `Finset.Ioc M₁ M₂`. -/
public theorem perronWeightedSum_half_int {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (s : ℂ) :
    perronWeightedSum ((M₁ : ℝ) + 1 / 2) ((M₂ : ℝ) + 1 / 2) s =
      ∑ n ∈ Finset.Ioc M₁ M₂, (n : ℂ) ^ (-s) := by
  have hceil : ⌈(M₁ : ℝ) + 1 / 2⌉₊ = M₁ + 1 := by
    rw [Nat.ceil_eq_iff (by omega)]
    push_cast
    exact ⟨by linarith, by linarith⟩
  have hfloor : ⌊(M₂ : ℝ) + 1 / 2⌋₊ = M₂ := by
    rw [Nat.floor_eq_iff (by positivity)]
    exact ⟨by linarith, by linarith⟩
  rw [perronWeightedSum_def, hceil, hfloor]
  have hset : Finset.Icc (M₁ + 1) M₂ = Finset.Ioc M₁ M₂ := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hset]
  refine Finset.sum_congr rfl fun n _hn ↦ ?_
  have hne1 : (n : ℝ) ≠ (M₁ : ℝ) + 1 / 2 := fun h1 ↦ by
    have : (2 * n : ℕ) = 2 * M₁ + 1 := by exact_mod_cast (by linarith : (2 : ℝ) * n = 2 * M₁ + 1)
    omega
  have hne2 : (n : ℝ) ≠ (M₂ : ℝ) + 1 / 2 := fun h2 ↦ by
    have : (2 * n : ℕ) = 2 * M₂ + 1 := by exact_mod_cast (by linarith : (2 : ℝ) * n = 2 * M₂ + 1)
    omega
  rw [ite_eq_right hne2, ite_eq_right hne1, sub_zero, one_mul]

/-! ### Section 4: Smoothed Perron Kernel (`\eqref{eq:3.3}`–`\eqref{eq:3.4}`) -/

/-- Integrated Perron kernel over unit intervals `[M₁, M₁ + 1]` and `[M₂, M₂ + 1]`:
`(((M₂ + 1)^{w + 1} - M₂^{w + 1}) - ((M₁ + 1)^{w + 1} - M₁^{w + 1})) / (w * (w + 1))`. -/
public noncomputable def smoothedPerronKernel (M₁ M₂ : ℕ) (w : ℂ) : ℂ :=
  (((((M₂ : ℝ) + 1 : ℝ) : ℂ) ^ (w + 1) - ((M₂ : ℂ) ^ (w + 1))) -
    ((((M₁ : ℝ) + 1 : ℝ) : ℂ) ^ (w + 1) - ((M₁ : ℂ) ^ (w + 1)))) / (w * (w + 1))

/-- Uniform quadratic lower bound
`u ^ 2 + R ^ 2 ≤ 2 * ‖((u : ℂ) + (R : ℂ) * I) * ((u : ℂ) + 1 + (R : ℂ) * I)‖`
for all `u : ℝ` and `R ≥ 2`. -/
public theorem sq_add_sq_le_two_mul_norm_mul_add_one (u R : ℝ) (hR : 2 ≤ R) :
    u ^ 2 + R ^ 2 ≤ 2 * ‖((u : ℂ) + (R : ℂ) * I) * ((u : ℂ) + 1 + (R : ℂ) * I)‖ := by
  have h1 : ‖(u : ℂ) + (R : ℂ) * I‖ ^ 2 = u ^ 2 + R ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have h2 : ‖(u : ℂ) + 1 + (R : ℂ) * I‖ ^ 2 = (u + 1) ^ 2 + R ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hR_sq : 4 ≤ R ^ 2 := by nlinarith
  have hprod : (u ^ 2 + R ^ 2) ^ 2 ≤
      4 * (‖(u : ℂ) + (R : ℂ) * I‖ * ‖(u : ℂ) + 1 + (R : ℂ) * I‖) ^ 2 := by
    rw [mul_pow, h1, h2]
    by_cases hu : |u| ≤ 2
    · have hu_sq : u ^ 2 ≤ 4 := by
        have h := (sq_le_sq₀ (abs_nonneg u) zero_le_two).mpr hu
        norm_num at h
        exact h
      nlinarith [sq_nonneg (u + 1), hR_sq]
    · push Not at hu
      rcases le_or_gt 0 u with hu0 | hu0
      · have : 2 < u := by rwa [abs_of_nonneg hu0] at hu
        nlinarith
      · have : u < -2 := by have := abs_of_neg hu0; linarith
        nlinarith
  rw [norm_mul]
  have hnonneg :
      0 ≤ 2 * (‖(u : ℂ) + (R : ℂ) * I‖ * ‖(u : ℂ) + 1 + (R : ℂ) * I‖) := by positivity
  nlinarith [sq_nonneg
    (2 * (‖(u : ℂ) + (R : ℂ) * I‖ * ‖(u : ℂ) + 1 + (R : ℂ) * I‖) - (u ^ 2 + R ^ 2))]

end Papers.arxiv_2310_04544

