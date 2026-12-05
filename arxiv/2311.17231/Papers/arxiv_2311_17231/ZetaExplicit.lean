module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meher Elijah Lippmann, Kevin J. McGown,
   "The counting function for Elkies primes", arXiv:2311.17231,
   https://arxiv.org/abs/2311.17231, DOI: https://doi.org/10.1016/j.jnt.2024.12.009. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17231.Defs

import PaperLib.NumberTheory.LSeries.Uncompleted
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Basic
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import TauCeti.NumberTheory.LSeries.CompletedRiemannZeta

/-!
# Riesz-Weighted Explicit Formula for the Riemann Zeta Function (Lemma 1)

Establishes absolute summability of the nontrivial-zero sum
`∑' ρ : ℂ, (zetaNontrivialZeroOrder ρ : ℂ) * X ^ ρ / (ρ * (ρ + 1))` and proves the exact
Riesz-weighted explicit formula for `weightedPsiZeta X` (`X > 1`) by shifting the vertical
integral of `-logDeriv riemannZeta s * (X ^ s / (s * (s + 1)))` from `Re s = 2` to
`Re s = -(2 N + 1 / 2)` and letting `N → ∞`.

## Main declarations

* `summable_zetaNontrivialZero_cpow_div`: absolute summability of
  `ρ ↦ (zetaNontrivialZeroOrder ρ : ℂ) * X ^ ρ / (ρ * (ρ + 1))` over `ℂ` for every `X > 0`.
* `weightedPsiZeta_explicit_formula`: exact Riesz-weighted explicit formula for
  `weightedPsiZeta X` for every `X > 1`.

## Source correspondence

* `arXiv:2311.17231`, `elkies_primes_paper_to_submit_AMS.tex`: Appendix, Lemma 1
  (`\label{L:explicit}`, first equation, lines 619--633; proof lines 676--731).

## Formalization notes

* Line 620 states `X ≥ 1`, whereas `log (1 - 1 / X ^ 2)` and `log (1 + 2 / (X - 1))` are singular
  at `X = 1`; the formula is formalized on its intended domain `X > 1`. Line 631 has a minor
  typographical lowercase `x` in `-1 / (2 x)` for `-1 / (2 X)`.
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ArithmeticFunction LSeries.notation

namespace Papers.arxiv_2311_17231

/-! ### 1. Absolute Summability of the Nontrivial-Zero Sum -/

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] {s : Finset α}
    {g : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion g, f b ≤ ∑ a ∈ s, ∑ b ∈ g a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun := Finset.sum_union_inter (s₁ := g a) (s₂ := s.biUnion g) (f := f)
    have hnn : 0 ≤ ∑ b ∈ g a ∩ s.biUnion g, f b := Finset.sum_nonneg fun b _ ↦ hf b
    linarith

private lemma mem_strip_and_eq_zero_of_zetaNontrivialZeroOrder_ne_zero {ρ : ℂ}
    (h : zetaNontrivialZeroOrder ρ ≠ 0) :
    riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 := by
  rw [zetaNontrivialZeroOrder_def] at h
  have hstrip : 0 < ρ.re ∧ ρ.re < 1 := by by_contra hc; exact h (by simp [hc])
  rw [ite_eq_left hstrip] at h
  have hρ1 : ρ ≠ 1 := fun h1 ↦ by rw [h1, one_re] at hstrip; linarith [hstrip.2]
  refine ⟨?_, hstrip.1, hstrip.2⟩
  by_contra hnz
  exact h (RiemannZeta.zetaZeroOrder_eq_zero_iff.mpr
    (mt (RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mp hnz))

private lemma summable_log_add_two_div_sq :
    Summable fun k : ℕ ↦ Real.log ((k : ℝ) + 2) / ((k : ℝ) ^ 2) := by
  have h32 : Summable fun k : ℕ ↦ 4 * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left _
  refine Summable.of_nonneg_of_le (fun k ↦ div_nonneg (Real.log_nonneg (by
    linarith [Nat.cast_nonneg (α := ℝ) k])) (sq_nonneg _)) (fun k ↦ ?_) h32
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hlog3 : Real.log 3 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num),
        show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
      nlinarith [Real.exp_one_gt_d9]
    have hlogk : Real.log ((k : ℝ) + 2) ≤ 4 * (k : ℝ) ^ (1 / 2 : ℝ) := by
      have hrt : 1 ≤ (k : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
      have hlt := Real.log_le_rpow_div hk_pos.le (by norm_num : (0 : ℝ) < 1 / 2)
      calc Real.log ((k : ℝ) + 2) ≤ Real.log (3 * (k : ℝ)) :=
            Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 3 + Real.log (k : ℝ) := Real.log_mul (by norm_num) hk_pos.ne'
        _ ≤ 4 * (k : ℝ) ^ (1 / 2 : ℝ) := by linarith
    calc Real.log ((k : ℝ) + 2) / (k : ℝ) ^ 2
        ≤ (4 * (k : ℝ) ^ (1 / 2 : ℝ)) / (k : ℝ) ^ 2 := by gcongr
      _ = 4 * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          rw [mul_div_assoc, ← Real.rpow_two (k : ℝ), ← Real.rpow_sub hk_pos,
            ← Real.rpow_neg hk_pos.le]; norm_num

/-- Absolute summability of `(zetaNontrivialZeroOrder ρ : ℂ) * X ^ ρ / (ρ * (ρ + 1))` over all
complex numbers `ρ` for every `X > 0`. -/
theorem summable_zetaNontrivialZero_cpow_div {X : ℝ} (hX : 0 < X) :
    Summable fun ρ : ℂ ↦ (zetaNontrivialZeroOrder ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1)) := by
  classical
  obtain ⟨C, hC, hcnt⟩ := RiemannZeta.exists_zetaZeroCount_unit_strip_le
  set f : ℂ → ℂ := fun ρ ↦ (zetaNontrivialZeroOrder ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1))
  set B₀ : Finset ℂ := RiemannZeta.zetaZerosInBox 0 1
  set S₀ : ℝ := ∑ ρ ∈ B₀, ‖f ρ‖
  set M_X : ℝ := max 1 X
  have hMX_pos : 0 < M_X := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set S_tail : ℝ := ∑' k : ℕ, Real.log ((k : ℝ) + 2) / ((k : ℝ) ^ 2)
  refine Summable.of_norm (summable_of_sum_le (fun _ ↦ norm_nonneg _)
    (c := S₀ + C * M_X * S_tail) fun u ↦ ?_)
  set K : ℕ := u.sup fun ρ ↦ ⌈|ρ.im|⌉₊
  set band : ℕ → Finset ℂ := fun k ↦
    RiemannZeta.zetaZerosInBox 0 ((k : ℝ) + 1) \ RiemannZeta.zetaZerosInBox 0 (k : ℝ)
  set U : Finset ℂ := B₀ ∪ (Finset.Icc 1 K).biUnion band
  have hu_le : ∑ ρ ∈ u, ‖f ρ‖ ≤ ∑ ρ ∈ U, ‖f ρ‖ := by
    calc ∑ ρ ∈ u, ‖f ρ‖ = ∑ ρ ∈ u.filter (fun ρ ↦ f ρ ≠ 0), ‖f ρ‖ := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun ρ _ ↦ by by_cases h : f ρ = 0 <;> simp [h]
      _ ≤ ∑ ρ ∈ U, ‖f ρ‖ := Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ ↦ by
          obtain ⟨hρu, hfρ⟩ := Finset.mem_filter.mp hρ
          obtain ⟨hζρ, hre0, hre1⟩ := mem_strip_and_eq_zero_of_zetaNontrivialZeroOrder_ne_zero
            (ρ := ρ) (fun h0 ↦ hfρ (by simp [f, h0]))
          by_cases him1 : |ρ.im| ≤ 1
          · exact Finset.mem_union_left _ (RiemannZeta.mem_zetaZerosInBox.mpr
              ⟨hζρ, hre0.le, hre1.le, him1⟩)
          · push Not at him1
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
            set m : ℕ := ⌈|ρ.im|⌉₊
            have hm2 : 2 ≤ m := by
              have h1lt : 1 < m := Nat.lt_ceil.mpr (by exact_mod_cast him1)
              omega
            set k : ℕ := m - 1
            have hk_pos : 1 ≤ k := by omega
            have hk_le_K : k ≤ K :=
              (Nat.sub_le m 1).trans (Finset.le_sup (f := fun z : ℂ ↦ ⌈|z.im|⌉₊) hρu)
            refine ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le_K⟩, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
            · have hm_eq : (k : ℝ) + 1 = (m : ℝ) := by exact_mod_cast (by omega : k + 1 = m)
              exact RiemannZeta.mem_zetaZerosInBox.mpr
                ⟨hζρ, hre0.le, hre1.le, by rw [hm_eq]; exact Nat.le_ceil _⟩
            · intro hmem
              have hle : |ρ.im| ≤ (k : ℝ) := (RiemannZeta.mem_zetaZerosInBox.mp hmem).2.2.2
              have hm_le : m ≤ k := Nat.ceil_le.mpr hle
              omega)
        (fun _ _ _ ↦ norm_nonneg _)
  have hpow_bd : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → ‖(X : ℂ) ^ ρ‖ ≤ M_X := fun ρ h0 h1 ↦ by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX]
    rcases le_or_gt X 1 with hX1 | hX1
    · exact (Real.rpow_le_one hX.le hX1 h0.le).trans (le_max_left _ _)
    · exact ((Real.rpow_le_rpow_of_exponent_le hX1.le h1.le).trans_eq
        (Real.rpow_one X)).trans (le_max_right _ _)
  have hband_bd : ∀ k : ℕ, 1 ≤ k →
      ∑ ρ ∈ band k, ‖f ρ‖ ≤ C * M_X * (Real.log ((k : ℝ) + 2) / (k : ℝ) ^ 2) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hterm_le : ∀ ρ ∈ band k,
        ‖f ρ‖ ≤ (RiemannZeta.zetaZeroOrder ρ : ℝ) * (M_X / (k : ℝ) ^ 2) := by
      intro ρ hρ
      obtain ⟨hρ_hi, hρ_not⟩ := Finset.mem_sdiff.mp hρ
      obtain ⟨hre0, hre1⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ_hi
      obtain ⟨hζρ, hlo, hhi, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ_hi
      have hk_le : (k : ℝ) ≤ |ρ.im| := by
        by_contra hlt; push Not at hlt
        exact hρ_not (RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζρ, hlo, hhi, hlt.le⟩)
      have hden : (k : ℝ) ^ 2 ≤ ‖ρ * (ρ + 1)‖ := by
        rw [norm_mul, sq]
        exact mul_le_mul (hk_le.trans (Complex.abs_im_le_norm ρ))
          (hk_le.trans (by simpa using Complex.abs_im_le_norm (ρ + 1)))
          hk_pos.le (norm_nonneg _)
      dsimp only [f]
      rw [zetaNontrivialZeroOrder_def, ite_eq_left ⟨hre0, hre1⟩, norm_div, norm_mul,
        Complex.norm_natCast, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div₀ hMX_pos.le (hpow_bd ρ hre0 hre1) (sq_pos_of_pos hk_pos) hden)
        (Nat.cast_nonneg _)
    have hsub : RiemannZeta.zetaZerosInBox 0 (k : ℝ) ⊆
        RiemannZeta.zetaZerosInBox 0 ((k : ℝ) + 1) := fun ρ hρ ↦ by
      obtain ⟨hζ, hlo, hhi, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
      exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, by linarith⟩
    have hsum_ord_eq : ∑ ρ ∈ band k, RiemannZeta.zetaZeroOrder ρ =
        RiemannZeta.zetaZeroCount 0 ((k : ℝ) + 1) - RiemannZeta.zetaZeroCount 0 (k : ℝ) := by
      have hadd : (∑ ρ ∈ band k, RiemannZeta.zetaZeroOrder ρ) +
          RiemannZeta.zetaZeroCount 0 (k : ℝ) =
          RiemannZeta.zetaZeroCount 0 ((k : ℝ) + 1) :=
        Finset.sum_sdiff (f := RiemannZeta.zetaZeroOrder) hsub
      omega
    have hsum_ord : ((∑ ρ ∈ band k, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) ≤
        C * Real.log ((k : ℝ) + 2) := by
      rw [hsum_ord_eq]
      exact (hcnt (k : ℝ) hk_pos.le).trans_eq (by ring)
    calc ∑ ρ ∈ band k, ‖f ρ‖
        ≤ ∑ ρ ∈ band k, (RiemannZeta.zetaZeroOrder ρ : ℝ) * (M_X / (k : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm_le
      _ = ((∑ ρ ∈ band k, RiemannZeta.zetaZeroOrder ρ : ℕ) : ℝ) * (M_X / (k : ℝ) ^ 2) := by
          rw [← Finset.sum_mul]; push_cast; rfl
      _ ≤ (C * Real.log ((k : ℝ) + 2)) * (M_X / (k : ℝ) ^ 2) := by gcongr
      _ = C * M_X * (Real.log ((k : ℝ) + 2) / (k : ℝ) ^ 2) := by ring
  have hbi_le : ∑ ρ ∈ (Finset.Icc 1 K).biUnion band, ‖f ρ‖ ≤ C * M_X * S_tail :=
    calc ∑ ρ ∈ (Finset.Icc 1 K).biUnion band, ‖f ρ‖
        ≤ ∑ k ∈ Finset.Icc 1 K, ∑ ρ ∈ band k, ‖f ρ‖ :=
          sum_biUnion_le_of_nonneg fun _ ↦ norm_nonneg _
      _ ≤ ∑ k ∈ Finset.Icc 1 K, C * M_X * (Real.log ((k : ℝ) + 2) / (k : ℝ) ^ 2) :=
          Finset.sum_le_sum fun k hk ↦ hband_bd k (Finset.mem_Icc.mp hk).1
      _ = C * M_X * ∑ k ∈ Finset.Icc 1 K, Real.log ((k : ℝ) + 2) / (k : ℝ) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ C * M_X * S_tail := by
          gcongr
          exact summable_log_add_two_div_sq.sum_le_tsum (Finset.Icc 1 K) fun k _ ↦
            div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])) (sq_nonneg _)
  have hU_le : ∑ ρ ∈ U, ‖f ρ‖ ≤ S₀ + ∑ ρ ∈ (Finset.Icc 1 K).biUnion band, ‖f ρ‖ := by
    have := Finset.sum_union_inter (s₁ := B₀) (s₂ := (Finset.Icc 1 K).biUnion band)
      (f := fun ρ ↦ ‖f ρ‖)
    have hnn : 0 ≤ ∑ ρ ∈ B₀ ∩ (Finset.Icc 1 K).biUnion band, ‖f ρ‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp only [U, S₀]; linarith
  linarith

private lemma tendsto_sum_zetaZerosInBox_riesz {X : ℝ} (hX : 0 < X)
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun N : ℕ ↦ ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (T N),
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1)))
      atTop (𝓝 (∑' ρ : ℂ, (zetaNontrivialZeroOrder ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1)))) := by
  classical
  set f : ℂ → ℂ := fun ρ ↦ (zetaNontrivialZeroOrder ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.mp (summable_zetaNontrivialZero_cpow_div hX).hasSum ε hε
  set M : ℝ := ((s₀.sup fun ρ ↦ ⌈|ρ.im|⌉₊ : ℕ) : ℝ)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hT.eventually_ge_atTop M)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  set S : Finset ℂ := RiemannZeta.zetaZerosInBox 0 (T N)
  have hcongr : ∑ ρ ∈ S,
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1)) =
      ∑ ρ ∈ S ∪ s₀, f ρ := by
    have h1 : ∑ ρ ∈ S,
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1)) =
        ∑ ρ ∈ S, f ρ := Finset.sum_congr rfl fun ρ hρ ↦ by
      obtain ⟨h0, h1⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
      simp [f, zetaNontrivialZeroOrder_def, h0, h1]
    rw [h1]
    refine Finset.sum_subset Finset.subset_union_left fun ρ hρu hρnotS ↦ ?_
    have hρs₀ : ρ ∈ s₀ := (Finset.mem_union.mp hρu).resolve_left hρnotS
    by_contra hfρ
    obtain ⟨hζρ, hre0, hre1⟩ := mem_strip_and_eq_zero_of_zetaNontrivialZeroOrder_ne_zero
      (ρ := ρ) (fun h0 ↦ hfρ (by simp [f, h0]))
    have him_le : |ρ.im| ≤ T N :=
      (Nat.le_ceil |ρ.im|).trans <|
        ((Nat.cast_le (α := ℝ)).mpr (Finset.le_sup (f := fun z : ℂ ↦ ⌈|z.im|⌉₊) hρs₀)).trans
          (hN₀ N hN)
    exact hρnotS (RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζρ, hre0.le, hre1.le, him_le⟩)
  rw [hcongr]
  exact hs₀ (S ∪ s₀) Finset.subset_union_right

/-! ### 2. Uniform Left Half-Plane Bound on `logDeriv riemannZeta` -/

private lemma summable_vonMangoldt_div_rpow {c : ℝ} (hc1 : 1 < c) :
    Summable fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ c :=
  (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (c : ℂ)) (by simpa)).norm.congr
    fun n ↦ by
      rw [LSeries.norm_term_eq]
      rcases eq_or_ne n 0 with rfl | hn
      · simp [ArithmeticFunction.map_zero]
      · simp [hn, Complex.norm_real, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

private lemma norm_logDeriv_riemannZeta_le_of_le_re {c : ℝ} (hc1 : 1 < c) {w : ℂ}
    (hw : c ≤ w.re) :
    ‖logDeriv riemannZeta w‖ ≤ ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ c := by
  have hw1 : 1 < w.re := hc1.trans_le hw
  have hld : -logDeriv riemannZeta w = LSeries ↗Λ w := by
    rw [logDeriv_apply, ← neg_div,
      ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hw1]
  rw [← norm_neg, hld, LSeries]
  have hsum_w := (ArithmeticFunction.LSeriesSummable_vonMangoldt hw1).norm
  refine (norm_tsum_le_tsum_norm hsum_w).trans
    (hsum_w.tsum_le_tsum (fun n ↦ ?_) (summable_vonMangoldt_div_rpow hc1))
  rw [LSeries.norm_term_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ArithmeticFunction.map_zero]
  · simp only [hn.ne', ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hw)

private lemma one_eighth_le_abs_sin_real {θ : ℝ}
    (hθ : ∀ k : ℤ, π / 16 ≤ |θ - (k : ℝ) * π|) :
    (1 / 8 : ℝ) ≤ |Real.sin θ| := by
  set k : ℤ := round (θ / π)
  set r : ℝ := θ - (k : ℝ) * π
  have hr_abs : |r| ≤ π / 2 := by
    have h := abs_sub_round (θ / π)
    rw [show r = (θ / π - (k : ℝ)) * π by dsimp only [r, k]; field_simp [Real.pi_ne_zero],
      abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
  rw [show θ = r + (k : ℝ) * π by dsimp only [r]; ring, Real.sin_add_int_mul_pi, abs_mul,
    show |((-1 : ℝ) ^ k)| = 1 by
      rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · rw [hm, show m + m = 2 * m by ring, zpow_mul]; norm_num
      · rw [hm, zpow_add₀ (by norm_num), zpow_mul]; norm_num,
    one_mul, show |Real.sin r| = Real.sin |r| by
      rcases le_or_gt 0 r with hr | hr
      · rw [abs_of_nonneg hr, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hr
          (by linarith [abs_of_nonneg hr ▸ hr_abs, Real.pi_pos]))]
      · rw [abs_of_neg hr, Real.sin_neg, abs_of_nonpos (by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -r) (by linarith)
            (by linarith [abs_of_neg hr ▸ hr_abs, Real.pi_pos])
          rw [Real.sin_neg] at this; linarith)]]
  calc (1 / 8 : ℝ) = (2 / π) * (π / 16) := by field_simp [Real.pi_ne_zero]; ring
    _ ≤ (2 / π) * |r| := by gcongr; exact hθ k
    _ ≤ Real.sin |r| := Real.mul_le_sin (abs_nonneg r) hr_abs

private lemma norm_cos_div_sin_le {z : ℂ}
    (hz : ∀ k : ℤ, π / 8 ≤ ‖z - (k : ℂ) * π‖) :
    Complex.sin z ≠ 0 ∧ ‖Complex.cos z / Complex.sin z‖ ≤ 9 := by
  set a : ℝ := z.re; set b : ℝ := z.im
  have hz_eq : z = (a : ℂ) + (b : ℂ) * I := (Complex.re_add_im z).symm
  have hnorm_sin_sq : ‖Complex.sin z‖ ^ 2 = (Real.sin a) ^ 2 + (Real.sinh b) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, show Complex.sin z =
      (Real.sin a * Real.cosh b : ℝ) + (Real.cos a * Real.sinh b : ℝ) * I by
      rw [hz_eq, Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]; push_cast; ring]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    nlinarith [Real.cosh_sq b, Real.sin_sq_add_cos_sq a]
  have hnorm_cos_sq : ‖Complex.cos z‖ ^ 2 = (Real.cos a) ^ 2 + (Real.sinh b) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, show Complex.cos z =
      (Real.cos a * Real.cosh b : ℝ) + (-(Real.sin a * Real.sinh b) : ℝ) * I by
      rw [hz_eq, Complex.cos_add, Complex.sin_mul_I, Complex.cos_mul_I, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]; push_cast; ring]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    nlinarith [Real.cosh_sq b, Real.sin_sq_add_cos_sq a]
  have hsinh_ge : |b| ≤ |Real.sinh b| := by
    rcases le_or_gt 0 b with hb | hb
    · rw [abs_of_nonneg hb, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hb)]
      exact Real.self_le_sinh_iff.mpr hb
    · rw [abs_of_neg hb, abs_of_nonpos (Real.sinh_nonpos_iff.mpr hb.le), ← Real.sinh_neg]
      exact Real.self_le_sinh_iff.mpr (by linarith)
  have hsin_lb : (1 / 8 : ℝ) ^ 2 ≤ ‖Complex.sin z‖ ^ 2 := by
    by_cases hb : 1 / 8 ≤ |b|
    · have : (1 / 8 : ℝ) ^ 2 ≤ (Real.sinh b) ^ 2 := by rw [← sq_abs (Real.sinh b)]; nlinarith
      linarith [sq_nonneg (Real.sin a)]
    · push Not at hb
      have hsin_a := one_eighth_le_abs_sin_real (θ := a) fun k ↦ by
        have htri : ‖z - (k : ℂ) * π‖ ≤ |a - (k : ℝ) * π| + |b| := by
          rw [show z - (k : ℂ) * π = ((a - (k : ℝ) * π : ℝ) : ℂ) + (b : ℂ) * I by
            rw [hz_eq]; push_cast; ring]
          exact (norm_add_le _ _).trans_eq (by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              Complex.norm_I, mul_one])
        linarith [hz k, Real.two_le_pi]
      have : (1 / 8 : ℝ) ^ 2 ≤ (Real.sin a) ^ 2 := by rw [← sq_abs (Real.sin a)]; nlinarith
      linarith [sq_nonneg (Real.sinh b)]
  have hsin_ne : Complex.sin z ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hsin_lb; norm_num at hsin_lb
  refine ⟨hsin_ne, ?_⟩
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hsin_ne)]
  have hcos_le : ‖Complex.cos z‖ ^ 2 ≤ 81 * ‖Complex.sin z‖ ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq a, sq_nonneg (Real.sin a)]
  nlinarith [norm_nonneg (Complex.cos z), norm_nonneg (Complex.sin z)]

private lemma exists_norm_logDeriv_riemannZeta_left_halfPlane_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, z.re ≤ -1 / 2 →
      (∀ n : ℕ, (1 / 4 : ℝ) ≤ ‖z + (n : ℂ)‖) →
      ‖logDeriv riemannZeta z‖ ≤ C * Real.log (‖z‖ + 4) := by
  set C_dir : ℝ := ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)
  have hC_dir_nn : 0 ≤ C_dir :=
    tsum_nonneg fun n ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  set C_abs : ℝ := 2 + (5 + π) + 9 * (π / 2) + C_dir
  refine ⟨C_abs / Real.log 2 + 1, by positivity, fun z hz_re hdist ↦ ?_⟩
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  set w : ℂ := 1 - z
  have hw_re : (3 / 2 : ℝ) ≤ w.re := by simp [w]; linarith
  have hw_pos : 0 < w.re := by linarith
  have hw_norm_ge : (3 / 2 : ℝ) ≤ ‖w‖ :=
    hw_re.trans ((le_abs_self w.re).trans (Complex.abs_re_le_norm w))
  have hw_norm_le : ‖w‖ ≤ ‖z‖ + 4 :=
    (norm_sub_le (1 : ℂ) z).trans (by rw [norm_one]; linarith)
  have hζw_ne : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge : Real.log 2 ≤ Real.log (‖z‖ + 4) :=
    Real.log_le_log zero_lt_two (by linarith [norm_nonneg z])
  have hz_int : ∀ k : ℤ, (1 / 4 : ℝ) ≤ ‖z - (k : ℂ)‖ := fun k ↦ by
    rcases le_or_gt k 0 with hk | hk
    · lift (-k) to ℕ using (by omega) with n hn
      rw [show (k : ℂ) = -(n : ℂ) by exact_mod_cast (by omega : k = -(n : ℤ)), sub_neg_eq_add]
      exact hdist n
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hre := Complex.abs_re_le_norm (z - (k : ℂ))
      rw [show (z - (k : ℂ)).re = z.re - (k : ℝ) by simp,
        abs_of_neg (by linarith : z.re - (k : ℝ) < 0)] at hre; linarith
  have hw_not_int : ∀ k : ℤ, w ≠ (k : ℂ) := fun k hk ↦ by
    have hge := hz_int (1 - k)
    have h0 : z - ((1 - k : ℤ) : ℂ) = 0 := by
      dsimp only [w] at hk; push_cast; linear_combination -hk
    rw [h0, norm_zero] at hge; norm_num at hge
  have hfe : -logDeriv riemannZeta z =
      logDeriv riemannZeta w - Complex.log (2 * (π : ℂ)) + Complex.digamma w -
        (π : ℂ) / 2 * Complex.tan ((π : ℂ) * w / 2) := by
    have h := logDeriv_riemannZeta_one_sub hw_not_int hζw_ne
    rw [show (1 : ℂ) - w = z by dsimp only [w]; ring] at h
    linear_combination -h
  have hlog2pi : ‖Complex.log (2 * (π : ℂ))‖ ≤ 2 := by
    rw [show 2 * (π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_log h2pi_pos.le,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by linarith [Real.two_le_pi]))]
    rw [Real.log_le_iff_le_exp h2pi_pos,
      show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
    nlinarith [Real.exp_one_gt_d9, Real.pi_lt_d2]
  have hdig_bd : ‖Complex.digamma w‖ ≤ Real.log (‖z‖ + 4) + (5 + π) := by
    have harg_le : |w.arg| ≤ π - π / 2 := by
      linarith [Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_pos)]
    have hsect := Complex.norm_digamma_sub_log_le_of_abs_arg_le
      (by positivity : (0 : ℝ) < π / 2) (by linarith [Real.pi_pos]) harg_le
    rw [Real.cos_pi_div_two, sub_zero, one_pow, div_one] at hsect
    have hsect' : ‖Complex.digamma w - Complex.log w‖ ≤ 5 :=
      hsect.trans ((div_le_iff₀ (by linarith : (0 : ℝ) < ‖w‖)).mpr (by linarith))
    have hlogw : ‖Complex.log w‖ ≤ Real.log ‖w‖ + π :=
      (Complex.norm_le_abs_re_add_abs_im _).trans
        (by rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg (by linarith))]
            linarith [abs_le.mpr ⟨(Complex.neg_pi_lt_arg w).le, Complex.arg_le_pi w⟩])
    have hlogw_le := Real.log_le_log (by linarith) hw_norm_le
    have htri := norm_add_le (Complex.digamma w - Complex.log w) (Complex.log w)
    rw [sub_add_cancel] at htri; linarith
  have hL_bd : ‖logDeriv riemannZeta w‖ ≤ C_dir :=
    norm_logDeriv_riemannZeta_le_of_le_re (by norm_num) hw_re
  have htan_bd : ‖(π : ℂ) / 2 * Complex.tan ((π : ℂ) * w / 2)‖ ≤ 9 * (π / 2) := by
    obtain ⟨_, hcot_le⟩ := norm_cos_div_sin_le (z := (π : ℂ) * w / 2 - (π : ℂ) / 2) fun k ↦ by
      rw [show ((π : ℂ) * w / 2 - (π : ℂ) / 2) - (k : ℂ) * π =
          -((π : ℂ) / 2) * (z - ((-2 * k : ℤ) : ℂ)) by dsimp only [w]; push_cast; ring,
        norm_mul, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_ofNat]
      exact (by ring : π / 8 = (π / 2) * (1 / 4)).trans_le
        (mul_le_mul_of_nonneg_left (hz_int (-2 * k)) (by positivity))
    rw [Complex.tan_eq_sin_div_cos, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_ofNat,
      show Complex.sin ((π : ℂ) * w / 2) = Complex.cos ((π : ℂ) * w / 2 - (π : ℂ) / 2) from
        (Complex.cos_sub_pi_div_two _).symm,
      show Complex.cos ((π : ℂ) * w / 2) = -Complex.sin ((π : ℂ) * w / 2 - (π : ℂ) / 2) by
        rw [Complex.sin_sub_pi_div_two]; ring,
      div_neg, norm_neg]
    nlinarith [Real.pi_pos]
  rw [← norm_neg (logDeriv riemannZeta z), hfe]
  have h1 := norm_sub_le
    (logDeriv riemannZeta w - Complex.log (2 * (π : ℂ)) + Complex.digamma w)
    ((π : ℂ) / 2 * Complex.tan ((π : ℂ) * w / 2))
  have h2 := norm_add_le (logDeriv riemannZeta w - Complex.log (2 * (π : ℂ))) (Complex.digamma w)
  have h3 := norm_sub_le (logDeriv riemannZeta w) (Complex.log (2 * (π : ℂ)))
  have hC_nn : 0 ≤ C_abs := by dsimp only [C_abs]; positivity
  have hmul : C_abs ≤ C_abs * (Real.log (‖z‖ + 4) / Real.log 2) :=
    (mul_one C_abs).symm.trans_le (mul_le_mul_of_nonneg_left ((one_le_div hlog2).mpr hlog_ge) hC_nn)
  dsimp only [C_abs] at hmul ⊢
  linarith [show Real.log (‖z‖ + 4) +
      (2 + (5 + π) + 9 * (π / 2) + C_dir) * (Real.log (‖z‖ + 4) / Real.log 2) =
    ((2 + (5 + π) + 9 * (π / 2) + C_dir) / Real.log 2 + 1) * Real.log (‖z‖ + 4) by ring]

/-! ### 3. Meromorphy, Exact Residues, and Trivial-Zero Series Limit -/

private noncomputable def zetaRieszIntegrand (X : ℝ) (s : ℂ) : ℂ :=
  -logDeriv riemannZeta s * ((X : ℂ) ^ s / (s * (s + 1)))

private lemma analyticAt_ofReal_cpow {X : ℝ} (hX : 0 < X) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ (X : ℂ) ^ z) s :=
  (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
    (Or.inl (ofReal_ne_zero.mpr hX.ne'))).analyticAt s

private lemma meromorphicAt_zetaRieszIntegrand {X : ℝ} (hX : 0 < X) (s : ℂ) :
    MeromorphicAt (zetaRieszIntegrand X) s := by
  have hmζ : MeromorphicAt riemannZeta s := TauCeti.meromorphic_riemannZeta s
  have hmLD : MeromorphicAt (logDeriv riemannZeta) s := by
    rw [show logDeriv riemannZeta = fun z ↦ deriv riemannZeta z / riemannZeta z from
      funext (logDeriv_apply _)]
    exact hmζ.deriv.div hmζ
  exact hmLD.neg.mul ((analyticAt_ofReal_cpow hX s).meromorphicAt.div
    (analyticAt_id.mul (analyticAt_id.add analyticAt_const)).meromorphicAt)

private lemma meromorphicOrderAt_riemannZeta_eq_of_ne_one {ρ : ℂ} (hρ1 : ρ ≠ 1) :
    meromorphicOrderAt riemannZeta ρ = ((RiemannZeta.zetaZeroOrder ρ : ℤ) : WithTop ℤ) := by
  have hev : riemannZeta =ᶠ[𝓝[≠] ρ] fun z ↦ (z - 1)⁻¹ * riemannZeta₁ z := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hρ1)] with z hz
    exact riemannZeta_eq_inv_sub_mul hz
  have hinv_an : AnalyticAt ℂ (fun z : ℂ ↦ (z - 1)⁻¹) ρ :=
    (analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hρ1)
  have hinv_ord : meromorphicOrderAt (fun z : ℂ ↦ (z - 1)⁻¹) ρ = 0 := by
    rw [hinv_an.meromorphicOrderAt_eq,
      hinv_an.analyticOrderAt_eq_zero.mpr (inv_ne_zero (sub_ne_zero.mpr hρ1))]
    rfl
  rw [meromorphicOrderAt_congr hev,
    fun_meromorphicOrderAt_mul hinv_an.meromorphicAt
      (RiemannZeta.analyticAt_riemannZeta₁ ρ).meromorphicAt,
    hinv_ord, zero_add, RiemannZeta.meromorphicOrderAt_riemannZeta₁_eq]

private lemma residue_zetaRieszIntegrand_of_ne {X : ℝ} (hX : 0 < X) {ρ : ℂ}
    (hρ0 : ρ ≠ 0) (hρm1 : ρ ≠ -1) (hρ1 : ρ ≠ 1) :
    TauCeti.Contour.residue (zetaRieszIntegrand X) ρ =
      -(RiemannZeta.zetaZeroOrder ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1)) := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_zetaRieszIntegrand hX ρ) ?_
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ := TauCeti.Contour.logDeriv_eventuallyEq_principalPart
    (TauCeti.meromorphic_riemannZeta ρ) (meromorphicOrderAt_riemannZeta_eq_of_ne_one hρ1)
  have hρ1' : ρ + 1 ≠ 0 := fun h ↦ hρm1 (by linear_combination h)
  have hf_cont : ContinuousAt (fun z : ℂ ↦
      (-((RiemannZeta.zetaZeroOrder ρ : ℂ) + (z - ρ) * logDeriv g z)) *
        ((X : ℂ) ^ z / (z * (z + 1)))) ρ :=
    (continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul
      (AnalyticAt.logDeriv hg_an hg_ne).continuousAt)).neg.mul
      ((analyticAt_ofReal_cpow hX ρ).continuousAt.div
        (continuousAt_id.mul (continuousAt_id.add continuousAt_const)) (mul_ne_zero hρ0 hρ1'))
  have hlim : Tendsto (fun z : ℂ ↦
      (-((RiemannZeta.zetaZeroOrder ρ : ℂ) + (z - ρ) * logDeriv g z)) *
        ((X : ℂ) ^ z / (z * (z + 1)))) (𝓝[≠] ρ)
      (𝓝 (-(RiemannZeta.zetaZeroOrder ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1)))) :=
    (hf_cont.tendsto.mono_left nhdsWithin_le_nhds).trans (le_of_eq (congrArg 𝓝 (by ring)))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hgerm] with z (hzρ : z ≠ ρ) hgz
  dsimp only [zetaRieszIntegrand]
  rw [show logDeriv riemannZeta z =
      (RiemannZeta.zetaZeroOrder ρ : ℂ) * (z - ρ)⁻¹ + logDeriv g z by
    simpa only [Int.cast_natCast] using hgz]
  field_simp [sub_ne_zero.mpr hzρ]

private lemma residue_zetaRieszIntegrand_one {X : ℝ} (hX : 0 < X) :
    TauCeti.Contour.residue (zetaRieszIntegrand X) 1 = (X : ℂ) / 2 := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_zetaRieszIntegrand hX 1) ?_
  have hord1 : meromorphicOrderAt riemannZeta 1 = ((-1 : ℤ) : WithTop ℤ) := by
    have hev : riemannZeta =ᶠ[𝓝[≠] (1 : ℂ)]
        PaperLib.LSeries.lFunction TauCeti.LFunctions.riemannZetaData := by
      filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 1)
      exact (PaperLib.LSeries.riemannZetaData_lFunction_eq_of_ne_one hz).symm
    rw [meromorphicOrderAt_congr hev,
      PaperLib.LSeries.meromorphicOrderAt_riemannZetaData_lFunction_one]
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ := TauCeti.Contour.logDeriv_eventuallyEq_principalPart
    (TauCeti.meromorphic_riemannZeta 1) hord1
  have hf_cont : ContinuousAt (fun z : ℂ ↦
      ((1 : ℂ) - (z - 1) * logDeriv g z) * ((X : ℂ) ^ z / (z * (z + 1)))) 1 :=
    (continuousAt_const.sub ((continuousAt_id.sub continuousAt_const).mul
      (AnalyticAt.logDeriv hg_an hg_ne).continuousAt)).mul
      ((analyticAt_ofReal_cpow hX 1).continuousAt.div
        (continuousAt_id.mul (continuousAt_id.add continuousAt_const)) (by norm_num))
  have hlim : Tendsto (fun z : ℂ ↦
      ((1 : ℂ) - (z - 1) * logDeriv g z) * ((X : ℂ) ^ z / (z * (z + 1)))) (𝓝[≠] 1)
      (𝓝 ((X : ℂ) / 2)) :=
    (hf_cont.tendsto.mono_left nhdsWithin_le_nhds).trans
      (le_of_eq (congrArg 𝓝 (by simp [Complex.cpow_one]; ring)))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hgerm] with z (hz1 : z ≠ 1) hgz
  dsimp only [zetaRieszIntegrand]
  rw [show logDeriv riemannZeta z = -(z - 1)⁻¹ + logDeriv g z by
    simpa only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] using hgz]
  field_simp [sub_ne_zero.mpr hz1]; ring

private lemma residue_zetaRieszIntegrand_zero {X : ℝ} (hX : 0 < X) :
    TauCeti.Contour.residue (zetaRieszIntegrand X) 0 = -logDeriv riemannZeta 0 := by
  have hζ0 : riemannZeta 0 ≠ 0 := by rw [riemannZeta_zero]; norm_num
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_zetaRieszIntegrand hX 0) ?_
  have hcont : ContinuousAt
      (fun z : ℂ ↦ -logDeriv riemannZeta z * ((X : ℂ) ^ z / (z + 1))) 0 :=
    (AnalyticAt.logDeriv
      (analyticOn_riemannZeta 0 zero_ne_one) hζ0).neg.continuousAt.mul
      ((analyticAt_ofReal_cpow hX 0).continuousAt.div
        (continuousAt_id.add continuousAt_const) (by norm_num))
  refine (show Tendsto (fun z : ℂ ↦ -logDeriv riemannZeta z * ((X : ℂ) ^ z / (z + 1)))
      (𝓝[≠] 0) (𝓝 (-logDeriv riemannZeta 0)) by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  dsimp only [zetaRieszIntegrand]; simp only [sub_zero]; field_simp [hz]

private lemma riemannZeta_neg_one_ne_zero : riemannZeta (-1) ≠ 0 := fun h0 ↦ by
  obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos (by simp : (-1 : ℂ).re ≤ 0)).mp h0
  have hre := congrArg Complex.re hn
  simp only [neg_re, one_re, mul_re, re_ofNat, add_re, natCast_re, add_im, natCast_im,
    one_im, add_zero, mul_zero, sub_zero] at hre
  have : (2 * (n + 1) : ℕ) = 1 := by exact_mod_cast (by linarith : 2 * ((n : ℝ) + 1) = 1)
  omega

private lemma residue_zetaRieszIntegrand_neg_one {X : ℝ} (hX : 0 < X) :
    TauCeti.Contour.residue (zetaRieszIntegrand X) (-1) =
      (1 / (X : ℂ)) * logDeriv riemannZeta (-1) := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_zetaRieszIntegrand hX (-1)) ?_
  have hcont : ContinuousAt (fun z : ℂ ↦ -logDeriv riemannZeta z * ((X : ℂ) ^ z / z)) (-1) :=
    (AnalyticAt.logDeriv
      (analyticOn_riemannZeta (-1) (by norm_num)) riemannZeta_neg_one_ne_zero).neg.continuousAt.mul
      ((analyticAt_ofReal_cpow hX (-1)).continuousAt.div continuousAt_id (by norm_num))
  have hlim : Tendsto (fun z : ℂ ↦ -logDeriv riemannZeta z * ((X : ℂ) ^ z / z))
      (𝓝[≠] (-1 : ℂ)) (𝓝 ((1 / (X : ℂ)) * logDeriv riemannZeta (-1))) :=
    (hcont.tendsto.mono_left nhdsWithin_le_nhds).trans
      (le_of_eq (congrArg 𝓝 (by rw [Complex.cpow_neg_one]; ring)))
  refine hlim.congr' ?_
  have hne0 : ∀ᶠ z : ℂ in 𝓝[≠] (-1 : ℂ), z ≠ 0 :=
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (-1 : ℂ) ≠ 0))
  filter_upwards [self_mem_nhdsWithin, hne0] with z (hz : z ≠ -1) hz0
  have hz1 : z + 1 ≠ 0 := fun h ↦ hz (by linear_combination h)
  dsimp only [zetaRieszIntegrand]; rw [sub_neg_eq_add]; field_simp [hz0, hz1]

private lemma zetaZeroOrder_neg_two_mul_add_one (j : ℕ) :
    RiemannZeta.zetaZeroOrder (-(2 * ((j + 1 : ℕ) : ℂ))) = 1 := by
  set s : ℂ := -(2 * ((j + 1 : ℕ) : ℂ))
  have hs1 : s ≠ 1 := fun h ↦ by
    have hre : s.re = -(2 * ((j : ℝ) + 1)) := by simp [s]
    rw [h, one_re] at hre; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hev : riemannZeta =ᶠ[𝓝 s]
      PaperLib.LSeries.lFunction TauCeti.LFunctions.riemannZetaData := by
    filter_upwards [isOpen_ne.mem_nhds hs1] with z hz
    exact (PaperLib.LSeries.riemannZetaData_lFunction_eq_of_ne_one hz).symm
  have han : AnalyticAt ℂ (PaperLib.LSeries.lFunction TauCeti.LFunctions.riemannZetaData) s :=
    (analyticOn_riemannZeta s hs1).congr hev
  have hord_eq : meromorphicOrderAt riemannZeta s = ((1 : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_congr (hev.filter_mono nhdsWithin_le_nhds), han.meromorphicOrderAt_eq,
      show s = -(2 * ((j : ℂ) + 1)) by dsimp only [s]; push_cast; ring,
      PaperLib.LSeries.analyticOrderAt_riemannZetaData_lFunction_neg_two_mul_add_one j]
    rfl
  rw [meromorphicOrderAt_riemannZeta_eq_of_ne_one hs1] at hord_eq
  exact Int.ofNat.inj (WithTop.coe_inj.mp hord_eq)

private lemma residue_zetaRieszIntegrand_neg_two_mul_add_one {X : ℝ} (hX : 0 < X) (j : ℕ) :
    TauCeti.Contour.residue (zetaRieszIntegrand X) (-(2 * ((j + 1 : ℕ) : ℂ))) =
      (((X⁻¹) ^ (2 * j + 2) / (2 * (j : ℝ) + 2) -
        X⁻¹ * ((X⁻¹) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) : ℝ) : ℂ) := by
  set s : ℂ := -(2 * ((j + 1 : ℕ) : ℂ))
  have hs_re : s.re = -(2 * ((j : ℝ) + 1)) := by simp [s]
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs_re; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hsm1 : s ≠ -1 := fun h ↦ by
    rw [h, neg_re, one_re] at hs_re; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_re] at hs_re; linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [residue_zetaRieszIntegrand_of_ne hX hs0 hsm1 hs1, zetaZeroOrder_neg_two_mul_add_one j,
    show s = -((2 * j + 2 : ℕ) : ℂ) by dsimp only [s]; push_cast; ring,
    Complex.cpow_neg, Complex.cpow_natCast, ← inv_pow]
  push_cast
  have hd1 : 2 * (j : ℂ) + 2 ≠ 0 := by exact_mod_cast (by positivity : 2 * (j : ℝ) + 2 ≠ 0)
  have hd2 : 2 * (j : ℂ) + 1 ≠ 0 := by exact_mod_cast (by positivity : 2 * (j : ℝ) + 1 ≠ 0)
  rw [show -(2 * (j : ℂ) + 2) + 1 = -(2 * (j : ℂ) + 1) by ring,
    show (X : ℂ)⁻¹ ^ (2 * j + 2) = (X : ℂ)⁻¹ * (X : ℂ)⁻¹ ^ (2 * j + 1) by rw [pow_succ']]
  field_simp [hd1, hd2]; ring

private noncomputable def trivZeroFinset (N : ℕ) : Finset ℂ := by
  classical
  exact (Finset.range N).image (fun j : ℕ ↦ -(2 * ((j + 1 : ℕ) : ℂ)))

private lemma tendsto_sum_even_pow_div {X : ℝ} (hX : 1 < X) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (X⁻¹) ^ (2 * j + 2) / (2 * (j : ℝ) + 2))
      atTop (𝓝 (-(1 / 2 : ℝ) * Real.log (1 - 1 / X ^ 2))) := by
  have hX_pos : 0 < X := by linarith
  have habs : |(1 / X ^ 2 : ℝ)| < 1 := by
    rw [abs_of_pos (by positivity)]
    exact (div_lt_one (by positivity)).mpr (by nlinarith)
  have hsum := ((Real.hasSum_pow_div_log_of_abs_lt_one habs).tendsto_sum_nat).const_mul (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) * (-Real.log (1 - 1 / X ^ 2)) =
    -(1 / 2 : ℝ) * Real.log (1 - 1 / X ^ 2) by ring] at hsum
  refine hsum.congr fun N ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show 2 * j + 2 = 2 * (j + 1) by omega, pow_mul, inv_pow, ← one_div]
  have hden : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hden]

private lemma tendsto_sum_odd_pow_div {X : ℝ} (hX : 1 < X) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.range N, (X⁻¹) ^ (2 * j + 1) / (2 * (j : ℝ) + 1))
      atTop (𝓝 ((1 / 2 : ℝ) * Real.log (1 + 2 / (X - 1)))) := by
  have hX_pos : 0 < X := by linarith
  have hXm1_pos : 0 < X - 1 := by linarith
  have habs : |X⁻¹| < 1 := by
    rw [abs_of_pos (inv_pos.mpr hX_pos)]; exact inv_lt_one_of_one_lt₀ hX
  have hpos := (Real.hasSum_pow_div_log_of_abs_lt_one habs).tendsto_sum_nat
  have hneg :=
    (Real.hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_neg] : |-X⁻¹| < 1)).tendsto_sum_nat
  have hmul2 : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have hpair : ∀ (a : ℝ) (N : ℕ), ∑ i ∈ Finset.range (2 * N), a ^ (i + 1) / ((i : ℝ) + 1) =
      (∑ j ∈ Finset.range N, a ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) +
        (∑ j ∈ Finset.range N, a ^ (2 * j + 2) / (2 * (j : ℝ) + 2)) := fun a N ↦ by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]; push_cast; ring
  have hcomb := ((hpos.comp hmul2).sub (hneg.comp hmul2)).const_mul (1 / 2 : ℝ)
  have hlog_eq : (1 / 2 : ℝ) * (-Real.log (1 - X⁻¹) - -Real.log (1 - -X⁻¹)) =
      (1 / 2 : ℝ) * Real.log (1 + 2 / (X - 1)) := by
    have h1m : 0 < 1 - X⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hX)
    have h1p : 0 < 1 + X⁻¹ := by positivity
    rw [sub_neg_eq_add, sub_neg_eq_add, ← sub_eq_neg_add, ← Real.log_div h1p.ne' h1m.ne',
      show (1 + X⁻¹) / (1 - X⁻¹) = 1 + 2 / (X - 1) by
        field_simp [hX_pos.ne', hXm1_pos.ne']; ring]
  rw [hlog_eq] at hcomb
  refine hcomb.congr fun N ↦ ?_
  dsimp only [Function.comp_apply]
  rw [hpair X⁻¹ N, hpair (-X⁻¹) N]
  have ho : ∀ j : ℕ, (-X⁻¹) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) =
      -((X⁻¹) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) := fun j ↦ by rw [Odd.neg_pow ⟨j, rfl⟩]; ring
  have he : ∀ j : ℕ, (-X⁻¹) ^ (2 * j + 2) / (2 * (j : ℝ) + 2) =
      (X⁻¹) ^ (2 * j + 2) / (2 * (j : ℝ) + 2) := fun j ↦ by rw [Even.neg_pow ⟨j + 1, by omega⟩]
  simp_rw [ho, he, Finset.sum_neg_distrib]; ring

private lemma tendsto_sum_trivZeroFinset {X : ℝ} (hX : 1 < X) :
    Tendsto (fun N : ℕ ↦ ∑ s ∈ trivZeroFinset N,
        TauCeti.Contour.residue (zetaRieszIntegrand X) s)
      atTop (𝓝 (-(1 / 2 : ℂ) * (Real.log (1 - 1 / X ^ 2) : ℂ) -
        (1 / (2 * (X : ℂ))) * (Real.log (1 + 2 / (X - 1)) : ℂ))) := by
  classical
  have hX_pos : 0 < X := by linarith
  have hterm : ∀ N : ℕ, ∑ s ∈ trivZeroFinset N,
        TauCeti.Contour.residue (zetaRieszIntegrand X) s =
      (((∑ j ∈ Finset.range N, (X⁻¹) ^ (2 * j + 2) / (2 * (j : ℝ) + 2)) -
        X⁻¹ * ∑ j ∈ Finset.range N, (X⁻¹) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) : ℝ) : ℂ) := by
    intro N
    unfold trivZeroFinset
    rw [Finset.sum_image (fun a _ b _ hab ↦ by
      have hre : (-(2 * ((a + 1 : ℕ) : ℂ))).re = (-(2 * ((b + 1 : ℕ) : ℂ))).re :=
        congrArg Complex.re hab
      simp only [neg_re, mul_re, re_ofNat, im_ofNat, Nat.cast_add, Nat.cast_one, add_re,
        natCast_re, one_re, zero_mul, sub_zero] at hre
      exact_mod_cast (by linarith : (a : ℝ) = b)),
      Finset.mul_sum, ← Finset.sum_sub_distrib, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ residue_zetaRieszIntegrand_neg_two_mul_add_one hX_pos j
  simp_rw [hterm]
  have hlim_r := (tendsto_sum_even_pow_div hX).sub ((tendsto_sum_odd_pow_div hX).const_mul X⁻¹)
  refine ((Complex.continuous_ofReal.tendsto _).comp hlim_r).trans (le_of_eq (congrArg 𝓝 ?_))
  push_cast
  have hXne : (X : ℂ) ≠ 0 := ofReal_ne_zero.mpr hX_pos.ne'
  field_simp [hXne]

/-! ### 4. Contour Shift on `R_N = [-(2 N + 1 / 2), 2] × [-T_N, T_N]` and Main Formula -/

private lemma integrable_zetaRieszIntegrand_vertical_two {X : ℝ} (hX : 0 < X) :
    Integrable fun t : ℝ ↦ zetaRieszIntegrand X ((2 : ℂ) + (t : ℂ) * I) := by
  set M₂ : ℝ := max 1 (∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (2 : ℝ))
  refine (integrable_inv_one_add_sq.const_mul (M₂ * X ^ 2)).mono' ?_
    (Filter.Eventually.of_forall fun t ↦ ?_)
  · have hline : Continuous (fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * I) := by fun_prop
    have hLD_cont : Continuous (fun t : ℝ ↦ logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun t ↦ by
        have hne1 : (2 : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
          have := congrArg Complex.re h; simp at this
        have hζ_ne : riemannZeta ((2 : ℂ) + (t : ℂ) * I) ≠ 0 :=
          riemannZeta_ne_zero_of_one_le_re (by simp)
        exact (AnalyticAt.logDeriv
          (analyticOn_riemannZeta _ hne1) hζ_ne).continuousAt.comp
          (f := fun u : ℝ ↦ (2 : ℂ) + (u : ℂ) * I) hline.continuousAt
    exact (hLD_cont.neg.mul ((hline.const_cpow (Or.inl (ofReal_ne_zero.mpr hX.ne'))).div
      (hline.mul (hline.add continuous_const)) fun t ↦ mul_ne_zero
        (fun h ↦ by have := congrArg Complex.re h; simp at this)
        (fun h ↦ by have := congrArg Complex.re h; simp at this; norm_num at this))
      ).aestronglyMeasurable
  · set s : ℂ := (2 : ℂ) + (t : ℂ) * I
    have hLD : ‖-logDeriv riemannZeta s‖ ≤ M₂ := by
      rw [norm_neg]
      exact (norm_logDeriv_riemannZeta_le_of_le_re (by norm_num : (1 : ℝ) < 2)
        (by simp [s])).trans (le_max_right _ _)
    have hden : 1 + t ^ 2 ≤ ‖s * (s + 1)‖ := by
      have hs_sq : ‖s‖ ^ 2 = 4 + t ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; ring
      have hs1_sq : ‖s + 1‖ ^ 2 = 9 + t ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [s]; ring
      have hle : ‖s‖ ≤ ‖s + 1‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hs_sq, hs1_sq]; linarith)
      have h4 : 4 + t ^ 2 ≤ ‖s * (s + 1)‖ := by
        rw [norm_mul, ← hs_sq, sq]; exact mul_le_mul_of_nonneg_left hle (norm_nonneg s)
      linarith
    have hpow : ‖(X : ℂ) ^ s‖ = X ^ 2 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX, show s.re = 2 by simp [s], Real.rpow_two]
    dsimp only [zetaRieszIntegrand]
    rw [norm_mul, norm_div, hpow, ← div_eq_mul_inv]
    exact (mul_le_mul hLD (div_le_div_of_nonneg_left (sq_nonneg X) (by positivity) hden)
      (by positivity) (by positivity)).trans_eq (by ring)

private lemma rect_contour_shift_zeta {X T' : ℝ} (hX : 0 < X) (hT' : 0 < T')
    (hno_zero : ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ T') {N : ℕ} (hN : 1 ≤ N) :
    let F := zetaRieszIntegrand X
    let a : ℝ := -(2 * (N : ℝ) + 1 / 2)
    ((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T')..T', F ((2 : ℂ) + (t : ℂ) * I)) =
      ((TauCeti.Contour.residue F 1 + TauCeti.Contour.residue F 0 +
          TauCeti.Contour.residue F (-1) +
          ∑ s ∈ trivZeroFinset N, TauCeti.Contour.residue F s) -
        ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1))) +
      (2 * (π : ℂ) * I)⁻¹ *
        ((∫ σ in a..2, F ((σ : ℂ) + (T' : ℂ) * I)) -
         (∫ σ in a..2, F ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)) +
         I * ∫ t in (-T')..T', F ((a : ℂ) + (t : ℂ) * I)) := by
  classical
  set F := zetaRieszIntegrand X
  set a : ℝ := -(2 * (N : ℝ) + 1 / 2)
  have hN_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have ha_lt_m1 : a < -1 := by dsimp only [a]; linarith
  set z_bl : ℂ := (a : ℂ) + ((-T' : ℝ) : ℂ) * I
  set w_tr : ℂ := (2 : ℂ) + (T' : ℂ) * I
  obtain ⟨hz_re, hz_im, hw_re, hw_im⟩ :
      z_bl.re = a ∧ z_bl.im = -T' ∧ w_tr.re = 2 ∧ w_tr.im = T' := by simp [z_bl, w_tr]
  set U : Set ℂ := Set.Ioo (-(2 * (N : ℝ) + 1)) 3 ×ℂ Set.Ioo (-(T' + 1)) (T' + 1)
  have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ U := fun s hs ↦ by
    rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im,
      Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hs
    exact ⟨⟨by dsimp only [a] at hs; linarith [hs.1.1], by linarith [hs.1.2]⟩,
      ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩⟩
  set S_extra : Finset ℂ := trivZeroFinset N
  set S_triv : Finset ℂ := insert 1 (insert 0 (insert (-1) S_extra))
  set S_nontriv : Finset ℂ := RiemannZeta.zetaZerosInBox 0 (T' + 1)
  set S_all : Finset ℂ := S_triv ∪ S_nontriv
  have hextra_in : ∀ s ∈ S_extra, a < s.re ∧ s.re ≤ -2 ∧ s.im = 0 := fun s hs ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
    have hjN : (j : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j + 1 ≤ N)
    exact ⟨by simp [a]; linarith, by simp, by simp⟩
  have htriv_in : ∀ s ∈ S_triv, a < s.re ∧ s.re ≤ 1 ∧ s.im = 0 ∧ ¬(0 < s.re ∧ s.re < 1) := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs1
    · exact ⟨by simp; linarith, by simp, one_im, by simp⟩
    · rcases Finset.mem_insert.mp hs1 with rfl | hs0
      · exact ⟨by simp; linarith, by simp, zero_im, by simp⟩
      · rcases Finset.mem_insert.mp hs0 with rfl | hse
        · exact ⟨by simp [ha_lt_m1], by simp, by simp, by simp⟩
        · have h := hextra_in s hse
          exact ⟨h.1, by linarith [h.2.1], h.2.2, fun hc ↦ by linarith [h.2.1, hc.1]⟩
  have hdisj : Disjoint S_triv S_nontriv := Finset.disjoint_left.mpr fun s h1 h2 ↦
    (htriv_in s h1).2.2.2 (RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl h2)
  have h1_not : (1 : ℂ) ∉ insert 0 (insert (-1 : ℂ) S_extra) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨by norm_num, by norm_num, fun h ↦ by
      have := (hextra_in 1 h).2.1; simp at this; norm_num at this⟩
  have h0_not : (0 : ℂ) ∉ insert (-1 : ℂ) S_extra := by
    rw [Finset.mem_insert, not_or]
    exact ⟨by norm_num, fun h ↦ by have := (hextra_in 0 h).2.1; simp at this; norm_num at this⟩
  have hm1_not : (-1 : ℂ) ∉ S_extra := fun h ↦ by
    have := (hextra_in (-1) h).2.1; simp at this
  have hF_diff : DifferentiableOn ℂ F (U \ (S_all : Set ℂ)) := fun s ⟨hsU, hsS⟩ ↦ by
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hsU
    have hs1 : s ≠ 1 := fun h ↦ hsS <| Finset.mem_coe.mpr <| Finset.mem_union_left _ <|
      by rw [h]; exact Finset.mem_insert_self _ _
    have hs0 : s ≠ 0 := fun h ↦ hsS <| Finset.mem_coe.mpr <| Finset.mem_union_left _ <|
      by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hsp1 : s + 1 ≠ 0 := fun h ↦ hsS <| Finset.mem_coe.mpr <| Finset.mem_union_left _ <| by
      rw [show s = -1 by linear_combination h]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hζs : riemannZeta s ≠ 0 := fun h0 ↦ hsS <| Finset.mem_coe.mpr <| by
      by_cases hre1 : 1 ≤ s.re
      · exact absurd h0 (riemannZeta_ne_zero_of_one_le_re hre1)
      · push Not at hre1
        by_cases hre0 : 0 < s.re
        · exact Finset.mem_union_right _ (RiemannZeta.mem_zetaZerosInBox.mpr
            ⟨h0, hre0.le, hre1.le, abs_le.mpr ⟨hsU.2.1.le, hsU.2.2.le⟩⟩)
        · push Not at hre0
          obtain ⟨j, hj⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos hre0).mp h0
          refine Finset.mem_union_left _ (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_))))
          have hre := hsU.1.1; rw [hj] at hre
          simp only [neg_mul, neg_re, mul_re, re_ofNat, im_ofNat, add_re, natCast_re, one_re,
            add_im, natCast_im, one_im, add_zero, mul_zero, sub_zero] at hre
          have hj_lt : j < N := by exact_mod_cast (by linarith : (j : ℝ) < (N : ℝ))
          exact ⟨j, Finset.mem_range.mpr hj_lt, by rw [hj]; push_cast; ring⟩
    exact ((AnalyticAt.logDeriv
      (analyticOn_riemannZeta s hs1) hζs).differentiableAt.neg.mul
      ((analyticAt_ofReal_cpow hX s).differentiableAt.div
        (differentiableAt_id.mul (differentiableAt_id.add_const 1))
        (mul_ne_zero hs0 hsp1))).differentiableWithinAt
  have hfront_off : ∀ s ∈ frontier (Complex.Rectangle z_bl w_tr), s ∉ (S_all : Set ℂ) := by
    intro s hs hmem
    rw [Complex.frontier_rectangle z_bl w_tr, hz_re, hw_re, hz_im, hw_im,
      Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hs
    simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_Icc] at hs
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hmem) with htriv | hnt
    · obtain ⟨hre_lo, hre_hi, him0, _⟩ := htriv_in s htriv
      rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
    · obtain ⟨hζ, _, _, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hnt
      obtain ⟨hgt0, hlt1⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hnt
      rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
      · exact hno_zero s hζ (by rw [him, abs_neg, abs_of_pos hT'])
      · exact hno_zero s hζ (by rw [him, abs_of_pos hT'])
      · linarith
      · linarith
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous
    (isOpen_Ioo.reProdIm isOpen_Ioo) hF_diff
    (fun s _ _ ↦ meromorphicAt_zetaRieszIntegrand hX s)
    (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr)
    (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t)) (by simp)
    (fun t _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier t))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
  set R_rhs : ℂ := (TauCeti.Contour.residue F 1 + TauCeti.Contour.residue F 0 +
      TauCeti.Contour.residue F (-1) + ∑ s ∈ S_extra, TauCeti.Contour.residue F s) -
    ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
      (RiemannZeta.zetaZeroOrder ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1))
  have hsum_res : ∑ s ∈ S_all,
      TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s *
        TauCeti.Contour.residue F s = R_rhs := by
    rw [Finset.sum_union hdisj]
    have htriv_sum : ∑ s ∈ S_triv,
        TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s *
          TauCeti.Contour.residue F s =
        TauCeti.Contour.residue F 1 + TauCeti.Contour.residue F 0 +
          TauCeti.Contour.residue F (-1) + ∑ s ∈ S_extra, TauCeti.Contour.residue F s := by
      rw [Finset.sum_congr rfl fun s hs ↦ by
        obtain ⟨h1, h2, h3, _⟩ := htriv_in s hs
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
          rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im, h3]
          exact ⟨⟨h1, by linarith⟩, ⟨by linarith, by linarith⟩⟩), one_mul],
        Finset.sum_insert h1_not, Finset.sum_insert h0_not, Finset.sum_insert hm1_not]; ring
    have hsub_box : RiemannZeta.zetaZerosInBox 0 T' ⊆ S_nontriv := fun ρ hρ ↦ by
      obtain ⟨hζ, hlo, hhi, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
      exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, by linarith⟩
    have hsum_zeros : ∑ ρ ∈ S_nontriv,
        TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 ρ *
          TauCeti.Contour.residue F ρ =
        ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          -((RiemannZeta.zetaZeroOrder ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1))) := by
      rw [← Finset.sum_subset hsub_box]
      · refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
        obtain ⟨hζ, _, _, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
        obtain ⟨hgt0, hlt1⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
        have him_lt : |ρ.im| < T' := lt_of_le_of_ne him (hno_zero ρ hζ)
        have hρ0 : ρ ≠ 0 := fun h ↦ by rw [h, zero_re] at hgt0; linarith
        have hρm1 : ρ ≠ -1 := fun h ↦ by rw [h, neg_re, one_re] at hgt0; linarith
        have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at hlt1; linarith
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
          rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
          exact ⟨⟨by linarith, by linarith⟩, abs_lt.mp him_lt⟩), one_mul,
          residue_zetaRieszIntegrand_of_ne hX hρ0 hρm1 hρ1]; ring
      · intro ρ hρ hnot
        obtain ⟨hζ, hlo, hhi, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
        have him_gt : T' < |ρ.im| := by
          by_contra hle; push Not at hle
          exact hnot (RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, hle⟩)
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero fun hmem ↦ by
          rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im,
            Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hmem
          linarith [abs_le.mpr hmem.2], zero_mul]
    rw [htriv_sum, hsum_zeros, Finset.sum_neg_distrib]; dsimp only [R_rhs]; ring
  have hrect_int := Complex.integral_rectBoundary (hF_diff.continuousOn.mono fun s hs ↦
    ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hs), hfront_off s hs⟩)
  rw [hz_re, hw_re, hz_im, hw_im] at hrect_int; rw [hrect_int, hsum_res] at hres
  have h2piI_ne : (2 * (π : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hres' : (∫ σ in a..2, F ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
      (∫ σ in a..2, F ((σ : ℂ) + (T' : ℂ) * I)) +
      I * (∫ y in (-T')..T', F ((2 : ℂ) + (y : ℂ) * I)) -
      I * (∫ y in (-T')..T', F ((a : ℂ) + (y : ℂ) * I)) = 2 * (π : ℂ) * I * R_rhs := by
    simpa only [smul_eq_mul, ofReal_ofNat] using hres
  have hmul := congrArg (fun u ↦ (2 * (π : ℂ) * I)⁻¹ * u) (show
      I * (∫ y in (-T')..T', F ((2 : ℂ) + (y : ℂ) * I)) =
        2 * (π : ℂ) * I * R_rhs + ((∫ σ in a..2, F ((σ : ℂ) + (T' : ℂ) * I)) -
          (∫ σ in a..2, F ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)) +
          I * ∫ y in (-T')..T', F ((a : ℂ) + (y : ℂ) * I)) by linear_combination hres')
  have hlhs : (2 * (π : ℂ) * I)⁻¹ * (I * ∫ y in (-T')..T', F ((2 : ℂ) + (y : ℂ) * I)) =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ y in (-T')..T', F ((2 : ℂ) + (y : ℂ) * I) := by
    push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rwa [hlhs, mul_add, ← mul_assoc, inv_mul_cancel₀ h2piI_ne, one_mul] at hmul

/-- Exact Riesz-weighted explicit formula for the Riemann zeta function: for every real `X > 1`,
`∑_{n ≤ X} Λ(n) (1 - n / X)` equals `X / 2` minus the nontrivial-zero sum plus the pole/constant
terms `logDeriv riemannZeta (-1) / X - logDeriv riemannZeta 0` and trivial-zero logarithmic terms.
-/
theorem weightedPsiZeta_explicit_formula {X : ℝ} (hX : 1 < X) :
    (weightedPsiZeta X : ℂ) =
      (X : ℂ) / 2 -
        (∑' ρ : ℂ, (zetaNontrivialZeroOrder ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1))) +
        (1 / (X : ℂ)) * logDeriv riemannZeta (-1) -
        logDeriv riemannZeta 0 -
        (1 / 2 : ℂ) * (Real.log (1 - 1 / X ^ 2) : ℂ) -
        (1 / (2 * (X : ℂ))) * (Real.log (1 + 2 / (X - 1)) : ℂ) := by
  classical
  have hX_pos : 0 < X := by linarith
  obtain ⟨C_hor, hC_hor, hhor⟩ := RiemannZeta.exists_good_height_and_logDeriv_bound
  obtain ⟨C_lhs, hC_lhs, hlhs⟩ := exists_norm_logDeriv_riemannZeta_left_halfPlane_le
  choose T hT_lo hT_hi hno_zero hhor_bd using
    fun N : ℕ ↦ hhor ((N : ℝ) ^ 2 + 2) (by nlinarith)
  have hT_top : Tendsto T atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨⌈max 0 b⌉₊, fun N hN ↦ by
      have h1 : max 0 b ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
      linarith [hT_lo N, le_max_right (0 : ℝ) b, show (N : ℝ) ≤ (N : ℝ) ^ 2 + 2 by nlinarith]⟩
  set F := zetaRieszIntegrand X
  set a : ℕ → ℝ := fun N ↦ -(2 * (N : ℝ) + 1 / 2)
  have hright_lim : Tendsto (fun N : ℕ ↦ ((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ t in (-T N)..(T N), F ((2 : ℂ) + (t : ℂ) * I))
      atTop (𝓝 (weightedPsiZeta X : ℂ)) := by
    rw [ofReal_weightedPsiZeta_eq,
      DirichletCharacter.weightedPsi_eq_vertical_integral (1 : DirichletCharacter ℂ 1) hX_pos,
      DirichletCharacter.LFunction_modOne_eq]
    exact (intervalIntegral_tendsto_integral (integrable_zetaRieszIntegrand_vertical_two hX_pos)
      (tendsto_neg_atTop_atBot.comp hT_top) hT_top).const_mul _
  have hhor_lim : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun N : ℕ ↦ ∫ σ in (a N)..2, F ((σ : ℂ) + ((sgn * T N : ℝ) : ℂ) * I))
        atTop (𝓝 0) := fun sgn hsgn ↦ by
    set C_edge : ℝ := 5 * (12 * C_hor + 11 * C_lhs) * X ^ 2
    have hlim_e : Tendsto (fun N : ℕ ↦ C_edge / (N : ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C_edge
    refine squeeze_zero_norm' ?_ hlim_e
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hy_abs : |sgn * T N| = T N := by
      rw [abs_mul, hsgn, one_mul, abs_of_pos (by nlinarith [hT_lo N])]
    have hpt : ∀ σ ∈ Set.uIoc (a N) 2, ‖F ((σ : ℂ) + ((sgn * T N : ℝ) : ℂ) * I)‖ ≤
        ((12 * C_hor + 11 * C_lhs) * (N : ℝ) ^ 2) * (X ^ 2 / (N : ℝ) ^ 4) := by
      intro σ hσ
      rw [Set.uIoc_of_le (by dsimp only [a]; linarith)] at hσ
      set z : ℂ := (σ : ℂ) + ((sgn * T N : ℝ) : ℂ) * I
      have hz_re : z.re = σ := by simp [z]
      have hz_im : z.im = sgn * T N := by simp [z]
      have hld : ‖logDeriv riemannZeta z‖ ≤ (12 * C_hor + 11 * C_lhs) * (N : ℝ) ^ 2 := by
        by_cases hσ1 : (-1 / 2 : ℝ) ≤ σ
        · have hbd1 : ‖logDeriv riemannZeta z‖ ≤
              C_hor * (Real.log ((N : ℝ) ^ 2 + 2)) ^ 2 := by
            rcases (abs_eq zero_le_one).mp hsgn with rfl | rfl
            · simpa [z] using (hhor_bd N σ hσ1 (by linarith [hσ.2])).1
            · rw [show z = (σ : ℂ) - (T N : ℂ) * I by simp [z]; ring]
              exact (hhor_bd N σ hσ1 (by linarith [hσ.2])).2
          set u : ℝ := (N : ℝ) ^ 2 + 2
          have hu1 : 1 ≤ u := by dsimp only [u]; nlinarith
          have hlog_sq : (Real.log u) ^ 2 ≤ 4 * u := by
            have h1 := Real.log_le_rpow_div (by linarith : 0 ≤ u) (by norm_num : (0 : ℝ) < 1 / 2)
            have h2 : 0 ≤ Real.log u := Real.log_nonneg hu1
            have h3 : (Real.log u) ^ 2 ≤ (u ^ (1 / 2 : ℝ) / (1 / 2 : ℝ)) ^ 2 :=
              sq_le_sq' (by linarith) h1
            have h4 : (u ^ (1 / 2 : ℝ)) ^ 2 = u := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
            nlinarith
          have hu_le : u ≤ 3 * (N : ℝ) ^ 2 := by dsimp only [u]; nlinarith
          have hC_pos : 0 ≤ 11 * C_lhs * (N : ℝ) ^ 2 := by positivity
          calc ‖logDeriv riemannZeta z‖ ≤ C_hor * (Real.log u) ^ 2 := hbd1
            _ ≤ C_hor * (4 * (3 * (N : ℝ) ^ 2)) := by gcongr; linarith
            _ ≤ (12 * C_hor + 11 * C_lhs) * (N : ℝ) ^ 2 := by linarith
        · push Not at hσ1
          have hdist : ∀ n : ℕ, (1 / 4 : ℝ) ≤ ‖z + (n : ℂ)‖ := fun n ↦ by
            have him := Complex.abs_im_le_norm (z + (n : ℂ))
            rw [show (z + (n : ℂ)).im = sgn * T N by simp [z], hy_abs] at him
            nlinarith [hT_lo N]
          have hbd2 := hlhs z (by rw [hz_re]; linarith) hdist
          have hnorm_z : ‖z‖ + 4 ≤ 11 * (N : ℝ) ^ 2 := by
            have htri := (Complex.norm_le_abs_re_add_abs_im z).trans_eq
              (by rw [hz_re, hz_im, hy_abs])
            rw [abs_of_neg (by linarith : σ < 0)] at htri
            dsimp only [a] at hσ; nlinarith [hσ.1, hT_hi N]
          have hlog_le : Real.log (‖z‖ + 4) ≤ 11 * (N : ℝ) ^ 2 :=
            (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
          have hC_pos : 0 ≤ 12 * C_hor * (N : ℝ) ^ 2 := by positivity
          calc ‖logDeriv riemannZeta z‖ ≤ C_lhs * Real.log (‖z‖ + 4) := hbd2
            _ ≤ C_lhs * (11 * (N : ℝ) ^ 2) := by gcongr
            _ ≤ (12 * C_hor + 11 * C_lhs) * (N : ℝ) ^ 2 := by linarith
      have hpow : ‖(X : ℂ) ^ z‖ ≤ X ^ 2 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, hz_re, ← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_le hX.le hσ.2
      have hden : (N : ℝ) ^ 4 ≤ ‖z * (z + 1)‖ := by
        have h1 : (N : ℝ) ^ 2 ≤ ‖z‖ := by
          have h := Complex.abs_im_le_norm z; rw [hz_im, hy_abs] at h; nlinarith [hT_lo N]
        have h2 : (N : ℝ) ^ 2 ≤ ‖z + 1‖ := by
          have h := Complex.abs_im_le_norm (z + 1)
          rw [show (z + 1).im = sgn * T N by simp [z], hy_abs] at h; nlinarith [hT_lo N]
        rw [norm_mul, show (N : ℝ) ^ 4 = (N : ℝ) ^ 2 * (N : ℝ) ^ 2 by ring]
        exact mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
      dsimp only [F, zetaRieszIntegrand]; rw [norm_mul, norm_neg, norm_div]
      exact mul_le_mul hld (div_le_div₀ (by positivity) hpow (by positivity) hden)
        (by positivity) (by positivity)
    calc ‖∫ σ in (a N)..2, F ((σ : ℂ) + ((sgn * T N : ℝ) : ℂ) * I)‖
        ≤ ((12 * C_hor + 11 * C_lhs) * (N : ℝ) ^ 2) * (X ^ 2 / (N : ℝ) ^ 4) * |2 - a N| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ ≤ ((12 * C_hor + 11 * C_lhs) * (N : ℝ) ^ 2) * (X ^ 2 / (N : ℝ) ^ 4) * (5 * (N : ℝ)) := by
          gcongr; dsimp only [a]; rw [abs_of_pos (by linarith)]; linarith
      _ = C_edge / (N : ℝ) := by dsimp only [C_edge]; field_simp [hN_pos.ne']
  have hleft_lim : Tendsto (fun N : ℕ ↦ ∫ t in (-T N)..(T N), F ((a N : ℂ) + (t : ℂ) * I))
      atTop (𝓝 0) := by
    set r : ℝ := (X ^ (2 : ℕ))⁻¹
    have hr_pos : 0 < r := by dsimp only [r]; positivity
    have hr_lt1 : r < 1 := by dsimp only [r]; exact inv_lt_one_of_one_lt₀ (by nlinarith)
    have hlim_rhs : Tendsto (fun N : ℕ ↦ (88 * C_lhs) * ((N : ℝ) ^ 4 * r ^ N)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_const_mul_const_pow_of_lt_one 4 hr_pos.le hr_lt1).const_mul (88 * C_lhs)
    refine squeeze_zero_norm' ?_ hlim_rhs
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hpt : ∀ t ∈ Set.uIoc (-T N) (T N),
        ‖F ((a N : ℂ) + (t : ℂ) * I)‖ ≤ (11 * C_lhs * (N : ℝ) ^ 2) * r ^ N := by
      intro t ht
      rw [Set.uIoc_of_le (by linarith [hT_lo N])] at ht
      set z : ℂ := (a N : ℂ) + (t : ℂ) * I
      have hz_re : z.re = a N := by simp [z]
      have hz_im : z.im = t := by simp [z]
      have hdist : ∀ n : ℕ, (1 / 4 : ℝ) ≤ ‖z + (n : ℂ)‖ := fun n ↦ by
        have hre := Complex.abs_re_le_norm (z + (n : ℂ))
        rw [show (z + (n : ℂ)).re = (n : ℝ) - 2 * (N : ℝ) - 1 / 2 by simp [z, a]; ring] at hre
        refine (?_ : (1 / 4 : ℝ) ≤ |(n : ℝ) - 2 * (N : ℝ) - 1 / 2|).trans hre
        by_cases hle : n ≤ 2 * N
        · have : (n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hle
          rw [abs_of_neg (by linarith)]; linarith
        · have : 2 * (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * N + 1 ≤ n)
          rw [abs_of_pos (by linarith)]; linarith
      have hld := hlhs z (by rw [hz_re]; dsimp only [a]; linarith) hdist
      have hnorm_z : ‖z‖ + 4 ≤ 11 * (N : ℝ) ^ 2 := by
        have htri := (Complex.norm_le_abs_re_add_abs_im z).trans_eq (by rw [hz_re, hz_im])
        have ha_abs : |a N| = 2 * (N : ℝ) + 1 / 2 := by
          dsimp only [a]; rw [abs_neg, abs_of_pos (by linarith)]
        have ht_abs : |t| ≤ T N := abs_le.mpr ⟨ht.1.le, ht.2⟩
        nlinarith [hT_hi N]
      have hlog_le : Real.log (‖z‖ + 4) ≤ 11 * (N : ℝ) ^ 2 :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have hpow : ‖(X : ℂ) ^ z‖ ≤ r ^ N := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hX_pos, hz_re]
        calc X ^ (a N) ≤ X ^ (-(2 * (N : ℝ))) :=
              Real.rpow_le_rpow_of_exponent_le hX.le (by dsimp only [a]; linarith)
          _ = r ^ N := by
              rw [Real.rpow_neg hX_pos.le,
                show 2 * (N : ℝ) = ((2 * N : ℕ) : ℝ) by push_cast; ring,
                Real.rpow_natCast, pow_mul, inv_pow]
      have hden : (1 : ℝ) ≤ ‖z * (z + 1)‖ := by
        have h1 : (1 : ℝ) ≤ ‖z‖ := by
          have h := Complex.abs_re_le_norm z
          rw [hz_re, abs_of_neg (by dsimp only [a]; linarith)] at h; dsimp only [a] at h; linarith
        have h2 : (1 : ℝ) ≤ ‖z + 1‖ := by
          have h := Complex.abs_re_le_norm (z + 1)
          rw [show (z + 1).re = a N + 1 by simp [z],
            abs_of_neg (by dsimp only [a]; linarith)] at h; dsimp only [a] at h; linarith
        rw [norm_mul]; exact one_le_mul_of_one_le_of_one_le h1 h2
      dsimp only [F, zetaRieszIntegrand]; rw [norm_mul, norm_neg, norm_div]
      exact mul_le_mul (hld.trans ((mul_le_mul_of_nonneg_left hlog_le hC_lhs.le).trans_eq
        (by ring))) ((div_le_div₀ (by positivity) hpow zero_lt_one hden).trans_eq (div_one _))
        (by positivity) (by positivity)
    calc ‖∫ t in (-T N)..(T N), F ((a N : ℂ) + (t : ℂ) * I)‖
        ≤ (11 * C_lhs * (N : ℝ) ^ 2) * r ^ N * |T N - (-T N)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ ≤ (11 * C_lhs * (N : ℝ) ^ 2) * r ^ N * (8 * (N : ℝ) ^ 2) := by
          gcongr; rw [sub_neg_eq_add, abs_of_pos (by nlinarith [hT_lo N])]; nlinarith [hT_hi N]
      _ = (88 * C_lhs) * ((N : ℝ) ^ 4 * r ^ N) := by ring
  have htop_lim : Tendsto (fun N : ℕ ↦ ∫ σ in (a N)..2, F ((σ : ℂ) + (T N : ℂ) * I))
      atTop (𝓝 0) := by simpa using hhor_lim 1 (by norm_num)
  have hbot_lim : Tendsto (fun N : ℕ ↦ ∫ σ in (a N)..2, F ((σ : ℂ) + ((-T N : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by simpa using hhor_lim (-1) (by norm_num)
  have herr_lim : Tendsto (fun N : ℕ ↦ (2 * (π : ℂ) * I)⁻¹ *
      ((∫ σ in (a N)..2, F ((σ : ℂ) + (T N : ℂ) * I)) -
       (∫ σ in (a N)..2, F ((σ : ℂ) + ((-T N : ℝ) : ℂ) * I)) +
       I * ∫ t in (-T N)..(T N), F ((a N : ℂ) + (t : ℂ) * I))) atTop (𝓝 0) := by
    simpa using ((htop_lim.sub hbot_lim).add (hleft_lim.const_mul I)).const_mul (2 * (π : ℂ) * I)⁻¹
  set L₀ : ℂ := (X : ℂ) / 2 - logDeriv riemannZeta 0 +
      (1 / (X : ℂ)) * logDeriv riemannZeta (-1) -
      (1 / 2 : ℂ) * (Real.log (1 - 1 / X ^ 2) : ℂ) -
      (1 / (2 * (X : ℂ))) * (Real.log (1 + 2 / (X - 1)) : ℂ)
  have hL : Tendsto (fun N : ℕ ↦ TauCeti.Contour.residue F 1 + TauCeti.Contour.residue F 0 +
      TauCeti.Contour.residue F (-1) + ∑ s ∈ trivZeroFinset N, TauCeti.Contour.residue F s)
      atTop (𝓝 L₀) := by
    dsimp only [F]
    simp_rw [residue_zetaRieszIntegrand_one hX_pos, residue_zetaRieszIntegrand_zero hX_pos,
      residue_zetaRieszIntegrand_neg_one hX_pos]
    exact (tendsto_const_nhds.add (tendsto_sum_trivZeroFinset hX)).trans
      (le_of_eq (congrArg 𝓝 (by dsimp only [L₀]; ring)))
  set rhs : ℕ → ℂ := fun N ↦
    ((TauCeti.Contour.residue F 1 + TauCeti.Contour.residue F 0 +
        TauCeti.Contour.residue F (-1) + ∑ s ∈ trivZeroFinset N, TauCeti.Contour.residue F s) -
      ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 (T N),
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1))) +
    (2 * (π : ℂ) * I)⁻¹ * ((∫ σ in (a N)..2, F ((σ : ℂ) + (T N : ℂ) * I)) -
      (∫ σ in (a N)..2, F ((σ : ℂ) + ((-T N : ℝ) : ℂ) * I)) +
      I * ∫ t in (-T N)..(T N), F ((a N : ℂ) + (t : ℂ) * I))
  have hrhs_lim : Tendsto rhs atTop (𝓝 ((X : ℂ) / 2 -
      (∑' ρ : ℂ, (zetaNontrivialZeroOrder ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1))) +
      (1 / (X : ℂ)) * logDeriv riemannZeta (-1) - logDeriv riemannZeta 0 -
      (1 / 2 : ℂ) * (Real.log (1 - 1 / X ^ 2) : ℂ) -
      (1 / (2 * (X : ℂ))) * (Real.log (1 + 2 / (X - 1)) : ℂ))) :=
    ((hL.sub (tendsto_sum_zetaZerosInBox_riesz hX_pos hT_top)).add herr_lim).trans
      (le_of_eq (congrArg 𝓝 (by dsimp only [L₀]; ring)))
  have hev_eq : (fun N : ℕ ↦ ((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ t in (-T N)..(T N), F ((2 : ℂ) + (t : ℂ) * I)) =ᶠ[atTop] rhs := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact rect_contour_shift_zeta hX_pos (by nlinarith [hT_lo N]) (hno_zero N) hN
  exact tendsto_nhds_unique hright_lim (hrhs_lim.congr' hev_eq.symm)

end Papers.arxiv_2311_17231
