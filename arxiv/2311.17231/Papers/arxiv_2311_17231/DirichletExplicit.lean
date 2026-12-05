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

public import PaperLib.NumberTheory.LFunctions.DirichletSmoothedExplicit
public import Papers.arxiv_2311_17231.Defs

import PaperLib.NumberTheory.LFunctions.DirichletExplicitFull
import PaperLib.NumberTheory.LSeries.Uncompleted
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Basic
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.NumberTheory.DirichletCharacter.Even
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv

/-!
# Riesz-Weighted Explicit Formula for Primitive Dirichlet Characters (Lemma 1)

Establishes absolute convergence of the nontrivial-zero sum `∑' ρ, m_ρ * X ^ ρ / (ρ * (ρ + 1))`
and proves the exact Riesz-weighted explicit formula for `DirichletCharacter.weightedPsi X χ`
(`X > 1`) for both odd and even primitive nonprincipal Dirichlet characters `χ` modulo `m` by
shifting the vertical integral of `-logDeriv χ.LFunction s * (X ^ s / (s * (s + 1)))` from
`Re s = 2` to `Re s = -(2 N + 1 / 2)` and letting `N → ∞`.

## Main declarations

* `summable_nontrivialZero_cpow_div`: absolute summability of
  `ρ ↦ (nontrivialZeroOrder χ ρ : ℂ) * X ^ ρ / (ρ * (ρ + 1))` for primitive `χ ≠ 1` and `X > 0`.
* `weightedPsi_explicit_formula_of_odd`: exact Riesz-weighted explicit formula for odd primitive
  nonprincipal characters `χ` (`χ (-1) = -1`) and `X > 1`.
* `weightedPsi_explicit_formula_of_even`: repaired exact Riesz-weighted explicit formula for even
  primitive nonprincipal characters `χ` (`χ (-1) = 1`) and `X > 1` (including the missing `+ 1`).
* `not_paper_lemma1_even_mod_five`: explicit counterexample modulo `5` at `X = 2` refuting the
  paper's un-repaired even-character identity without `+ 1`.

## Source correspondence

* `arXiv:2311.17231`, `elkies_primes_paper_to_submit_AMS.tex`: Appendix, Lemma 1
  (`\label{L:explicit}`, lines 634--667; proof lines 732--760; Table 4, `\label{tab:residues}`,
  lines 763--781).

## Formalization notes

* In Lemma 1 (lines 652--665) and Table 4 (`\label{tab:residues}`, line 776) of `arXiv:2311.17231`,
  the even-character (`χ (-1) = 1`) formula omits the additive constant `+ 1` arising from the
  residue `+ X` at `s = 1` of `(L' / L)(s - 1, χ) * X ^ s / s` (equivalently, from the double-pole
  residue `-b_χ - log X + 1` at `s = 0` of `-logDeriv χ.LFunction s * X ^ s / (s * (s + 1))`).
  Both the repaired theorem `weightedPsi_explicit_formula_of_even` and the concrete refutation
  `not_paper_lemma1_even_mod_five` are proved below.
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ArithmeticFunction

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

private lemma mem_strip_and_eq_zero_of_nontrivialZeroOrder_ne_zero {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hne : χ ≠ 1) {ρ : ℂ} (h : nontrivialZeroOrder χ ρ ≠ 0) :
    χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 := by
  rw [nontrivialZeroOrder_def] at h
  have hstrip : 0 < ρ.re ∧ ρ.re < 1 := by by_contra hc; exact h (by simp [hc])
  rw [ite_eq_left hstrip] at h
  refine ⟨?_, hstrip.1, hstrip.2⟩
  by_contra hnz
  exact h ((DirichletCharacter.dirichletZeroOrder_eq_zero_iff hne).mpr hnz)

private lemma summable_log_mul_div_sq (m : ℕ) (hm : 1 ≤ m) :
    Summable fun k : ℕ ↦ Real.log ((m : ℝ) * ((k : ℝ) + 4)) / ((k : ℝ) ^ 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h2 : Summable fun k : ℕ ↦ Real.log (m : ℝ) * ((k : ℝ) ^ (2 : ℝ))⁻¹ :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).mul_left _
  have h32 : Summable fun k : ℕ ↦ 4 * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left _
  refine Summable.of_nonneg_of_le (fun k ↦ div_nonneg (Real.log_nonneg (by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [Nat.cast_nonneg (α := ℝ) k])) (sq_nonneg _)) (fun k ↦ ?_) (h2.add h32)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hlog5 : Real.log 5 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num),
        show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
      nlinarith [Real.exp_one_gt_d9]
    have hlogk : Real.log ((k : ℝ) + 4) ≤ 4 * (k : ℝ) ^ (1 / 2 : ℝ) := by
      have hrt : 1 ≤ (k : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
      have hlt := Real.log_le_rpow_div hk_pos.le (by norm_num : (0 : ℝ) < 1 / 2)
      calc Real.log ((k : ℝ) + 4) ≤ Real.log (5 * (k : ℝ)) :=
            Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 5 + Real.log (k : ℝ) := Real.log_mul (by norm_num) hk_pos.ne'
        _ ≤ 4 * (k : ℝ) ^ (1 / 2 : ℝ) := by linarith
    rw [Real.log_mul hm_pos.ne' (by linarith : (k : ℝ) + 4 ≠ 0), add_div]
    refine add_le_add (by rw [div_eq_mul_inv, Real.rpow_two]) ?_
    calc Real.log ((k : ℝ) + 4) / (k : ℝ) ^ 2
        ≤ (4 * (k : ℝ) ^ (1 / 2 : ℝ)) / (k : ℝ) ^ 2 := by gcongr
      _ = 4 * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          rw [mul_div_assoc, ← Real.rpow_two (k : ℝ), ← Real.rpow_sub hk_pos,
            ← Real.rpow_neg hk_pos.le]; norm_num

/-- Absolute summability of `(nontrivialZeroOrder χ ρ : ℂ) * X ^ ρ / (ρ * (ρ + 1))` over all
complex numbers `ρ` for every primitive nonprincipal character `χ` and every `X > 0`. -/
theorem summable_nontrivialZero_cpow_div {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {X : ℝ} (hX : 0 < X) :
    Summable fun ρ : ℂ ↦ (nontrivialZeroOrder χ ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1)) := by
  classical
  obtain ⟨C, hC, hcnt⟩ := DirichletCharacter.exists_dirichletZeroCount_unit_band_le
  have hm3 : 3 ≤ m := DirichletCharacter.three_le_level_of_ne_one_dirichlet_bounds hne
  set f : ℂ → ℂ := fun ρ ↦ (nontrivialZeroOrder χ ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1))
  set B₀ : Finset ℂ := DirichletCharacter.dirichletZeroFinset χ (-1) 1
  set S₀ : ℝ := ∑ ρ ∈ B₀, ‖f ρ‖
  set M_X : ℝ := max 1 X
  have hMX_pos : 0 < M_X := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hsum_log := summable_log_mul_div_sq m (by omega)
  set S_tail : ℝ := ∑' k : ℕ, Real.log ((m : ℝ) * ((k : ℝ) + 4)) / ((k : ℝ) ^ 2)
  refine Summable.of_norm (summable_of_sum_le (fun _ ↦ norm_nonneg _)
    (c := S₀ + 2 * C * M_X * S_tail) fun u ↦ ?_)
  set K : ℕ := u.sup fun ρ ↦ ⌈|ρ.im|⌉₊
  set band : ℕ → Finset ℂ := fun k ↦
    DirichletCharacter.dirichletZeroFinset χ (k : ℝ) ((k : ℝ) + 1) ∪
    DirichletCharacter.dirichletZeroFinset χ (-((k : ℝ) + 1)) (-(k : ℝ))
  set U : Finset ℂ := B₀ ∪ (Finset.Icc 1 K).biUnion band
  have hu_le : ∑ ρ ∈ u, ‖f ρ‖ ≤ ∑ ρ ∈ U, ‖f ρ‖ := by
    calc ∑ ρ ∈ u, ‖f ρ‖ = ∑ ρ ∈ u.filter (fun ρ ↦ f ρ ≠ 0), ‖f ρ‖ := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun ρ _ ↦ by by_cases h : f ρ = 0 <;> simp [h]
      _ ≤ ∑ ρ ∈ U, ‖f ρ‖ := Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ ↦ by
          obtain ⟨hρu, hfρ⟩ := Finset.mem_filter.mp hρ
          obtain ⟨hLρ, hre0, hre1⟩ := mem_strip_and_eq_zero_of_nontrivialZeroOrder_ne_zero hne
            (ρ := ρ) (fun h0 ↦ hfρ (by simp [f, h0]))
          by_cases him1 : |ρ.im| ≤ 1
          · exact Finset.mem_union_left _ ((DirichletCharacter.mem_dirichletZeroFinset hne).mpr
              ⟨hLρ, hre0, hre1, (abs_le.mp him1).1, (abs_le.mp him1).2⟩)
          · push Not at him1
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
            set k : ℕ := ⌊|ρ.im|⌋₊
            have hk_pos : 1 ≤ k := Nat.le_floor (by exact_mod_cast him1.le)
            have hk_le_K : k ≤ K :=
              (Nat.floor_le_ceil |ρ.im|).trans (Finset.le_sup (f := fun z : ℂ ↦ ⌈|z.im|⌉₊) hρu)
            refine ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le_K⟩, ?_⟩
            have hk_lo : (k : ℝ) ≤ |ρ.im| := Nat.floor_le (abs_nonneg _)
            have hk_hi : |ρ.im| ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one |ρ.im|).le
            rcases le_or_gt 0 ρ.im with hnn | hneg
            · rw [abs_of_nonneg hnn] at hk_lo hk_hi
              exact Finset.mem_union_left _ ((DirichletCharacter.mem_dirichletZeroFinset hne).mpr
                ⟨hLρ, hre0, hre1, hk_lo, hk_hi⟩)
            · rw [abs_of_neg hneg] at hk_lo hk_hi
              exact Finset.mem_union_right _ ((DirichletCharacter.mem_dirichletZeroFinset hne).mpr
                ⟨hLρ, hre0, hre1, by linarith, by linarith⟩))
        (fun _ _ _ ↦ norm_nonneg _)
  have hpow_bd : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → ‖(X : ℂ) ^ ρ‖ ≤ M_X := fun ρ h0 h1 ↦ by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX]
    rcases le_or_gt X 1 with hX1 | hX1
    · exact (Real.rpow_le_one hX.le hX1 h0.le).trans (le_max_left _ _)
    · exact ((Real.rpow_le_rpow_of_exponent_le hX1.le h1.le).trans_eq
        (Real.rpow_one X)).trans (le_max_right _ _)
  have hband_bd : ∀ k : ℕ, 1 ≤ k →
      ∑ ρ ∈ band k, ‖f ρ‖ ≤ 2 * C * M_X * (Real.log ((m : ℝ) * ((k : ℝ) + 4)) / (k : ℝ) ^ 2) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hterm_le : ∀ ρ ∈ band k,
        ‖f ρ‖ ≤ (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) * (M_X / (k : ℝ) ^ 2) := by
      intro ρ hρ
      have hinfo : 0 < ρ.re ∧ ρ.re < 1 ∧ (k : ℝ) ≤ |ρ.im| := by
        rcases Finset.mem_union.mp hρ with h1 | h2
        · obtain ⟨_, h0, h1, hlo, _⟩ := (DirichletCharacter.mem_dirichletZeroFinset hne).mp h1
          exact ⟨h0, h1, hlo.trans (le_abs_self _)⟩
        · obtain ⟨_, h0, h1, _, hhi⟩ := (DirichletCharacter.mem_dirichletZeroFinset hne).mp h2
          exact ⟨h0, h1, (by linarith : (k : ℝ) ≤ -ρ.im).trans (neg_le_abs _)⟩
      have hden : (k : ℝ) ^ 2 ≤ ‖ρ * (ρ + 1)‖ := by
        rw [norm_mul, sq]
        exact mul_le_mul (hinfo.2.2.trans (Complex.abs_im_le_norm ρ))
          (hinfo.2.2.trans (by simpa using Complex.abs_im_le_norm (ρ + 1)))
          hk_pos.le (norm_nonneg _)
      dsimp only [f]
      rw [nontrivialZeroOrder_def, ite_eq_left ⟨hinfo.1, hinfo.2.1⟩, norm_div, norm_mul,
        Complex.norm_natCast, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div₀ hMX_pos.le (hpow_bd ρ hinfo.1 hinfo.2.1) (sq_pos_of_pos hk_pos) hden)
        (Nat.cast_nonneg _)
    have hcnt_pos := hcnt χ hχ hne (k : ℝ); rw [abs_of_nonneg hk_pos.le] at hcnt_pos
    have hcnt_neg := hcnt χ hχ hne (-(k : ℝ)); rw [abs_neg, abs_of_nonneg hk_pos.le] at hcnt_neg
    have hmono1 := DirichletCharacter.dirichletZeroCount_mono hne (T₁ := (k : ℝ))
      (T₂ := (k : ℝ) + 1) (S₁ := (k : ℝ) - 1) (S₂ := (k : ℝ) + 1) (by linarith) le_rfl
    have hmono2 := DirichletCharacter.dirichletZeroCount_mono hne (T₁ := -((k : ℝ) + 1))
      (T₂ := -(k : ℝ)) (S₁ := -(k : ℝ) - 1) (S₂ := -(k : ℝ) + 1) (by linarith) (by linarith)
    have hsum_ord : ((∑ ρ ∈ band k, DirichletCharacter.dirichletZeroOrder χ ρ : ℕ) : ℝ) ≤
        2 * C * Real.log ((m : ℝ) * ((k : ℝ) + 4)) := by
      have hun := Finset.sum_union_inter
        (s₁ := DirichletCharacter.dirichletZeroFinset χ (k : ℝ) ((k : ℝ) + 1))
        (s₂ := DirichletCharacter.dirichletZeroFinset χ (-((k : ℝ) + 1)) (-(k : ℝ)))
        (f := DirichletCharacter.dirichletZeroOrder χ)
      have hnat : ∑ ρ ∈ band k, DirichletCharacter.dirichletZeroOrder χ ρ ≤
          DirichletCharacter.dirichletZeroCount χ ((k : ℝ) - 1) ((k : ℝ) + 1) +
            DirichletCharacter.dirichletZeroCount χ (-(k : ℝ) - 1) (-(k : ℝ) + 1) := by
        simp only [band, DirichletCharacter.dirichletZeroCount_def] at hmono1 hmono2 ⊢; omega
      have hcast : ((∑ ρ ∈ band k, DirichletCharacter.dirichletZeroOrder χ ρ : ℕ) : ℝ) ≤
          (DirichletCharacter.dirichletZeroCount χ ((k : ℝ) - 1) ((k : ℝ) + 1) : ℝ) +
          (DirichletCharacter.dirichletZeroCount χ (-(k : ℝ) - 1) (-(k : ℝ) + 1) : ℝ) := by
        exact_mod_cast hnat
      linarith
    calc ∑ ρ ∈ band k, ‖f ρ‖
        ≤ ∑ ρ ∈ band k, (DirichletCharacter.dirichletZeroOrder χ ρ : ℝ) * (M_X / (k : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm_le
      _ = ((∑ ρ ∈ band k, DirichletCharacter.dirichletZeroOrder χ ρ : ℕ) : ℝ) *
            (M_X / (k : ℝ) ^ 2) := by rw [← Finset.sum_mul]; push_cast; rfl
      _ ≤ (2 * C * Real.log ((m : ℝ) * ((k : ℝ) + 4))) * (M_X / (k : ℝ) ^ 2) := by gcongr
      _ = 2 * C * M_X * (Real.log ((m : ℝ) * ((k : ℝ) + 4)) / (k : ℝ) ^ 2) := by ring
  have hbi_le : ∑ ρ ∈ (Finset.Icc 1 K).biUnion band, ‖f ρ‖ ≤ 2 * C * M_X * S_tail :=
    calc ∑ ρ ∈ (Finset.Icc 1 K).biUnion band, ‖f ρ‖
        ≤ ∑ k ∈ Finset.Icc 1 K, ∑ ρ ∈ band k, ‖f ρ‖ :=
          sum_biUnion_le_of_nonneg fun _ ↦ norm_nonneg _
      _ ≤ ∑ k ∈ Finset.Icc 1 K,
            2 * C * M_X * (Real.log ((m : ℝ) * ((k : ℝ) + 4)) / (k : ℝ) ^ 2) :=
          Finset.sum_le_sum fun k hk ↦ hband_bd k (Finset.mem_Icc.mp hk).1
      _ = 2 * C * M_X * ∑ k ∈ Finset.Icc 1 K,
            Real.log ((m : ℝ) * ((k : ℝ) + 4)) / (k : ℝ) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ 2 * C * M_X * S_tail := by
          gcongr
          exact hsum_log.sum_le_tsum (Finset.Icc 1 K) fun k _ ↦
            div_nonneg (Real.log_nonneg (by
              have : (3 : ℝ) ≤ m := by exact_mod_cast hm3
              nlinarith [Nat.cast_nonneg (α := ℝ) k])) (sq_nonneg _)
  have hU_le : ∑ ρ ∈ U, ‖f ρ‖ ≤ S₀ + ∑ ρ ∈ (Finset.Icc 1 K).biUnion band, ‖f ρ‖ := by
    have := Finset.sum_union_inter (s₁ := B₀) (s₂ := (Finset.Icc 1 K).biUnion band)
      (f := fun ρ ↦ ‖f ρ‖)
    have hnn : 0 ≤ ∑ ρ ∈ B₀ ∩ (Finset.Icc 1 K).biUnion band, ‖f ρ‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp only [U, S₀]; linarith
  linarith

private lemma tendsto_sum_dirichletZeroFinset_riesz {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {X : ℝ} (hX : 0 < X)
    {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun N : ℕ ↦ ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-T N) (T N),
        (DirichletCharacter.dirichletZeroOrder χ ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1)))
      atTop (𝓝 (∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1)))) := by
  classical
  set f : ℂ → ℂ := fun ρ ↦ (nontrivialZeroOrder χ ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1))
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨s₀, hs₀⟩ :=
    Metric.tendsto_atTop.mp (summable_nontrivialZero_cpow_div hχ hne hX).hasSum ε hε
  set M : ℝ := ((s₀.sup fun ρ ↦ ⌈|ρ.im|⌉₊ : ℕ) : ℝ)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hT.eventually_ge_atTop M)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  set S : Finset ℂ := DirichletCharacter.dirichletZeroFinset χ (-T N) (T N)
  have hcongr : ∑ ρ ∈ S,
        (DirichletCharacter.dirichletZeroOrder χ ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1)) =
      ∑ ρ ∈ S ∪ s₀, f ρ := by
    have h1 : ∑ ρ ∈ S,
          (DirichletCharacter.dirichletZeroOrder χ ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1)) =
        ∑ ρ ∈ S, f ρ := Finset.sum_congr rfl fun ρ hρ ↦ by
      obtain ⟨_, h0, h1, _, _⟩ := (DirichletCharacter.mem_dirichletZeroFinset hne).mp hρ
      simp [f, nontrivialZeroOrder_def, h0, h1]
    rw [h1]
    refine Finset.sum_subset Finset.subset_union_left fun ρ hρu hρnotS ↦ ?_
    have hρs₀ : ρ ∈ s₀ := (Finset.mem_union.mp hρu).resolve_left hρnotS
    by_contra hfρ
    obtain ⟨hLρ, hre0, hre1⟩ := mem_strip_and_eq_zero_of_nontrivialZeroOrder_ne_zero hne
      (ρ := ρ) (fun h0 ↦ hfρ (by simp [f, h0]))
    have him_le : |ρ.im| ≤ T N :=
      (Nat.le_ceil |ρ.im|).trans <|
        ((Nat.cast_le (α := ℝ)).mpr (Finset.le_sup (f := fun z : ℂ ↦ ⌈|z.im|⌉₊) hρs₀)).trans
          (hN₀ N hN)
    exact hρnotS ((DirichletCharacter.mem_dirichletZeroFinset hne).mpr
      ⟨hLρ, hre0, hre1, (abs_le.mp him_le).1, (abs_le.mp him_le).2⟩)
  rw [hcongr]
  exact hs₀ (S ∪ s₀) Finset.subset_union_right

/-! ### 2. Residues of the Riesz Explicit-Formula Integrand -/

private noncomputable def rieszIntegrand {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (X : ℝ) (s : ℂ) : ℂ :=
  -logDeriv χ.LFunction s * ((X : ℂ) ^ s / (s * (s + 1)))

private lemma analyticAt_ofReal_cpow {X : ℝ} (hX : 0 < X) (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ (X : ℂ) ^ z) s :=
  (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
    (Or.inl (ofReal_ne_zero.mpr hX.ne'))).analyticAt s

private lemma meromorphicAt_rieszIntegrand {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hne : χ ≠ 1) {X : ℝ} (hX : 0 < X) (s : ℂ) :
    MeromorphicAt (rieszIntegrand χ X) s := by
  have hmL := (DirichletCharacter.analyticAt_LFunction_of_ne_one hne s).meromorphicAt
  have hmLD : MeromorphicAt (logDeriv χ.LFunction) s := by
    rw [show logDeriv χ.LFunction = fun z ↦ deriv χ.LFunction z / χ.LFunction z from
      funext (logDeriv_apply _)]
    exact hmL.deriv.div hmL
  exact hmLD.neg.mul ((analyticAt_ofReal_cpow hX s).meromorphicAt.div
    (analyticAt_id.mul (analyticAt_id.add analyticAt_const)).meromorphicAt)

private lemma laurentConstL_eq_of_principalPart {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} {p : ℂ} {g : ℂ → ℂ}
    (hp : DirichletCharacter.trivialZeroPole χ = p)
    (hg_an : AnalyticAt ℂ g p) (hg_ne : g p ≠ 0)
    (hgerm : logDeriv χ.LFunction =ᶠ[𝓝[≠] p] fun z ↦ ((1 : ℤ) : ℂ) * (z - p)⁻¹ + logDeriv g z) :
    laurentConstL χ = logDeriv g p := by
  rw [laurentConstL_def, hp]
  refine Tendsto.limUnder_eq
    (((AnalyticAt.logDeriv hg_an hg_ne).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {p}ᶜ))).congr' ?_)
  filter_upwards [hgerm] with z hgz
  have hgz' : logDeriv χ.LFunction z = (z - p)⁻¹ + logDeriv g z := by
    simpa only [Int.cast_one, one_mul] using hgz
  rw [hgz']; ring

private lemma residue_rieszIntegrand_of_ne_zero_neg_one {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hne : χ ≠ 1) {X : ℝ} (hX : 0 < X) {ρ : ℂ}
    (hρ0 : ρ ≠ 0) (hρm1 : ρ ≠ -1) :
    TauCeti.Contour.residue (rieszIntegrand χ X) ρ =
      -(DirichletCharacter.dirichletZeroOrder χ ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1)) := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_rieszIntegrand hne hX ρ) ?_
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ := TauCeti.Contour.logDeriv_eventuallyEq_principalPart
    (DirichletCharacter.analyticAt_LFunction_of_ne_one hne ρ).meromorphicAt
    (DirichletCharacter.meromorphicOrderAt_LFunction_eq hne ρ)
  have hρ1 : ρ + 1 ≠ 0 := fun h ↦ hρm1 (by linear_combination h)
  have hf_cont : ContinuousAt (fun z : ℂ ↦
      (-((DirichletCharacter.dirichletZeroOrder χ ρ : ℂ) + (z - ρ) * logDeriv g z)) *
        ((X : ℂ) ^ z / (z * (z + 1)))) ρ :=
    (continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul
      (AnalyticAt.logDeriv hg_an hg_ne).continuousAt)).neg.mul
      ((analyticAt_ofReal_cpow hX ρ).continuousAt.div
        (continuousAt_id.mul (continuousAt_id.add continuousAt_const)) (mul_ne_zero hρ0 hρ1))
  have hlim : Tendsto (fun z : ℂ ↦
      (-((DirichletCharacter.dirichletZeroOrder χ ρ : ℂ) + (z - ρ) * logDeriv g z)) *
        ((X : ℂ) ^ z / (z * (z + 1)))) (𝓝[≠] ρ)
      (𝓝 (-(DirichletCharacter.dirichletZeroOrder χ ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1)))) :=
    (hf_cont.tendsto.mono_left nhdsWithin_le_nhds).trans (le_of_eq (congrArg 𝓝 (by ring)))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hgerm] with z (hzρ : z ≠ ρ) hgz
  dsimp only [rieszIntegrand]
  rw [show logDeriv χ.LFunction z =
      (DirichletCharacter.dirichletZeroOrder χ ρ : ℂ) * (z - ρ)⁻¹ + logDeriv g z by
    simpa only [Int.cast_natCast] using hgz]
  field_simp [sub_ne_zero.mpr hzρ]

private lemma residue_rieszIntegrand_zero_of_odd {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (ho : χ.Odd)
    {X : ℝ} (hX : 0 < X) :
    TauCeti.Contour.residue (rieszIntegrand χ X) 0 = -logDeriv χ.LFunction 0 := by
  have hL0 := (PaperLib.DirichletCharacter.LFunction_zero_ne_zero_iff_odd hχ hne).mpr ho
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_rieszIntegrand hne hX 0) ?_
  have hcont : ContinuousAt
      (fun z : ℂ ↦ -logDeriv χ.LFunction z * ((X : ℂ) ^ z / (z + 1))) 0 :=
    (AnalyticAt.logDeriv
      (DirichletCharacter.analyticAt_LFunction_of_ne_one hne 0) hL0).neg.continuousAt.mul
      ((analyticAt_ofReal_cpow hX 0).continuousAt.div
        (continuousAt_id.add continuousAt_const) (by norm_num))
  refine (show Tendsto (fun z : ℂ ↦ -logDeriv χ.LFunction z * ((X : ℂ) ^ z / (z + 1)))
      (𝓝[≠] 0) (𝓝 (-logDeriv χ.LFunction 0)) by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
  dsimp only [rieszIntegrand]; simp only [sub_zero]; field_simp [hz]

private lemma residue_rieszIntegrand_double_pole {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hne : χ ≠ 1) {X : ℝ} (hX : 0 < X)
    {p q' : ℂ} {q : ℂ → ℂ} (hp : DirichletCharacter.trivialZeroPole χ = p)
    (hord : DirichletCharacter.dirichletZeroOrder χ p = 1)
    (hq_an : AnalyticAt ℂ q p) (hq_ne : q p ≠ 0) (hq_deriv : HasDerivAt q q' p)
    (hfac : ∀ᶠ z : ℂ in 𝓝[≠] p, z * (z + 1) = (z - p) * q z) :
    TauCeti.Contour.residue (rieszIntegrand χ X) p =
      -(((X : ℂ) ^ p * (Real.log X : ℂ) * q p - (X : ℂ) ^ p * q') / (q p) ^ 2) -
        laurentConstL χ * (X : ℂ) ^ p / q p := by
  have hmord : meromorphicOrderAt χ.LFunction p = ((1 : ℤ) : WithTop ℤ) := by
    rw [DirichletCharacter.meromorphicOrderAt_LFunction_eq hne p, hord]; rfl
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ := TauCeti.Contour.logDeriv_eventuallyEq_principalPart
    (DirichletCharacter.analyticAt_LFunction_of_ne_one hne p).meromorphicAt hmord
  have hlogg_an := AnalyticAt.logDeriv hg_an hg_ne
  have hb_eq := laurentConstL_eq_of_principalPart hp hg_an hg_ne hgerm
  set h₁ : ℂ → ℂ := fun z ↦ -((X : ℂ) ^ z / q z)
  set h₂ : ℂ → ℂ := fun z ↦ -(logDeriv g z * (X : ℂ) ^ z / q z)
  have h1_an : AnalyticAt ℂ h₁ p := ((analyticAt_ofReal_cpow hX p).div hq_an hq_ne).neg
  have h2_an : AnalyticAt ℂ h₂ p :=
    ((hlogg_an.mul (analyticAt_ofReal_cpow hX p)).div hq_an hq_ne).neg
  have hsplit : rieszIntegrand χ X =ᶠ[𝓝[≠] p]
      (fun z : ℂ ↦ h₁ z / (z - p) ^ (1 + 1)) + (fun z : ℂ ↦ h₂ z / (z - p) ^ (0 + 1)) := by
    have hq_ev : ∀ᶠ z : ℂ in 𝓝[≠] p, q z ≠ 0 :=
      nhdsWithin_le_nhds (hq_an.continuousAt.eventually_ne hq_ne)
    filter_upwards [self_mem_nhdsWithin, hq_ev, hfac, hgerm] with z (hz : z ≠ p) hqz hfz hgz
    have hzp : z - p ≠ 0 := sub_ne_zero.mpr hz
    have hgz' : logDeriv χ.LFunction z = (z - p)⁻¹ + logDeriv g z := by
      simpa only [Int.cast_one, one_mul] using hgz
    simp only [rieszIntegrand, Pi.add_apply, h₁, h₂, hfz, hgz', zero_add, pow_one]
    field_simp [hqz, hzp]; ring
  have hm1 : MeromorphicAt (fun z : ℂ ↦ h₁ z / (z - p) ^ (1 + 1)) p :=
    h1_an.meromorphicAt.div ((analyticAt_id.sub analyticAt_const).pow 2).meromorphicAt
  have hm2 : MeromorphicAt (fun z : ℂ ↦ h₂ z / (z - p) ^ (0 + 1)) p :=
    h2_an.meromorphicAt.div ((analyticAt_id.sub analyticAt_const).pow 1).meromorphicAt
  rw [TauCeti.Contour.residue_congr_nhdsNE hsplit, TauCeti.Contour.residue_add hm1 hm2,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt h1_an 1,
    TauCeti.Contour.residue_div_sub_pow_of_analyticAt h2_an 0]
  have hd_pow : HasDerivAt (fun z : ℂ ↦ (X : ℂ) ^ z)
      ((X : ℂ) ^ p * Complex.log (X : ℂ)) p := by
    simpa using (hasDerivAt_id p).const_cpow (Or.inl (ofReal_ne_zero.mpr hX.ne'))
  have hd1 : HasDerivAt h₁
      (-(((X : ℂ) ^ p * Complex.log (X : ℂ) * q p - (X : ℂ) ^ p * q') / (q p) ^ 2)) p :=
    (hd_pow.div hq_deriv hq_ne).neg
  simp only [iteratedDeriv_one, iteratedDeriv_zero, Nat.factorial_one, Nat.factorial_zero,
    Nat.cast_one, div_one, hd1.deriv, Complex.ofReal_log hX.le, h₂, hb_eq]
  ring

private lemma residue_rieszIntegrand_neg_one_of_odd {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (ho : χ.Odd)
    {X : ℝ} (hX : 0 < X) :
    TauCeti.Contour.residue (rieszIntegrand χ X) (-1) =
      laurentConstL χ / (X : ℂ) + (Real.log X : ℂ) / (X : ℂ) + 1 / (X : ℂ) := by
  rw [residue_rieszIntegrand_double_pole (q := fun z : ℂ ↦ z) hne hX
    (DirichletCharacter.trivialZeroPole_of_odd ho)
    (DirichletCharacter.dirichletZeroOrder_neg_one_of_odd hχ hne ho) analyticAt_id
    (by norm_num) (hasDerivAt_id (-1 : ℂ)) (Filter.Eventually.of_forall fun z ↦ by ring),
    Complex.cpow_neg_one]
  have hXne : (X : ℂ) ≠ 0 := ofReal_ne_zero.mpr hX.ne'
  field_simp [hXne]; ring

private lemma residue_rieszIntegrand_zero_of_even {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (he : χ.Even)
    {X : ℝ} (hX : 0 < X) :
    TauCeti.Contour.residue (rieszIntegrand χ X) 0 =
      -laurentConstL χ - (Real.log X : ℂ) + 1 := by
  rw [residue_rieszIntegrand_double_pole (q := fun z : ℂ ↦ z + 1) hne hX
    (DirichletCharacter.trivialZeroPole_of_even he)
    (DirichletCharacter.dirichletZeroOrder_zero_of_even hχ hne he)
    (analyticAt_id.add analyticAt_const) (by norm_num)
    ((hasDerivAt_id (0 : ℂ)).add_const 1) (Filter.Eventually.of_forall fun z ↦ by ring),
    Complex.cpow_zero]
  ring

private lemma residue_rieszIntegrand_neg_one_of_even {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (he : χ.Even)
    {X : ℝ} (hX : 0 < X) :
    TauCeti.Contour.residue (rieszIntegrand χ X) (-1) =
      (1 / (X : ℂ)) * logDeriv χ.LFunction (-1) := by
  have hLm1 : χ.LFunction (-1) ≠ 0 := fun h0 ↦ by
    rcases (PaperLib.DirichletCharacter.LFunction_eq_zero_iff_exists_of_re_nonpos hχ hne
      (by simp : (-1 : ℂ).re ≤ 0)).mp h0 with ⟨_, n, hn⟩ | ⟨ho, _, _⟩
    · have hre := congrArg Complex.re hn
      simp only [neg_re, one_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im,
        mul_zero, sub_zero] at hre
      have : (2 * n : ℕ) = 1 := by exact_mod_cast (by linarith : (2 * (n : ℝ)) = 1)
      omega
    · exact DirichletCharacter.Even.not_odd χ he ho
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_rieszIntegrand hne hX (-1)) ?_
  have hcont : ContinuousAt
      (fun z : ℂ ↦ -logDeriv χ.LFunction z * ((X : ℂ) ^ z / z)) (-1) :=
    (AnalyticAt.logDeriv
      (DirichletCharacter.analyticAt_LFunction_of_ne_one hne (-1)) hLm1).neg.continuousAt.mul
      ((analyticAt_ofReal_cpow hX (-1)).continuousAt.div continuousAt_id (by norm_num))
  have hlim : Tendsto (fun z : ℂ ↦ -logDeriv χ.LFunction z * ((X : ℂ) ^ z / z))
      (𝓝[≠] (-1 : ℂ)) (𝓝 ((1 / (X : ℂ)) * logDeriv χ.LFunction (-1))) :=
    (hcont.tendsto.mono_left nhdsWithin_le_nhds).trans (le_of_eq (congrArg 𝓝 (by
      rw [Complex.cpow_neg_one]; ring)))
  refine hlim.congr' ?_
  have hne0 : ∀ᶠ z : ℂ in 𝓝[≠] (-1 : ℂ), z ≠ 0 :=
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (-1 : ℂ) ≠ 0))
  filter_upwards [self_mem_nhdsWithin, hne0] with z (hz : z ≠ -1) hz0
  have hz1 : z + 1 ≠ 0 := fun h ↦ hz (by linear_combination h)
  dsimp only [rieszIntegrand]; rw [sub_neg_eq_add]; field_simp [hz0, hz1]

/-! ### 3. Trivial-Zero Residue Series Limits -/

private lemma nat_eq_of_neg_two_mul_eq {a b : ℕ}
    (h : -(2 * (a : ℂ)) = -(2 * (b : ℂ))) : a = b := by
  have hre := congrArg Complex.re h
  simp only [neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero] at hre
  exact_mod_cast (by linarith : (a : ℝ) = b)

private lemma dirichletZeroOrder_neg_two_mul_of_even {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (he : χ.Even) (k : ℕ) :
    DirichletCharacter.dirichletZeroOrder χ (-(2 * (k : ℂ))) = 1 := by
  have hord :=
    PaperLib.DirichletCharacter.analyticOrderAt_LFunction_of_even_of_re_nonpos hχ hne he
      (s := -(2 * (k : ℂ))) (by simp)
  have hsub : Subsingleton {n : ℕ // -(2 * (k : ℂ)) = -(2 * (n : ℂ))} :=
    ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext (nat_eq_of_neg_two_mul_eq (ha.symm.trans hb))⟩
  have hne_sub : Nonempty {n : ℕ // -(2 * (k : ℂ)) = -(2 * (n : ℂ))} := ⟨⟨k, rfl⟩⟩
  rw [@Nat.card_unique _ hne_sub hsub, Nat.cast_one] at hord
  rw [DirichletCharacter.dirichletZeroOrder_def, analyticOrderNatAt, hord, ENat.toNat_one]

private lemma dirichletZeroOrder_neg_two_mul_add_one_of_odd {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (ho : χ.Odd) (k : ℕ) :
    DirichletCharacter.dirichletZeroOrder χ (-(2 * (k : ℂ) + 1)) = 1 := by
  have hord :=
    PaperLib.DirichletCharacter.analyticOrderAt_LFunction_of_odd_of_re_nonpos hχ hne ho
      (s := -(2 * (k : ℂ) + 1)) (by simp; linarith [Nat.cast_nonneg (α := ℝ) k])
  have hsub : Subsingleton {n : ℕ // -(2 * (k : ℂ) + 1) + 1 = -(2 * (n : ℂ))} :=
    ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext <| nat_eq_of_neg_two_mul_eq <| by
      linear_combination ha.symm.trans hb⟩
  have hne_sub : Nonempty {n : ℕ // -(2 * (k : ℂ) + 1) + 1 = -(2 * (n : ℂ))} := ⟨⟨k, by ring⟩⟩
  rw [@Nat.card_unique _ hne_sub hsub, Nat.cast_one] at hord
  rw [DirichletCharacter.dirichletZeroOrder_def, analyticOrderNatAt, hord, ENat.toNat_one]

private lemma residue_rieszIntegrand_neg_add_two {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hne : χ ≠ 1) {X : ℝ} (hX : 0 < X) (k : ℕ)
    (hord : DirichletCharacter.dirichletZeroOrder χ (-((k + 2 : ℕ) : ℂ)) = 1) :
    TauCeti.Contour.residue (rieszIntegrand χ X) (-((k + 2 : ℕ) : ℂ)) =
      (((X⁻¹) ^ (k + 2) / ((k : ℝ) + 2) - X⁻¹ * ((X⁻¹) ^ (k + 1) / ((k : ℝ) + 1)) : ℝ) : ℂ) := by
  have hz0 : (-((k + 2 : ℕ) : ℂ)) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hzm1 : (-((k + 2 : ℕ) : ℂ)) ≠ -1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [residue_rieszIntegrand_of_ne_zero_neg_one hne hX hz0 hzm1, hord,
    Complex.cpow_neg, Complex.cpow_natCast, ← inv_pow]
  push_cast
  have hd1 : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (by positivity : (k : ℝ) + 2 ≠ 0)
  have hd2 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (by positivity : (k : ℝ) + 1 ≠ 0)
  rw [show -((k : ℂ) + 2) + 1 = -((k : ℂ) + 1) by ring,
    show (X : ℂ)⁻¹ ^ (k + 2) = (X : ℂ)⁻¹ * (X : ℂ)⁻¹ ^ (k + 1) by rw [pow_succ']]
  field_simp [hd1, hd2]; ring

private noncomputable def extraTrivZeroFinset {m : ℕ} (χ : DirichletCharacter ℂ m)
    (N : ℕ) : Finset ℂ := by
  classical
  exact if χ.Even then
    (Finset.range N).image (fun j : ℕ ↦ -(2 * ((j + 1 : ℕ) : ℂ)))
  else
    (Finset.range (N - 1)).image (fun j : ℕ ↦ -(2 * ((j + 1 : ℕ) : ℂ) + 1))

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

private lemma tendsto_sum_extraTriv_of_odd {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (ho : χ.Odd)
    {X : ℝ} (hX : 1 < X) :
    Tendsto (fun N : ℕ ↦ ∑ s ∈ extraTrivZeroFinset χ N,
        TauCeti.Contour.residue (rieszIntegrand χ X) s)
      atTop (𝓝 (((1 / 2 : ℂ) * (Real.log (1 + 2 / (X - 1)) : ℂ) - 1 / (X : ℂ)) +
        (1 / (2 * (X : ℂ))) * (Real.log (1 - 1 / X ^ 2) : ℂ))) := by
  classical
  have hX_pos : 0 < X := by linarith
  have hterm : ∀ N : ℕ, ∑ s ∈ extraTrivZeroFinset χ N,
        TauCeti.Contour.residue (rieszIntegrand χ X) s =
      ((((∑ j ∈ Finset.range (N - 1 + 1), (X⁻¹) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) - X⁻¹) -
        X⁻¹ * ∑ j ∈ Finset.range (N - 1), (X⁻¹) ^ (2 * j + 2) / (2 * (j : ℝ) + 2) : ℝ) : ℂ) := by
    intro N
    unfold extraTrivZeroFinset
    rw [ite_eq_right (DirichletCharacter.Odd.not_even χ ho), Finset.sum_image (fun a _ b _ hab ↦ by
      have := nat_eq_of_neg_two_mul_eq (a := a + 1) (b := b + 1) (by linear_combination hab)
      omega)]
    have hshift : (∑ j ∈ Finset.range (N - 1 + 1), (X⁻¹) ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) - X⁻¹ =
        ∑ j ∈ Finset.range (N - 1), (X⁻¹) ^ (2 * j + 3) / (2 * (j : ℝ) + 3) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_add, pow_one, div_one, add_sub_cancel_right]
      exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
    rw [hshift, Finset.mul_sum, ← Finset.sum_sub_distrib, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcast : -(2 * ((j + 1 : ℕ) : ℂ) + 1) = -(((2 * j + 1) + 2 : ℕ) : ℂ) := by push_cast; ring
    have hord : DirichletCharacter.dirichletZeroOrder χ (-(((2 * j + 1) + 2 : ℕ) : ℂ)) = 1 := by
      rw [← hcast]; exact dirichletZeroOrder_neg_two_mul_add_one_of_odd hχ hne ho (j + 1)
    rw [hcast, residue_rieszIntegrand_neg_add_two hne hX_pos (2 * j + 1) hord]
    congr 1; push_cast; ring
  simp_rw [hterm]
  have hsub1 : Tendsto (fun N : ℕ ↦ N - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun a ha ↦ by omega⟩
  have hsub1p : Tendsto (fun N : ℕ ↦ N - 1 + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have hlim_r :=
    (((tendsto_sum_odd_pow_div hX).comp hsub1p).sub (tendsto_const_nhds (x := X⁻¹))).sub
      (((tendsto_sum_even_pow_div hX).comp hsub1).const_mul X⁻¹)
  refine ((Complex.continuous_ofReal.tendsto _).comp hlim_r).trans (le_of_eq (congrArg 𝓝 ?_))
  push_cast
  have hXne : (X : ℂ) ≠ 0 := ofReal_ne_zero.mpr hX_pos.ne'
  field_simp [hXne]; ring

private lemma tendsto_sum_extraTriv_of_even {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (he : χ.Even)
    {X : ℝ} (hX : 1 < X) :
    Tendsto (fun N : ℕ ↦ ∑ s ∈ extraTrivZeroFinset χ N,
        TauCeti.Contour.residue (rieszIntegrand χ X) s)
      atTop (𝓝 (-(1 / 2 : ℂ) * (Real.log (1 - 1 / X ^ 2) : ℂ) -
        (1 / (2 * (X : ℂ))) * (Real.log (1 + 2 / (X - 1)) : ℂ))) := by
  classical
  have hX_pos : 0 < X := by linarith
  have hterm : ∀ N : ℕ, ∑ s ∈ extraTrivZeroFinset χ N,
        TauCeti.Contour.residue (rieszIntegrand χ X) s =
      (((∑ j ∈ Finset.range N, (X⁻¹) ^ (2 * j + 2) / (2 * (j : ℝ) + 2)) -
        X⁻¹ * ∑ j ∈ Finset.range N, (X⁻¹) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) : ℝ) : ℂ) := by
    intro N
    unfold extraTrivZeroFinset
    rw [ite_eq_left he, Finset.sum_image (fun a _ b _ hab ↦ by
      have := nat_eq_of_neg_two_mul_eq (a := a + 1) (b := b + 1) hab; omega),
      Finset.mul_sum, ← Finset.sum_sub_distrib, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcast : -(2 * ((j + 1 : ℕ) : ℂ)) = -(((2 * j) + 2 : ℕ) : ℂ) := by push_cast; ring
    have hord : DirichletCharacter.dirichletZeroOrder χ (-(((2 * j) + 2 : ℕ) : ℂ)) = 1 := by
      rw [← hcast]; exact dirichletZeroOrder_neg_two_mul_of_even hχ hne he (j + 1)
    rw [hcast, residue_rieszIntegrand_neg_add_two hne hX_pos (2 * j) hord]
    congr 1; push_cast; ring
  simp_rw [hterm]
  have hlim_r := (tendsto_sum_even_pow_div hX).sub ((tendsto_sum_odd_pow_div hX).const_mul X⁻¹)
  refine ((Complex.continuous_ofReal.tendsto _).comp hlim_r).trans (le_of_eq (congrArg 𝓝 ?_))
  push_cast
  have hXne : (X : ℂ) ≠ 0 := ofReal_ne_zero.mpr hX_pos.ne'
  field_simp [hXne]

/-! ### 4. Contour Shift on `R_N = [-(2 N + 1 / 2), 2] × [-T_N, T_N]` and Edge Vanishing -/

private lemma integrable_rieszIntegrand_vertical_two {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) {X : ℝ} (hX : 0 < X) :
    Integrable fun t : ℝ ↦ rieszIntegrand χ X ((2 : ℂ) + (t : ℂ) * I) := by
  have hsum_vm : Summable fun n : ℕ ↦ (Λ n : ℝ) / (n : ℝ) ^ (2 : ℝ) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by norm_num)).norm.congr
      fun n ↦ by
        rw [LSeries.norm_term_eq]
        rcases eq_or_ne n 0 with rfl | hn
        · simp [ArithmeticFunction.map_zero]
        · simp [hn, Complex.norm_real, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  set M₂ : ℝ := max 1 (∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ (2 : ℝ))
  refine (integrable_inv_one_add_sq.const_mul (M₂ * X ^ 2)).mono' ?_
    (Filter.Eventually.of_forall fun t ↦ ?_)
  · have hline : Continuous (fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * I) := by fun_prop
    have hdiff : DifferentiableOn ℂ χ.LFunction {z : ℂ | 1 < z.re} := fun z hz ↦
      (DirichletCharacter.differentiableAt_LFunction χ z
        (Or.inl fun h ↦ by subst h; simp at hz)).differentiableWithinAt
    have hLD_cont : Continuous (fun t : ℝ ↦ logDeriv χ.LFunction ((2 : ℂ) + (t : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun t ↦ by
        have hL_ne : χ.LFunction ((2 : ℂ) + (t : ℂ) * I) ≠ 0 := fun h0 ↦ by
          have := DirichletCharacter.one_fourth_le_norm_LFunction_of_two_le_re χ
            (s := (2 : ℂ) + (t : ℂ) * I) (by simp)
          rw [h0, norm_zero] at this; norm_num at this
        exact (AnalyticAt.logDeriv
          (hdiff.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)))
          hL_ne).continuousAt.comp (f := fun u : ℝ ↦ (2 : ℂ) + (u : ℂ) * I) hline.continuousAt
    exact (hLD_cont.neg.mul ((hline.const_cpow (Or.inl (ofReal_ne_zero.mpr hX.ne'))).div
      (hline.mul (hline.add continuous_const)) fun t ↦ mul_ne_zero
        (fun h ↦ by have := congrArg Complex.re h; simp at this)
        (fun h ↦ by have := congrArg Complex.re h; simp at this; norm_num at this))
      ).aestronglyMeasurable
  · set s : ℂ := (2 : ℂ) + (t : ℂ) * I
    have hs1 : 1 < s.re := by simp [s]
    have hLD : ‖-logDeriv χ.LFunction s‖ ≤ M₂ := by
      rw [χ.logDeriv_LFunction_eq_neg_LSeries hs1, neg_neg, LSeries]
      have hLs := χ.LSeriesSummable_twist_vonMangoldt hs1
      refine (norm_tsum_le_tsum_norm hLs.norm).trans
        ((hLs.norm.tsum_le_tsum (fun n ↦ ?_) hsum_vm).trans (le_max_right _ _))
      rw [LSeries.norm_term_eq]
      rcases eq_or_ne n 0 with rfl | hn
      · simp [ArithmeticFunction.map_zero]
      · simp only [hn, ↓reduceIte, Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, show s.re = 2 by simp [s]]
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg) (by positivity)).trans_eq
          (by ring)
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
    dsimp only [rieszIntegrand]
    rw [norm_mul, norm_div, hpow, ← div_eq_mul_inv]
    exact (mul_le_mul hLD (div_le_div_of_nonneg_left (sq_nonneg X) (by positivity) hden)
      (by positivity) (by positivity)).trans_eq (by ring)

private lemma rect_contour_shift_riesz {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hne : χ ≠ 1)
    {X T' : ℝ} (hX : 0 < X) (hT' : 0 < T')
    (hno_zero : ∀ ρ : ℂ, χ.LFunction ρ = 0 → |ρ.im| ≠ T') {N : ℕ} (hN : 1 ≤ N) :
    let F := rieszIntegrand χ X
    let a : ℝ := -(2 * (N : ℝ) + 1 / 2)
    ((2 * π : ℝ) : ℂ)⁻¹ * (∫ t in (-T')..T', F ((2 : ℂ) + (t : ℂ) * I)) =
      ((TauCeti.Contour.residue F 0 + TauCeti.Contour.residue F (-1) +
          ∑ s ∈ extraTrivZeroFinset χ N, TauCeti.Contour.residue F s) -
        ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-T') T',
          (DirichletCharacter.dirichletZeroOrder χ ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1))) +
      (2 * (π : ℂ) * I)⁻¹ *
        ((∫ σ in a..2, F ((σ : ℂ) + (T' : ℂ) * I)) -
         (∫ σ in a..2, F ((σ : ℂ) + ((-T' : ℝ) : ℂ) * I)) +
         I * ∫ t in (-T')..T', F ((a : ℂ) + (t : ℂ) * I)) := by
  classical
  set F := rieszIntegrand χ X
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
  set S_extra : Finset ℂ := extraTrivZeroFinset χ N
  set S_triv : Finset ℂ := insert 0 (insert (-1) S_extra)
  set S_nontriv : Finset ℂ := DirichletCharacter.dirichletZeroFinset χ (-(T' + 1)) (T' + 1)
  set S_all : Finset ℂ := S_triv ∪ S_nontriv
  have hextra_in : ∀ s ∈ S_extra, a < s.re ∧ s.re ≤ -2 ∧ s.im = 0 := fun s hs ↦ by
    dsimp only [S_extra, extraTrivZeroFinset] at hs
    split_ifs at hs with he
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
      have hjN : (j : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j + 1 ≤ N)
      exact ⟨by simp [a]; linarith, by simp, by simp⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
      have hjN : (j : ℝ) + 2 ≤ (N : ℝ) := by
        exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j + 2 ≤ N)
      exact ⟨by simp [a]; linarith, by simp; linarith [Nat.cast_nonneg (α := ℝ) j], by simp⟩
  have htriv_in : ∀ s ∈ S_triv, a < s.re ∧ s.re ≤ 0 ∧ s.im = 0 := fun s hs ↦ by
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · exact ⟨by simp; linarith, by simp, zero_im⟩
    · rcases Finset.mem_insert.mp hs' with rfl | hs_e
      · exact ⟨by simp [ha_lt_m1], by simp, by simp⟩
      · have h := hextra_in s hs_e; exact ⟨h.1, by linarith [h.2.1], h.2.2⟩
  have hdisj : Disjoint S_triv S_nontriv := Finset.disjoint_left.mpr fun s h1 h2 ↦ by
    linarith [(htriv_in s h1).2.1, ((DirichletCharacter.mem_dirichletZeroFinset hne).mp h2).2.1]
  have h0_not : (0 : ℂ) ∉ insert (-1 : ℂ) S_extra := by
    rw [Finset.mem_insert, not_or]
    exact ⟨by norm_num, fun h ↦ by have := (hextra_in 0 h).2.1; simp at this; norm_num at this⟩
  have hm1_not : (-1 : ℂ) ∉ S_extra := fun h ↦ by
    have := (hextra_in (-1) h).2.1; simp at this
  have hF_diff : DifferentiableOn ℂ F (U \ (S_all : Set ℂ)) := fun s ⟨hsU, hsS⟩ ↦ by
    rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo] at hsU
    have hs0 : s ≠ 0 := fun h ↦ hsS <| Finset.mem_coe.mpr <| Finset.mem_union_left _ <|
      by rw [h]; exact Finset.mem_insert_self _ _
    have hs1 : s + 1 ≠ 0 := fun h ↦ hsS <| Finset.mem_coe.mpr <| Finset.mem_union_left _ <| by
      rw [show s = -1 by linear_combination h]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hLs : χ.LFunction s ≠ 0 := fun h0 ↦ hsS <| Finset.mem_coe.mpr <| by
      rcases DirichletCharacter.re_mem_Ioo_or_im_eq_zero_of_LFunction_eq_zero hχ hne h0 with
        ⟨hgt0, hlt1⟩ | ⟨_, hle0⟩
      · exact Finset.mem_union_right _
          ((DirichletCharacter.mem_dirichletZeroFinset hne).mpr
            ⟨h0, hgt0, hlt1, hsU.2.1.le, hsU.2.2.le⟩)
      · refine Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_))
        dsimp only [S_extra, extraTrivZeroFinset]
        rcases (PaperLib.DirichletCharacter.LFunction_eq_zero_iff_exists_of_re_nonpos hχ hne
            hle0).mp h0 with ⟨he, k, rfl⟩ | ⟨ho, k, hk⟩
        · rw [ite_eq_left he, Finset.mem_image]
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · exact False.elim (hs0 (by simp))
          · have hre := hsU.1.1
            simp only [neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im,
              mul_zero, sub_zero] at hre
            have hk_lt : k < N + 1 := by exact_mod_cast (by linarith : (k : ℝ) < (N : ℝ) + 1)
            exact ⟨k - 1, Finset.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel hk_pos]⟩
        · rw [ite_eq_right (DirichletCharacter.Odd.not_even χ ho), Finset.mem_image]
          have hseq : s = -(2 * (k : ℂ) + 1) := by linear_combination hk
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · exact False.elim (hs1 (by rw [hseq]; ring))
          · have hre := hsU.1.1; rw [hseq] at hre
            simp only [neg_re, add_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im,
              mul_zero, sub_zero, one_re] at hre
            have hk_lt : k < N := by exact_mod_cast (by linarith : (k : ℝ) < (N : ℝ))
            exact ⟨k - 1, Finset.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel hk_pos, hseq]⟩
    exact ((AnalyticAt.logDeriv
      (DirichletCharacter.analyticAt_LFunction_of_ne_one hne s) hLs).differentiableAt.neg.mul
      ((analyticAt_ofReal_cpow hX s).differentiableAt.div
        (differentiableAt_id.mul (differentiableAt_id.add_const 1))
        (mul_ne_zero hs0 hs1))).differentiableWithinAt
  have hfront_off : ∀ s ∈ frontier (Complex.Rectangle z_bl w_tr), s ∉ (S_all : Set ℂ) := by
    intro s hs hmem
    rw [Complex.frontier_rectangle z_bl w_tr, hz_re, hw_re, hz_im, hw_im,
      Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hs
    simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_Icc] at hs
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hmem) with htriv | hnt
    · obtain ⟨hre_lo, hre_hi, him0⟩ := htriv_in s htriv
      rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
    · obtain ⟨hL, hgt0, hlt1, _, _⟩ := (DirichletCharacter.mem_dirichletZeroFinset hne).mp hnt
      rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩
      · exact hno_zero s hL (by rw [him, abs_neg, abs_of_pos hT'])
      · exact hno_zero s hL (by rw [him, abs_of_pos hT'])
      · linarith
      · linarith
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous
    (isOpen_Ioo.reProdIm isOpen_Ioo) hF_diff
    (fun s _ _ ↦ meromorphicAt_rieszIntegrand hne hX s)
    (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr)
    (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t)) (by simp)
    (fun t _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier t))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
  set R_rhs : ℂ := (TauCeti.Contour.residue F 0 + TauCeti.Contour.residue F (-1) +
      ∑ s ∈ S_extra, TauCeti.Contour.residue F s) -
    ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-T') T',
      (DirichletCharacter.dirichletZeroOrder χ ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1))
  have hsum_res : ∑ s ∈ S_all,
      TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s *
        TauCeti.Contour.residue F s = R_rhs := by
    rw [Finset.sum_union hdisj]
    have htriv_sum : ∑ s ∈ S_triv,
        TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s *
          TauCeti.Contour.residue F s =
        TauCeti.Contour.residue F 0 + TauCeti.Contour.residue F (-1) +
          ∑ s ∈ S_extra, TauCeti.Contour.residue F s := by
      rw [Finset.sum_congr rfl fun s hs ↦ by
        obtain ⟨h1, h2, h3⟩ := htriv_in s hs
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
          rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im, h3]
          exact ⟨⟨h1, by linarith⟩, ⟨by linarith, by linarith⟩⟩), one_mul],
        Finset.sum_insert h0_not, Finset.sum_insert hm1_not]; ring
    have hsub_box : DirichletCharacter.dirichletZeroFinset χ (-T') T' ⊆ S_nontriv := fun ρ hρ ↦ by
      obtain ⟨hL, h0, h1, hlo, hhi⟩ := (DirichletCharacter.mem_dirichletZeroFinset hne).mp hρ
      exact (DirichletCharacter.mem_dirichletZeroFinset hne).mpr
        ⟨hL, h0, h1, by linarith, by linarith⟩
    have hsum_zeros : ∑ ρ ∈ S_nontriv,
        TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 ρ *
          TauCeti.Contour.residue F ρ =
        ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-T') T',
          -((DirichletCharacter.dirichletZeroOrder χ ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1))) := by
      rw [← Finset.sum_subset hsub_box]
      · refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
        obtain ⟨hL, hgt0, hlt1, hlo, hhi⟩ := (DirichletCharacter.mem_dirichletZeroFinset hne).mp hρ
        have him_lt : |ρ.im| < T' := lt_of_le_of_ne (abs_le.mpr ⟨hlo, hhi⟩) (hno_zero ρ hL)
        have hρ0 : ρ ≠ 0 := fun h ↦ by rw [h, zero_re] at hgt0; linarith
        have hρm1 : ρ ≠ -1 := fun h ↦ by rw [h, neg_re, one_re] at hgt0; linarith
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
          rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
          exact ⟨⟨by linarith, by linarith⟩, abs_lt.mp him_lt⟩), one_mul,
          residue_rieszIntegrand_of_ne_zero_neg_one hne hX hρ0 hρm1]; ring
      · intro ρ hρ hnot
        obtain ⟨hL, hgt0, hlt1, _, _⟩ := (DirichletCharacter.mem_dirichletZeroFinset hne).mp hρ
        have him_gt : T' < |ρ.im| := by
          by_contra hle; push Not at hle
          exact hnot ((DirichletCharacter.mem_dirichletZeroFinset hne).mpr
            ⟨hL, hgt0, hlt1, (abs_le.mp hle).1, (abs_le.mp hle).2⟩)
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero fun hmem ↦ by
          rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im,
            Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hmem
          linarith [abs_le.mpr hmem.2], zero_mul]
    rw [htriv_sum, hsum_zeros, Finset.sum_neg_distrib]; dsimp only [R_rhs]; ring
  have hrect_int := Complex.integral_rectBoundary (hF_diff.continuousOn.mono fun s hs ↦
    ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hs), hfront_off s hs⟩)
  rw [hz_re, hw_re, hz_im, hw_im] at hrect_int
  rw [hrect_int, hsum_res] at hres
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
  rw [hlhs, mul_add, ← mul_assoc, inv_mul_cancel₀ h2piI_ne, one_mul] at hmul
  exact hmul

private lemma weightedPsi_eq_neg_tsum_add_of_tendsto_triv {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {X : ℝ} (hX : 1 < X)
    {L₀ : ℂ} (hL : Tendsto (fun N : ℕ ↦
        ∑ s ∈ extraTrivZeroFinset χ N, TauCeti.Contour.residue (rieszIntegrand χ X) s)
      atTop (𝓝 L₀)) :
    DirichletCharacter.weightedPsi X χ =
      -(∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1))) +
        TauCeti.Contour.residue (rieszIntegrand χ X) 0 +
        TauCeti.Contour.residue (rieszIntegrand χ X) (-1) + L₀ := by
  classical
  have hX_pos : 0 < X := by linarith
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast DirichletCharacter.three_le_level_of_ne_one_dirichlet_bounds hne
  obtain ⟨C_hor, hC_hor, hhor⟩ := DirichletCharacter.exists_horizontal_line_logDeriv_LFunction_le
  obtain ⟨C_lhs, hC_lhs, hlhs⟩ :=
    DirichletCharacter.exists_norm_logDeriv_LFunction_left_halfPlane_le
  have hchoice : ∀ N : ℕ, ∃ T' : ℝ, (N : ℝ) ^ 2 + 2 ≤ T' ∧ T' ≤ (N : ℝ) ^ 2 + 3 ∧
      (∀ ρ : ℂ, χ.LFunction ρ = 0 → |ρ.im| ≠ T') ∧
      ∀ σ : ℝ, (-1 : ℝ) ≤ σ → σ ≤ 2 →
        ‖logDeriv χ.LFunction ((σ : ℂ) + (T' : ℂ) * I)‖ ≤
          C_hor * (Real.log ((m : ℝ) * (((N : ℝ) ^ 2 + 2) + 4))) ^ 2 ∧
        ‖logDeriv χ.LFunction ((σ : ℂ) - (T' : ℂ) * I)‖ ≤
          C_hor * (Real.log ((m : ℝ) * (((N : ℝ) ^ 2 + 2) + 4))) ^ 2 := fun N ↦ by
    obtain ⟨T', h1, h2, h3, h4⟩ := hhor χ hχ hne ((N : ℝ) ^ 2 + 2) (by nlinarith)
    exact ⟨T', h1, by linarith, h3, h4⟩
  choose T hT_lo hT_hi hno_zero hhor_bd using hchoice
  have hT_top : Tendsto T atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨⌈max 0 b⌉₊, fun N hN ↦ by
      have h1 : max 0 b ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
      linarith [hT_lo N, le_max_right (0 : ℝ) b, show (N : ℝ) ≤ (N : ℝ) ^ 2 + 2 by nlinarith]⟩
  set F := rieszIntegrand χ X
  set a : ℕ → ℝ := fun N ↦ -(2 * (N : ℝ) + 1 / 2)
  have hright_lim : Tendsto (fun N : ℕ ↦ ((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ t in (-T N)..(T N), F ((2 : ℂ) + (t : ℂ) * I))
      atTop (𝓝 (DirichletCharacter.weightedPsi X χ)) := by
    rw [DirichletCharacter.weightedPsi_eq_vertical_integral χ hX_pos]
    exact (intervalIntegral_tendsto_integral (integrable_rieszIntegrand_vertical_two χ hX_pos)
      (tendsto_neg_atTop_atBot.comp hT_top) hT_top).const_mul _
  have hhor_lim : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun N : ℕ ↦ ∫ σ in (a N)..2, F ((σ : ℂ) + ((sgn * T N : ℝ) : ℂ) * I))
        atTop (𝓝 0) := fun sgn hsgn ↦ by
    set C_edge : ℝ := 5 * (28 * C_hor + 11 * C_lhs) * (m : ℝ) * X ^ 2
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
        ((28 * C_hor + 11 * C_lhs) * (m : ℝ) * (N : ℝ) ^ 2) * (X ^ 2 / (N : ℝ) ^ 4) := by
      intro σ hσ
      rw [Set.uIoc_of_le (by dsimp only [a]; linarith)] at hσ
      set z : ℂ := (σ : ℂ) + ((sgn * T N : ℝ) : ℂ) * I
      have hz_re : z.re = σ := by simp [z]
      have hz_im : z.im = sgn * T N := by simp [z]
      have hld : ‖logDeriv χ.LFunction z‖ ≤
          (28 * C_hor + 11 * C_lhs) * (m : ℝ) * (N : ℝ) ^ 2 := by
        by_cases hσ1 : -1 ≤ σ
        · have hbd1 : ‖logDeriv χ.LFunction z‖ ≤
              C_hor * (Real.log ((m : ℝ) * (((N : ℝ) ^ 2 + 2) + 4))) ^ 2 := by
            rcases (abs_eq zero_le_one).mp hsgn with rfl | rfl
            · simpa [z] using (hhor_bd N σ hσ1 hσ.2).1
            · rw [show z = (σ : ℂ) - (T N : ℂ) * I by simp [z]; ring]
              exact (hhor_bd N σ hσ1 hσ.2).2
          set u : ℝ := (m : ℝ) * (((N : ℝ) ^ 2 + 2) + 4)
          have hu1 : 1 ≤ u := by dsimp only [u]; nlinarith
          have hlog_sq : (Real.log u) ^ 2 ≤ 4 * u := by
            have h1 := Real.log_le_rpow_div (by linarith : 0 ≤ u) (by norm_num : (0 : ℝ) < 1 / 2)
            have h4 : (u ^ (1 / 2 : ℝ)) ^ 2 = u := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
            nlinarith [Real.log_nonneg hu1, sq_le_sq' (by linarith [Real.log_nonneg hu1]) h1]
          have hC_pos : 0 ≤ 11 * C_lhs * (m : ℝ) * (N : ℝ) ^ 2 := by positivity
          calc ‖logDeriv χ.LFunction z‖ ≤ C_hor * (Real.log u) ^ 2 := hbd1
            _ ≤ C_hor * (4 * (7 * (m : ℝ) * (N : ℝ) ^ 2)) := by
                gcongr; dsimp only [u] at hlog_sq; nlinarith
            _ ≤ (28 * C_hor + 11 * C_lhs) * (m : ℝ) * (N : ℝ) ^ 2 := by linarith
        · push Not at hσ1
          have hdist : ∀ n : ℕ, (1 / 4 : ℝ) ≤ ‖z + (n : ℂ)‖ := fun n ↦ by
            have him := Complex.abs_im_le_norm (z + (n : ℂ))
            rw [show (z + (n : ℂ)).im = sgn * T N by simp [z], hy_abs] at him
            nlinarith [hT_lo N]
          have hbd2 := hlhs χ hχ hne z (by rw [hz_re]; linarith) hdist
          have hnorm_z : ‖z‖ + 4 ≤ 11 * (N : ℝ) ^ 2 := by
            have htri := (Complex.norm_le_abs_re_add_abs_im z).trans_eq
              (by rw [hz_re, hz_im, hy_abs])
            rw [abs_of_neg (by linarith : σ < 0)] at htri
            dsimp only [a] at hσ; nlinarith [hσ.1, hT_hi N]
          have hlog_le : Real.log ((m : ℝ) * (‖z‖ + 4)) ≤ 11 * (m : ℝ) * (N : ℝ) ^ 2 :=
            (Real.log_le_sub_one_of_pos (by positivity)).trans (by nlinarith)
          have hC_pos : 0 ≤ 28 * C_hor * (m : ℝ) * (N : ℝ) ^ 2 := by positivity
          calc ‖logDeriv χ.LFunction z‖ ≤ C_lhs * Real.log ((m : ℝ) * (‖z‖ + 4)) := hbd2
            _ ≤ C_lhs * (11 * (m : ℝ) * (N : ℝ) ^ 2) := by gcongr
            _ ≤ (28 * C_hor + 11 * C_lhs) * (m : ℝ) * (N : ℝ) ^ 2 := by linarith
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
      dsimp only [F, rieszIntegrand]; rw [norm_mul, norm_neg, norm_div]
      exact mul_le_mul hld (div_le_div₀ (by positivity) hpow (by positivity) hden)
        (by positivity) (by positivity)
    calc ‖∫ σ in (a N)..2, F ((σ : ℂ) + ((sgn * T N : ℝ) : ℂ) * I)‖
        ≤ ((28 * C_hor + 11 * C_lhs) * (m : ℝ) * (N : ℝ) ^ 2) * (X ^ 2 / (N : ℝ) ^ 4) *
            |2 - a N| := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ ≤ ((28 * C_hor + 11 * C_lhs) * (m : ℝ) * (N : ℝ) ^ 2) * (X ^ 2 / (N : ℝ) ^ 4) *
            (5 * (N : ℝ)) := by
          gcongr; dsimp only [a]; rw [abs_of_pos (by linarith)]; linarith
      _ = C_edge / (N : ℝ) := by dsimp only [C_edge]; field_simp [hN_pos.ne']
  have hleft_lim : Tendsto (fun N : ℕ ↦ ∫ t in (-T N)..(T N), F ((a N : ℂ) + (t : ℂ) * I))
      atTop (𝓝 0) := by
    set r : ℝ := (X ^ (2 : ℕ))⁻¹
    have hr_pos : 0 < r := by dsimp only [r]; positivity
    have hr_lt1 : r < 1 := by dsimp only [r]; exact inv_lt_one_of_one_lt₀ (by nlinarith)
    have hlim_rhs : Tendsto (fun N : ℕ ↦ (88 * C_lhs * (m : ℝ)) * ((N : ℝ) ^ 4 * r ^ N))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_const_mul_const_pow_of_lt_one 4 hr_pos.le hr_lt1).const_mul
          (88 * C_lhs * (m : ℝ))
    refine squeeze_zero_norm' ?_ hlim_rhs
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hpt : ∀ t ∈ Set.uIoc (-T N) (T N),
        ‖F ((a N : ℂ) + (t : ℂ) * I)‖ ≤ (11 * C_lhs * (m : ℝ) * (N : ℝ) ^ 2) * r ^ N := by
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
      have hld := hlhs χ hχ hne z (by rw [hz_re]; dsimp only [a]; linarith) hdist
      have hnorm_z : ‖z‖ + 4 ≤ 11 * (N : ℝ) ^ 2 := by
        have htri := (Complex.norm_le_abs_re_add_abs_im z).trans_eq (by rw [hz_re, hz_im])
        have ha_abs : |a N| = 2 * (N : ℝ) + 1 / 2 := by
          dsimp only [a]; rw [abs_neg, abs_of_pos (by linarith)]
        have ht_abs : |t| ≤ T N := abs_le.mpr ⟨ht.1.le, ht.2⟩
        nlinarith [hT_hi N]
      have hlog_le : Real.log ((m : ℝ) * (‖z‖ + 4)) ≤ 11 * (m : ℝ) * (N : ℝ) ^ 2 :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by nlinarith)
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
      dsimp only [F, rieszIntegrand]; rw [norm_mul, norm_neg, norm_div]
      exact mul_le_mul (hld.trans ((mul_le_mul_of_nonneg_left hlog_le hC_lhs.le).trans_eq
        (by ring))) ((div_le_div₀ (by positivity) hpow zero_lt_one hden).trans_eq (div_one _))
        (by positivity) (by positivity)
    calc ‖∫ t in (-T N)..(T N), F ((a N : ℂ) + (t : ℂ) * I)‖
        ≤ (11 * C_lhs * (m : ℝ) * (N : ℝ) ^ 2) * r ^ N * |T N - (-T N)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ ≤ (11 * C_lhs * (m : ℝ) * (N : ℝ) ^ 2) * r ^ N * (8 * (N : ℝ) ^ 2) := by
          gcongr; rw [sub_neg_eq_add, abs_of_pos (by nlinarith [hT_lo N])]; nlinarith [hT_hi N]
      _ = (88 * C_lhs * (m : ℝ)) * ((N : ℝ) ^ 4 * r ^ N) := by ring
  have htop_lim : Tendsto (fun N : ℕ ↦ ∫ σ in (a N)..2, F ((σ : ℂ) + (T N : ℂ) * I))
      atTop (𝓝 0) := by simpa using hhor_lim 1 (by norm_num)
  have hbot_lim : Tendsto (fun N : ℕ ↦ ∫ σ in (a N)..2, F ((σ : ℂ) + ((-T N : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by simpa using hhor_lim (-1) (by norm_num)
  set E : ℕ → ℂ := fun N ↦ (2 * (π : ℂ) * I)⁻¹ *
      ((∫ σ in (a N)..2, F ((σ : ℂ) + (T N : ℂ) * I)) -
       (∫ σ in (a N)..2, F ((σ : ℂ) + ((-T N : ℝ) : ℂ) * I)) +
       I * ∫ t in (-T N)..(T N), F ((a N : ℂ) + (t : ℂ) * I))
  have herr_lim : Tendsto E atTop (𝓝 0) := by
    simpa [E] using ((htop_lim.sub hbot_lim).add (hleft_lim.const_mul I)).const_mul
      (2 * (π : ℂ) * I)⁻¹
  set R : ℕ → ℂ := fun N ↦
      (TauCeti.Contour.residue F 0 + TauCeti.Contour.residue F (-1) +
        ∑ s ∈ extraTrivZeroFinset χ N, TauCeti.Contour.residue F s) -
      ∑ ρ ∈ DirichletCharacter.dirichletZeroFinset χ (-T N) (T N),
        (DirichletCharacter.dirichletZeroOrder χ ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1))
  have hrhs_lim : Tendsto (fun N ↦ R N + E N) atTop
      (𝓝 (-(∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1))) +
        TauCeti.Contour.residue F 0 + TauCeti.Contour.residue F (-1) + L₀)) :=
    ((((tendsto_const_nhds.add hL).sub
      (tendsto_sum_dirichletZeroFinset_riesz hχ hne hX_pos hT_top)).add herr_lim)).trans
      (le_of_eq (congrArg 𝓝 (by ring)))
  have hev_eq : (fun N : ℕ ↦ ((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ t in (-T N)..(T N), F ((2 : ℂ) + (t : ℂ) * I)) =ᶠ[atTop] fun N ↦ R N + E N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact rect_contour_shift_riesz hχ hne hX_pos (by nlinarith [hT_lo N]) (hno_zero N) hN
  exact tendsto_nhds_unique hright_lim (hrhs_lim.congr' hev_eq.symm)

/-! ### 5. Lemma 1 (Odd and Even Characters) and Counterexample to the Un-repaired Even Formula -/

/-- Exact Riesz-weighted explicit formula for odd primitive nonprincipal Dirichlet characters: for
every odd primitive `χ ≠ 1` modulo `m` and every real `X > 1`, `∑_{n ≤ X} Λ(n) χ(n) (1 - n / X)`
equals the negative nontrivial-zero sum plus `-logDeriv χ.LFunction 0`, the pole/Laurent terms
`laurentConstL χ / X + log X / X`, and the trivial-zero logarithmic terms. -/
theorem weightedPsi_explicit_formula_of_odd {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (ho : χ.Odd) {X : ℝ} (hX : 1 < X) :
    DirichletCharacter.weightedPsi X χ =
      -(∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1))) -
        logDeriv χ.LFunction 0 + laurentConstL χ / (X : ℂ) + (Real.log X : ℂ) / (X : ℂ) +
        (1 / 2 : ℂ) * (Real.log (1 + 2 / (X - 1)) : ℂ) +
        (1 / (2 * (X : ℂ))) * (Real.log (1 - 1 / X ^ 2) : ℂ) := by
  rw [weightedPsi_eq_neg_tsum_add_of_tendsto_triv hχ hne hX
      (tendsto_sum_extraTriv_of_odd hχ hne ho hX),
    residue_rieszIntegrand_zero_of_odd hχ hne ho (by linarith),
    residue_rieszIntegrand_neg_one_of_odd hχ hne ho (by linarith)]
  ring

/-- Exact Riesz-weighted explicit formula for even primitive nonprincipal Dirichlet characters: for
every even primitive `χ ≠ 1` modulo `m` and every real `X > 1`, `∑_{n ≤ X} Λ(n) χ(n) (1 - n / X)`
equals the negative nontrivial-zero sum plus `logDeriv χ.LFunction (-1) / X`, the double-pole
residue `-laurentConstL χ - log X + 1` at `s = 0`, and the trivial-zero logarithmic terms. -/
theorem weightedPsi_explicit_formula_of_even {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) (he : χ.Even) {X : ℝ} (hX : 1 < X) :
    DirichletCharacter.weightedPsi X χ =
      -(∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) * (X : ℂ) ^ ρ / (ρ * (ρ + 1))) +
        (1 / (X : ℂ)) * logDeriv χ.LFunction (-1) - laurentConstL χ - (Real.log X : ℂ) + 1 -
        (1 / 2 : ℂ) * (Real.log (1 - 1 / X ^ 2) : ℂ) -
        (1 / (2 * (X : ℂ))) * (Real.log (1 + 2 / (X - 1)) : ℂ) := by
  rw [weightedPsi_eq_neg_tsum_add_of_tendsto_triv hχ hne hX
      (tendsto_sum_extraTriv_of_even hχ hne he hX),
    residue_rieszIntegrand_zero_of_even hχ hne he (by linarith),
    residue_rieszIntegrand_neg_one_of_even hχ hne he (by linarith)]
  ring

/-- Counterexample modulo `5` at `X = 2` showing that the even-character Riesz-weighted explicit
formula fails without the additive `+ 1` term coming from the double pole at `s = 0`. -/
theorem not_paper_lemma1_even_mod_five :
    ∃ χ : DirichletCharacter ℂ 5, χ.IsPrimitive ∧ χ ≠ 1 ∧ χ.Even ∧
      DirichletCharacter.weightedPsi 2 χ ≠
        -(∑' ρ : ℂ, (nontrivialZeroOrder χ ρ : ℂ) * (2 : ℂ) ^ ρ / (ρ * (ρ + 1))) +
          (1 / (2 : ℂ)) * logDeriv χ.LFunction (-1) - laurentConstL χ - (Real.log 2 : ℂ) -
          (1 / 2 : ℂ) * (Real.log (1 - 1 / (2 : ℝ) ^ 2) : ℂ) -
          (1 / (2 * (2 : ℂ))) * (Real.log (1 + 2 / ((2 : ℝ) - 1)) : ℂ) := by
  obtain ⟨χ, hχ, hne, he, _, _⟩ :=
    PaperLib.DirichletCharacter.exists_primitive_mod_five_LFunction_zero_eq_zero
  refine ⟨χ, hχ, hne, he, fun hbad ↦ ?_⟩
  have hgood := weightedPsi_explicit_formula_of_even hχ hne he (by norm_num : (1 : ℝ) < 2)
  simp only [Complex.ofReal_ofNat] at hgood
  have h10 : (1 : ℂ) = 0 := by linear_combination hgood.symm.trans hbad
  exact one_ne_zero h10

end Papers.arxiv_2311_17231
