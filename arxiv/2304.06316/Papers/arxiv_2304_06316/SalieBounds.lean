module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen W.J. Zhang, Ying Zhong, "Asymptotics
   for k-crank of k-colored partitions", arXiv:2304.06316, https://arxiv.org/abs/2304.06316,
   DOI: https://doi.org/10.1016/j.jmaa.2025.129447. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06316.DedekindMultiplier
public import Papers.arxiv_2304_06316.TwistedKloosterman

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Incomplete Salié and Kloosterman Sum Bounds Modulo $p$

This module proves the discrete Fourier completion identity for incomplete congruence intervals on
`(ZMod p)ˣ`, the harmonic logarithmic bound for incomplete exponential sums, the repaired
incomplete Salié / Dedekind-twisted Kloosterman bounds modulo $p$ (`\label{bound}`,
`\eqref{asym-form-1}`, `\eqref{asym-form-2}` of `main.tex`,
`arXiv:2304.06316v1`), and the counterexample demonstrating why the literal `(24 n + k, p)` GCD
factor in the paper fails, all under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2304.06316».fourier_incomplete_coprimeResidues_eq`
- `Papers.«arxiv-2304.06316».norm_incomplete_dedekindOmega_sum_shift_le`
- `Papers.«arxiv-2304.06316».norm_incomplete_dedekindOmega_sum_le`
- `Papers.«arxiv-2304.06316».norm_incomplete_sumB_kernel_shift_le`
- `Papers.«arxiv-2304.06316».norm_incomplete_sumB_kernel_le`
- `Papers.«arxiv-2304.06316».not_salieSum_literal_add_k`

## Source correspondence

- `main.tex` (`arXiv:2304.06316v1`):
  - Lemma `\label{bound}` (`L437–510`), `\eqref{asym-form-1}` and `\eqref{asym-form-2}`:
    `Papers.«arxiv-2304.06316».norm_incomplete_dedekindOmega_sum_le`,
    `Papers.«arxiv-2304.06316».norm_incomplete_sumB_kernel_le`.

## Formalization notes

Lemma `\label{bound}` (`\eqref{asym-form-1}` and `\eqref{asym-form-2}`, `main.tex:444,451`) writes
`(24 n + k, p)^{1/2}`; the true GCD factor is `Nat.gcd (24 * n - (k : ℤ)).natAbs p`
(`(24 n - k, p)^{1/2}`). `Papers.«arxiv-2304.06316».not_salieSum_literal_add_k` constructs an
explicit prime-modulus family refuting the `(24 n + k, p)^{1/2}` bound for `k = 2`, `ε = 1/4`.
-/

public section

namespace Papers.arxiv_2304_06316

open Complex Finset
open scoped BigOperators Real

/-! ### 1. Discrete Fourier Completion and Logarithmic Harmonic Bound -/

private lemma card_fiber_surjective_hom {G H : Type*} [Group G] [Fintype G] [Group H]
    [DecidableEq H] {φ : G →* H} (hφ : Function.Surjective φ) (h : H) :
    #{g : G | φ g = h} = Nat.card φ.ker := by
  classical
  rw [Nat.card_eq_fintype_card]
  obtain ⟨g₀, rfl⟩ := hφ h
  refine Finset.card_bij (fun g hg ↦ ⟨g₀⁻¹ * g, ?_⟩) (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ heq ↦ mul_left_cancel (Subtype.mk.inj heq)) ?_
  · rw [MonoidHom.mem_ker, map_mul, map_inv, (mem_filter.mp hg).2, inv_mul_cancel]
  · rintro ⟨k, hk⟩ _
    exact ⟨g₀ * k, mem_filter.mpr ⟨mem_univ _, by rw [MonoidHom.mem_ker] at hk; simp [hk]⟩,
      by simp⟩

private lemma sum_comp_surjective_hom {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    {φ : G →* H} (hφ : Function.Surjective φ) (f : H → ℂ) :
    (∑ g : G, f (φ g)) = (Nat.card φ.ker : ℂ) * ∑ h : H, f h := by
  classical
  rw [Finset.sum_comp, Finset.image_univ_of_surjective hφ, mul_sum]
  exact sum_congr rfl fun h _ ↦ by rw [card_fiber_surjective_hom hφ h, nsmul_eq_mul]

private lemma sum_coprimeResidues_eq_sum_units {p : ℕ} [NeZero p] (f : ℕ → ℂ) :
    ∑ h ∈ coprimeResidues p, f h = ∑ w : (ZMod p)ˣ, f (w : ZMod p).val := by
  symm
  refine Finset.sum_bij (fun (w : (ZMod p)ˣ) _ ↦ (w : ZMod p).val) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro w _; rw [coprimeResidues_def, mem_filter, mem_range]
    exact ⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime w⟩
  · intro w₁ _ w₂ _ heq; exact Units.ext (ZMod.val_injective p heq)
  · intro h hh
    rw [coprimeResidues_def, mem_filter, mem_range] at hh
    refine ⟨ZMod.unitOfCoprime h hh.2, mem_univ _, ?_⟩
    change (h : ZMod p).val = h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hh.1]

private lemma zmod_stdExpChar_eq_exp_div {p : ℕ} (a : ℤ) :
    ZMod.stdExpChar p (a : ZMod p) =
      Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) * (a : ℂ)) := by
  rw [ZMod.stdExpChar_intCast, CircleMethod.stdExp_def]
  congr 1; push_cast; ring

private lemma exp_two_pi_I_div_congr {p : ℕ} (hp : 1 ≤ p) {a b : ℤ}
    (h : a ≡ b [ZMOD (p : ℤ)]) :
    Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) * (a : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) * (b : ℂ)) := by
  obtain ⟨k, hk⟩ := h.symm.dvd
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg :
      2 * Real.pi * Complex.I / (p : ℂ) * (a : ℂ) =
        2 * Real.pi * Complex.I / (p : ℂ) * (b : ℂ) +
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
    have hkC : (a : ℂ) - (b : ℂ) = (p : ℂ) * (k : ℂ) := by exact_mod_cast hk
    have haC : (a : ℂ) = (b : ℂ) + (p : ℂ) * (k : ℂ) := by linear_combination hkC
    rw [haC]; field_simp [hpC]
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma distInt_nat_div_ge {p j : ℕ} (hj1 : 1 ≤ j) (hjp : j < p) :
    ((min j (p - j) : ℕ) : ℝ) / (p : ℝ) ≤ Real.distInt ((j : ℝ) / (p : ℝ)) ∧
      0 < Real.distInt ((j : ℝ) / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  set x : ℝ := (j : ℝ) / (p : ℝ)
  have hmin_pos : 0 < ((min j (p - j) : ℕ) : ℝ) / (p : ℝ) := by
    have hmin_nat : 0 < min j (p - j) := lt_min hj1 (Nat.sub_pos_of_lt hjp)
    exact div_pos (Nat.cast_pos.mpr hmin_nat) hp_pos
  have hmin_le : ((min j (p - j) : ℕ) : ℝ) / (p : ℝ) ≤ Real.distInt x := by
    obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq x
    rw [hm]
    rcases le_or_gt m 0 with hm0 | hm1
    · have hmR : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
      have hmin_x : ((min j (p - j) : ℕ) : ℝ) / (p : ℝ) ≤ x := by
        refine div_le_div_of_nonneg_right ?_ hp_pos.le
        exact Nat.cast_le.mpr (min_le_left j (p - j))
      have hx0 : 0 ≤ x := by positivity
      exact hmin_x.trans (by rw [abs_of_nonneg (by linarith)]; linarith)
    · have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have h1x : 1 - x = ((p - j : ℕ) : ℝ) / (p : ℝ) := by
        rw [Nat.cast_sub hjp.le]; dsimp only [x]; field_simp [hp_pos.ne']
      have hmin_1x : ((min j (p - j) : ℕ) : ℝ) / (p : ℝ) ≤ 1 - x := by
        rw [h1x]
        refine div_le_div_of_nonneg_right ?_ hp_pos.le
        exact Nat.cast_le.mpr (min_le_right j (p - j))
      have hx1 : x ≤ 1 := (div_le_one hp_pos).mpr (by exact_mod_cast hjp.le)
      exact hmin_1x.trans (by rw [abs_of_nonpos (by linarith)]; linarith)
  exact ⟨hmin_le, hmin_pos.trans_le hmin_le⟩

private lemma sum_norm_exp_Icc_le {p : ℕ} [NeZero p] (hp : 1 ≤ p) {σ₁ σ₂ : ℤ} :
    ∑ t : ZMod p,
        (p : ℝ)⁻¹ *
          ‖∑ y ∈ Finset.Icc (max σ₁ 0) (min σ₂ ((p : ℤ) - 1)),
            ZMod.stdExpChar p (-t * (y : ZMod p))‖ ≤
      3 * (1 + Real.log (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  let J := Finset.Icc (max σ₁ 0) (min σ₂ ((p : ℤ) - 1))
  have hsum_val :
      ∑ t : ZMod p, (p : ℝ)⁻¹ * ‖∑ y ∈ J, ZMod.stdExpChar p (-t * (y : ZMod p))‖ =
        ∑ j ∈ Finset.range p,
          (p : ℝ)⁻¹ * ‖∑ y ∈ J, ZMod.stdExpChar p (-(j : ZMod p) * (y : ZMod p))‖ := by
    rw [← ZMod.sum_val_eq_sum_range
      (fun j ↦ (p : ℝ)⁻¹ * ‖∑ y ∈ J, ZMod.stdExpChar p (-(j : ZMod p) * (y : ZMod p))‖)]
    exact Finset.sum_congr rfl fun t _ ↦ by simp only [ZMod.natCast_zmod_val]
  have hsplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
    ext j; simp only [mem_range, mem_insert, mem_Ico]; omega
  rw [hsum_val, hsplit, Finset.sum_insert (by simp)]
  have ht0 :
      (p : ℝ)⁻¹ * ‖∑ y ∈ J, ZMod.stdExpChar p (-(0 : ZMod p) * (y : ZMod p))‖ ≤ 1 := by
    have h0 : ∑ y ∈ J, ZMod.stdExpChar p (-(0 : ZMod p) * (y : ZMod p)) = (J.card : ℂ) := by
      simp [ZMod.stdExpChar_zero]
    rw [h0, Complex.norm_natCast]
    have hJ_sub : J ⊆ Finset.Icc 0 ((p : ℤ) - 1) :=
      Finset.Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)
    have hcard_le : J.card ≤ p :=
      (Finset.card_le_card hJ_sub).trans_eq (by rw [Int.card_Icc]; omega)
    calc (p : ℝ)⁻¹ * (J.card : ℝ) ≤ (p : ℝ)⁻¹ * (p : ℝ) := by gcongr
      _ = 1 := inv_mul_cancel₀ hp_pos.ne'
  have ht_pos : ∀ j ∈ Finset.Ico 1 p,
      (p : ℝ)⁻¹ * ‖∑ y ∈ J, ZMod.stdExpChar p (-(j : ZMod p) * (y : ZMod p))‖ ≤
        ((min j (p - j) : ℕ) : ℝ)⁻¹ := by
    intro j hj
    rcases mem_Ico.mp hj with ⟨hj1, hjp⟩
    have ⟨hdist_ge, hdist_pos⟩ := distInt_nat_div_ge hj1 hjp
    have hmin_pos : (0 : ℝ) < ((min j (p - j) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_min hj1 (Nat.sub_pos_of_lt hjp))
    by_cases hJ_ne : max σ₁ 0 ≤ min σ₂ ((p : ℤ) - 1)
    · have hIcc_eq : J = Finset.Ioc (max σ₁ 0 - 1) (min σ₂ ((p : ℤ) - 1)) := by
        ext y; simp only [J, mem_Icc, mem_Ioc]; omega
      have hterm : ∀ y : ℤ,
          ZMod.stdExpChar p (-(j : ZMod p) * (y : ZMod p)) =
            CircleMethod.stdExp ((y : ℝ) * (-((j : ℝ) / (p : ℝ)))) := fun y ↦ by
        rw [show -(j : ZMod p) * (y : ZMod p) = ((-((j : ℤ) * y) : ℤ) : ZMod p) by
          push_cast; ring, ZMod.stdExpChar_intCast]
        congr 1; push_cast; ring
      rw [hIcc_eq]; simp_rw [hterm]
      have hbound := (CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap
        (by omega : max σ₁ 0 - 1 ≤ min σ₂ ((p : ℤ) - 1)) (-((j : ℝ) / (p : ℝ)))).trans
        (Real.expSumCap_le_inv_distInt (by rwa [Real.distInt_neg]))
      rw [Real.distInt_neg] at hbound
      have hinv : (Real.distInt ((j : ℝ) / (p : ℝ)))⁻¹ ≤
          (p : ℝ) / ((min j (p - j) : ℕ) : ℝ) := by
        rw [inv_le_comm₀ hdist_pos (div_pos hp_pos hmin_pos), inv_div]
        exact hdist_ge
      calc (p : ℝ)⁻¹ * ‖∑ y ∈ Finset.Ioc (max σ₁ 0 - 1) (min σ₂ ((p : ℤ) - 1)),
            CircleMethod.stdExp ((y : ℝ) * (-((j : ℝ) / (p : ℝ))))‖
          ≤ (p : ℝ)⁻¹ * ((p : ℝ) / ((min j (p - j) : ℕ) : ℝ)) := by
            gcongr; exact hbound.trans hinv
        _ = ((min j (p - j) : ℕ) : ℝ)⁻¹ := by field_simp [hp_pos.ne']
    · have hJe : J = ∅ := Finset.Icc_eq_empty hJ_ne
      rw [hJe, sum_empty, norm_zero, mul_zero]; positivity
  have hsum_ico :
      ∑ j ∈ Finset.Ico 1 p,
          (p : ℝ)⁻¹ * ‖∑ y ∈ J, ZMod.stdExpChar p (-(j : ZMod p) * (y : ZMod p))‖ ≤
        2 * (Real.log (p : ℝ) + 1) := by
    refine (Finset.sum_le_sum ht_pos).trans ?_
    have hsplit_ico : Finset.Ico 1 p = Finset.Icc 1 (p / 2) ∪ Finset.Ico (p / 2 + 1) p := by
      ext j; simp only [mem_Ico, mem_union, mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (p / 2)) (Finset.Ico (p / 2 + 1) p) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      rw [mem_Icc] at hj1; rw [mem_Ico] at hj2; omega
    rw [hsplit_ico, Finset.sum_union hdisj]
    have hs1 : ∑ j ∈ Finset.Icc 1 (p / 2), ((min j (p - j) : ℕ) : ℝ)⁻¹ ≤
        ∑ m ∈ Finset.Icc 1 p, (m : ℝ)⁻¹ := by
      have hcon : ∑ j ∈ Finset.Icc 1 (p / 2), ((min j (p - j) : ℕ) : ℝ)⁻¹ =
          ∑ j ∈ Finset.Icc 1 (p / 2), (j : ℝ)⁻¹ := Finset.sum_congr rfl fun j hj ↦ by
        have hj' := mem_Icc.mp hj; rw [min_eq_left (by omega)]
      rw [hcon]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (Nat.div_le_self p 2)) fun _ _ _ ↦ by positivity
    have hs2 : ∑ j ∈ Finset.Ico (p / 2 + 1) p, ((min j (p - j) : ℕ) : ℝ)⁻¹ ≤
        ∑ m ∈ Finset.Icc 1 p, (m : ℝ)⁻¹ := by
      have hcon : ∑ j ∈ Finset.Ico (p / 2 + 1) p, ((min j (p - j) : ℕ) : ℝ)⁻¹ =
          ∑ j ∈ Finset.Ico (p / 2 + 1) p, ((p - j : ℕ) : ℝ)⁻¹ :=
        Finset.sum_congr rfl fun j hj ↦ by have hj' := mem_Ico.mp hj; rw [min_eq_right (by omega)]
      rw [hcon]
      have hinj : (Finset.Ico (p / 2 + 1) p).image (fun j ↦ p - j) ⊆ Finset.Icc 1 p := by
        intro m hm; rcases mem_image.mp hm with ⟨j, hj, rfl⟩
        rw [mem_Ico] at hj; rw [mem_Icc]; omega
      rw [← Finset.sum_image (f := fun m : ℕ ↦ (m : ℝ)⁻¹) (g := fun j ↦ p - j)
        fun j₁ hj₁ j₂ hj₂ heq ↦ by rw [mem_coe, mem_Ico] at hj₁ hj₂; dsimp only at heq; omega]
      exact Finset.sum_le_sum_of_subset_of_nonneg hinj fun _ _ _ ↦ by positivity
    have hlog := Nat.sum_Icc_inv_le_log_add_one hp
    linarith
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
  linarith

private lemma one_add_log_le_rpow {δ x : ℝ} (hδ : 0 < δ) (hx : 1 ≤ x) :
    1 + Real.log x ≤ (1 + 1 / δ) * x ^ δ := by
  have hx_pos : 0 < x := by linarith
  have hpow_ge : 1 ≤ x ^ δ := Real.one_le_rpow hx hδ.le
  have hlog : Real.log (x ^ δ) ≤ x ^ δ - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_rpow hx_pos] at hlog
  have hlogx : Real.log x ≤ x ^ δ / δ := by rw [le_div_iff₀ hδ]; linarith
  calc 1 + Real.log x ≤ 1 * x ^ δ + x ^ δ / δ := by linarith
    _ = (1 + 1 / δ) * x ^ δ := by ring

/-- **Discrete Fourier completion on `coprimeResidues p`**: for `p ≥ 1`, any linear multiplier
`D : ℤ`, any shift `s : ℤ`, any interval bounds `σ₁ σ₂ : ℤ`, and any summand `f : ℕ → ℂ`,
filtering `coprimeResidues p` by `σ₁ ≤ (D * modNegInv h p + s) % p ≤ σ₂` expands into a
weighted average of twisted sums over `coprimeResidues p`. -/
theorem fourier_incomplete_coprimeResidues_eq {p : ℕ} (hp : 1 ≤ p) (D s σ₁ σ₂ : ℤ)
    (f : ℕ → ℂ) :
    ∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
        σ₁ ≤ (D * modNegInv (h : ℤ) p + s) % (p : ℤ) ∧
          (D * modNegInv (h : ℤ) p + s) % (p : ℤ) ≤ σ₂), f h =
      (p : ℂ)⁻¹ *
        (have : NeZero p := ⟨by omega⟩
        ∑ t : ZMod p,
          (ZMod.stdExpChar p (t * (s : ZMod p)) *
            ∑ y ∈ Finset.Icc (max σ₁ 0) (min σ₂ ((p : ℤ) - 1)),
              ZMod.stdExpChar p (-t * (y : ZMod p))) *
          ∑ h ∈ coprimeResidues p,
            f h * Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
              (((t.val : ℤ) * D * modNegInv (h : ℤ) p : ℤ) : ℂ))) := by
  have : NeZero p := ⟨by omega⟩
  have hpZ : (0 : ℤ) < (p : ℤ) := by omega
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let J := Finset.Icc (max σ₁ 0) (min σ₂ ((p : ℤ) - 1))
  have hfilt_eq :
      ∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
          σ₁ ≤ (D * modNegInv (h : ℤ) p + s) % (p : ℤ) ∧
            (D * modNegInv (h : ℤ) p + s) % (p : ℤ) ≤ σ₂), f h =
        ∑ h ∈ coprimeResidues p,
          f h * ∑ y ∈ J,
            if ((D * modNegInv (h : ℤ) p + s : ℤ) : ZMod p) - (y : ZMod p) = 0 then
              (1 : ℂ) else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    set x : ℤ := (D * modNegInv (h : ℤ) p + s) % (p : ℤ)
    have hx0 : 0 ≤ x := Int.emod_nonneg _ hpZ.ne'
    have hxp : x < (p : ℤ) := Int.emod_lt_of_pos _ hpZ
    have hmod_x : ((D * modNegInv (h : ℤ) p + s : ℤ) : ZMod p) = (x : ZMod p) := by
      rw [ZMod.intCast_eq_intCast_iff]; exact (Int.mod_modEq _ _).symm
    have hinj : ∀ y ∈ J,
        (((D * modNegInv (h : ℤ) p + s : ℤ) : ZMod p) - (y : ZMod p) = 0) ↔ x = y := by
      intro y hy
      rw [hmod_x, sub_eq_zero, ZMod.intCast_eq_intCast_iff]
      have hy0 : 0 ≤ y := (le_max_right σ₁ 0).trans (mem_Icc.mp hy).1
      have hyp : y < (p : ℤ) := (mem_Icc.mp hy).2.trans (min_le_right σ₂ ((p : ℤ) - 1)) |>.trans_lt
        (by omega)
      refine ⟨fun hmod ↦ ?_, fun heq ↦ by rw [heq]⟩
      obtain ⟨k, hk⟩ := hmod.symm.dvd
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk; omega
    have hsum_ind :
        (∑ y ∈ J,
            if ((D * modNegInv (h : ℤ) p + s : ℤ) : ZMod p) - (y : ZMod p) = 0 then
              (1 : ℂ) else 0) =
          if x ∈ J then 1 else 0 := by
      classical
      have hcon :
          (∑ y ∈ J,
              if ((D * modNegInv (h : ℤ) p + s : ℤ) : ZMod p) - (y : ZMod p) = 0 then
                (1 : ℂ) else 0) =
            ∑ y ∈ J, if x = y then (1 : ℂ) else 0 :=
        Finset.sum_congr rfl fun y hy ↦ by
          by_cases h1 : ((D * modNegInv (h : ℤ) p + s : ℤ) : ZMod p) - (y : ZMod p) = 0
          · rw [ite_eq_left h1, ite_eq_left ((hinj y hy).mp h1)]
          · rw [ite_eq_right h1, ite_eq_right (fun h2 ↦ h1 ((hinj y hy).mpr h2))]
      rw [hcon, Finset.sum_ite_eq]
    rw [hsum_ind]
    have hxJ : x ∈ J ↔ σ₁ ≤ x ∧ x ≤ σ₂ := by simp only [J, mem_Icc]; omega
    by_cases h1 : σ₁ ≤ x ∧ x ≤ σ₂
    · rw [ite_eq_left h1, ite_eq_left (hxJ.mpr h1), mul_one]
    · rw [ite_eq_right h1, ite_eq_right (fun h2 ↦ h1 (hxJ.mp h2)), mul_zero]
  rw [hfilt_eq]
  have horth (h : ℕ) (y : ℤ) :
      (if ((D * modNegInv (h : ℤ) p + s : ℤ) : ZMod p) - (y : ZMod p) = 0 then (1 : ℂ) else 0) =
        (p : ℂ)⁻¹ * ∑ t : ZMod p,
          ZMod.stdExpChar p (t * (s : ZMod p)) * ZMod.stdExpChar p (-t * (y : ZMod p)) *
            Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
              (((t.val : ℤ) * D * modNegInv (h : ℤ) p : ℤ) : ℂ)) := by
    have hsum := ZMod.sum_stdExpChar_mul p
      (((D * modNegInv (h : ℤ) p + s : ℤ) : ZMod p) - (y : ZMod p))
    have hsplit : (if ((D * modNegInv (h : ℤ) p + s : ℤ) : ZMod p) - (y : ZMod p) = 0 then
        (1 : ℂ) else 0) =
        (p : ℂ)⁻¹ * ∑ t : ZMod p,
          ZMod.stdExpChar p
            (t * (((D * modNegInv (h : ℤ) p + s : ℤ) : ZMod p) - (y : ZMod p))) := by
      have hcomm :
          ∑ t : ZMod p, ZMod.stdExpChar p
              (t * (((D * modNegInv (h : ℤ) p + s : ℤ) : ZMod p) - (y : ZMod p))) =
            ∑ t : ZMod p, ZMod.stdExpChar p
              ((((D * modNegInv (h : ℤ) p + s : ℤ) : ZMod p) - (y : ZMod p)) * t) :=
        Finset.sum_congr rfl fun t _ ↦ by rw [mul_comm]
      rw [hcomm, hsum]
      split_ifs <;> simp [hpC]
    rw [hsplit]; congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hadd : t * (((D * modNegInv (h : ℤ) p + s : ℤ) : ZMod p) - (y : ZMod p)) =
        t * (s : ZMod p) + (-t * (y : ZMod p)) +
          (((t.val : ℤ) * D * modNegInv (h : ℤ) p : ℤ) : ZMod p) := by
      push_cast; rw [ZMod.natCast_zmod_val]; ring
    rw [hadd, ZMod.stdExpChar_add, ZMod.stdExpChar_add, zmod_stdExpChar_eq_exp_div]
  simp_rw [horth]
  have hlhs :
      (∑ h ∈ coprimeResidues p, f h * ∑ y ∈ J, (p : ℂ)⁻¹ * ∑ t : ZMod p,
          ZMod.stdExpChar p (t * (s : ZMod p)) * ZMod.stdExpChar p (-t * (y : ZMod p)) *
            Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
              (((t.val : ℤ) * D * modNegInv (h : ℤ) p : ℤ) : ℂ))) =
        ∑ t : ZMod p, ∑ h ∈ coprimeResidues p, f h * ((p : ℂ)⁻¹ * ∑ y ∈ J,
          ZMod.stdExpChar p (t * (s : ZMod p)) * ZMod.stdExpChar p (-t * (y : ZMod p)) *
            Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
              (((t.val : ℤ) * D * modNegInv (h : ℤ) p : ℤ) : ℂ))) := by
    trans ∑ h ∈ coprimeResidues p, ∑ t : ZMod p, f h * ((p : ℂ)⁻¹ * ∑ y ∈ J,
        ZMod.stdExpChar p (t * (s : ZMod p)) * ZMod.stdExpChar p (-t * (y : ZMod p)) *
          Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
            (((t.val : ℤ) * D * modNegInv (h : ℤ) p : ℤ) : ℂ)))
    · refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [← Finset.mul_sum, Finset.sum_comm (s := J), Finset.mul_sum, Finset.mul_sum]
    · exact Finset.sum_comm
  rw [hlhs, mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  calc ∑ h ∈ coprimeResidues p, f h * ((p : ℂ)⁻¹ * ∑ y ∈ J,
          ZMod.stdExpChar p (t * (s : ZMod p)) * ZMod.stdExpChar p (-t * (y : ZMod p)) *
            Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
              (((t.val : ℤ) * D * modNegInv (h : ℤ) p : ℤ) : ℂ)))
      = (p : ℂ)⁻¹ * ∑ h ∈ coprimeResidues p, ∑ y ∈ J,
          (ZMod.stdExpChar p (t * (s : ZMod p)) * ZMod.stdExpChar p (-t * (y : ZMod p))) *
            (f h * Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
              (((t.val : ℤ) * D * modNegInv (h : ℤ) p : ℤ) : ℂ))) := by
        have hstep : ∀ h : ℕ,
            f h * ((p : ℂ)⁻¹ * ∑ y ∈ J,
                ZMod.stdExpChar p (t * (s : ZMod p)) * ZMod.stdExpChar p (-t * (y : ZMod p)) *
                  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
                    (((t.val : ℤ) * D * modNegInv (h : ℤ) p : ℤ) : ℂ))) =
              (p : ℂ)⁻¹ * ∑ y ∈ J,
                (ZMod.stdExpChar p (t * (s : ZMod p)) * ZMod.stdExpChar p (-t * (y : ZMod p))) *
                  (f h * Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
                    (((t.val : ℤ) * D * modNegInv (h : ℤ) p : ℤ) : ℂ))) := fun h ↦ by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
        rw [Finset.sum_congr rfl fun h _ ↦ hstep h, ← Finset.mul_sum]
    _ = (p : ℂ)⁻¹ * ((ZMod.stdExpChar p (t * (s : ZMod p)) *
          ∑ y ∈ J, ZMod.stdExpChar p (-t * (y : ZMod p))) *
          ∑ h ∈ coprimeResidues p, f h * Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
            (((t.val : ℤ) * D * modNegInv (h : ℤ) p : ℤ) : ℂ))) := by
        rw [Finset.sum_comm]
        have hinner :
            (∑ y ∈ J, ∑ h ∈ coprimeResidues p,
                (ZMod.stdExpChar p (t * (s : ZMod p)) * ZMod.stdExpChar p (-t * (y : ZMod p))) *
                  (f h * Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
                    (((t.val : ℤ) * D * modNegInv (h : ℤ) p : ℤ) : ℂ)))) =
              (ZMod.stdExpChar p (t * (s : ZMod p)) *
                ∑ y ∈ J, ZMod.stdExpChar p (-t * (y : ZMod p))) *
                ∑ h ∈ coprimeResidues p, f h * Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
                  (((t.val : ℤ) * D * modNegInv (h : ℤ) p : ℤ) : ℂ)) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.mul_sum]
        rw [hinner]

/-! ### 2. Complete Salié Bound and Repaired Lemma 3.1 (1)–(2) -/

private lemma card_ker_pos {G H : Type*} [Group G] [Finite G] [Group H]
    (φ : G →* H) : 0 < Nat.card φ.ker := Nat.card_pos

private lemma gcd_natAbs_twentyFour_mul_le (a : ℤ) {p : ℕ} (hp : 1 ≤ p) :
    Nat.gcd a.natAbs (24 * p) ≤ 24 * Nat.gcd a.natAbs p := by
  have hpos : 0 < 24 * Nat.gcd a.natAbs p := by
    have := Nat.gcd_pos_of_pos_right a.natAbs hp; omega
  refine Nat.le_of_dvd hpos ?_
  have hgcd : Nat.gcd a.natAbs (24 * p) ∣ Nat.gcd (24 * a.natAbs) (24 * p) :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left a.natAbs (24 * p)).trans (dvd_mul_left a.natAbs 24))
      (Nat.gcd_dvd_right a.natAbs (24 * p))
  rwa [Nat.gcd_mul_left] at hgcd

private lemma gcd_natAbs_eq_of_modEq {a b : ℤ} {p : ℕ} (h : a ≡ b [ZMOD (p : ℤ)]) :
    Nat.gcd a.natAbs p = Nat.gcd b.natAbs p := by
  obtain ⟨q, hq⟩ := h.symm.dvd
  refine Nat.dvd_antisymm (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
    (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
  · exact Int.natCast_dvd.mp <| by
      have : b = a - (p : ℤ) * q := by linarith
      rw [this]; exact dvd_sub (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))
        (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)) q)
  · exact Int.natCast_dvd.mp <| by
      have : a = b + (p : ℤ) * q := by linarith
      rw [this]; exact dvd_add (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))
        (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)) q)

private lemma neg_unitInv_modEq_modNegInv {q h : ℕ} [NeZero q] (hcop : Nat.Coprime h q)
    (u : (ZMod (24 * q))ˣ) (hu : ZMod.unitsMap (dvd_mul_left q 24) u = ZMod.unitOfCoprime h hcop) :
    ((u : ZMod (24 * q)).val : ℤ) ≡ (h : ℤ) [ZMOD (q : ℤ)] ∧
      (((u : ZMod (24 * q)).val : ℤ) *
        (-(((u⁻¹ : (ZMod (24 * q))ˣ) : ZMod (24 * q)).val : ℤ)) ≡ -1 [ZMOD ((24 * q : ℕ) : ℤ)]) ∧
      (-(((u⁻¹ : (ZMod (24 * q))ˣ) : ZMod (24 * q)).val : ℤ) ≡
        modNegInv (h : ℤ) q [ZMOD (q : ℤ)]) := by
  have : NeZero (24 * q) := ⟨by have := NeZero.pos q; omega⟩
  set uNat : ℕ := (u : ZMod (24 * q)).val
  set uInvNat : ℕ := ((u⁻¹ : (ZMod (24 * q))ˣ) : ZMod (24 * q)).val
  have hu_mod : (uNat : ℤ) ≡ (h : ℤ) [ZMOD (q : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    have hval : ((ZMod.unitsMap (dvd_mul_left q 24) u : (ZMod q)ˣ) : ZMod q) = (h : ZMod q) := by
      rw [hu]; rfl
    have hval2 :
        ((ZMod.unitsMap (dvd_mul_left q 24) u : (ZMod q)ˣ) : ZMod q) = (uNat : ZMod q) := by
      rw [ZMod.unitsMap_val, ← ZMod.castHom_apply (h := dvd_mul_left q 24),
        ← ZMod.natCast_zmod_val (u : ZMod (24 * q)), map_natCast]
    simpa [uNat] using hval2.symm.trans hval
  have hu_inv : (uNat : ℤ) * (-(uInvNat : ℤ)) ≡ -1 [ZMOD ((24 * q : ℕ) : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    change (uNat : ZMod (24 * q)) * (-(uInvNat : ZMod (24 * q))) = -1
    rw [show (uNat : ZMod (24 * q)) = (u : ZMod (24 * q)) from ZMod.natCast_zmod_val _,
      show (uInvNat : ZMod (24 * q)) = ((u⁻¹ : (ZMod (24 * q))ˣ) : ZMod (24 * q)) from
        ZMod.natCast_zmod_val _,
      mul_neg, Units.mul_inv]
  have hinv_mod : -(uInvNat : ℤ) ≡ modNegInv (h : ℤ) q [ZMOD (q : ℤ)] := by
    have h1 : (h : ℤ) * (-(uInvNat : ℤ)) ≡ -1 [ZMOD (q : ℤ)] :=
      (Int.ModEq.mul_right (-(uInvNat : ℤ)) hu_mod).symm.trans
        (hu_inv.of_dvd (by exact_mod_cast dvd_mul_left q 24))
    have h2 : (h : ℤ) * modNegInv (h : ℤ) q ≡ -1 [ZMOD (q : ℤ)] :=
      mul_modNegInv_modEq_neg_one (by simpa [Int.gcd_def] using hcop.gcd_eq_one)
    rw [← ZMod.intCast_eq_intCast_iff] at h1 h2 ⊢
    have hunit : IsUnit ((h : ℤ) : ZMod q) := by
      rw [Int.cast_natCast]; exact ⟨ZMod.unitOfCoprime h hcop, rfl⟩
    exact hunit.mul_left_cancel (by push_cast at h1 h2 ⊢; exact h1.trans h2.symm)
  exact ⟨hu_mod, hu_inv, hinv_mod⟩

private lemma complete_dedekindOmega_sum_eq {p : ℕ} (hp : 1 ≤ p) (k : ℕ) (n m : ℤ) :
    let φ : (ZMod (24 * p))ˣ →* (ZMod p)ˣ := ZMod.unitsMap (dvd_mul_left p 24)
    let a : ℤ := (k : ℤ) * (1 - 3 * (p : ℤ)) - 24 * n
    let b : ℤ := (k : ℤ) * ((p : ℤ) ^ 2 + 1) - 24 * m
    (Nat.card φ.ker : ℂ) *
        ∑ h ∈ coprimeResidues p,
          dedekindOmega (h : ℤ) p ^ k *
            Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
              ((-n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ))) =
      unitTwistedKloosterman (24 * p)
        (fun u ↦ (jacobiSym (p : ℤ) ((u : ZMod (24 * p)).val) : ℂ) ^ k) a b := by
  intro φ a b
  have : NeZero p := ⟨by omega⟩
  have : NeZero (24 * p) := ⟨by omega⟩
  rw [sum_coprimeResidues_eq_sum_units
    (fun h ↦ dedekindOmega (h : ℤ) p ^ k * Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
      ((-n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ))))]
  rw [← sum_comp_surjective_hom (ZMod.unitsMap_surjective (dvd_mul_left p 24))]
  rw [unitTwistedKloosterman_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  set uNat : ℕ := (u : ZMod (24 * p)).val
  set uInvNat : ℕ := ((u⁻¹ : (ZMod (24 * p))ˣ) : ZMod (24 * p)).val
  set wNat : ℕ := (φ u : ZMod p).val
  have hcop_u : Nat.Coprime uNat (24 * p) := ZMod.val_coe_unit_coprime u
  have hcop_w : Nat.Coprime wNat p := ZMod.val_coe_unit_coprime (φ u)
  have hunit_eq : φ u = ZMod.unitOfCoprime wNat hcop_w :=
    Units.ext (by change (φ u : ZMod p) = (wNat : ZMod p); rw [ZMod.natCast_zmod_val])
  obtain ⟨hu_mod_w, hu_inv, hinv_mod⟩ := neg_unitInv_modEq_modNegInv hcop_w u hunit_eq
  have homega : dedekindOmega (wNat : ℤ) p ^ k = dedekindOmega (uNat : ℤ) p ^ k := by
    congr 1; rw [dedekindOmega_def, dedekindOmega_def, GaussSum.dedekindSum_congr hu_mod_w.symm]
  have hexp_klo :
      Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
          ((-n : ℂ) * (wNat : ℂ) + (m : ℂ) * (modNegInv (wNat : ℤ) p : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
          ((-n : ℂ) * (uNat : ℂ) + (m : ℂ) * (-(uInvNat : ℤ) : ℂ))) := by
    have hcong := (Int.ModEq.mul_left (-n) hu_mod_w.symm).add (Int.ModEq.mul_left m hinv_mod.symm)
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_natCast] using
      exp_two_pi_I_div_congr hp hcong
  rw [homega, hexp_klo, dedekindOmega_pow_eq_jacobiSym_pow_mul_exp hp hcop_u hu_inv k, mul_assoc]
  congr 1
  have hcast_eq :
      ((a * (uNat : ℤ) + b * (uInvNat : ℤ) : ℤ) : ZMod (24 * p)) =
        (a : ZMod (24 * p)) * (u : ZMod (24 * p)) +
          (b : ZMod (24 * p)) * ((u⁻¹ : (ZMod (24 * p))ˣ) : ZMod (24 * p)) := by
    push_cast
    simp only [uNat, uInvNat, ZMod.natCast_zmod_val]
  rw [← hcast_eq, zmod_stdExpChar_eq_exp_div (p := 24 * p)
    (a * (uNat : ℤ) + b * (uInvNat : ℤ)), ← Complex.exp_add]
  congr 1
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [a, b]; push_cast; field_simp [hpC]; ring

private lemma norm_complete_dedekindOmega_sum_le {p : ℕ} (hp : 1 ≤ p) (k : ℕ) (n m : ℤ)
    {ε : ℝ} (hε : 0 < ε) :
    ‖∑ h ∈ coprimeResidues p,
        dedekindOmega (h : ℤ) p ^ k *
          Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
            ((-n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ)))‖ ≤
      (192 * (24 : ℝ) ^ (ε / 2) * Nat.divisorRpowBoundConst (ε / 2)) *
        Real.sqrt (Nat.gcd (24 * n - (k : ℤ)).natAbs p) * (p : ℝ) ^ (1 / 2 + ε / 2) := by
  let φ : (ZMod (24 * p))ˣ →* (ZMod p)ˣ := ZMod.unitsMap (dvd_mul_left p 24)
  let a : ℤ := (k : ℤ) * (1 - 3 * (p : ℤ)) - 24 * n
  let b : ℤ := (k : ℤ) * ((p : ℤ) ^ 2 + 1) - 24 * m
  have hker_pos : (1 : ℝ) ≤ (Nat.card φ.ker : ℝ) := by exact_mod_cast card_ker_pos φ
  have htw := norm_twentyFourMul_jacobi_le hp k a b
  rw [← complete_dedekindOmega_sum_eq hp k n m, norm_mul, Complex.norm_natCast] at htw
  have hsum_le :
      ‖∑ h ∈ coprimeResidues p,
          dedekindOmega (h : ℤ) p ^ k *
            Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
              ((-n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ)))‖ ≤
        8 * ((24 * p).divisors.card : ℝ) *
          Real.sqrt (Nat.gcd (Int.gcd a b) (24 * p)) * Real.sqrt (24 * (p : ℝ)) :=
    (le_mul_of_one_le_left (norm_nonneg _) hker_pos).trans htw
  have hdivC_nn : 0 ≤ Nat.divisorRpowBoundConst (ε / 2) :=
    (Nat.divisorRpowBoundConst_pos (half_pos hε)).le
  have hdiv_le : ((24 * p).divisors.card : ℝ) ≤
      Nat.divisorRpowBoundConst (ε / 2) * (24 : ℝ) ^ (ε / 2) * (p : ℝ) ^ (ε / 2) := by
    have h1 := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow (half_pos hε) (24 * p)
    have h24p : ((24 * p : ℕ) : ℝ) ^ (ε / 2) = (24 : ℝ) ^ (ε / 2) * (p : ℝ) ^ (ε / 2) := by
      rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), Nat.cast_ofNat]
    rw [h24p] at h1
    linarith
  have ha_mod : a ≡ -(24 * n - (k : ℤ)) [ZMOD (p : ℤ)] := by
    dsimp only [a]; rw [Int.modEq_iff_dvd]; exact ⟨3 * (k : ℤ), by ring⟩
  have hgcd_mod : Nat.gcd a.natAbs p = Nat.gcd (24 * n - (k : ℤ)).natAbs p := by
    rw [gcd_natAbs_eq_of_modEq ha_mod, Int.natAbs_neg]
  have hgcd_le : Nat.gcd (Int.gcd a b) (24 * p) ≤ 24 * Nat.gcd (24 * n - (k : ℤ)).natAbs p := by
    have hd1 : Nat.gcd (Int.gcd a b) (24 * p) ∣ Nat.gcd a.natAbs (24 * p) :=
      Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)
    exact (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) hd1).trans
      ((gcd_natAbs_twentyFour_mul_le a hp).trans_eq (by rw [hgcd_mod]))
  have hsqrt_gcd : Real.sqrt (Nat.gcd (Int.gcd a b) (24 * p)) ≤
      Real.sqrt 24 * Real.sqrt (Nat.gcd (24 * n - (k : ℤ)).natAbs p) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hgcd_le)
  have hsqrt_24p : Real.sqrt (24 * (p : ℝ)) = Real.sqrt 24 * (p : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_mul (by norm_num)]
    congr 1
    exact Real.sqrt_eq_rpow (p : ℝ)
  have hp_rpow : (p : ℝ) ^ (ε / 2) * (p : ℝ) ^ (1 / 2 : ℝ) = (p : ℝ) ^ (1 / 2 + ε / 2) := by
    rw [← Real.rpow_add (by positivity), add_comm]
  have hsq24 : Real.sqrt 24 * Real.sqrt 24 = 24 := Real.mul_self_sqrt (by norm_num)
  rw [hsqrt_24p] at hsum_le
  calc ‖∑ h ∈ coprimeResidues p, _‖
      ≤ 8 * ((24 * p).divisors.card : ℝ) *
          Real.sqrt (Nat.gcd (Int.gcd a b) (24 * p)) * (Real.sqrt 24 * (p : ℝ) ^ (1 / 2 : ℝ)) :=
        hsum_le
    _ ≤ 8 * (Nat.divisorRpowBoundConst (ε / 2) * (24 : ℝ) ^ (ε / 2) * (p : ℝ) ^ (ε / 2)) *
          (Real.sqrt 24 * Real.sqrt (Nat.gcd (24 * n - (k : ℤ)).natAbs p)) *
          (Real.sqrt 24 * (p : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
    _ = (192 * (24 : ℝ) ^ (ε / 2) * Nat.divisorRpowBoundConst (ε / 2)) *
          Real.sqrt (Nat.gcd (24 * n - (k : ℤ)).natAbs p) * (p : ℝ) ^ (1 / 2 + ε / 2) := by
        rw [← hp_rpow]
        calc _ = (8 * (Real.sqrt 24 * Real.sqrt 24)) * (24 : ℝ) ^ (ε / 2) *
                Nat.divisorRpowBoundConst (ε / 2) *
                Real.sqrt (Nat.gcd (24 * n - (k : ℤ)).natAbs p) *
                ((p : ℝ) ^ (ε / 2) * (p : ℝ) ^ (1 / 2 : ℝ)) := by ring
          _ = _ := by rw [hsq24]; ring

/-- **Repaired shifted incomplete Salié sum bound**: for every `ε > 0`, there exists `C₁ > 0`
(depending only on `ε`) such that for every `k : ℕ`, `n m : ℤ`, `p ≥ 1`, and arbitrary congruence
filter `σ₁ ≤ (D * modNegInv h p + s) % p ≤ σ₂`, the incomplete Dedekind-twisted Kloosterman sum
is bounded by `C₁ * √(gcd (24n - k) p) * p^(1/2 + ε)`. -/
theorem norm_incomplete_dedekindOmega_sum_shift_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ > 0, ∀ (k : ℕ) (n m : ℤ) (p : ℕ) (_hp : 1 ≤ p) (D s σ₁ σ₂ : ℤ),
      ‖∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
          σ₁ ≤ (D * modNegInv (h : ℤ) p + s) % (p : ℤ) ∧
            (D * modNegInv (h : ℤ) p + s) % (p : ℤ) ≤ σ₂),
          dedekindOmega (h : ℤ) p ^ k *
            Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
              ((-n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ)))‖ ≤
        C₁ * Real.sqrt (Nat.gcd (24 * n - (k : ℤ)).natAbs p) * (p : ℝ) ^ (1 / 2 + ε) := by
  let C₀ : ℝ := 192 * (24 : ℝ) ^ (ε / 2) * Nat.divisorRpowBoundConst (ε / 2)
  let C₁ : ℝ := 3 * (1 + 2 / ε) * C₀
  have hdivC_pos : 0 < Nat.divisorRpowBoundConst (ε / 2) :=
    Nat.divisorRpowBoundConst_pos (half_pos hε)
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  refine ⟨C₁, hC₁_pos, fun k n m p hp D s σ₁ σ₂ ↦ ?_⟩
  have : NeZero p := ⟨by omega⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  let f : ℕ → ℂ := fun h ↦
    dedekindOmega (h : ℤ) p ^ k *
      Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
        ((-n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ)))
  rw [fourier_incomplete_coprimeResidues_eq hp D s σ₁ σ₂ f, norm_mul, norm_inv,
    Complex.norm_natCast]
  have htri :
      ‖∑ t : ZMod p,
          (ZMod.stdExpChar p (t * (s : ZMod p)) *
            ∑ y ∈ Finset.Icc (max σ₁ 0) (min σ₂ ((p : ℤ) - 1)),
              ZMod.stdExpChar p (-t * (y : ZMod p))) *
          ∑ h ∈ coprimeResidues p,
            f h * Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
              (((t.val : ℤ) * D * modNegInv (h : ℤ) p : ℤ) : ℂ))‖ ≤
        ∑ t : ZMod p,
          ‖∑ y ∈ Finset.Icc (max σ₁ 0) (min σ₂ ((p : ℤ) - 1)),
              ZMod.stdExpChar p (-t * (y : ZMod p))‖ *
            (C₀ * Real.sqrt (Nat.gcd (24 * n - (k : ℤ)).natAbs p) * (p : ℝ) ^ (1 / 2 + ε / 2)) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
    rw [norm_mul, norm_mul, ZMod.norm_stdExpChar, one_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hcon :
        (∑ h ∈ coprimeResidues p,
            f h * Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
              (((t.val : ℤ) * D * modNegInv (h : ℤ) p : ℤ) : ℂ))) =
          ∑ h ∈ coprimeResidues p,
            dedekindOmega (h : ℤ) p ^ k *
              Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
                ((-n : ℂ) * (h : ℂ) +
                  ((m + (t.val : ℤ) * D : ℤ) : ℂ) * (modNegInv (h : ℤ) p : ℂ))) :=
      Finset.sum_congr rfl fun h _ ↦ by
        dsimp only [f]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hcon]
    exact norm_complete_dedekindOmega_sum_le hp k n (m + (t.val : ℤ) * D) hε
  have hlog_bound : 3 * (1 + Real.log (p : ℝ)) ≤ 3 * (1 + 2 / ε) * (p : ℝ) ^ (ε / 2) := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have h1 := one_add_log_le_rpow (half_pos hε) hp1
    rw [show 1 / (ε / 2) = 2 / ε by ring] at h1
    nlinarith
  have hp_rpow : (p : ℝ) ^ (ε / 2) * (p : ℝ) ^ (1 / 2 + ε / 2) = (p : ℝ) ^ (1 / 2 + ε) := by
    rw [← Real.rpow_add hp_pos]; congr 1; ring
  calc (p : ℝ)⁻¹ * ‖∑ t : ZMod p, _‖
      ≤ (p : ℝ)⁻¹ * ∑ t : ZMod p,
          ‖∑ y ∈ Finset.Icc (max σ₁ 0) (min σ₂ ((p : ℤ) - 1)),
              ZMod.stdExpChar p (-t * (y : ZMod p))‖ *
            (C₀ * Real.sqrt (Nat.gcd (24 * n - (k : ℤ)).natAbs p) * (p : ℝ) ^ (1 / 2 + ε / 2)) := by
        gcongr
    _ = (∑ t : ZMod p, (p : ℝ)⁻¹ * ‖∑ y ∈ Finset.Icc (max σ₁ 0) (min σ₂ ((p : ℤ) - 1)),
            ZMod.stdExpChar p (-t * (y : ZMod p))‖) *
          (C₀ * Real.sqrt (Nat.gcd (24 * n - (k : ℤ)).natAbs p) * (p : ℝ) ^ (1 / 2 + ε / 2)) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ ↦ by ring
    _ ≤ (3 * (1 + Real.log (p : ℝ))) *
          (C₀ * Real.sqrt (Nat.gcd (24 * n - (k : ℤ)).natAbs p) * (p : ℝ) ^ (1 / 2 + ε / 2)) := by
        gcongr; exact sum_norm_exp_Icc_le hp
    _ ≤ (3 * (1 + 2 / ε) * (p : ℝ) ^ (ε / 2)) *
          (C₀ * Real.sqrt (Nat.gcd (24 * n - (k : ℤ)).natAbs p) * (p : ℝ) ^ (1 / 2 + ε / 2)) := by
        gcongr
    _ = C₁ * Real.sqrt (Nat.gcd (24 * n - (k : ℤ)).natAbs p) * (p : ℝ) ^ (1 / 2 + ε) := by
        dsimp only [C₁]; rw [← hp_rpow]; ring

/-- **Repaired Lemma 3.1 (1) (`\label{bound}`, `\eqref{asym-form-1}`)**: for every `ε > 0`, there
exists `C₁ > 0` such that for all `k : ℕ`, `n m : ℤ`, `p ≥ 1`, and `D σ₁ σ₂ : ℤ`, the incomplete
Dedekind-twisted Kloosterman sum satisfies the bound with the corrected GCD factor
`Nat.gcd (24 * n - (k : ℤ)).natAbs p`. -/
theorem norm_incomplete_dedekindOmega_sum_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C₁ > 0, ∀ (k : ℕ) (n m : ℤ) (p : ℕ) (_hp : 1 ≤ p) (D σ₁ σ₂ : ℤ),
      ‖∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
          σ₁ ≤ (D * modNegInv (h : ℤ) p) % (p : ℤ) ∧
            (D * modNegInv (h : ℤ) p) % (p : ℤ) ≤ σ₂),
          dedekindOmega (h : ℤ) p ^ k *
            Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
              ((-n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ)))‖ ≤
        C₁ * Real.sqrt (Nat.gcd (24 * n - (k : ℤ)).natAbs p) * (p : ℝ) ^ (1 / 2 + ε) := by
  obtain ⟨C₁, hC₁, hbound⟩ := norm_incomplete_dedekindOmega_sum_shift_le hε
  refine ⟨C₁, hC₁, fun k n m p hp D σ₁ σ₂ ↦ ?_⟩
  simpa only [add_zero] using hbound k n m p hp D 0 σ₁ σ₂

private lemma cBar_dvd_of_odd {c p : ℕ} (hc : Odd c) (hcp : c ∣ p) :
    (if Even p then 2 * c else c) ∣ p := by
  split_ifs with hp
  · exact (Nat.coprime_two_left.mpr hc).mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp hp) hcp
  · exact hcp

private lemma sin_pi_div_le_abs_sin_mul {c : ℕ} (hc : 2 ≤ c) {a x : ℤ}
    (hac : ¬ (c : ℤ) ∣ a) (hxc : Int.gcd x c = 1) :
    Real.sin (Real.pi / (c : ℝ)) ≤ |Real.sin (Real.pi * (a : ℝ) * (x : ℝ) / (c : ℝ))| := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hcZ : (0 : ℤ) < (c : ℤ) := by omega
  have hndvd : ¬ (c : ℤ) ∣ a * x := fun hdvd ↦ by
    have hcop : IsCoprime (c : ℤ) x :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd_comm] using hxc)
    exact hac (hcop.dvd_of_dvd_mul_right hdvd)
  set r : ℤ := (a * x) % (c : ℤ)
  set q : ℤ := (a * x) / (c : ℤ)
  have hr_pos : 1 ≤ r := by
    have h0 := Int.emod_nonneg (a * x) hcZ.ne'
    have hne : r ≠ 0 := fun h0 ↦ hndvd (Int.dvd_of_emod_eq_zero h0)
    omega
  have hr_lt : r < (c : ℤ) := Int.emod_lt_of_pos _ hcZ
  have hdiv_eq : a * x = (c : ℤ) * q + r := (Int.mul_ediv_add_emod (a * x) (c : ℤ)).symm
  have harg : Real.pi * (a : ℝ) * (x : ℝ) / (c : ℝ) =
      Real.pi * (r : ℝ) / (c : ℝ) + (q : ℝ) * Real.pi := by
    have hC : (a : ℝ) * (x : ℝ) = (c : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hdiv_eq
    calc Real.pi * (a : ℝ) * (x : ℝ) / (c : ℝ) = Real.pi * ((a : ℝ) * (x : ℝ)) / (c : ℝ) := by ring
      _ = Real.pi * ((c : ℝ) * (q : ℝ) + (r : ℝ)) / (c : ℝ) := by rw [hC]
      _ = Real.pi * (r : ℝ) / (c : ℝ) + (q : ℝ) * Real.pi := by field_simp [hc_pos.ne']; ring
  rw [harg, Real.sin_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
  have hbound : ∀ u : ℤ, 1 ≤ u → 2 * u ≤ (c : ℤ) →
      Real.sin (Real.pi / (c : ℝ)) ≤ |Real.sin (Real.pi * (u : ℝ) / (c : ℝ))| := by
    intro u hu1 hu2
    have hle : Real.pi * (u : ℝ) / (c : ℝ) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hc_pos two_pos]
      have hu2R : 2 * (u : ℝ) ≤ (c : ℝ) := by exact_mod_cast hu2
      nlinarith [Real.pi_pos]
    have hge : Real.pi / (c : ℝ) ≤ Real.pi * (u : ℝ) / (c : ℝ) := by
      have hu1R : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
      nlinarith [div_pos Real.pi_pos hc_pos,
        show Real.pi * (u : ℝ) / (c : ℝ) = (Real.pi / (c : ℝ)) * (u : ℝ) from by ring]
    have hsin_le := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos, div_pos Real.pi_pos hc_pos]) hle hge
    have hsin_nn : 0 ≤ Real.sin (Real.pi * (u : ℝ) / (c : ℝ)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (hle.trans (by linarith [Real.pi_pos]))
    rwa [abs_of_nonneg hsin_nn]
  rcases le_or_gt (2 * r) (c : ℤ) with hr2 | hr2
  · exact hbound r hr_pos hr2
  · have harg' : Real.pi * (r : ℝ) / (c : ℝ) =
        Real.pi - Real.pi * (((c : ℤ) - r : ℤ) : ℝ) / (c : ℝ) := by
      push_cast; field_simp [hc_pos.ne']; ring
    rw [harg', Real.sin_pi_sub]
    exact hbound ((c : ℤ) - r) (by omega) (by omega)

private lemma sumB_kernel_congr {a : ℤ} {c p : ℕ} (hc_odd : Odd c) (_hcp : c ∣ p)
    {x y : ℤ} (hmod : x ≡ y [ZMOD ((if Even p then 2 * c else c : ℕ) : ℤ)]) :
    Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
          (x : ℂ) / (c : ℂ)) /
        (Real.sin (Real.pi * (a : ℝ) * (x : ℝ) / (c : ℝ)) : ℂ) =
      Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
          (y : ℂ) / (c : ℂ)) /
        (Real.sin (Real.pi * (a : ℝ) * (y : ℝ) / (c : ℝ)) : ℂ) := by
  have hc_pos : 0 < c := hc_odd.pos
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
  obtain ⟨t, ht⟩ := hmod.symm.dvd
  by_cases hp_even : Even p
  · simp only [hp_even, ↓reduceIte] at ht
    have hxyR : (x : ℝ) = (y : ℝ) + 2 * (c : ℝ) * (t : ℝ) := by
      have hxyZ : x = y + 2 * (c : ℤ) * t := by push_cast at ht; linarith
      exact_mod_cast hxyZ
    have hxyC : (x : ℂ) = (y : ℂ) + 2 * (c : ℂ) * (t : ℂ) := by exact_mod_cast hxyR
    have hsin : Real.sin (Real.pi * (a : ℝ) * (x : ℝ) / (c : ℝ)) =
        Real.sin (Real.pi * (a : ℝ) * (y : ℝ) / (c : ℝ)) := by
      rw [show Real.pi * (a : ℝ) * (x : ℝ) / (c : ℝ) =
          Real.pi * (a : ℝ) * (y : ℝ) / (c : ℝ) + ((a * t : ℤ) : ℝ) * (2 * Real.pi) by
        rw [hxyR]; push_cast; field_simp [hcR]]
      exact Real.sin_add_int_mul_two_pi _ _
    have hexp : Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
          (x : ℂ) / (c : ℂ)) =
        Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
          (y : ℂ) / (c : ℂ)) := by
      rw [show -Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) * (x : ℂ) / (c : ℂ) =
          -Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) * (y : ℂ) / (c : ℂ) +
            ((-a ^ 2 * (reducedP1 p c : ℤ) * t : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        rw [hxyC]; push_cast; field_simp [hcC]; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hsin, hexp]
  · simp only [hp_even, ↓reduceIte] at ht
    have hp_odd : Odd p := Nat.not_even_iff_odd.mp hp_even
    have hp1_odd : Odd (reducedP1 p c) := by
      have hm : reducedP1 p c * Nat.gcd p c = p := by
        rw [reducedP1_def]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left p c)
      rw [← hm] at hp_odd
      exact Nat.Odd.of_mul_left hp_odd
    have hxyR : (x : ℝ) = (y : ℝ) + (c : ℝ) * (t : ℝ) := by
      have hxyZ : x = y + (c : ℤ) * t := by linarith
      exact_mod_cast hxyZ
    have hxyC : (x : ℂ) = (y : ℂ) + (c : ℂ) * (t : ℂ) := by exact_mod_cast hxyR
    have hsin : Real.sin (Real.pi * (a : ℝ) * (x : ℝ) / (c : ℝ)) =
        (-1 : ℝ) ^ (a * t) * Real.sin (Real.pi * (a : ℝ) * (y : ℝ) / (c : ℝ)) := by
      rw [show Real.pi * (a : ℝ) * (x : ℝ) / (c : ℝ) =
          Real.pi * (a : ℝ) * (y : ℝ) / (c : ℝ) + ((a * t : ℤ) : ℝ) * Real.pi by
        rw [hxyR]; push_cast; field_simp [hcR]]
      rw [Real.sin_add_int_mul_pi, mul_comm]
    have hpar : Even (-a ^ 2 * (reducedP1 p c : ℤ) * t - a * t) := by
      obtain ⟨m, hm⟩ := hp1_odd
      have hp1Z : (reducedP1 p c : ℤ) = 2 * m + 1 := by exact_mod_cast hm
      rw [hp1Z]
      rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(-2 * k ^ 2 * (2 * m + 1) - k) * t, by ring⟩
      · exact ⟨(-(2 * k + 1) ^ 2 * m - (2 * k ^ 2 + 3 * k + 1)) * t, by ring⟩
    have hpow : (-1 : ℂ) ^ (-a ^ 2 * (reducedP1 p c : ℤ) * t) = (-1 : ℂ) ^ (a * t) := by
      obtain ⟨s, hs⟩ := hpar
      rw [show -a ^ 2 * (reducedP1 p c : ℤ) * t = a * t + 2 * s by linarith,
        zpow_add₀ (by norm_num)]
      conv_lhs => rhs; rw [zpow_mul]
      norm_num
    have hexp : Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
          (x : ℂ) / (c : ℂ)) =
        (-1 : ℂ) ^ (a * t) * Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 *
          (reducedP1 p c : ℂ) * (y : ℂ) / (c : ℂ)) := by
      rw [show -Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) * (x : ℂ) / (c : ℂ) =
          -Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) * (y : ℂ) / (c : ℂ) +
            ((-a ^ 2 * (reducedP1 p c : ℤ) * t : ℤ) : ℂ) * (Real.pi * Complex.I) by
        rw [hxyC]; push_cast; field_simp [hcC]; ring,
        Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, hpow, mul_comm]
    rw [hsin, hexp, Complex.ofReal_mul, Complex.ofReal_zpow]
    push_cast
    exact mul_div_mul_left _ _ (zpow_ne_zero _ (by norm_num))

private lemma sum_filter_modNegInv_kernel_eq {p cBar : ℕ} [NeZero cBar] (_hp : 1 ≤ p)
    (hcBar_pos : 0 < cBar) (hcBar_dvd : cBar ∣ p) (S : Finset ℕ) (hS : S ⊆ coprimeResidues p)
    (K : ℤ → ℂ) (hK : ∀ x y : ℤ, x ≡ y [ZMOD (cBar : ℤ)] → K x = K y)
    (k : ℕ) (n m : ℤ) :
    ∑ h ∈ S,
        dedekindOmega (h : ℤ) p ^ k * K (modNegInv (h : ℤ) p) *
          Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
            ((-n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ))) =
      ∑ c_j ∈ coprimeResidues cBar, K (c_j : ℤ) * ((cBar : ℂ)⁻¹ *
        ∑ r : ZMod cBar,
          ZMod.stdExpChar cBar (-r * (c_j : ZMod cBar)) *
            ∑ h ∈ S, dedekindOmega (h : ℤ) p ^ k *
              Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
                ((-n : ℂ) * (h : ℂ) +
                  ((m + ((p / cBar : ℕ) : ℤ) * (r.val : ℤ) : ℤ) : ℂ) *
                    (modNegInv (h : ℤ) p : ℂ)))) := by
  have hcBarZ : (0 : ℤ) < (cBar : ℤ) := by exact_mod_cast hcBar_pos
  have hcBarC : (cBar : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hcBar_pos.ne'
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm_eq : ∀ h ∈ S,
      dedekindOmega (h : ℤ) p ^ k * K (modNegInv (h : ℤ) p) *
          Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
            ((-n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ))) =
        ∑ c_j ∈ coprimeResidues cBar,
          (if (modNegInv (h : ℤ) p : ZMod cBar) = (c_j : ZMod cBar) then K (c_j : ℤ) else 0) *
            dedekindOmega (h : ℤ) p ^ k *
            Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
              ((-n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ))) := by
    intro h hh
    have hh_cop : Nat.Coprime h p := by
      have hm := hS hh
      rw [coprimeResidues_def, mem_filter] at hm
      exact hm.2
    have hcop_is : IsCoprime (modNegInv (h : ℤ) p) (cBar : ℤ) := by
      have hcBar_dvdZ : (cBar : ℤ) ∣ (p : ℤ) := by exact_mod_cast hcBar_dvd
      have hm := (mul_modNegInv_modEq_neg_one (h := (h : ℤ))
        (by simpa [Int.gcd_def] using hh_cop.gcd_eq_one)).of_dvd hcBar_dvdZ
      obtain ⟨q, hq⟩ := hm.symm.dvd
      exact ⟨-(h : ℤ), q, by linarith⟩
    have hcop_h : Int.gcd (modNegInv (h : ℤ) p) cBar = 1 := by
      simpa using Int.isCoprime_iff_gcd_eq_one.mp hcop_is
    set j₀ : ℕ := (modNegInv (h : ℤ) p % (cBar : ℤ)).toNat
    have hj₀_eq : (j₀ : ℤ) = modNegInv (h : ℤ) p % (cBar : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hcBarZ.ne')
    have hj₀_lt : j₀ < cBar := by have := Int.emod_lt_of_pos (modNegInv (h : ℤ) p) hcBarZ; omega
    have hj₀_cop : Nat.Coprime j₀ cBar := by
      have hgcd := gcd_natAbs_eq_of_modEq (by rw [hj₀_eq]; exact Int.mod_modEq _ _ :
        (j₀ : ℤ) ≡ modNegInv (h : ℤ) p [ZMOD (cBar : ℤ)])
      rw [Int.natAbs_natCast] at hgcd
      exact hgcd.trans hcop_h
    have hj₀_mem : j₀ ∈ coprimeResidues cBar := by
      rw [coprimeResidues_def, mem_filter, mem_range]; exact ⟨hj₀_lt, hj₀_cop⟩
    have huniq : ∀ c_j ∈ coprimeResidues cBar,
        ((modNegInv (h : ℤ) p : ZMod cBar) = (c_j : ZMod cBar)) ↔ c_j = j₀ := by
      intro c_j hcj
      rw [coprimeResidues_def, mem_filter, mem_range] at hcj
      have hmod_j₀ : (modNegInv (h : ℤ) p : ZMod cBar) = (j₀ : ZMod cBar) := by
        rw [show (j₀ : ZMod cBar) = ((j₀ : ℤ) : ZMod cBar) from by simp, hj₀_eq,
          ZMod.intCast_eq_intCast_iff]
        exact (Int.mod_modEq _ _).symm
      rw [hmod_j₀]
      exact ⟨fun heq ↦ by
          have hv := congrArg ZMod.val heq
          simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hj₀_lt,
            Nat.mod_eq_of_lt hcj.1] using hv.symm,
        fun heq ↦ by rw [heq]⟩
    have hsum_cj :
        (∑ c_j ∈ coprimeResidues cBar,
            if (modNegInv (h : ℤ) p : ZMod cBar) = (c_j : ZMod cBar) then K (c_j : ℤ) else 0) =
          K (j₀ : ℤ) := by
      classical
      have hcon :
          (∑ c_j ∈ coprimeResidues cBar,
              if (modNegInv (h : ℤ) p : ZMod cBar) = (c_j : ZMod cBar) then K (c_j : ℤ) else 0) =
            ∑ c_j ∈ coprimeResidues cBar, if c_j = j₀ then K (c_j : ℤ) else 0 :=
        Finset.sum_congr rfl fun c_j hcj ↦ by
          by_cases h1 : (modNegInv (h : ℤ) p : ZMod cBar) = (c_j : ZMod cBar)
          · rw [ite_eq_left h1, ite_eq_left ((huniq c_j hcj).mp h1)]
          · rw [ite_eq_right h1, ite_eq_right (fun h2 ↦ h1 ((huniq c_j hcj).mpr h2))]
      rw [hcon, Finset.sum_ite_eq', ite_eq_left hj₀_mem]
    have hK_eq : K (modNegInv (h : ℤ) p) = K (j₀ : ℤ) :=
      hK _ _ (by rw [hj₀_eq]; exact (Int.mod_modEq _ _).symm)
    rw [← Finset.sum_mul, ← Finset.sum_mul, hsum_cj, ← hK_eq]
    ring
  have horth (h : ℕ) (c_j : ℕ) :
      (if (modNegInv (h : ℤ) p : ZMod cBar) = (c_j : ZMod cBar) then (1 : ℂ) else 0) =
        (cBar : ℂ)⁻¹ * ∑ r : ZMod cBar,
          ZMod.stdExpChar cBar (-r * (c_j : ZMod cBar)) *
            Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
              ((((p / cBar : ℕ) : ℤ) * (r.val : ℤ) : ℤ) : ℂ) * (modNegInv (h : ℤ) p : ℂ)) := by
    have hsum := ZMod.sum_stdExpChar_mul cBar
      ((modNegInv (h : ℤ) p : ZMod cBar) - (c_j : ZMod cBar))
    have h1 :
        (if (modNegInv (h : ℤ) p : ZMod cBar) = (c_j : ZMod cBar) then (1 : ℂ) else 0) =
          (cBar : ℂ)⁻¹ * ∑ r : ZMod cBar,
            ZMod.stdExpChar cBar (r * ((modNegInv (h : ℤ) p : ZMod cBar) - (c_j : ZMod cBar))) := by
      have hcomm :
          ∑ r : ZMod cBar, ZMod.stdExpChar cBar
              (r * ((modNegInv (h : ℤ) p : ZMod cBar) - (c_j : ZMod cBar))) =
            ∑ r : ZMod cBar, ZMod.stdExpChar cBar
              (((modNegInv (h : ℤ) p : ZMod cBar) - (c_j : ZMod cBar)) * r) :=
        Finset.sum_congr rfl fun r _ ↦ by rw [mul_comm]
      rw [show (if (modNegInv (h : ℤ) p : ZMod cBar) = (c_j : ZMod cBar) then (1 : ℂ) else 0) =
          if (modNegInv (h : ℤ) p : ZMod cBar) - (c_j : ZMod cBar) = 0 then (1 : ℂ) else 0 by
        simp [sub_eq_zero], hcomm, hsum]
      split_ifs <;> simp [hcBarC]
    rw [h1]; congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hadd : r * ((modNegInv (h : ℤ) p : ZMod cBar) - (c_j : ZMod cBar)) =
        -r * (c_j : ZMod cBar) + (((r.val : ℤ) * modNegInv (h : ℤ) p : ℤ) : ZMod cBar) := by
      push_cast; rw [ZMod.natCast_zmod_val]; ring
    have hdiv_cast : ((p / cBar : ℕ) : ℂ) = (p : ℂ) / (cBar : ℂ) := by
      rw [eq_div_iff hcBarC]
      exact_mod_cast Nat.div_mul_cancel hcBar_dvd
    rw [hadd, ZMod.stdExpChar_add, zmod_stdExpChar_eq_exp_div (p := cBar)]
    congr 1
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, hdiv_cast]
    field_simp [hcBarC, hpC]
  rw [Finset.sum_congr rfl hterm_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c_j _ ↦ ?_
  have hite : ∀ h ∈ S,
      (if (modNegInv (h : ℤ) p : ZMod cBar) = (c_j : ZMod cBar) then K (c_j : ℤ) else 0) *
          dedekindOmega (h : ℤ) p ^ k *
          Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
            ((-n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ))) =
        K (c_j : ℤ) * ((cBar : ℂ)⁻¹ * ∑ r : ZMod cBar,
          ZMod.stdExpChar cBar (-r * (c_j : ZMod cBar)) *
            (dedekindOmega (h : ℤ) p ^ k *
              Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
                ((-n : ℂ) * (h : ℂ) +
                  ((m + ((p / cBar : ℕ) : ℤ) * (r.val : ℤ) : ℤ) : ℂ) *
                    (modNegInv (h : ℤ) p : ℂ))))) := fun h _ ↦ by
    have hid :
        (if (modNegInv (h : ℤ) p : ZMod cBar) = (c_j : ZMod cBar) then K (c_j : ℤ) else 0) =
          K (c_j : ℤ) *
            (if (modNegInv (h : ℤ) p : ZMod cBar) = (c_j : ZMod cBar) then (1 : ℂ) else 0) := by
      split_ifs <;> simp
    rw [hid, horth h c_j, mul_assoc (K (c_j : ℤ)), mul_assoc (K (c_j : ℤ))]
    congr 1
    calc ((cBar : ℂ)⁻¹ * ∑ r : ZMod cBar,
            ZMod.stdExpChar cBar (-r * (c_j : ZMod cBar)) *
              Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
                ((((p / cBar : ℕ) : ℤ) * (r.val : ℤ) : ℤ) : ℂ) * (modNegInv (h : ℤ) p : ℂ))) *
          dedekindOmega (h : ℤ) p ^ k *
          Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
            ((-n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ)))
        = (cBar : ℂ)⁻¹ * ∑ r : ZMod cBar,
            ZMod.stdExpChar cBar (-r * (c_j : ZMod cBar)) *
              Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
                ((((p / cBar : ℕ) : ℤ) * (r.val : ℤ) : ℤ) : ℂ) * (modNegInv (h : ℤ) p : ℂ)) *
              (dedekindOmega (h : ℤ) p ^ k *
                Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
                  ((-n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ)))) := by
          rw [mul_assoc _ (dedekindOmega (h : ℤ) p ^ k), mul_assoc ((cBar : ℂ)⁻¹),
            Finset.sum_mul]
      _ = (cBar : ℂ)⁻¹ * ∑ r : ZMod cBar,
            ZMod.stdExpChar cBar (-r * (c_j : ZMod cBar)) *
              (dedekindOmega (h : ℤ) p ^ k *
                Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
                  ((-n : ℂ) * (h : ℂ) +
                    ((m + ((p / cBar : ℕ) : ℤ) * (r.val : ℤ) : ℤ) : ℂ) *
                      (modNegInv (h : ℤ) p : ℂ)))) := by
          congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
          have hexp_mul :
              Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
                    ((((p / cBar : ℕ) : ℤ) * (r.val : ℤ) : ℤ) : ℂ) *
                      (modNegInv (h : ℤ) p : ℂ)) *
                  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
                    ((-n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ))) =
                Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
                  ((-n : ℂ) * (h : ℂ) +
                    ((m + ((p / cBar : ℕ) : ℤ) * (r.val : ℤ) : ℤ) : ℂ) *
                      (modNegInv (h : ℤ) p : ℂ))) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          calc ZMod.stdExpChar cBar (-r * (c_j : ZMod cBar)) *
                  Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
                    ((((p / cBar : ℕ) : ℤ) * (r.val : ℤ) : ℤ) : ℂ) *
                      (modNegInv (h : ℤ) p : ℂ)) *
                  (dedekindOmega (h : ℤ) p ^ k *
                    Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
                      ((-n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ))))
              = ZMod.stdExpChar cBar (-r * (c_j : ZMod cBar)) *
                  (dedekindOmega (h : ℤ) p ^ k *
                    (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
                        ((((p / cBar : ℕ) : ℤ) * (r.val : ℤ) : ℤ) : ℂ) *
                          (modNegInv (h : ℤ) p : ℂ)) *
                      Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
                        ((-n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ))))) := by
                  ring
            _ = _ := by rw [hexp_mul]
  rw [Finset.sum_congr rfl hite, ← mul_sum, ← mul_sum, Finset.sum_comm]
  congr 2; exact Finset.sum_congr rfl fun r _ ↦ by rw [← mul_sum]

/-- **Repaired shifted Lemma 3.1 (2) (`\eqref{asym-form-2}`)**: for every `ε > 0` and odd `c : ℕ`,
there exists `C₂ > 0` (independent of `a`, `p`, `k`, `n`, `m`, `D`, `s`, `σ₁`, `σ₂`) bounding the
incomplete `sumB`-kernel sum modulo `p` (`c ∣ p`) by `C₂ * √(gcd (24n - k) p) * p^(1/2 + ε)`. -/
theorem norm_incomplete_sumB_kernel_shift_le {ε : ℝ} (hε : 0 < ε) {c : ℕ} (hc_odd : Odd c) :
    ∃ C₂ > 0, ∀ (k : ℕ) (a n m : ℤ) (p : ℕ) (_hp : 1 ≤ p) (_hcp : c ∣ p) (D s σ₁ σ₂ : ℤ),
      ‖(-1 : ℂ) ^ (a * (p : ℤ) + 1) * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
          ∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
              σ₁ ≤ (D * modNegInv (h : ℤ) p + s) % (p : ℤ) ∧
                (D * modNegInv (h : ℤ) p + s) % (p : ℤ) ≤ σ₂),
            (dedekindOmega (h : ℤ) p ^ k /
                (Real.sin (Real.pi * (a : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ)) : ℂ)) *
              Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
                (modNegInv (h : ℤ) p : ℂ) / (c : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
                ((-n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ)))‖ ≤
        C₂ * Real.sqrt (Nat.gcd (24 * n - (k : ℤ)).natAbs p) * (p : ℝ) ^ (1 / 2 + ε) := by
  obtain ⟨C₁, hC₁, hbound₁⟩ := norm_incomplete_dedekindOmega_sum_shift_le hε
  have hc_pos : 0 < c := hc_odd.pos
  by_cases hc1 : c = 1
  · subst hc1
    refine ⟨C₁, hC₁, fun k a n m p hp hcp D s σ₁ σ₂ ↦ ?_⟩
    have hsin0 : Real.sin (Real.pi * (a : ℝ) / ((1 : ℕ) : ℝ)) = 0 := by
      simp only [Nat.cast_one, div_one]; rw [mul_comm]; exact Real.sin_int_mul_pi a
    simp only [hsin0, Complex.ofReal_zero, mul_zero, zero_mul, norm_zero]; positivity
  · have hc2 : 2 ≤ c := by omega
    have hsin_pos : 0 < Real.sin (Real.pi / (c : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos (by exact_mod_cast hc2))
    let C₂ : ℝ := C₁ * (2 * (c : ℝ)) / Real.sin (Real.pi / (c : ℝ))
    have hC₂_pos : 0 < C₂ := by dsimp [C₂]; positivity
    refine ⟨C₂, hC₂_pos, fun k a n m p hp hcp D s σ₁ σ₂ ↦ ?_⟩
    by_cases ha : (c : ℤ) ∣ a
    · obtain ⟨q, rfl⟩ := ha
      have hsin0 : Real.sin (Real.pi * (((c : ℤ) * q : ℤ) : ℝ) / (c : ℝ)) = 0 := by
        have hcR : (c : ℝ) ≠ 0 := by positivity
        rw [show Real.pi * (((c : ℤ) * q : ℤ) : ℝ) / (c : ℝ) = (q : ℝ) * Real.pi by
          push_cast; field_simp [hcR]]
        exact Real.sin_int_mul_pi q
      simp only [hsin0, Complex.ofReal_zero, mul_zero, zero_mul, norm_zero]; positivity
    · let cBar : ℕ := if Even p then 2 * c else c
      have hcBar_dvd : cBar ∣ p := cBar_dvd_of_odd hc_odd hcp
      have hcBar_pos : 0 < cBar := by dsimp [cBar]; split_ifs <;> positivity
      have : NeZero cBar := ⟨hcBar_pos.ne'⟩
      have hcBar_le : cBar ≤ 2 * c := by dsimp [cBar]; split_ifs <;> omega
      let S := (coprimeResidues p).filter (fun h : ℕ ↦
        σ₁ ≤ (D * modNegInv (h : ℤ) p + s) % (p : ℤ) ∧
          (D * modNegInv (h : ℤ) p + s) % (p : ℤ) ≤ σ₂)
      let K : ℤ → ℂ := fun x ↦
        Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
            (x : ℂ) / (c : ℂ)) /
          (Real.sin (Real.pi * (a : ℝ) * (x : ℝ) / (c : ℝ)) : ℂ)
      have hsplit := sum_filter_modNegInv_kernel_eq hp hcBar_pos hcBar_dvd S
        (Finset.filter_subset _ _) K (fun _ _ hxy ↦ sumB_kernel_congr hc_odd hcp hxy) k n m
      have hrewr :
          ∑ h ∈ S,
              (dedekindOmega (h : ℤ) p ^ k /
                  (Real.sin (Real.pi * (a : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ)) : ℂ)) *
                Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
                  (modNegInv (h : ℤ) p : ℂ) / (c : ℂ)) *
                Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
                  ((-n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ))) =
            ∑ h ∈ S, dedekindOmega (h : ℤ) p ^ k * K (modNegInv (h : ℤ) p) *
              Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
                ((-n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ))) :=
        Finset.sum_congr rfl fun h _ ↦ by dsimp only [K]; ring
      rw [show (coprimeResidues p).filter _ = S from rfl, hrewr, hsplit]
      have hsign_norm : ‖(-1 : ℂ) ^ (a * (p : ℤ) + 1)‖ = 1 := by
        rw [norm_zpow, norm_neg, norm_one, one_zpow]
      rw [mul_assoc, norm_mul, hsign_norm, one_mul, mul_sum]
      refine (norm_sum_le _ _).trans ?_
      have hterm_bd : ∀ c_j ∈ coprimeResidues cBar,
          ‖(Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) * (K (c_j : ℤ) * ((cBar : ℂ)⁻¹ *
              ∑ r : ZMod cBar,
                ZMod.stdExpChar cBar (-r * (c_j : ZMod cBar)) *
                  ∑ h ∈ S, dedekindOmega (h : ℤ) p ^ k *
                    Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
                      ((-n : ℂ) * (h : ℂ) +
                        ((m + ((p / cBar : ℕ) : ℤ) * (r.val : ℤ) : ℤ) : ℂ) *
                          (modNegInv (h : ℤ) p : ℂ)))))‖ ≤
            (1 / Real.sin (Real.pi / (c : ℝ))) *
              (C₁ * Real.sqrt (Nat.gcd (24 * n - (k : ℤ)).natAbs p) * (p : ℝ) ^ (1 / 2 + ε)) := by
        intro c_j hcj
        have hcj_cop : Nat.Coprime c_j c := by
          rw [coprimeResidues_def, mem_filter] at hcj
          exact hcj.2.coprime_dvd_right (by dsimp [cBar]; split_ifs <;> simp)
        have hcj_gcd : Int.gcd (c_j : ℤ) c = 1 := by
          simpa [Int.gcd_def] using hcj_cop.gcd_eq_one
        have hsin_ge := sin_pi_div_le_abs_sin_mul hc2 ha hcj_gcd
        have hK_bd : ‖(Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) * K (c_j : ℤ)‖ ≤
            1 / Real.sin (Real.pi / (c : ℝ)) := by
          dsimp only [K]
          rw [← mul_div_assoc, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
          have hexp_norm :
              ‖Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
                  ((c_j : ℤ) : ℂ) / (c : ℂ))‖ = 1 := by
            rw [Complex.norm_exp]
            have hre :
                (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
                    ((c_j : ℤ) : ℂ) / (c : ℂ)).re = 0 := by
              rw [show -Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
                    ((c_j : ℤ) : ℂ) / (c : ℂ) =
                  (((-Real.pi * (a : ℝ) ^ 2 * (reducedP1 p c : ℝ) * (c_j : ℝ) / (c : ℝ) : ℝ)) :
                    ℂ) * Complex.I by push_cast; ring, Complex.mul_I_re, Complex.ofReal_im,
                neg_zero]
            rw [hre, Real.exp_zero]
          rw [hexp_norm, mul_one, one_div]
          have hsin_ge' :
              Real.sin (Real.pi / (c : ℝ)) ≤
                |Real.sin (Real.pi * (a : ℝ) * ((c_j : ℤ) : ℝ) / (c : ℝ))| := by
            simpa only [Int.cast_natCast] using hsin_ge
          calc |Real.sin (Real.pi * (a : ℝ) / (c : ℝ))| /
                |Real.sin (Real.pi * (a : ℝ) * ((c_j : ℤ) : ℝ) / (c : ℝ))|
              ≤ 1 / |Real.sin (Real.pi * (a : ℝ) * ((c_j : ℤ) : ℝ) / (c : ℝ))| := by
                gcongr; exact Real.abs_sin_le_one _
            _ ≤ (Real.sin (Real.pi / (c : ℝ)))⁻¹ := by rw [one_div]; gcongr
        have hr_bd :
            ‖(cBar : ℂ)⁻¹ * ∑ r : ZMod cBar, ZMod.stdExpChar cBar (-r * (c_j : ZMod cBar)) *
                  ∑ h ∈ S, dedekindOmega (h : ℤ) p ^ k *
                    Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
                      ((-n : ℂ) * (h : ℂ) +
                        ((m + ((p / cBar : ℕ) : ℤ) * (r.val : ℤ) : ℤ) : ℂ) *
                          (modNegInv (h : ℤ) p : ℂ)))‖ ≤
              C₁ * Real.sqrt (Nat.gcd (24 * n - (k : ℤ)).natAbs p) * (p : ℝ) ^ (1 / 2 + ε) := by
          rw [norm_mul, norm_inv, Complex.norm_natCast]
          have hsum_le :
              ‖∑ r : ZMod cBar, ZMod.stdExpChar cBar (-r * (c_j : ZMod cBar)) *
                    ∑ h ∈ S, dedekindOmega (h : ℤ) p ^ k *
                      Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
                        ((-n : ℂ) * (h : ℂ) +
                          ((m + ((p / cBar : ℕ) : ℤ) * (r.val : ℤ) : ℤ) : ℂ) *
                            (modNegInv (h : ℤ) p : ℂ)))‖ ≤
                ∑ _r : ZMod cBar,
                  C₁ * Real.sqrt (Nat.gcd (24 * n - (k : ℤ)).natAbs p) * (p : ℝ) ^ (1 / 2 + ε) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
            rw [norm_mul, ZMod.norm_stdExpChar, one_mul]
            exact hbound₁ k n (m + ((p / cBar : ℕ) : ℤ) * (r.val : ℤ)) p hp D s σ₁ σ₂
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum_le
          calc (cBar : ℝ)⁻¹ * ‖∑ r : ZMod cBar, _‖
              ≤ (cBar : ℝ)⁻¹ * ((cBar : ℝ) *
                  (C₁ * Real.sqrt (Nat.gcd (24 * n - (k : ℤ)).natAbs p) *
                    (p : ℝ) ^ (1 / 2 + ε))) := by gcongr
            _ = _ := by field_simp
        rw [← mul_assoc, norm_mul]
        exact mul_le_mul hK_bd hr_bd (norm_nonneg _) (by positivity)
      refine (Finset.sum_le_sum hterm_bd).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_le : ((coprimeResidues cBar).card : ℝ) ≤ 2 * (c : ℝ) := by
        have h1 : (coprimeResidues cBar).card ≤ cBar := by
          rw [coprimeResidues_def]; exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
        exact_mod_cast h1.trans hcBar_le
      calc ((coprimeResidues cBar).card : ℝ) * ((1 / Real.sin (Real.pi / (c : ℝ))) *
            (C₁ * Real.sqrt (Nat.gcd (24 * n - (k : ℤ)).natAbs p) * (p : ℝ) ^ (1 / 2 + ε)))
          ≤ (2 * (c : ℝ)) * ((1 / Real.sin (Real.pi / (c : ℝ))) *
              (C₁ * Real.sqrt (Nat.gcd (24 * n - (k : ℤ)).natAbs p) * (p : ℝ) ^ (1 / 2 + ε))) := by
            gcongr
        _ = C₂ * Real.sqrt (Nat.gcd (24 * n - (k : ℤ)).natAbs p) * (p : ℝ) ^ (1 / 2 + ε) := by
            dsimp only [C₂]; ring

/-- **Repaired Lemma 3.1 (2) (`\label{bound}`, `\eqref{asym-form-2}`)**: for every `ε > 0` and odd
`c : ℕ`, there exists `C₂ > 0` (independent of `a`, `p`, `k`, `n`, `m`, `D`, `σ₁`, `σ₂`) bounding
the incomplete `sumB`-kernel sum modulo `p` (`c ∣ p`) with the corrected GCD factor
`Nat.gcd (24 * n - (k : ℤ)).natAbs p`. -/
theorem norm_incomplete_sumB_kernel_le {ε : ℝ} (hε : 0 < ε) {c : ℕ} (hc_odd : Odd c) :
    ∃ C₂ > 0, ∀ (k : ℕ) (a n m : ℤ) (p : ℕ) (_hp : 1 ≤ p) (_hcp : c ∣ p) (D σ₁ σ₂ : ℤ),
      ‖(-1 : ℂ) ^ (a * (p : ℤ) + 1) * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
          ∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
              σ₁ ≤ (D * modNegInv (h : ℤ) p) % (p : ℤ) ∧
                (D * modNegInv (h : ℤ) p) % (p : ℤ) ≤ σ₂),
            (dedekindOmega (h : ℤ) p ^ k /
                (Real.sin (Real.pi * (a : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ)) : ℂ)) *
              Complex.exp (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
                (modNegInv (h : ℤ) p : ℂ) / (c : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
                ((-n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ)))‖ ≤
        C₂ * Real.sqrt (Nat.gcd (24 * n - (k : ℤ)).natAbs p) * (p : ℝ) ^ (1 / 2 + ε) := by
  obtain ⟨C₂, hC₂, hbound⟩ := norm_incomplete_sumB_kernel_shift_le hε hc_odd
  refine ⟨C₂, hC₂, fun k a n m p hp hcp D σ₁ σ₂ ↦ ?_⟩
  simpa only [add_zero] using hbound k a n m p hp hcp D 0 σ₁ σ₂

/-! ### 3. Counterexample to Literal `\eqref{asym-form-1}` with `(24 n + k, p)` -/

private lemma mod_twelve_mul_odd_eq {a u : ℤ} (ha : 2 ∣ a) (hu : u % 2 = 1) :
    3 * a * u ≡ 3 * a [ZMOD (12 : ℤ)] := by
  rw [Int.modEq_iff_dvd]
  obtain ⟨b, rfl⟩ := ha
  obtain ⟨c, hc⟩ : ∃ c : ℤ, u = 2 * c + 1 := ⟨u / 2, by omega⟩
  rw [hc]
  exact ⟨-b * c, by ring⟩

private lemma sq_modEq_one_mod_twelve_of_odd_not_three {x : ℤ} (h2 : x % 2 = 1)
    (h3 : x % 3 ≠ 0) : x ^ 2 ≡ 1 [ZMOD (12 : ℤ)] := by
  have h4 : (4 : ℤ) ∣ x ^ 2 - 1 := by
    obtain ⟨c, hc⟩ : ∃ c : ℤ, x = 2 * c + 1 := ⟨x / 2, by omega⟩
    rw [hc]; exact ⟨c * (c + 1), by ring⟩
  have h3d : (3 : ℤ) ∣ x ^ 2 - 1 := by
    rcases (by omega : x % 3 = 1 ∨ x % 3 = 2) with r | r
    · obtain ⟨c, hc⟩ : ∃ c : ℤ, x = 3 * c + 1 := ⟨x / 3, by omega⟩
      rw [hc]; exact ⟨c * (3 * c + 2), by ring⟩
    · obtain ⟨c, hc⟩ : ∃ c : ℤ, x = 3 * c + 2 := ⟨x / 3, by omega⟩
      rw [hc]; exact ⟨3 * c ^ 2 + 4 * c + 1, by ring⟩
  exact (Int.modEq_iff_dvd.mpr ((by decide : IsCoprime (4 : ℤ) 3).mul_dvd h4 h3d)).symm

private lemma counterexample_term_phase {q : ℕ} (hq5 : 5 ≤ q) (hq_prime : Nat.Prime q)
    {n : ℤ} (h12n : 12 * n ≡ 1 [ZMOD (q : ℤ)]) {h : ℕ} (hh : h ∈ coprimeResidues q) :
    ∃ N : ℤ,
      dedekindOmega (h : ℤ) q ^ 2 *
          Complex.exp (2 * Real.pi * Complex.I / (q : ℂ) *
            ((-n : ℂ) * (h : ℂ) + (n : ℂ) * (modNegInv (h : ℤ) q : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) / ((12 * q : ℕ) : ℂ)) ∧
        N ≡ 0 [ZMOD (q : ℤ)] ∧ N ≡ 3 * (1 - (q : ℤ)) [ZMOD (12 : ℤ)] := by
  have hq_pos : 0 < q := by omega
  have : NeZero q := ⟨by omega⟩
  have : NeZero (24 * q) := ⟨by omega⟩
  have hcop_hq : Nat.Coprime h q := by
    rw [coprimeResidues_def, mem_filter] at hh; exact hh.2
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective (dvd_mul_left q 24) (ZMod.unitOfCoprime h hcop_hq)
  set uNat : ℕ := (u : ZMod (24 * q)).val
  set uInvNat : ℕ := ((u⁻¹ : (ZMod (24 * q))ˣ) : ZMod (24 * q)).val
  let u' : ℤ := -(uInvNat : ℤ)
  have hcop_u : Nat.Coprime uNat (24 * q) := ZMod.val_coe_unit_coprime u
  obtain ⟨hu_mod_h, hu_inv, hu'_mod⟩ := neg_unitInv_modEq_modNegInv hcop_hq u hu
  have heval_u :
      dedekindOmega (h : ℤ) q ^ 2 *
          Complex.exp (2 * Real.pi * Complex.I / (q : ℂ) *
            ((-n : ℂ) * (h : ℂ) + (n : ℂ) * (modNegInv (h : ℤ) q : ℂ))) =
        dedekindOmega (uNat : ℤ) q ^ 2 *
          Complex.exp (2 * Real.pi * Complex.I / (q : ℂ) *
            ((-n : ℂ) * (uNat : ℂ) + (n : ℂ) * (u' : ℂ))) := by
    congr 1
    · congr 1
      rw [dedekindOmega_def, dedekindOmega_def, GaussSum.dedekindSum_congr hu_mod_h.symm]
    · have hcong :=
        (Int.ModEq.mul_left (-n) hu_mod_h.symm).add (Int.ModEq.mul_left n hu'_mod.symm)
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_natCast, u'] using
        exp_two_pi_I_div_congr hq_pos hcong
  rw [dedekindOmega_pow_eq_jacobiSym_pow_mul_exp hq_pos hcop_u hu_inv 2] at heval_u
  have hjac1 : (jacobiSym (q : ℤ) uNat : ℂ) ^ 2 = 1 := by
    have h1 : jacobiSym (q : ℤ) uNat ^ 2 = 1 := jacobiSym.sq_one <| by
      rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]
      exact (hcop_u.coprime_dvd_right (dvd_mul_left q 24)).symm.gcd_eq_one
    exact_mod_cast h1
  rw [hjac1, one_mul, ← Complex.exp_add] at heval_u
  let N : ℤ := (1 - 3 * (q : ℤ) - 12 * n) * (uNat : ℤ) - ((q : ℤ) ^ 2 + 1 - 12 * n) * u'
  have hexp_N :
      dedekindOmega (h : ℤ) q ^ 2 *
          Complex.exp (2 * Real.pi * Complex.I / (q : ℂ) *
            ((-n : ℂ) * (h : ℂ) + (n : ℂ) * (modNegInv (h : ℤ) q : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * (N : ℂ) / ((12 * q : ℕ) : ℂ)) := by
    rw [heval_u]; congr 1
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
    dsimp only [N, u']; push_cast; field_simp [hqC]; ring
  have hNq : N ≡ 0 [ZMOD (q : ℤ)] := by
    obtain ⟨t, ht⟩ := h12n.symm.dvd
    have hc1 : 1 - 3 * (q : ℤ) - 12 * n ≡ 0 [ZMOD (q : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨3 + t, by linarith⟩
    have hc2 : (q : ℤ) ^ 2 + 1 - 12 * n ≡ 0 [ZMOD (q : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨t - (q : ℤ), by linarith⟩
    simpa [N] using (hc1.mul_right (uNat : ℤ)).sub (hc2.mul_right u')
  have hN12 : N ≡ 3 * (1 - (q : ℤ)) [ZMOD (12 : ℤ)] := by
    have hcop_u24 : Nat.Coprime uNat 24 := hcop_u.coprime_dvd_right (dvd_mul_right 24 q)
    have hu_odd : (uNat : ℤ) % 2 = 1 := by
      have h2 : Nat.Coprime uNat 2 := hcop_u24.coprime_dvd_right (by decide : 2 ∣ 24)
      exact_mod_cast (Nat.odd_iff.mp (Nat.coprime_two_right.mp h2))
    have hu3 : (uNat : ℤ) % 3 ≠ 0 := fun h0 ↦ by
      have hcop3 : Nat.Coprime uNat 3 := hcop_u24.coprime_dvd_right (by decide : 3 ∣ 24)
      have hd3 : 3 ∣ uNat := Int.natCast_dvd_natCast.mp (Int.dvd_of_emod_eq_zero h0)
      have := Nat.dvd_gcd hd3 (dvd_refl 3); rw [hcop3] at this; omega
    have hu_sq12 : (uNat : ℤ) ^ 2 ≡ 1 [ZMOD (12 : ℤ)] :=
      sq_modEq_one_mod_twelve_of_odd_not_three hu_odd hu3
    have hu'_neg : u' ≡ -(uNat : ℤ) [ZMOD (12 : ℤ)] := by
      have h12 : (uNat : ℤ) * u' ≡ -1 [ZMOD (12 : ℤ)] :=
        hu_inv.of_dvd ⟨2 * (q : ℤ), by push_cast; ring⟩
      calc u' = 1 * u' := (one_mul u').symm
        _ ≡ (uNat : ℤ) ^ 2 * u' [ZMOD (12 : ℤ)] := hu_sq12.symm.mul_right u'
        _ = (uNat : ℤ) * ((uNat : ℤ) * u') := by ring
        _ ≡ (uNat : ℤ) * (-1) [ZMOD (12 : ℤ)] := h12.mul_left _
        _ = -(uNat : ℤ) := by ring
    have hq_odd : (q : ℤ) % 2 = 1 := by
      rcases hq_prime.eq_two_or_odd with rfl | hodd
      · omega
      · exact_mod_cast hodd
    have hq3 : (q : ℤ) % 3 ≠ 0 := fun h0 ↦ by
      have hd3 : 3 ∣ q := Int.natCast_dvd_natCast.mp (Int.dvd_of_emod_eq_zero h0)
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq_prime).mp hd3; omega
    have hq_sq12 : (q : ℤ) ^ 2 ≡ 1 [ZMOD (12 : ℤ)] :=
      sq_modEq_one_mod_twelve_of_odd_not_three hq_odd hq3
    have hstep : N ≡ 3 * (1 - (q : ℤ)) * (uNat : ℤ) [ZMOD (12 : ℤ)] := by
      have h2 : ((q : ℤ) ^ 2 + 1 - 12 * n) * u' ≡
          (1 + 1 - 12 * n) * (-(uNat : ℤ)) [ZMOD (12 : ℤ)] :=
        ((hq_sq12.add (Int.ModEq.refl (1 : ℤ))).sub (Int.ModEq.refl (12 * n))).mul hu'_neg
      have h24 : 3 * (1 - (q : ℤ)) * (uNat : ℤ) - 24 * n * (uNat : ℤ) ≡
          3 * (1 - (q : ℤ)) * (uNat : ℤ) [ZMOD (12 : ℤ)] :=
        Int.modEq_iff_dvd.mpr ⟨2 * n * (uNat : ℤ), by ring⟩
      calc N = (1 - 3 * (q : ℤ) - 12 * n) * (uNat : ℤ) - ((q : ℤ) ^ 2 + 1 - 12 * n) * u' := rfl
        _ ≡ (1 - 3 * (q : ℤ) - 12 * n) * (uNat : ℤ) -
            (1 + 1 - 12 * n) * (-(uNat : ℤ)) [ZMOD (12 : ℤ)] := Int.ModEq.rfl.sub h2
        _ = 3 * (1 - (q : ℤ)) * (uNat : ℤ) - 24 * n * (uNat : ℤ) := by ring
        _ ≡ 3 * (1 - (q : ℤ)) * (uNat : ℤ) [ZMOD (12 : ℤ)] := h24
    exact hstep.trans (mod_twelve_mul_odd_eq ⟨(1 - (q : ℤ)) / 2, by omega⟩ hu_odd)
  exact ⟨N, hexp_N, hNq, hN12⟩

private lemma coprime_twentyFour_of_prime_ge_five {q : ℕ} (hq5 : 5 ≤ q) (hq_prime : Nat.Prime q) :
    Nat.Coprime 24 q := by
  have h2 : ¬ 2 ∣ q := fun hd ↦ by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hq_prime).mp hd; omega
  have h3 : ¬ 3 ∣ q := fun hd ↦ by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq_prime).mp hd; omega
  have hc2 : Nat.Coprime 2 q := (by decide : Nat.Prime 2).coprime_iff_not_dvd.mpr h2
  have hc3 : Nat.Coprime 3 q := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr h3
  rw [show (24 : ℕ) = 2 * 2 * 2 * 3 by norm_num]
  exact ((hc2.mul_left hc2).mul_left hc2).mul_left hc3

private lemma counterexample_norm_sum_eq {q : ℕ} (hq5 : 5 ≤ q) (hq_prime : Nat.Prime q)
    {n : ℤ} (h12n : 12 * n ≡ 1 [ZMOD (q : ℤ)]) :
    ‖∑ h ∈ coprimeResidues q,
        dedekindOmega (h : ℤ) q ^ 2 *
          Complex.exp (2 * Real.pi * Complex.I / (q : ℂ) *
            ((-n : ℂ) * (h : ℂ) + (n : ℂ) * (modNegInv (h : ℤ) q : ℂ)))‖ = (q : ℝ) - 1 := by
  let evalTerm : ℕ → ℂ := fun h ↦
    dedekindOmega (h : ℤ) q ^ 2 *
      Complex.exp (2 * Real.pi * Complex.I / (q : ℂ) *
        ((-n : ℂ) * (h : ℂ) + (n : ℂ) * (modNegInv (h : ℤ) q : ℂ)))
  have hcop24 : Nat.Coprime 24 q := coprime_twentyFour_of_prime_ge_five hq5 hq_prime
  have h1_mem : 1 ∈ coprimeResidues q := by
    rw [coprimeResidues_def, mem_filter, mem_range]; exact ⟨by omega, Nat.coprime_one_left q⟩
  obtain ⟨N₁, hN₁_eq, hN₁_q, hN₁_12⟩ := counterexample_term_phase hq5 hq_prime h12n h1_mem
  have hterm_eq : ∀ h ∈ coprimeResidues q, evalTerm h = evalTerm 1 := fun h hh ↦ by
    obtain ⟨N, hN_eq, hN_q, hN_12⟩ := counterexample_term_phase hq5 hq_prime h12n hh
    have hcop12q : IsCoprime (12 : ℤ) (q : ℤ) := by
      simpa using (hcop24.coprime_dvd_left (by decide : 12 ∣ 24)).isCoprime
    have hdvd12 : (12 : ℤ) ∣ N - N₁ := by
      have h := (hN_12.sub hN₁_12).symm.dvd
      simpa only [sub_self, sub_zero] using h
    have hdvdq : (q : ℤ) ∣ N - N₁ := by
      have h := (hN_q.sub hN₁_q).symm.dvd
      simpa only [sub_self, sub_zero] using h
    have hdvd : ((12 * q : ℕ) : ℤ) ∣ N - N₁ := by
      exact_mod_cast hcop12q.mul_dvd hdvd12 hdvdq
    rw [show evalTerm h = _ from hN_eq, show evalTerm 1 = _ from hN₁_eq]
    have hmul : ∀ z : ℤ, 2 * Real.pi * Complex.I * (z : ℂ) / ((12 * q : ℕ) : ℂ) =
        2 * Real.pi * Complex.I / ((12 * q : ℕ) : ℂ) * (z : ℂ) := fun _ ↦ by ring
    rw [hmul, hmul]
    refine exp_two_pi_I_div_congr (by omega : 1 ≤ 12 * q) (Int.modEq_iff_dvd.mpr ?_)
    obtain ⟨t, ht⟩ := hdvd; exact ⟨-t, by linarith⟩
  have hterm1_norm : ‖evalTerm 1‖ = 1 := by
    dsimp only [evalTerm]
    rw [norm_mul, norm_pow, norm_dedekindOmega, one_pow, one_mul, Complex.norm_exp]
    have hre : (2 * Real.pi * Complex.I / (q : ℂ) *
          ((-n : ℂ) * ((1 : ℕ) : ℂ) + (n : ℂ) * (modNegInv ((1 : ℕ) : ℤ) q : ℂ))).re = 0 := by
      rw [show 2 * Real.pi * Complex.I / (q : ℂ) *
            ((-n : ℂ) * ((1 : ℕ) : ℂ) + (n : ℂ) * (modNegInv ((1 : ℕ) : ℤ) q : ℂ)) =
          (((2 * Real.pi / (q : ℝ) *
              (((-n : ℤ) : ℝ) + (n : ℝ) * (modNegInv 1 q : ℝ)) : ℝ)) : ℂ) * Complex.I by
        push_cast; ring, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    rw [hre, Real.exp_zero]
  have hflt : coprimeResidues q = Finset.Ico 1 q := by
    ext h; rw [coprimeResidues_def, mem_filter, mem_range, mem_Ico]
    refine ⟨fun ⟨hq, hcop⟩ ↦ ⟨Nat.pos_of_ne_zero fun h0 ↦ ?_, hq⟩,
      fun ⟨h1, hq⟩ ↦ ⟨hq, (hq_prime.coprime_iff_not_dvd.mpr fun hd ↦ by
        have := Nat.le_of_dvd h1 hd; omega).symm⟩⟩
    rw [h0, Nat.coprime_zero_left] at hcop; omega
  change ‖∑ h ∈ coprimeResidues q, evalTerm h‖ = (q : ℝ) - 1
  rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul, norm_mul,
    Complex.norm_natCast, hterm1_norm, mul_one, hflt, Nat.card_Ico, Nat.cast_sub (by omega),
    Nat.cast_one]

/-- **Source erratum counterexample**: the literal bound of `\eqref{asym-form-1}` (`main.tex:444`)
with `Nat.gcd (24 * n + (k : ℤ)).natAbs p` is false at fixed `k = 2` (`1 ≤ k ≤ 12`) and
`ε = 1 / 4`, even allowing `C₁` to depend on `k`. For any prime `q ≥ 5` and `n = m` solving
`24 n ≡ 2 (mod q)`, `gcd(24 n + 2, q) = gcd(4, q) = 1`, while every summand in `F` is equal to
the same unit-modulus complex number, giving `‖F‖ = q - 1`. -/
theorem not_salieSum_literal_add_k :
    ¬ ∃ C₁ > (0 : ℝ),
        ∀ (n m : ℤ) (p : ℕ) (_hp : 1 ≤ p) (D : ℤ) (_hD : Int.gcd D p = 1)
          (σ₁ σ₂ : ℤ) (_hσ : 0 ≤ σ₁ ∧ σ₁ < σ₂ ∧ σ₂ ≤ (p : ℤ)),
          ‖∑ h ∈ (coprimeResidues p).filter (fun h : ℕ ↦
              σ₁ ≤ (D * modNegInv (h : ℤ) p) % (p : ℤ) ∧
                (D * modNegInv (h : ℤ) p) % (p : ℤ) ≤ σ₂),
              dedekindOmega (h : ℤ) p ^ 2 *
                Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) *
                  ((-n : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ)))‖ ≤
            C₁ * Real.sqrt (Nat.gcd (24 * n + 2).natAbs p) *
              (p : ℝ) ^ ((1 / 2 : ℝ) + 1 / 4) := by
  rintro ⟨C₁, hC₁, hbound⟩
  let M₀ : ℕ := max 5 (Nat.ceil ((C₁ + 2) ^ 4) + 1)
  obtain ⟨q, hqM, hq_prime⟩ := Nat.exists_infinite_primes M₀
  have hq5 : 5 ≤ q := le_trans (le_max_left _ _) hqM
  have hq_pos : 0 < q := by omega
  have hqR_gt : (C₁ + 2) ^ 4 < (q : ℝ) := by
    have h1 : Nat.ceil ((C₁ + 2) ^ 4) + 1 ≤ q := le_trans (le_max_right _ _) hqM
    have h2 : (C₁ + 2) ^ 4 ≤ (Nat.ceil ((C₁ + 2) ^ 4) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil ((C₁ + 2) ^ 4) : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast h1
    linarith
  have hcop24 : Nat.Coprime 24 q := coprime_twentyFour_of_prime_ge_five hq5 hq_prime
  obtain ⟨x, y, hxy⟩ : IsCoprime (24 : ℤ) (q : ℤ) := by simpa using hcop24.isCoprime
  let n : ℤ := 2 * x
  have h12n : 12 * n ≡ 1 [ZMOD (q : ℤ)] := by
    rw [Int.modEq_iff_dvd]; exact ⟨y, by dsimp [n]; linarith⟩
  have h24n : 24 * n + 2 ≡ 4 [ZMOD (q : ℤ)] := by
    rw [Int.modEq_iff_dvd]; exact ⟨2 * y, by dsimp [n]; linarith⟩
  have hgcd4 : Nat.gcd (24 * n + 2).natAbs q = 1 := by
    rw [gcd_natAbs_eq_of_modEq h24n]
    have hcop4 : Nat.Coprime 4 q := hcop24.coprime_dvd_left (by decide : 4 ∣ 24)
    simpa using hcop4.gcd_eq_one
  have hspec := hbound n n q hq_pos 1 (by simp) 0 q (by omega)
  have hfilt :
      (coprimeResidues q).filter (fun h : ℕ ↦
          (0 : ℤ) ≤ (1 * modNegInv (h : ℤ) q) % (q : ℤ) ∧
            (1 * modNegInv (h : ℤ) q) % (q : ℤ) ≤ (q : ℤ)) = coprimeResidues q :=
    Finset.filter_true_of_mem fun _ _ ↦
      ⟨Int.emod_nonneg _ (by omega : (q : ℤ) ≠ 0),
        (Int.emod_lt_of_pos _ (by omega : (0 : ℤ) < q)).le⟩
  rw [hfilt, counterexample_norm_sum_eq hq5 hq_prime h12n,
    hgcd4, Nat.cast_one, Real.sqrt_one, mul_one] at hspec
  have h14 : C₁ + 2 < (q : ℝ) ^ (1 / 4 : ℝ) := by
    have hrpow : ((C₁ + 2) ^ 4) ^ (1 / 4 : ℝ) = C₁ + 2 := by
      rw [← Real.rpow_natCast (C₁ + 2) 4, ← Real.rpow_mul (by linarith)]; norm_num
    rw [← hrpow]; exact Real.rpow_lt_rpow (by positivity) hqR_gt (by norm_num)
  have hq_mul : (q : ℝ) ^ (1 / 4 : ℝ) * (q : ℝ) ^ ((1 / 2 : ℝ) + 1 / 4) = (q : ℝ) := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  have hq34 : (1 : ℝ) ≤ (q : ℝ) ^ ((1 / 2 : ℝ) + 1 / 4) :=
    Real.one_le_rpow (by exact_mod_cast hq_pos) (by norm_num)
  have h1 : (C₁ + 2) * (q : ℝ) ^ ((1 / 2 : ℝ) + 1 / 4) < (q : ℝ) :=
    (mul_lt_mul_of_pos_right h14 (by positivity)).trans_eq hq_mul
  nlinarith

end Papers.arxiv_2304_06316
