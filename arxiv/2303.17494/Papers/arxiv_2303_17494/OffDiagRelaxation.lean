module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Granet, "Wavelet representation of
   hardcore bosons", arXiv:2303.17494 (v2), https://arxiv.org/abs/2303.17494, DOI:
   https://doi.org/10.1088/1742-5468/ad082c. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17494.HydrodynamicRelaxation

import PaperLib.Analysis.Fourier.TwistedLattice
import Mathlib.Analysis.PSeries

/-!
# Off-Diagonal Local Relaxation `P_w^{hydro}(ᾱ; δ)` (§5.4.2)

Formalizes §5.4.2 (`\label{palphadelta}`, `Eqs. 1007–1044`) of Etienne Granet,
*"Wavelet representation of hardcore bosons"*, `arXiv:2303.17494v2`, under standard Lean axioms:

1. Off-diagonal hydrodynamic content `hydroOffDiagContent` (`Eq. 1007`) and summability for
   bounded test functions `w`.
2. Exact evaluation of the off-diagonal tail sum `offDiagTailSum` (`Eqs. 1021–1039`) via
   `TwistedLattice.tendsto_sum_inv_mul_exp`, proving `S_0 = O(1)` (`offDiagTailSum_one_pi_div_two`).
3. Repaired hydrodynamic limit `tendsto_hydroOffDiagContent_sub_limit` to `hydroOffDiagLimit`
   (`Eq. 1044` with `O(1)` tail cancellation).

## Source correspondence (`main.tex`, `arXiv:2303.17494v2`)
* `\label{palphadelta}` (`Eqs. 1007–1044`): `hydroOffDiagContent`, `offDiagTailSum`,
  `offDiagTailSum_eq`, `offDiagTailSum_one_pi_div_two`, `hydroOffDiagLimit`,
  `tendsto_hydroOffDiagContent_sub_limit`.

## Formalization Notes
* `Eq. 1007` inherits the argument transposition from `Eq. (633)` (`hydroGreen L t u ⟨b, m⟩` vs
  physical `hydroGreen L t ⟨b, m⟩ u`, flipping `b - b(ᾱ)` to `b(ᾱ) - b` and `+2α` to `-2α`); see
  `hydroOffDiag_transposed_arg_counterexample`.
* `Eqs. 1031–1044`: `S` omits `e^{4π i t κ δ α}`, flips `-i x m`, and is `O(1)` rather than
  `o(1)` (`offDiagTailSum_one_pi_div_two`), cancelling `|z|` and replacing `1/(iπδ)` with
  `1/(2πiδ)`.
-/

public section

noncomputable section

open Complex Filter
open scoped Real Topology

namespace Papers.arxiv_2303_17494

/-! ### Off-Diagonal Local Relaxation `P_w^{hydro}(ᾱ; δ)` (§5.4.2, Eqs. 1007–1044) -/

/-- Off-diagonal local relaxation amplitude `P_w^{hydro}(ᾱ; δ)` (`Eq. 1007`, in physical
untransposed argument order `G_t^{hydro}(⟨b, m⟩, ᾱ)`). -/
def hydroOffDiagContent (L t : ℝ) {n : ℕ} (u : WaveletMode n) (b : Fin n) (δ : ℤ)
    (w : ℝ → ℂ) : ℂ :=
  ∑' m : ℤ, w (boxMomentum L n m) *
    (hydroGreen L t ⟨b, m⟩ u * starRingEnd ℂ (hydroGreen L t ⟨b, m + δ⟩ u))

theorem hydroOffDiagContent_def (L t : ℝ) {n : ℕ} (u : WaveletMode n) (b : Fin n) (δ : ℤ)
    (w : ℝ → ℂ) : hydroOffDiagContent L t u b δ w = ∑' m : ℤ, w (boxMomentum L n m) *
      (hydroGreen L t ⟨b, m⟩ u * starRingEnd ℂ (hydroGreen L t ⟨b, m + δ⟩ u)) := by rfl

@[simp, grind =] theorem hydroOffDiagContent_apply (L t : ℝ) {n : ℕ} (u : WaveletMode n)
    (b : Fin n) (δ : ℤ) (w : ℝ → ℂ) : hydroOffDiagContent L t u b δ w = ∑' m : ℤ,
      w (boxMomentum L n m) *
        (hydroGreen L t ⟨b, m⟩ u * starRingEnd ℂ (hydroGreen L t ⟨b, m + δ⟩ u)) := by rfl

/-- Summability of `hydroOffDiagContent L t u b δ w` whenever `w` is bounded. -/
theorem summable_hydroOffDiagContent {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) (t : ℝ)
    (u : WaveletMode n) (b : Fin n) (δ : ℤ) {w : ℝ → ℂ} (hw : ∃ M : ℝ, ∀ x, ‖w x‖ ≤ M) :
    Summable (fun m : ℤ ↦ w (boxMomentum L n m) *
      (hydroGreen L t ⟨b, m⟩ u * starRingEnd ℂ (hydroGreen L t ⟨b, m + δ⟩ u))) := by
  rcases hw with ⟨M, hM⟩; have h1 := summable_hydroGreen_sq hL hn t u b
  refine Summable.of_norm_bounded
    (((h1.add ((Equiv.addRight δ).summable_iff.mpr h1)).div_const 2).mul_left (max M 0)) fun m ↦ ?_
  rw [norm_mul, norm_mul, RCLike.norm_conj]
  refine mul_le_mul ((hM _).trans (le_max_left _ _)) ?_ (by positivity) (le_max_right _ _)
  dsimp only [Function.comp_apply, Equiv.coe_addRight]
  nlinarith [sq_nonneg (‖hydroGreen L t ⟨b, m⟩ u‖ - ‖hydroGreen L t ⟨b, m + δ⟩ u‖)]

private lemma offDiag_denom_ineq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    4 / (a * b) ≤ 2 * (1 / a ^ 2 + 1 / b ^ 2) := by
  rw [show 2 * (1 / a ^ 2 + 1 / b ^ 2) = 2 * (a ^ 2 + b ^ 2) / (a ^ 2 * b ^ 2) by
    field_simp [ha.ne', hb.ne']; ring, div_le_div_iff₀ (mul_pos ha hb) (by positivity)]
  nlinarith [sq_nonneg (a - b), mul_pos ha hb]

/-- Exact off-diagonal tail sum `S_0(δ, x)` appearing in `Eqs. 1021–1039`. -/
def offDiagTailSum (δ : ℤ) (x : ℝ) : ℂ :=
  ∑' k : ℤ, if k = 0 ∨ k = -δ then 0 else
    (1 - Complex.exp (-Complex.I * x * k)) * (1 - Complex.exp (Complex.I * x * (k + δ))) /
      ((k : ℂ) * ((k : ℂ) + δ))

theorem offDiagTailSum_def (δ : ℤ) (x : ℝ) : offDiagTailSum δ x =
    ∑' k : ℤ, if k = 0 ∨ k = -δ then 0 else
      (1 - Complex.exp (-Complex.I * x * k)) * (1 - Complex.exp (Complex.I * x * (k + δ))) /
        ((k : ℂ) * ((k : ℂ) + δ)) := by rfl

@[simp, grind =] theorem offDiagTailSum_apply (δ : ℤ) (x : ℝ) : offDiagTailSum δ x =
    ∑' k : ℤ, if k = 0 ∨ k = -δ then 0 else
      (1 - Complex.exp (-Complex.I * x * k)) * (1 - Complex.exp (Complex.I * x * (k + δ))) /
        ((k : ℂ) * ((k : ℂ) + δ)) := by rfl

/-- Absolute summability of `offDiagTailSum δ x` for all `δ : ℤ` and `x : ℝ`. -/
theorem summable_offDiagTailSum (δ : ℤ) (x : ℝ) :
    Summable (fun k : ℤ ↦ if k = 0 ∨ k = -δ then (0 : ℂ) else
      (1 - Complex.exp (-Complex.I * x * k)) * (1 - Complex.exp (Complex.I * x * (k + δ))) /
        ((k : ℂ) * ((k : ℂ) + δ))) := by
  refine Summable.of_norm_bounded
    ((summable_inv_int_sq.add (summable_inv_int_sq_add (a := δ))).mul_left 2) fun k ↦ ?_
  split_ifs with hk
  · rw [norm_zero]; positivity
  · push Not at hk; have hkR : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk.1)
    have hkdR : 0 < |((k + δ : ℤ) : ℝ)| :=
      abs_pos.mpr ((Int.cast_ne_zero (α := ℝ)).mpr (by omega))
    rw [norm_div, norm_mul, norm_mul, Complex.norm_intCast,
      show (k : ℂ) + δ = (((k + δ : ℤ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖1 - Complex.exp (Complex.I * (x : ℂ) * (((k + δ : ℤ) : ℝ) : ℂ))‖ ≤ 2 := by
      simpa using norm_one_sub_exp_I_phase x (k + δ)
    have hnum : ‖1 - Complex.exp (-Complex.I * x * k)‖ *
        ‖1 - Complex.exp (Complex.I * x * (((k + δ : ℤ) : ℝ) : ℂ))‖ ≤ 4 :=
      (mul_le_mul (norm_one_sub_exp_neg_I_phase x k) h1 (norm_nonneg _)
        (by positivity)).trans_eq (by norm_num)
    have hden := offDiag_denom_ineq hkR hkdR; rw [sq_abs, sq_abs] at hden
    exact (div_le_div_of_nonneg_right hnum (mul_pos hkR hkdR).le).trans hden

private lemma tendsto_sum_Icc_shift_sub (a : ℤ) {c : ℤ → ℂ} {C : ℝ} (hC : ∀ m, ‖c m‖ ≤ C) :
    Tendsto (fun M : ℕ ↦
      (∑ m ∈ (Finset.Icc (-(M : ℤ) + a) (M + a)).erase 0, c m / (m : ℂ)) -
      (∑ m ∈ (Finset.Icc (-(M : ℤ)) M).erase 0, c m / (m : ℂ))) atTop (nhds 0) := by
  have hC0 := le_max_right C 0; rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
    simpa only [mul_zero, div_eq_mul_inv, Function.comp_def] using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).const_mul
      (4 * (a.natAbs : ℝ) * (2 * max C 0)))
  rw [eventually_atTop]; refine ⟨2 * a.natAbs + 1, fun M hM ↦ ?_⟩
  let J₁ := (Finset.Icc (-(M : ℤ) + a) (M + a)).erase 0
  let J₂ := (Finset.Icc (-(M : ℤ)) M).erase 0
  let A₁ := Finset.Icc (-(M : ℤ) - a.natAbs) (-(M : ℤ) - 1) ∪
    Finset.Icc ((M : ℤ) + 1) ((M : ℤ) + a.natAbs)
  let A₂ := Finset.Icc (-(M : ℤ)) (-(M : ℤ) + a.natAbs - 1) ∪
    Finset.Icc ((M : ℤ) - a.natAbs + 1) M
  have hs1 : J₁ \ J₂ ⊆ A₁ := fun m hm ↦ by
    simp only [J₁, J₂, A₁, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_Icc,
      Finset.mem_union] at hm ⊢; omega
  have hs2 : J₂ \ J₁ ⊆ A₂ := fun m hm ↦ by
    simp only [J₁, J₂, A₂, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_Icc,
      Finset.mem_union] at hm ⊢; omega
  have hs_le : ∀ J : Finset ℤ, J.card ≤ 2 * a.natAbs → (∀ m ∈ J, (M : ℤ) + 1 ≤ 2 * m.natAbs) →
      ‖∑ m ∈ J, c m / (m : ℂ)‖ ≤ (2 * (a.natAbs : ℝ)) * (2 * max C 0 / ((M : ℝ) + 1)) :=
    fun J hJc hJm ↦ (norm_sum_le _ _).trans <|
      (Finset.sum_le_card_nsmul J _ (2 * max C 0 / ((M : ℝ) + 1)) fun m hm ↦ by
        have h1 : (M : ℝ) + 1 ≤ 2 * |(m : ℝ)| := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast hJm m hm
        have hm_pos : 0 < |(m : ℝ)| := by linarith [show (0 : ℝ) < (M : ℝ) + 1 by positivity]
        rw [norm_div, Complex.norm_intCast]
        refine (div_le_div_of_nonneg_right ((hC m).trans (le_max_left C 0)) hm_pos.le).trans ?_
        rw [div_le_div_iff₀ hm_pos (by positivity)]; nlinarith [h1, hC0]).trans <| by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hJc) (by positivity)
  have h1 := Finset.sum_sdiff (s₁ := J₁ ∩ J₂) Finset.inter_subset_left (f := fun m ↦ c m / (m : ℂ))
  have h2 := Finset.sum_sdiff (s₁ := J₁ ∩ J₂) Finset.inter_subset_right (f := fun m ↦ c m / (m : ℂ))
  rw [Finset.sdiff_inter_self_left] at h1; rw [Finset.sdiff_inter_self_right] at h2
  rw [show (∑ m ∈ J₁, c m / (m : ℂ)) - ∑ m ∈ J₂, c m / (m : ℂ) =
      (∑ m ∈ J₁ \ J₂, c m / (m : ℂ)) - ∑ m ∈ J₂ \ J₁, c m / (m : ℂ) by rw [← h1, ← h2]; ring]
  refine (norm_sub_le _ _).trans <| (add_le_add (hs_le _ ((Finset.card_le_card hs1).trans <|
    (Finset.card_union_le _ _).trans <| by simp only [Int.card_Icc]; omega) fun m hm ↦ by
      have := hs1 hm; simp only [A₁, Finset.mem_union, Finset.mem_Icc] at this; omega)
    (hs_le _ ((Finset.card_le_card hs2).trans <| (Finset.card_union_le _ _).trans <| by
      simp only [Int.card_Icc]; omega) fun m hm ↦ by
      have := hs2 hm; simp only [A₂, Finset.mem_union, Finset.mem_Icc] at this; omega)).trans_eq
    (by ring)

private lemma sum_Icc_erase_neg (M : ℕ) (f : ℤ → ℂ) :
    ∑ m ∈ (Finset.Icc (-(M : ℤ)) M).erase 0, f (-m) =
      ∑ m ∈ (Finset.Icc (-(M : ℤ)) M).erase 0, f m :=
  Finset.sum_equiv (Equiv.neg ℤ)
    (fun m ↦ by simp only [Equiv.neg_apply, Finset.mem_erase, Finset.mem_Icc, neg_ne_zero]; omega)
    fun _ _ ↦ rfl

private lemma sum_erase_zero_inv_eq_zero (M : ℕ) :
    ∑ m ∈ (Finset.Icc (-(M : ℤ)) M).erase 0, (1 : ℂ) / (m : ℂ) = 0 := by
  have h := sum_Icc_erase_neg M (fun m ↦ (1 : ℂ) / m)
  simp only [Int.cast_neg, div_neg, Finset.sum_neg_distrib] at h
  exact (mul_eq_zero.mp (by rw [two_mul]; nth_rw 1 [← h]; ring :
    (2 : ℂ) * ∑ m ∈ (Finset.Icc (-(M : ℤ)) M).erase 0, (1 : ℂ) / m = 0)).resolve_left two_ne_zero

private lemma sum_erase_zero_exp_neg_eq_neg (M : ℕ) (x : ℝ) :
    ∑ m ∈ (Finset.Icc (-(M : ℤ)) M).erase 0, Complex.exp (-Complex.I * x * m) / (m : ℂ) =
      - ∑ m ∈ (Finset.Icc (-(M : ℤ)) M).erase 0, Complex.exp (Complex.I * x * m) / (m : ℂ) := by
  rw [← Finset.sum_neg_distrib, ← sum_Icc_erase_neg M]
  exact Finset.sum_congr rfl fun m _ ↦ by
    simp only [Int.cast_neg, div_neg]; congr 3; ring

/-- Exact closed-form evaluation of `offDiagTailSum δ x` (`δ ≠ 0`, `x ∉ 2πℤ`) via
`TwistedLattice.tendsto_sum_inv_mul_exp`, proving `S = O(1)` (`Eq. 1039` erratum). -/
theorem offDiagTailSum_eq {δ : ℤ} (hδ : δ ≠ 0) {x : ℝ} (hx : ∀ m : ℤ, x ≠ 2 * Real.pi * m) :
    offDiagTailSum δ x =
      (2 * (1 - Complex.exp (Complex.I * x * δ)) / δ) *
        (Complex.I * ((Real.pi - |x - 2 * Real.pi * ⌊x / (2 * Real.pi) + 1 / 2⌋|) *
          Real.sign (x - 2 * Real.pi * ⌊x / (2 * Real.pi) + 1 / 2⌋))) := by
  let Lx : ℂ := Complex.I * ((Real.pi - |x - 2 * Real.pi * ⌊x / (2 * Real.pi) + 1 / 2⌋|) *
    Real.sign (x - 2 * Real.pi * ⌊x / (2 * Real.pi) + 1 / 2⌋))
  let S₁ := fun M : ℕ ↦ (Finset.Icc (-(M : ℤ)) M).erase 0
  let T₁ := fun M : ℕ ↦ (Finset.Icc (-(M : ℤ) + δ) (M + δ)).erase 0
  let invS : (ℤ → ℂ) → Finset ℤ → ℂ := fun c s ↦ ∑ m ∈ s, c m / (m : ℂ)
  let c1 : ℤ → ℂ := fun _ ↦ 1; let cp : ℤ → ℂ := fun m ↦ Complex.exp (Complex.I * x * m)
  let cn : ℤ → ℂ := fun m ↦ Complex.exp (-Complex.I * x * m)
  let eδ := Complex.exp (Complex.I * x * δ)
  have hSpos : Tendsto (fun M ↦ invS cp (S₁ M)) atTop (nhds Lx) :=
    TwistedLattice.tendsto_sum_inv_mul_exp hx
  have hT_lim : ∀ c C, (∀ m, ‖c m‖ ≤ C) → ∀ L0, Tendsto (fun M ↦ invS c (S₁ M)) atTop (nhds L0) →
      Tendsto (fun M ↦ invS c (T₁ M)) atTop (nhds L0) := fun c C hc _ hL0 ↦ by
    simpa only [invS, S₁, T₁, sub_add_cancel, zero_add] using
      (tendsto_sum_Icc_shift_sub δ hc).add hL0
  have hTone := hT_lim c1 1 (fun _ ↦ by simp [c1]) 0 (by
    simpa only [invS, c1, S₁, sum_erase_zero_inv_eq_zero] using tendsto_const_nhds)
  have hTpos := hT_lim cp 1 (fun m ↦ by dsimp [cp]; rw [show Complex.I * (x : ℂ) * m =
    ((x * m : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) Lx hSpos
  have hTneg := hT_lim cn 1 (fun m ↦ by dsimp [cn]; rw [show -Complex.I * (x : ℂ) * m =
    ((-(x * m) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]) (-Lx) (by
    simpa only [invS, cn, cp, S₁, sum_erase_zero_exp_neg_eq_neg] using hSpos.neg)
  have hδC : (δ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hδ
  have hcomb : Tendsto (fun M : ℕ ↦ (1 / (δ : ℂ)) * (((1 - eδ) * invS cp (S₁ M)) -
      ((1 + eδ) * invS c1 (T₁ M) - eδ * invS cn (T₁ M) - invS cp (T₁ M))))
      atTop (nhds ((2 * (1 - eδ) / δ) * Lx)) := by
    rw [show (2 * (1 - eδ) / δ) * Lx = (1 / (δ : ℂ)) * (((1 - eδ) * Lx) -
      ((1 + eδ) * 0 - eδ * (-Lx) - Lx)) by ring]
    exact (((tendsto_const_nhds.mul hSpos).sub (((tendsto_const_nhds.mul hTone).sub
      (tendsto_const_nhds.mul hTneg)).sub hTpos)).const_mul (1 / (δ : ℂ)))
  have heq : ∀ᶠ M : ℕ in atTop, (∑ k ∈ Finset.Icc (-(M : ℤ)) M,
      if k = 0 ∨ k = -δ then (0 : ℂ) else (1 - Complex.exp (-Complex.I * x * k)) *
        (1 - Complex.exp (Complex.I * x * (k + δ))) / ((k : ℂ) * ((k : ℂ) + δ))) =
      (1 / (δ : ℂ)) * (((1 - eδ) * invS cp (S₁ M)) -
        ((1 + eδ) * invS c1 (T₁ M) - eδ * invS cn (T₁ M) - invS cp (T₁ M))) := by
    rw [eventually_atTop]; refine ⟨δ.natAbs, fun M hM ↦ ?_⟩
    let S₂ := (S₁ M).erase (-δ)
    let F : ℤ → ℂ := fun k ↦ (1 - cn k) * (1 - cp (k + δ)) / ((k : ℂ) * ((k : ℂ) + δ))
    have hmδ : -δ ∈ S₁ M := Finset.mem_erase.mpr
      ⟨neg_ne_zero.mpr hδ, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hpδ : δ ∈ T₁ M := Finset.mem_erase.mpr ⟨hδ, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hIcc : (∑ k ∈ Finset.Icc (-(M : ℤ)) M, if k = 0 ∨ k = -δ then (0 : ℂ) else
        (1 - Complex.exp (-Complex.I * x * k)) * (1 - Complex.exp (Complex.I * x * (k + δ))) /
          ((k : ℂ) * ((k : ℂ) + δ))) = ∑ k ∈ S₂, F k := by
      rw [← Finset.sum_subset ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have h2 := Finset.mem_erase.mp hk; have h1 := Finset.mem_erase.mp h2.2
        simp [h1.1, h2.1, F, cn, cp, Int.cast_add]
      · intro k hk hnk; by_cases hk0 : k = 0 ∨ k = -δ
        · simp [hk0]
        · exact absurd (Finset.mem_erase.mpr ⟨by tauto, Finset.mem_erase.mpr ⟨by tauto, hk⟩⟩) hnk
    have hpt : ∀ k ∈ S₂, F k = (1 / (δ : ℂ)) * (((1 + eδ) * (c1 k / k) - cn k / k -
          eδ * (cp k / k)) - ((1 + eδ) * (c1 (k + δ) / (k + δ : ℤ)) -
          eδ * (cn (k + δ) / (k + δ : ℤ)) - cp (k + δ) / (k + δ : ℤ))) := fun k hk ↦ by
      have hk' := Finset.mem_erase.mp hk; have hk0 := Finset.mem_erase.mp hk'.2
      have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk0.1
      have hkdC : (k : ℂ) + δ ≠ 0 := by exact_mod_cast (show k + δ ≠ 0 by omega)
      have he1 : cn k * cp (k + δ) = eδ := by
        dsimp [cn, cp, eδ]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      have he2 : eδ * cn (k + δ) = cn k := by
        dsimp [cn, eδ]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      have he3 : eδ * cp k = cp (k + δ) := by
        dsimp [cp, eδ]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      dsimp [F, c1]; push_cast
      rw [show (1 - cn k) * (1 - cp (k + δ)) = 1 + eδ - cn k - cp (k + δ) by
          linear_combination he1, ← mul_div_assoc eδ, he3, ← mul_div_assoc eδ, he2]
      field_simp [hδC, hkC, hkdC]; ring
    have hsplit : (∑ k ∈ S₂, F k) = (1 / (δ : ℂ)) * (((1 + eδ) * invS c1 S₂ - invS cn S₂ -
          eδ * invS cp S₂) - ((1 + eδ) * (∑ k ∈ S₂, c1 (k + δ) / (k + δ : ℤ)) -
            eδ * (∑ k ∈ S₂, cn (k + δ) / (k + δ : ℤ)) - ∑ k ∈ S₂, cp (k + δ) / (k + δ : ℤ))) := by
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]; congr 1
      simp only [Finset.sum_sub_distrib, Finset.mul_sum, invS]
    have hEr : ∀ g : ℤ → ℂ, (∑ k ∈ S₂, g k) = (∑ k ∈ S₁ M, g k) - g (-δ) := fun g ↦
      eq_sub_of_add_eq' (Finset.add_sum_erase (S₁ M) g hmδ)
    have hshift : ∀ f : ℤ → ℂ, (∑ k ∈ S₂, f (k + δ)) = (∑ m ∈ T₁ M, f m) - f δ := fun f ↦
      (Finset.sum_bij (fun k _ ↦ k + δ)
        (fun k hk ↦ by simp only [T₁, S₂, S₁, Finset.mem_erase, Finset.mem_Icc] at hk ⊢; omega)
        (fun _ _ _ _ h ↦ add_right_cancel h) (fun m hm ↦ ⟨m - δ, by
          simp only [T₁, S₂, S₁, Finset.mem_erase, Finset.mem_Icc] at hm ⊢; omega,
          sub_add_cancel _ _⟩) fun _ _ ↦ rfl).trans
        (eq_sub_of_add_eq' (Finset.add_sum_erase (T₁ M) f hpδ))
    have hinv_e : eδ * Complex.exp (-Complex.I * x * δ) = 1 := by
      dsimp [eδ]; rw [← Complex.exp_add, show Complex.I * x * δ + -Complex.I * x * δ = 0 by ring,
        Complex.exp_zero]
    rw [hIcc, hsplit, show invS c1 S₂ = 1 / (δ : ℂ) by
        dsimp [invS]; rw [hEr, sum_erase_zero_inv_eq_zero]; dsimp [c1]; push_cast; ring,
      show invS cn S₂ = -invS cp (S₁ M) + eδ / (δ : ℂ) by
        dsimp [invS]; rw [hEr, sum_erase_zero_exp_neg_eq_neg]; dsimp [cn, eδ]; push_cast
        rw [show -Complex.I * (x : ℂ) * -(δ : ℂ) = Complex.I * x * δ by ring]; ring,
      show invS cp S₂ = invS cp (S₁ M) + Complex.exp (-Complex.I * x * δ) / (δ : ℂ) by
        dsimp [invS]; rw [hEr]; dsimp [invS, cp]; push_cast
        rw [show Complex.I * (x : ℂ) * -(δ : ℂ) = -Complex.I * x * δ by ring]; ring,
      hshift (fun m : ℤ ↦ c1 m / (m : ℂ)), hshift (fun m : ℤ ↦ cn m / (m : ℂ)),
      hshift (fun m : ℤ ↦ cp m / (m : ℂ))]
    dsimp [invS, c1, cn, cp, eδ]; linear_combination -(2 / (δ : ℂ) ^ 2) * hinv_e
  exact tendsto_nhds_unique (tendsto_sum_Icc_tsum' (summable_offDiagTailSum δ x))
    (hcomb.congr' (heq.mono fun _ h ↦ h.symm))

/-- Exact nonzero witness `offDiagTailSum 1 (π / 2) = π * (1 + I) ≠ 0`, refuting `S = o(1)`
(`Eq. 1039`). -/
theorem offDiagTailSum_one_pi_div_two :
    offDiagTailSum 1 (Real.pi / 2) = Real.pi * (1 + Complex.I) ∧
      offDiagTailSum 1 (Real.pi / 2) ≠ 0 := by
  have hx : ∀ m : ℤ, Real.pi / 2 ≠ 2 * Real.pi * m := fun m hm ↦ by
    have : (1 : ℤ) = 4 * m := by
      exact_mod_cast (by field_simp [Real.pi_ne_zero] at hm; linarith : (1 : ℝ) = 4 * m)
    omega
  rw [offDiagTailSum_eq (by omega) hx,
    show ⌊(Real.pi / 2) / (2 * Real.pi) + 1 / 2⌋ = 0 from by
      rw [show (Real.pi / 2) / (2 * Real.pi) + 1 / 2 = 3 / 4 by field_simp [Real.pi_ne_zero]; ring]
      exact Int.floor_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩,
    show Complex.exp (Complex.I * (Real.pi / 2 : ℝ) * (1 : ℤ)) = Complex.I by
      rw [Int.cast_one, mul_one, mul_comm Complex.I, Complex.exp_mul_I]
      simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]]
  have hre : (Real.pi / 2 : ℝ) > 0 := by positivity
  rw [Int.cast_zero, mul_zero, sub_zero, abs_of_pos hre, Real.sign_of_pos hre]
  refine ⟨by push_cast; rw [mul_one, show (2 : ℂ) * (1 - Complex.I) / 1 * (Complex.I *
      ((Real.pi : ℂ) - (Real.pi : ℂ) / 2)) = (Real.pi : ℂ) * (Complex.I - Complex.I ^ 2) by ring,
    Complex.I_sq]; ring, fun h0 ↦ ?_⟩
  have hre0 := congrArg Complex.re h0; simp at hre0; linarith [Real.pi_pos]

/-- Repaired hydrodynamic limit of `P_w^{hydro}(ᾱ; δ)` (`δ ≠ 0`, `Eq. 1044` with corrected `O(1)`
tail cancellation `S` removing `|z|` and changing `1 / (i π δ)` to `1 / (2 π i δ)`). -/
def hydroOffDiagLimit (n : ℕ) (d : ℤ) (t κ α : ℝ) (δ : ℤ) (wα : ℂ) : ℂ :=
  wα * ((1 - Complex.exp (4 * Real.pi * Complex.I * t * κ * δ * α)) /
      (2 * Real.pi * Complex.I * δ)) *
    ((if (n : ℤ) ∣ (d - ⌊2 * t * κ * α⌋) then (1 : ℂ) else 0) -
      (if (n : ℤ) ∣ (d - ⌊2 * t * κ * α⌋ - 1) then (1 : ℂ) else 0))

theorem hydroOffDiagLimit_def (n : ℕ) (d : ℤ) (t κ α : ℝ) (δ : ℤ) (wα : ℂ) :
    hydroOffDiagLimit n d t κ α δ wα =
      wα * ((1 - Complex.exp (4 * Real.pi * Complex.I * t * κ * δ * α)) /
          (2 * Real.pi * Complex.I * δ)) *
        ((if (n : ℤ) ∣ (d - ⌊2 * t * κ * α⌋) then (1 : ℂ) else 0) -
          (if (n : ℤ) ∣ (d - ⌊2 * t * κ * α⌋ - 1) then (1 : ℂ) else 0)) := by rfl

@[simp, grind =] theorem hydroOffDiagLimit_apply (n : ℕ) (d : ℤ) (t κ α : ℝ) (δ : ℤ) (wα : ℂ) :
    hydroOffDiagLimit n d t κ α δ wα =
      wα * ((1 - Complex.exp (4 * Real.pi * Complex.I * t * κ * δ * α)) /
          (2 * Real.pi * Complex.I * δ)) *
        ((if (n : ℤ) ∣ (d - ⌊2 * t * κ * α⌋) then (1 : ℂ) else 0) -
          (if (n : ℤ) ∣ (d - ⌊2 * t * κ * α⌋ - 1) then (1 : ℂ) else 0)) := by rfl

private lemma approxG_mul_conj_approxG (n : ℕ) (d : ℤ) (t κ α : ℝ) {r s : ℤ}
    (hr : r ≠ 0) (hs : s ≠ 0) : approxG n d t κ α r * starRingEnd ℂ (approxG n d t κ α s) =
      ((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * discreteDeriv n d ⌊2 * t * κ * α⌋ ^ 2 *
        ((1 - Complex.exp (-Complex.I * (4 * Real.pi * t * κ * α) * r)) *
          (1 - Complex.exp (Complex.I * (4 * Real.pi * t * κ * α) * s)) / ((r : ℂ) * s)) := by
  have hrC : (r : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hr
  have hsC : (s : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hs
  rw [conj_approxG n d t κ α hs, approxG_apply]
  have hmul : (-(1 / (2 * (Real.pi : ℂ) * Complex.I * r)) *
      Complex.exp (-Complex.I * t * (α : ℂ) ^ 2)) * (1 / (2 * Real.pi * Complex.I * s) *
      Complex.exp (Complex.I * t * (α : ℂ) ^ 2)) = ((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) /
      ((r : ℂ) * s) := by
    rw [mul_mul_mul_comm, exp_neg_I_sq_mul_exp_I_sq, mul_one]; push_cast
    field_simp [Real.pi_ne_zero, Complex.I_ne_zero, hrC, hsC]; rw [Complex.I_sq]; ring
  linear_combination ((1 - Complex.exp (-Complex.I * (4 * Real.pi * t * κ * α) * r)) *
    (1 - Complex.exp (Complex.I * (4 * Real.pi * t * κ * α) * s)) *
    discreteDeriv n d ⌊2 * t * κ * α⌋ ^ 2) * hmul

theorem diag_mul_conj_approxG (L t : ℝ) {n : ℕ} (u : WaveletMode n) (b : Fin n)
    {δ : ℤ} (hδ : δ ≠ 0) :
    let κ := boxSpacing L n; let α := modeMomentum L u
    let d := (b.val + 1 : ℤ) - (boxIndex u : ℤ); let y := 2 * t * κ * α
    hydroGreen L t ⟨b, u.freq⟩ u * starRingEnd ℂ (approxG n d t κ α δ) =
      ((1 - Complex.exp (4 * Real.pi * Complex.I * t * κ * δ * α)) /
        (2 * Real.pi * Complex.I * δ)) *
        ((tildeDelta n (d - ⌊y + 1 / 2⌋) - ((y - ⌊y + 1 / 2⌋ : ℝ) : ℂ) *
            discreteDeriv n d ⌊y⌋) * discreteDeriv n d ⌊y⌋) := by
  intro κ α d y; rw [hydroGreen_of_freq_eq (u := ⟨b, u.freq⟩) (w := u) L t rfl,
    show (boxIndex (⟨b, u.freq⟩ : WaveletMode n) : ℤ) - (boxIndex u : ℤ) = d by
      simp [d, boxIndex_apply],
    show modeMomentum L (⟨b, u.freq⟩ : WaveletMode n) = α by
      dsimp [α]; simp only [modeMomentum_apply],
    conj_approxG n d t κ α hδ,
    show Complex.exp (Complex.I * (4 * (Real.pi : ℂ) * t * κ * α) * δ) =
      Complex.exp (4 * Real.pi * Complex.I * t * κ * δ * α) by congr 1; ring]
  linear_combination (((1 - Complex.exp (4 * Real.pi * Complex.I * t * κ * δ * α)) /
      (2 * Real.pi * Complex.I * δ)) * ((tildeDelta n (d - ⌊y + 1 / 2⌋) -
      ((y - ⌊y + 1 / 2⌋ : ℝ) : ℂ) * discreteDeriv n d ⌊y⌋) * discreteDeriv n d ⌊y⌋)) *
    (exp_neg_I_sq_mul_exp_I_sq t α)

theorem approxG_mul_diag_conj (L t : ℝ) {n : ℕ} (u : WaveletMode n) (b : Fin n)
    {δ : ℤ} (hδ : δ ≠ 0) :
    let κ := boxSpacing L n; let α := modeMomentum L u
    let d := (b.val + 1 : ℤ) - (boxIndex u : ℤ); let y := 2 * t * κ * α
    approxG n d t κ α (-δ) * starRingEnd ℂ (hydroGreen L t ⟨b, u.freq⟩ u) =
      ((1 - Complex.exp (4 * Real.pi * Complex.I * t * κ * δ * α)) /
        (2 * Real.pi * Complex.I * δ)) *
        ((tildeDelta n (d - ⌊y + 1 / 2⌋) - ((y - ⌊y + 1 / 2⌋ : ℝ) : ℂ) *
            discreteDeriv n d ⌊y⌋) * discreteDeriv n d ⌊y⌋) := by
  intro κ α d y; have hδC : (δ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hδ
  rw [hydroGreen_of_freq_eq (u := ⟨b, u.freq⟩) (w := u) L t rfl,
    show (boxIndex (⟨b, u.freq⟩ : WaveletMode n) : ℤ) - (boxIndex u : ℤ) = d by
      simp [d, boxIndex_apply],
    show modeMomentum L (⟨b, u.freq⟩ : WaveletMode n) = α by
      dsimp [α]; simp only [modeMomentum_apply],
    map_mul, map_sub, map_mul, ← Complex.exp_conj,
    Complex.conj_eq_iff_im.mpr (tildeDelta_im n _),
    Complex.conj_eq_iff_im.mpr (discreteDeriv_im n _ _), Complex.conj_ofReal,
    show starRingEnd ℂ (-Complex.I * (t : ℂ) * (α : ℂ) ^ 2) = Complex.I * t * (α : ℂ) ^ 2 by
      simp only [map_mul, map_neg, map_pow, Complex.conj_I, Complex.conj_ofReal]; ring]
  rw [approxG_apply, show -Complex.I * (4 * (Real.pi : ℂ) * t * κ * α) * (-δ : ℤ) =
      4 * Real.pi * Complex.I * t * κ * δ * α by push_cast; ring,
    show -(1 / (2 * (Real.pi : ℂ) * Complex.I * (-δ : ℤ))) = 1 / (2 * Real.pi * Complex.I * δ) by
      push_cast; field_simp [Real.pi_ne_zero, Complex.I_ne_zero, hδC]]
  linear_combination (((1 - Complex.exp (4 * Real.pi * Complex.I * t * κ * δ * α)) /
      (2 * Real.pi * Complex.I * δ)) * ((tildeDelta n (d - ⌊y + 1 / 2⌋) -
      ((y - ⌊y + 1 / 2⌋ : ℝ) : ℂ) * discreteDeriv n d ⌊y⌋) * discreteDeriv n d ⌊y⌋)) *
    (exp_neg_I_sq_mul_exp_I_sq t α)

private lemma tendsto_offDiag_pair {ι : Type*} {l : Filter ι} {w1 w2 u1 u2 v1 v2 : ι → ℂ}
    {C : ℝ} (hC : 0 ≤ C) (hw : ∀ᶠ i in l, ‖w1 i‖ ≤ C)
    (hw_diff : Tendsto (fun i ↦ w1 i - w2 i) l (nhds 0)) {Bu Bv : ℝ} (hBu0 : 0 ≤ Bu)
    (hBu : ∀ᶠ i in l, ‖u1 i‖ ≤ Bu) (hBu2 : ∀ᶠ i in l, ‖u2 i‖ ≤ Bu) (hBv : ∀ᶠ i in l, ‖v2 i‖ ≤ Bv)
    (hu_diff : Tendsto (fun i ↦ u1 i - u2 i) l (nhds 0))
    (hv_diff : Tendsto (fun i ↦ v1 i - v2 i) l (nhds 0)) :
    Tendsto (fun i ↦ w1 i * (u1 i * v1 i) - w2 i * (u2 i * v2 i)) l (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
    simpa only [mul_zero, add_zero, zero_mul] using
      ((((tendsto_zero_iff_norm_tendsto_zero.mp hv_diff).const_mul Bu).add
        ((tendsto_zero_iff_norm_tendsto_zero.mp hu_diff).mul_const Bv)).const_mul C).add
        ((tendsto_zero_iff_norm_tendsto_zero.mp hw_diff).mul_const (Bu * Bv)))
  filter_upwards [hw, hBu, hBu2, hBv] with i hwi hBui hBu2i hBvi
  calc ‖w1 i * (u1 i * v1 i) - w2 i * (u2 i * v2 i)‖
      = ‖w1 i * (u1 i * (v1 i - v2 i) + (u1 i - u2 i) * v2 i) +
          (w1 i - w2 i) * (u2 i * v2 i)‖ := by congr 1; ring
    _ ≤ ‖w1 i‖ * (‖u1 i‖ * ‖v1 i - v2 i‖ + ‖u1 i - u2 i‖ * ‖v2 i‖) +
          ‖w1 i - w2 i‖ * (‖u2 i‖ * ‖v2 i‖) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_mul, norm_mul]))
        rw [norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
    _ ≤ C * (Bu * ‖v1 i - v2 i‖ + ‖u1 i - u2 i‖ * Bv) + ‖w1 i - w2 i‖ * (Bu * Bv) := by
        gcongr

private lemma norm_hydroGreen_shift_ite_le {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) (t : ℝ)
    (u : WaveletMode n) (b : Fin n) (r : ℤ) :
    ‖hydroGreen L t ⟨b, u.freq + r⟩ u‖ ≤ if r = 0 then 2 else 2 / (Real.pi * |(r : ℝ)|) := by
  split_ifs with hr
  · subst hr; rw [add_zero]; exact norm_hydroGreen_diag_le hn L t u b
  · exact norm_hydroGreen_offDiag_shift_le hL hn t u b hr

private lemma offDiag_B_bound {M : ℝ} (hM0 : 0 ≤ M) {δ k : ℤ} (hδ : δ ≠ 0) {w0 u0 v0 : ℂ}
    (hw0 : ‖w0‖ ≤ M) (hu0 : ‖u0‖ ≤ if k = 0 then 2 else 2 / (Real.pi * |(k : ℝ)|))
    (hv0 : ‖v0‖ ≤ if k + δ = 0 then 2 else 2 / (Real.pi * |((k + δ : ℤ) : ℝ)|)) :
    ‖w0 * (u0 * v0)‖ ≤ if k = 0 ∨ k = -δ then 4 * M / (Real.pi * |(δ : ℝ)|)
      else M * (2 / Real.pi ^ 2) * (1 / (k : ℝ) ^ 2 + 1 / ((k + δ : ℤ) : ℝ) ^ 2) := by
  rw [norm_mul, norm_mul]; by_cases hk0 : k = 0
  · subst hk0; simp only [zero_add, hδ, ↓reduceIte, true_or] at hu0 hv0 ⊢
    exact (mul_le_mul hw0 (mul_le_mul hu0 hv0 (norm_nonneg _) (by norm_num))
      (by positivity) hM0).trans_eq (by ring)
  · by_cases hkδ : k = -δ
    · subst hkδ
      simp only [hk0, neg_add_cancel, Int.cast_neg, abs_neg, ↓reduceIte, or_true] at hu0 hv0 ⊢
      exact (mul_le_mul hw0 (mul_le_mul hu0 hv0 (norm_nonneg _) (by positivity))
        (by positivity) hM0).trans_eq (by ring)
    · have hkδ' : k + δ ≠ 0 := by omega
      simp only [hk0, hkδ, hkδ', or_self, ↓reduceIte] at hu0 hv0 ⊢
      have hkR : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk0)
      have hkdR : 0 < |((k + δ : ℤ) : ℝ)| := abs_pos.mpr ((Int.cast_ne_zero (α := ℝ)).mpr hkδ')
      have hpb : (2 / (Real.pi * |(k : ℝ)|)) * (2 / (Real.pi * |((k + δ : ℤ) : ℝ)|)) ≤
          (2 / Real.pi ^ 2) * (1 / (k : ℝ) ^ 2 + 1 / ((k + δ : ℤ) : ℝ) ^ 2) := by
        rw [div_mul_div_comm, show (2 : ℝ) * 2 / ((Real.pi * |(k : ℝ)|) *
            (Real.pi * |((k + δ : ℤ) : ℝ)|)) = (4 / (|(k : ℝ)| * |((k + δ : ℤ) : ℝ)|)) /
            Real.pi ^ 2 by ring, ← sq_abs (k : ℝ), ← sq_abs ((k + δ : ℤ) : ℝ)]
        exact (div_le_div_of_nonneg_right (offDiag_denom_ineq hkR hkdR) (sq_nonneg _)).trans_eq
          (by ring)
      exact (mul_le_mul hw0 ((mul_le_mul hu0 hv0 (norm_nonneg _) (by positivity)).trans hpb)
        (by positivity) hM0).trans_eq (by ring)

/-- Repaired hydrodynamic limit of `P_w^{hydro}(ᾱ; δ)` (`δ ≠ 0`, `Eq. 1044` repaired) for
bounded slowly varying `w` away from integer resonances `2 t κ α ∈ ℤ`. -/
theorem tendsto_hydroOffDiagContent_sub_limit {ι : Type*} {l : Filter ι}
    {L t : ι → ℝ} {n : ι → ℕ} {u : (i : ι) → WaveletMode (n i)} {b : (i : ι) → Fin (n i)}
    {w : ι → ℝ → ℂ} {δ : ℤ} (hδ : δ ≠ 0) {η : ℝ} (hη : 0 < η)
    (hL : ∀ᶠ i in l, 0 < L i) (hn : ∀ᶠ i in l, 2 ≤ n i)
    (hres : ∀ᶠ i in l, ∀ k : ℤ,
      η ≤ |2 * t i * boxSpacing (L i) (n i) * modeMomentum (L i) (u i) - k|)
    (htκ2 : Filter.Tendsto (fun i ↦ t i * boxSpacing (L i) (n i) ^ 2) l (nhds 0))
    {M : ℝ} (hw_bdd : ∀ᶠ i in l, ∀ x, ‖w i x‖ ≤ M)
    (hw_slow : ∀ k : ℤ, Filter.Tendsto (fun i ↦
      w i (modeMomentum (L i) (u i) + 2 * Real.pi * boxSpacing (L i) (n i) * k) -
        w i (modeMomentum (L i) (u i))) l (nhds 0)) :
    Filter.Tendsto (fun i ↦
      hydroOffDiagContent (L i) (t i) (u i) (b i) δ (w i) -
        hydroOffDiagLimit (n i) (((b i).val + 1 : ℤ) - (boxIndex (u i) : ℤ))
          (t i) (boxSpacing (L i) (n i)) (modeMomentum (L i) (u i)) δ
          (w i (modeMomentum (L i) (u i))))
      l (nhds 0) := by
  by_cases hl : l = ⊥; · subst hl; simp
  have hM0 : 0 ≤ M := by
    have : l.NeBot := ⟨hl⟩; rcases hw_bdd.exists with ⟨i, hi⟩; exact (norm_nonneg _).trans (hi 0)
  have hδC : (δ : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hδ
  let κ := fun i ↦ boxSpacing (L i) (n i); let α := fun i ↦ modeMomentum (L i) (u i)
  let d := fun i ↦ ((b i).val + 1 : ℤ) - (boxIndex (u i) : ℤ); let y := fun i ↦ 2 * t i * κ i * α i
  let f : ι → ℤ → ℂ := fun i k ↦ w i (boxMomentum (L i) (n i) ((u i).freq + k)) *
    (hydroGreen (L i) (t i) ⟨b i, (u i).freq + k⟩ (u i) *
      starRingEnd ℂ (hydroGreen (L i) (t i) ⟨b i, (u i).freq + (k + δ)⟩ (u i)))
  let g : ι → ℤ → ℂ := fun i k ↦ w i (α i) *
    if k = 0 then hydroGreen (L i) (t i) ⟨b i, (u i).freq⟩ (u i) *
      starRingEnd ℂ (approxG (n i) (d i) (t i) (κ i) (α i) δ)
    else if k = -δ then approxG (n i) (d i) (t i) (κ i) (α i) (-δ) *
      starRingEnd ℂ (hydroGreen (L i) (t i) ⟨b i, (u i).freq⟩ (u i))
    else approxG (n i) (d i) (t i) (κ i) (α i) k *
      starRingEnd ℂ (approxG (n i) (d i) (t i) (κ i) (α i) (k + δ))
  let B : ℤ → ℝ := fun k ↦ if k = 0 ∨ k = -δ then 4 * M / (Real.pi * |(δ : ℝ)|)
    else M * (2 / Real.pi ^ 2) * (1 / (k : ℝ) ^ 2 + 1 / ((k + δ : ℤ) : ℝ) ^ 2)
  have hB : Summable B := ((summable_of_ne_finset_zero (s := {0, -δ}) (f := fun k : ℤ ↦
      if k = 0 ∨ k = -δ then 4 * M / (Real.pi * |(δ : ℝ)|) else 0) fun k hk ↦ by simp_all).add
    ((summable_inv_int_sq.add (summable_inv_int_sq_add (a := δ))).mul_left
      (M * (2 / Real.pi ^ 2)))).of_nonneg_of_le (fun k ↦ by dsimp [B]; split_ifs <;> positivity)
    fun k ↦ by dsimp [B]; split_ifs <;> [exact le_add_of_nonneg_right (by positivity);
      exact le_add_of_nonneg_left (by positivity)]
  have hbound : ∀ᶠ i in l, ∀ k : ℤ, ‖f i k‖ ≤ B k ∧ ‖g i k‖ ≤ B k := by
    filter_upwards [hL, hn, hw_bdd] with i hLi hni hwi k; have hni0 : 0 < n i := by omega
    have hv : ‖starRingEnd ℂ (hydroGreen (L i) (t i) ⟨b i, (u i).freq + (k + δ)⟩ (u i))‖ ≤
        if k + δ = 0 then 2 else 2 / (Real.pi * |((k + δ : ℤ) : ℝ)|) := by
      rw [RCLike.norm_conj]; exact norm_hydroGreen_shift_ite_le hLi hni0 (t i) (u i) (b i) (k + δ)
    refine ⟨offDiag_B_bound hM0 hδ (hwi _)
      (norm_hydroGreen_shift_ite_le hLi hni0 (t i) (u i) (b i) k) hv, ?_⟩
    dsimp [g]; split_ifs with hk0 hkδ
    · subst hk0; exact offDiag_B_bound hM0 hδ (hwi _)
        (by simpa using norm_hydroGreen_diag_le hni0 (L i) (t i) (u i) (b i))
        (by simpa [hδ] using norm_conj_approxG_le hni0 (d i) (t i) (κ i) (α i) hδ)
    · subst hkδ; exact offDiag_B_bound hM0 hδ (hwi _)
        (by simpa [hk0] using norm_approxG_le hni0 (d i) (t i) (κ i) (α i) hk0)
        (by simpa using norm_hydroGreen_diag_le hni0 (L i) (t i) (u i) (b i))
    · have hkδ' : k + δ ≠ 0 := by omega
      exact offDiag_B_bound hM0 hδ (hwi _)
        (by simpa [hk0] using norm_approxG_le hni0 (d i) (t i) (κ i) (α i) hk0)
        (by simpa [hkδ'] using norm_conj_approxG_le hni0 (d i) (t i) (κ i) (α i) hkδ')
  have hpw : ∀ k : ℤ, Filter.Tendsto (fun i ↦ f i k - g i k) l (nhds 0) := fun k ↦ by
    have hn0 : ∀ᶠ i in l, 0 < n i := hn.mono fun _ h ↦ by omega
    have hdiag := hn0.mono fun i hni ↦ norm_hydroGreen_diag_le hni (L i) (t i) (u i) (b i)
    have hz : Filter.Tendsto (fun _ : ι ↦ (0 : ℂ)) l (nhds 0) := tendsto_const_nhds
    by_cases hk0 : k = 0
    · subst hk0; dsimp [f, g]; simp only [add_zero, zero_add]
      exact tendsto_offDiag_pair hM0 (hw_bdd.mono fun i h ↦ h _)
        (hz.congr fun i ↦ by rw [← modeMomentum_apply]; exact (sub_self _).symm)
        (by norm_num) hdiag hdiag (hn0.mono fun i hni ↦ norm_conj_approxG_le hni _ _ _ _ hδ)
        (hz.congr fun _ ↦ (sub_self _).symm)
        (tendsto_hydroGreen_conj_sub_approxG hη hL hn0 hres htκ2 hδ)
    · by_cases hkδ : k = -δ
      · subst hkδ; have hnd := neg_ne_zero.mpr hδ
        dsimp [f, g]; simp only [hnd, ↓reduceIte, neg_add_cancel, add_zero, boxMomentum_add_freq]
        exact tendsto_offDiag_pair hM0 (hw_bdd.mono fun i h ↦ h _) (hw_slow (-δ)) (by positivity)
          ((hL.and hn0).mono fun i ⟨hLi, hni⟩ ↦ norm_hydroGreen_offDiag_shift_le hLi hni _ _ _ hnd)
          (hn0.mono fun i hni ↦ norm_approxG_le hni _ _ _ _ hnd)
          (hdiag.mono fun i h ↦ by rw [RCLike.norm_conj]; exact h)
          (tendsto_hydroGreen_sub_approxG hη hL hn0 hres htκ2 hnd)
          (hz.congr fun _ ↦ (sub_self _).symm)
      · have hkδ' : k + δ ≠ 0 := by omega
        dsimp [f, g]; simp only [hk0, hkδ, ↓reduceIte, boxMomentum_add_freq]
        exact tendsto_offDiag_pair hM0 (hw_bdd.mono fun i h ↦ h _) (hw_slow k) (by positivity)
          ((hL.and hn0).mono fun i ⟨hLi, hni⟩ ↦ norm_hydroGreen_offDiag_shift_le hLi hni _ _ _ hk0)
          (hn0.mono fun i hni ↦ norm_approxG_le hni _ _ _ _ hk0)
          (hn0.mono fun i hni ↦ norm_conj_approxG_le hni _ _ _ _ hkδ')
          (tendsto_hydroGreen_sub_approxG hη hL hn0 hres htκ2 hk0)
          (tendsto_hydroGreen_conj_sub_approxG hη hL hn0 hres htκ2 hkδ')
  refine (tendsto_tsum_sub_of_tail_bound hB (fun k ↦ by dsimp [B]; split_ifs <;> positivity)
    hbound hpw).congr' ?_
  filter_upwards [hL, hn, hres, hbound] with i hLi hni hresi hbi
  have hf_eq : ∑' k : ℤ, f i k = hydroOffDiagContent (L i) (t i) (u i) (b i) δ (w i) := by
    rw [hydroOffDiagContent_apply]; simpa [f, add_assoc] using (Equiv.addLeft (u i).freq).tsum_eq
      fun m ↦ w i (boxMomentum (L i) (n i) m) * (hydroGreen (L i) (t i) ⟨b i, m⟩ (u i) *
        starRingEnd ℂ (hydroGreen (L i) (t i) ⟨b i, m + δ⟩ (u i)))
  have hg_summ : Summable (g i) := hB.of_norm_bounded fun k ↦ (hbi k).2
  let z := y i - ⌊y i + 1 / 2⌋; let D := discreteDeriv (n i) (d i) ⌊y i⌋
  let P := (1 - Complex.exp (4 * Real.pi * Complex.I * t i * κ i * δ * α i)) /
    (2 * Real.pi * Complex.I * δ)
  let R : ℂ := (((1 - 2 * |z|) * Real.sign z : ℝ) : ℂ)
  let A := (tildeDelta (n i) (d i - ⌊y i + 1 / 2⌋) - (z : ℂ) * D) * D
  have hg_fin : ∑ k ∈ ({0, -δ} : Finset ℤ), g i k = 2 * (w i (α i) * (P * A)) := by
    rw [Finset.sum_pair (show (0 : ℤ) ≠ -δ by omega), two_mul]
    rw [show g i 0 = w i (α i) * (P * A) from
        congrArg (w i (α i) * ·) (diag_mul_conj_approxG _ _ _ _ hδ),
      show g i (-δ) = w i (α i) * (P * A) by
        dsimp [g]; rw [ite_eq_right (neg_ne_zero.mpr hδ), ite_eq_left rfl]
        exact congrArg (w i (α i) * ·) (approxG_mul_diag_conj _ _ _ _ hδ)]
  have hz_ne : z ≠ 0 := fun hz ↦ by
    have := hresi ⌊y i + 1 / 2⌋; dsimp [z, y] at hz; rw [hz, abs_zero] at this; linarith
  have hx_res : ∀ m : ℤ, 4 * Real.pi * t i * κ i * α i ≠ 2 * Real.pi * m := fun m hm ↦ by
    have := hresi m; rw [show 2 * t i * boxSpacing (L i) (n i) * modeMomentum (L i) (u i) = m by
      dsimp [κ, α] at hm ⊢; field_simp [Real.pi_ne_zero] at hm ⊢; linarith,
      sub_self, abs_zero] at this; linarith
  have hcompl : ∑' k : ↥(({0, -δ} : Finset ℤ) : Set ℤ)ᶜ, g i k.1 = w i (α i) * D ^ 2 *
      (((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) * offDiagTailSum δ (4 * Real.pi * t i * κ i * α i)) := by
    let x := 4 * Real.pi * t i * κ i * α i
    have hterm : ∀ k : ↥(({0, -δ} : Finset ℤ) : Set ℤ)ᶜ, g i k.1 =
        (w i (α i) * D ^ 2 * ((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ)) *
          ((1 - Complex.exp (-Complex.I * (x : ℂ) * k.1)) *
            (1 - Complex.exp (Complex.I * (x : ℂ) * (k.1 + δ))) /
            ((k.1 : ℂ) * ((k.1 : ℂ) + δ))) := fun k ↦ by
      have hk : ¬ (k.1 = 0 ∨ k.1 = -δ) := by simpa using k.2
      dsimp [g, y]; rw [ite_eq_right (fun h ↦ hk (.inl h)), ite_eq_right (fun h ↦ hk (.inr h)),
        approxG_mul_conj_approxG _ _ _ _ _ (fun h ↦ hk (.inl h)) (by omega)]
      simp only [x, D, Int.cast_add]; push_cast; ring
    simp_rw [hterm, tsum_mul_left]; rw [mul_assoc (w i (α i) * D ^ 2)]; congr 2
    rw [offDiagTailSum_apply, ← (summable_offDiagTailSum δ x).sum_add_tsum_compl
      (s := ({0, -δ} : Finset ℤ)), Finset.sum_eq_zero (fun _ hk ↦ by simp_all), zero_add]
    exact tsum_congr fun k ↦ by rw [ite_eq_right (fun h ↦ absurd h (by simpa using k.2))]
  have htail_prod : ((1 / (4 * Real.pi ^ 2) : ℝ) : ℂ) *
      offDiagTailSum δ (4 * Real.pi * t i * κ i * α i) = -P * R := by
    have htail_val := offDiagTailSum_eq hδ hx_res
    have hsign_2pi : Real.sign (2 * Real.pi * z) = Real.sign z := by
      rcases lt_or_gt_of_ne hz_ne with hz | hz <;>
        [rw [Real.sign_of_neg hz, Real.sign_of_neg (mul_neg_of_pos_of_neg (by positivity) hz)];
         rw [Real.sign_of_pos hz, Real.sign_of_pos (mul_pos (by positivity) hz)]]
    rw [show 4 * Real.pi * t i * κ i * α i -
          2 * Real.pi * ⌊(4 * Real.pi * t i * κ i * α i) / (2 * Real.pi) + 1 / 2⌋ =
          2 * Real.pi * z by
        rw [show (4 * Real.pi * t i * κ i * α i) / (2 * Real.pi) = y i by
          dsimp [y]; field_simp [Real.pi_ne_zero]; ring]; dsimp [z, y]; ring,
      abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), hsign_2pi,
      show Complex.exp (Complex.I * (4 * Real.pi * t i * κ i * α i : ℝ) * δ) =
        Complex.exp (4 * Real.pi * Complex.I * t i * κ i * δ * α i) by congr 1; push_cast; ring]
      at htail_val
    rw [htail_val]; dsimp [P, R]; push_cast
    field_simp [Real.pi_ne_zero, Complex.I_ne_zero, hδC]; rw [Complex.I_sq]; ring
  have hcomb_alg : 2 * A - D ^ 2 * R =
      (if (n i : ℤ) ∣ (d i - ⌊y i⌋) then (1 : ℂ) else 0) -
        (if (n i : ℤ) ∣ (d i - ⌊y i⌋ - 1) then (1 : ℂ) else 0) := by
    have hre : D = ((D.re : ℝ) : ℂ) := Complex.ext rfl (discreteDeriv_im (n i) (d i) ⌊y i⌋)
    have hd_sq : D ^ 2 = (if (n i : ℤ) ∣ (d i - ⌊y i⌋) then (1 : ℂ) else 0) +
        (if (n i : ℤ) ∣ (d i - ⌊y i⌋ - 1) then (1 : ℂ) else 0) := by
      rw [show D ^ 2 = ((‖D‖ ^ 2 : ℝ) : ℂ) by
        rw [hre, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_pow],
        norm_discreteDeriv_sq hni, Complex.ofReal_add]; split_ifs <;> simp
    have htd_dd := tildeDelta_mul_discreteDeriv_of_not_int hni (d i) fun m hm ↦ by
      have := hresi m; change 2 * t i * κ i * α i = (m : ℝ) at hm
      rw [hm, sub_self, abs_zero] at this; linarith
    have h2z : 2 * (z : ℂ) + R = (Real.sign z : ℂ) := by
      dsimp [R]; exact_mod_cast (by
        rcases lt_or_gt_of_ne hz_ne with hz | hz
        · rw [abs_of_neg hz, Real.sign_of_neg hz]; ring
        · rw [abs_of_pos hz, Real.sign_of_pos hz]; ring :
        2 * z + (1 - 2 * |z|) * Real.sign z = Real.sign z)
    dsimp [A]; rw [sub_mul, htd_dd, mul_assoc (z : ℂ), ← sq, hd_sq]
    set p1 : ℂ := if (n i : ℤ) ∣ (d i - ⌊y i⌋) then 1 else 0
    set p2 : ℂ := if (n i : ℤ) ∣ (d i - ⌊y i⌋ - 1) then 1 else 0
    rw [show 2 * ((if (n i : ℤ) ∣ (d i - ⌊y i + 1 / 2⌋) then (Real.sign z : ℂ) else 0) -
          (z : ℂ) * (p1 + p2)) - (p1 + p2) * R =
        2 * (if (n i : ℤ) ∣ (d i - ⌊y i + 1 / 2⌋) then (Real.sign z : ℂ) else 0) -
          (p1 + p2) * (2 * (z : ℂ) + R) by ring, h2z]
    rcases lt_or_ge (y i - (⌊y i⌋ : ℝ)) (1 / 2) with hlt | hge
    · have hfl : ⌊y i + 1 / 2⌋ = ⌊y i⌋ :=
        Int.floor_eq_iff.mpr ⟨by linarith [Int.floor_le (y i)], by linarith⟩
      rw [hfl, Real.sign_of_pos (lt_of_le_of_ne
        (by dsimp [z]; rw [hfl]; linarith [Int.floor_le (y i)]) hz_ne.symm)]
      dsimp [p1, p2]; split_ifs <;> ring
    · have hfl : ⌊y i + 1 / 2⌋ = ⌊y i⌋ + 1 := by
        rw [Int.floor_eq_iff]; push_cast
        exact ⟨by linarith, by linarith [Int.lt_floor_add_one (y i)]⟩
      rw [hfl, show d i - (⌊y i⌋ + 1) = d i - ⌊y i⌋ - 1 by omega, Real.sign_of_neg (by
        dsimp [z]; rw [hfl]; push_cast; linarith [Int.lt_floor_add_one (y i)])]
      dsimp [p1, p2]; push_cast; split_ifs <;> ring
  rw [hf_eq, ← hg_summ.sum_add_tsum_compl (s := ({0, -δ} : Finset ℤ)), hg_fin, hcompl,
    htail_prod, hydroOffDiagLimit_apply, ← hcomb_alg]; dsimp [P]; ring

/-- **Counterexample to the transposed argument order propagated from `Eq. (633)` into
`Eq. (1007)`**: at `L = 1`, `n = 4`, `u = ⟨0, 1⟩`, `b = 1`, `t = 1 / (128π)`, `δ = 1`, and
`w(λ) = 1_{λ = α_1}`:
1. `‖hydroGreen 1 t ⟨1, 1⟩ u‖ = 1 / 2 ≠ 0 = ‖hydroGreen 1 t u ⟨1, 1⟩‖`,
2. `hydroOffDiagContent 1 t u 1 1 w ≠ 0` whereas the transposed `Eq. (1007)` formula vanishes
   identically,
3. the physical limit `hydroOffDiagLimit 4 ((b.val + 1 : ℤ) - (boxIndex u : ℤ)) t κ α 1 1 ≠ 0`,
   whereas the transposed limit with `(boxIndex u : ℤ) - (b.val + 1 : ℤ)` equals `0`. -/
theorem hydroOffDiag_transposed_arg_counterexample :
    let L : ℝ := 1; let n : ℕ := 4; let u : WaveletMode n := ⟨0, 1⟩; let b : Fin n := 1
    let t : ℝ := 1 / (128 * Real.pi)
    let w : ℝ → ℂ := fun lam ↦ if lam = boxMomentum L n 1 then 1 else 0
    ‖hydroGreen L t ⟨b, 1⟩ u‖ ≠ ‖hydroGreen L t u ⟨b, 1⟩‖ ∧
      hydroOffDiagContent L t u b 1 w ≠
        ∑' m : ℤ, w (boxMomentum L n m) *
          (hydroGreen L t u ⟨b, m⟩ * starRingEnd ℂ (hydroGreen L t u ⟨b, m + 1⟩)) ∧
      hydroOffDiagLimit n ((b.val + 1 : ℤ) - (boxIndex u : ℤ)) t
          (boxSpacing L n) (modeMomentum L u) 1 1 ≠
        hydroOffDiagLimit n ((boxIndex u : ℤ) - (b.val + 1 : ℤ)) t
          (boxSpacing L n) (modeMomentum L u) 1 1 := by
  intro L n u b t w
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hy : 2 * t * boxSpacing L n * modeMomentum L u = 1 / 2 := by
    dsimp [L, n, u, t]; rw [boxSpacing_apply, modeMomentum_apply, boxMomentum_apply]
    push_cast; field_simp [hpi]; ring
  have hfl_half : ⌊(1 / 2 : ℝ) + 1 / 2⌋ = (1 : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hfl_zero : ⌊(1 / 2 : ℝ)⌋ = (0 : ℤ) :=
    Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hhg_phys_ne : hydroGreen L t ⟨b, 1⟩ u ≠ 0 := by
    rw [hydroGreen_of_freq_eq L t (u := ⟨b, 1⟩) (w := u) rfl,
      show (boxIndex (⟨b, 1⟩ : WaveletMode n) : ℤ) - (boxIndex u : ℤ) = 1 by
        simp [b, u, n, boxIndex_apply],
      show modeMomentum L (⟨b, 1⟩ : WaveletMode n) = modeMomentum L u by
        simp only [modeMomentum_apply, u],
      show 2 * t * boxSpacing L n * modeMomentum L u = 1 / 2 from hy,
      hfl_half, hfl_zero, discreteDeriv_apply]
    dsimp [n]
    rw [tildeDelta_zero, tildeDelta_of_not_dvd (by decide : ¬ ((4 : ℤ) ∣ 1))]
    refine mul_ne_zero (Complex.exp_ne_zero _) ?_
    push_cast; norm_num
  have hhg_trans_zero : hydroGreen L t u ⟨b, 1⟩ = 0 := by
    rw [hydroGreen_of_freq_eq L t (u := u) (w := ⟨b, 1⟩) rfl,
      show (boxIndex u : ℤ) - (boxIndex (⟨b, 1⟩ : WaveletMode n) : ℤ) = -1 by
        simp [b, u, n, boxIndex_apply],
      show 2 * t * boxSpacing L n * modeMomentum L u = 1 / 2 from hy,
      hfl_half, hfl_zero,
      tildeDelta_of_not_dvd (by decide), discreteDeriv_apply,
      tildeDelta_of_not_dvd (by decide), tildeDelta_of_not_dvd (by decide),
      sub_zero, mul_zero, sub_zero, mul_zero]
  have hnorm_ne : ‖hydroGreen L t ⟨b, 1⟩ u‖ ≠ ‖hydroGreen L t u ⟨b, 1⟩‖ := by
    rw [hhg_trans_zero, norm_zero]
    exact norm_ne_zero_iff.mpr hhg_phys_ne
  have hm_inj : ∀ m : ℤ, w (boxMomentum L n m) = if m = 1 then 1 else 0 := fun m ↦ by
    dsimp [w]
    by_cases hm : m = 1
    · simp [hm]
    · simp only [hm, ↓reduceIte]; refine ite_eq_right fun hbm ↦ absurd ?_ hm
      have hbm' := hbm; rw [boxMomentum_apply, boxMomentum_apply] at hbm'
      have hpos : (2 * Real.pi * (n : ℝ) / L) ≠ 0 := by dsimp [L, n]; positivity
      exact_mod_cast (mul_left_cancel₀ hpos (by linarith :
        (2 * Real.pi * (n : ℝ) / L) * (m : ℝ) = (2 * Real.pi * (n : ℝ) / L) * (1 : ℝ)))
  have hcontent_ne : hydroOffDiagContent L t u b 1 w ≠
      ∑' m : ℤ, w (boxMomentum L n m) *
        (hydroGreen L t u ⟨b, m⟩ * starRingEnd ℂ (hydroGreen L t u ⟨b, m + 1⟩)) := by
    rw [hydroOffDiagContent_apply]
    simp_rw [hm_inj, ite_mul, one_mul, zero_mul, tsum_ite_eq, hhg_trans_zero, zero_mul]
    rw [show (1 : ℤ) + 1 = 2 by rfl]
    have hnext_ne : hydroGreen L t ⟨b, 2⟩ u ≠ 0 := by
      have hfreq : (⟨b, 2⟩ : WaveletMode n).freq ≠ u.freq := by dsimp [u]; omega
      have hne : modeMomentum L (⟨b, 2⟩ : WaveletMode n) ≠ modeMomentum L u := by
        rw [modeMomentum_apply, modeMomentum_apply, boxMomentum_apply, boxMomentum_apply]
        dsimp [L, n, u]
        intro h
        have : (2 : ℝ) = 1 := by
          have hp : 2 * Real.pi * (4 : ℝ) / 1 ≠ 0 := by positivity
          exact mul_left_cancel₀ hp (by push_cast at h ⊢; linarith)
        norm_num at this
      rw [hydroGreen_of_freq_ne L t hfreq,
        show (boxIndex (⟨b, 2⟩ : WaveletMode n) : ℤ) - (boxIndex u : ℤ) = 1 by
          simp [b, u, n, boxIndex_apply]]
      have hy2 : 2 * t * boxSpacing L n * modeMomentum L ⟨b, 2⟩ = 1 := by
        dsimp [L, n, t]; rw [boxSpacing_apply, modeMomentum_apply, boxMomentum_apply]
        push_cast; field_simp [hpi]; ring
      have ha2 : t * modeMomentum L (⟨b, 2⟩ : WaveletMode n) ^ 2 = 2 * Real.pi := by
        dsimp [L, n, t]; rw [modeMomentum_apply, boxMomentum_apply]
        push_cast; field_simp [hpi]; ring
      have ha1 : t * modeMomentum L u ^ 2 = Real.pi / 2 := by
        dsimp [L, n, u, t]; rw [modeMomentum_apply, boxMomentum_apply]
        push_cast; field_simp [hpi]; ring
      rw [show 2 * t * boxSpacing L n * modeMomentum L ⟨b, 2⟩ = 1 from hy2,
        show 2 * t * boxSpacing L n * modeMomentum L u = 1 / 2 from hy,
        show ⌊(1 : ℝ)⌋ = (1 : ℤ) from Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩,
        hfl_zero, discreteDeriv_apply, discreteDeriv_apply]
      dsimp [n]
      rw [tildeDelta_zero, tildeDelta_of_not_dvd (by decide : ¬ ((4 : ℤ) ∣ -1)),
        tildeDelta_of_not_dvd (by decide : ¬ ((4 : ℤ) ∣ 1)),
        sub_zero, zero_sub, mul_one, mul_neg, mul_one]
      have he1 : Complex.exp (-Complex.I * (t : ℂ) * (modeMomentum L ⟨b, 2⟩ : ℂ) ^ 2) = 1 := by
        rw [show -Complex.I * (t : ℂ) * (modeMomentum L ⟨b, 2⟩ : ℂ) ^ 2 =
            ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          have := congrArg (fun r : ℝ ↦ (-Complex.I * (r : ℂ))) ha2
          push_cast at this ⊢; linear_combination this,
          Complex.exp_int_mul_two_pi_mul_I]
      have he2 : Complex.exp (-Complex.I * (t : ℂ) * (modeMomentum L u : ℂ) ^ 2) = -Complex.I := by
        rw [show -Complex.I * (t : ℂ) * (modeMomentum L u : ℂ) ^ 2 =
            -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by
          have := congrArg (fun r : ℝ ↦ (-Complex.I * (r : ℂ))) ha1
          push_cast at this ⊢; linear_combination this,
          Complex.exp_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp
      rw [he1, he2, neg_neg]
      refine mul_ne_zero (div_ne_zero (Complex.ofReal_ne_zero.mpr
          (by dsimp [L]; rw [boxSpacing_apply]; positivity))
        (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)))) ?_
      intro h0
      have him := congrArg Complex.im h0
      simp at him
    exact mul_ne_zero hhg_phys_ne ((map_ne_zero (starRingEnd ℂ)).mpr hnext_ne)
  have hlim_ne :
      hydroOffDiagLimit n ((b.val + 1 : ℤ) - (boxIndex u : ℤ)) t
          (boxSpacing L n) (modeMomentum L u) 1 1 ≠
        hydroOffDiagLimit n ((boxIndex u : ℤ) - (b.val + 1 : ℤ)) t
          (boxSpacing L n) (modeMomentum L u) 1 1 := by
    rw [hydroOffDiagLimit_apply, hydroOffDiagLimit_apply,
      show (b.val + 1 : ℤ) - (boxIndex u : ℤ) = 1 by simp [b, u, n, boxIndex_apply],
      show (boxIndex u : ℤ) - (b.val + 1 : ℤ) = -1 by simp [b, u, n, boxIndex_apply],
      show 2 * t * boxSpacing L n * modeMomentum L u = 1 / 2 from hy,
      hfl_zero, Int.cast_one, one_mul]
    dsimp [n]
    rw [zero_sub, sub_self, mul_zero]
    have hexp : Complex.exp (4 * Real.pi * Complex.I * t * boxSpacing L n * 1 *
        modeMomentum L u) = -1 := by
      have harg : 4 * Real.pi * Complex.I * t * boxSpacing L n * (1 : ℂ) * modeMomentum L u =
          ((Real.pi : ℝ) : ℂ) * Complex.I := by
        have := congrArg (fun r : ℝ ↦ (2 * Real.pi * Complex.I * (r : ℂ))) hy
        push_cast at this ⊢; linear_combination this
      rw [harg, Complex.exp_pi_mul_I]
    rw [hexp]
    refine mul_ne_zero (div_ne_zero (by norm_num) ?_) (by norm_num)
    simp [hpi]
  exact ⟨hnorm_ne, hcontent_ne, hlim_ne⟩

end Papers.arxiv_2303_17494

end
