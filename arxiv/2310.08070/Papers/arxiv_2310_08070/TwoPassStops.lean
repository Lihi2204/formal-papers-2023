module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Lyu, Avishay Tal, Hongxun Wu, Junzhao
   Yang, "Tight Time-Space Lower Bounds for Constant-Pass Learning", arXiv:2310.08070,
   https://arxiv.org/abs/2310.08070. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08070.TwoPassTransfer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Pass Instantiations and Edge / Pass-1 Stopping Bounds (`arXiv:2310.08070`)

This module instantiates `TruncatedPass` and `CoupledPasses` for the modified two-pass branching
program of `TwoPassTransfer`, and proves the first three stopping-rule probability bounds of
Section 4.5 (`two-pass-analysis.tex`): pass-1 stops, high-probability edge counter overflow, and
bad non-high edge stops.

## Main definitions

- `twoPassTruncatedPass`: instantiates `TruncatedPass` for the modified second pass starting at
  `v₁ ∈ V`.
- `twoPassCoupledPasses`: instantiates `CoupledPasses` pairing pass 1 and pass 2 starting at `v₁`.

## Main results

- `twoPass_counter_card_le`: counter state-space bound `(⌊ℓ⌋₊ + 1)(⌊15ℓ⌋₊ + 1) ≤ 2^(2ℓ)`.
- `twoPass_stopPass1_le`: pass-1 stopping probability bound.
- `twoPass_stopChOv_le`: pass-2 high-probability counter overflow bound.
- `twoPass_stopBad2_le`: pass-2 bad non-high edge stopping bound.
-/

namespace Papers.arxiv_2310_08070

public section

/-! ### `TruncatedPass` and `CoupledPasses` Instantiations for Pass 2 -/

private theorem massOf_pos_of_reach_and_label {X Ω : Type*} [Fintype X] [Fintype Ω]
    {R : X × Ω → Prop} {M_a : X → ℤˣ} {b : ℤˣ} {p : X × Ω}
    (hR : R p) (hM : M_a p.1 = b) :
    0 < massOf (fun x => M_a x = b) (condDistX R) := by
  classical
  have hR_pos : 0 < unifProb R := (unifProb_pos_iff R).mpr ⟨p, hR⟩
  have hnum_pos : 0 < unifProb (fun q : X × Ω => q.1 = p.1 ∧ R q) :=
    (unifProb_pos_iff _).mpr ⟨p, rfl, hR⟩
  have hpx_pos : 0 < condDistX R p.1 := by
    rw [condDistX_eq_div_unifProb]
    exact div_pos hnum_pos hR_pos
  rw [massOf_eq_sum]
  have hle : (if M_a p.1 = b then condDistX R p.1 else 0) ≤
      ∑ x : X, if M_a x = b then condDistX R x else 0 :=
    Finset.single_le_sum (f := fun x => if M_a x = b then condDistX R x else 0)
      (fun x _ => by split_ifs <;> [exact condDistX_nonneg _ _; exact le_rfl])
      (Finset.mem_univ p.1)
  simp only [hM, ↓reduceIte] at hle
  exact lt_of_lt_of_le hpx_pos hle

/-- Instantiate `TruncatedPass` for the modified second pass starting from `v₁ ∈ V`, with
`j = 2`, `chCap = ⌊ell_high⌋₊`, and `cbCap = ⌊ell_bias⌋₊`. -/
noncomputable def twoPassTruncatedPass {T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    {k_ext r_ext ell_s1 ell_s2 ell_sigv ell_high ell_bias : ℝ}
    (hs1_le_s2 : ell_s1 ≤ ell_s2)
    (chCap cbCap : ℕ)
    (hchCap : (chCap : ℝ) ≤ ell_high) (hcbCap : (cbCap : ℝ) ≤ ell_bias)
    (v₁ : V) :
    TruncatedPass T (TwoPassVert V chCap cbCap) A X M k_ext r_ext ell_s2 ell_sigv
      ell_high ell_bias where
  start := ⟨B.start, v₁, ⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩⟩
  step i u a b :=
    twoPassStep2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ i.val i.isLt u a b
  ch _ u := u.ch.val
  cb _ u := u.cb.val
  j := 2
  hj := by omega
  reach i u p :=
    twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
      i.val (Nat.le_of_lt_succ i.isLt) u p
  high i u a :=
    twoPassHigh2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ i.val i.isLt u a
  sigValAll i u x :=
    (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
      condDistX (twoPassReach1 B M r_ext ell_s1 ell_sigv i.val (Nat.le_of_lt i.isLt) u.v1Cur) x ∨
    (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
      condDistX (twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
        i.val (Nat.le_of_lt i.isLt) u) x
  canTraverse i u a b :=
    let R1 := twoPassReach1 B M r_ext ell_s1 ell_sigv i.val (Nat.le_of_lt i.isLt) u.v1Cur
    let R2 := twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
      i.val (Nat.le_of_lt i.isLt) u
    let Pu1 := condDistX R1
    let Pu2 := condDistX R2
    let isHigh :=
      twoPassHigh2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ i.val i.isLt u a
    let isBad2 :=
      2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
        |innerX (fun x => signReal (M a x)) Pu2|
    let Δ := biasDelta (massOf (fun x => M a x = b) Pu2)
    let chNext := by classical exact if isHigh then u.ch.val + 1 else u.ch.val
    let cbNext := by classical exact if isHigh then u.cb.val + Δ else u.cb.val
    l2Norm Pu1 < (2 : ℝ) ^ ell_s1 * (Fintype.card X : ℝ)⁻¹ ∧
    |innerX (fun x => signReal (M a x)) Pu1| < 2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ∧
    l2Norm Pu2 < (2 : ℝ) ^ ell_s2 * (Fintype.card X : ℝ)⁻¹ ∧
    ¬ (isBad2 ∧ ¬ isHigh) ∧
    chNext ≤ chCap ∧ cbNext ≤ cbCap ∧
    0 < massOf (fun x => M a x = b) Pu2
  edgeReach i u a b p :=
    let R1 := twoPassReach1 B M r_ext ell_s1 ell_sigv i.val (Nat.le_of_lt i.isLt) u.v1Cur
    let R2 := twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
      i.val (Nat.le_of_lt i.isLt) u
    let Pu1 := condDistX R1
    let Pu2 := condDistX R2
    let isHigh :=
      twoPassHigh2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ i.val i.isLt u a
    let isBad2 :=
      2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
        |innerX (fun x => signReal (M a x)) Pu2|
    let Δ := biasDelta (massOf (fun x => M a x = b) Pu2)
    let chNext := by classical exact if isHigh then u.ch.val + 1 else u.ch.val
    let cbNext := by classical exact if isHigh then u.cb.val + Δ else u.cb.val
    R2 p ∧
    ¬ ((2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤ Pu1 p.1 ∨
       (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤ Pu2 p.1) ∧
    p.2 i = a ∧ M a p.1 = b ∧
    l2Norm Pu1 < (2 : ℝ) ^ ell_s1 * (Fintype.card X : ℝ)⁻¹ ∧
    |innerX (fun x => signReal (M a x)) Pu1| < 2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ∧
    l2Norm Pu2 < (2 : ℝ) ^ ell_s2 * (Fintype.card X : ℝ)⁻¹ ∧
    ¬ (isBad2 ∧ ¬ isHigh) ∧
    chNext ≤ chCap ∧ cbNext ≤ cbCap ∧
    0 < massOf (fun x => M a x = b) Pu2
  ch_zero := rfl
  cb_zero := rfl
  reach_zero v p := twoPassReach2_zero B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ _ v p
  reach_disjoint i u₁ u₂ p h1 h2 :=
    twoPassReach2_disjoint B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ i.val _ u₁ u₂ p h1
      h2
  reach_prefix i u x a₁ a₂ h :=
    twoPassReach2_prefix B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ i.val _ u x a₁ a₂ h
  edgeReach_iff _ _ _ _ _ := Iff.rfl
  reach_succ i v p := by
    refine (twoPassReach2_succ B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
      i.val i.isLt v p).trans ?_
    constructor
    · rintro ⟨u, hru, h1l2, h1v, h1b, h2l2, h2v, h2b, hch, hcb, hst⟩
      refine ⟨u, p.2 i, M (p.2 i) p.1, ?_, hst⟩
      refine ⟨hru, ?_, rfl, rfl, h1l2, h1b, h2l2, h2b, hch, hcb,
        massOf_pos_of_reach_and_label hru rfl⟩
      rintro (h | h) <;> linarith
    · rintro ⟨u, a, b, ⟨hru, hns, ha, hM, h1l2, h1b, h2l2, h2b, hch, hcb, _⟩, hst⟩
      subst ha; subst hM
      refine ⟨u, hru, h1l2, ?_, h1b, h2l2, ?_, h2b, hch, hcb, hst⟩
      · exact not_le.mp fun h => hns (Or.inl h)
      · exact not_le.mp fun h => hns (Or.inr h)
  not_sig_of_canTraverse _ _ _ _ hcan _ := le_of_lt hcan.2.2.1
  not_sigValAll_le _ _ _ _ _ _ hns := le_of_lt (not_le.mp fun h => hns (Or.inr h))
  sigValAll_tail i u _ _ hcan _ := by
    have h := claim_v1_sig_value_stop (X := X) (j := 2) (ell_s := ell_s2) (ell_sigv := ell_sigv)
      (by omega) (condDistX_nonneg _)
      (fun _ : Fin (2 - 1) =>
        condDistX (twoPassReach1 B M r_ext ell_s1 ell_sigv i.val (Nat.le_of_lt i.isLt) u.v1Cur))
      (fun _ => condDistX_nonneg _)
      (le_of_lt hcan.2.2.1)
      (fun _ => (le_of_lt hcan.1).trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1_le_s2)
        (inv_nonneg.mpr (Nat.cast_nonneg _))))
    have hcongr : massOf (fun x : X =>
        (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
          condDistX (twoPassReach1 B M r_ext ell_s1 ell_sigv i.val (Nat.le_of_lt i.isLt) u.v1Cur)
            x ∨
        (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
          condDistX (twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
            i.val (Nat.le_of_lt i.isLt) u) x)
        (condDistX (twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
          i.val (Nat.le_of_lt i.isLt) u)) =
      massOf (fun x : X =>
        (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
          condDistX (twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
            i.val (Nat.le_of_lt i.isLt) u) x ∨
        ∃ _ : Fin (2 - 1), (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤
          condDistX (twoPassReach1 B M r_ext ell_s1 ell_sigv i.val (Nat.le_of_lt i.isLt) u.v1Cur)
            x)
        (condDistX (twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
          i.val (Nat.le_of_lt i.isLt) u)) :=
      massOf_congr (fun _ => ⟨fun h => h.elim (fun h1 => Or.inr ⟨⟨0, by omega⟩, h1⟩) Or.inl,
        fun h => h.elim Or.inr (fun ⟨_, h1⟩ => Or.inl h1)⟩) _
    have hcast : twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
        i.castSucc.val (Nat.le_of_lt_succ i.castSucc.isLt) u =
      twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
        i.val (Nat.le_of_lt i.isLt) u := rfl
    rw [hcast, hcongr]; exact h
  high_card i u :=
    twoPassHigh2_unifProb_le B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ i.val i.isLt u
  nonHigh_unbiased i u a b hcan hnh hu := by
    have hnbad : |innerX (fun x => signReal (M a x))
        (condDistX (twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
          i.val (Nat.le_of_lt i.isLt) u))| <
        2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ := by
      by_contra hge
      push Not at hge
      exact hcan.2.2.2.1 ⟨hge, hnh⟩
    exact (innerX_sign_to_massOf_bounds (sum_condDistX hu) b hnbad).1
  nonHigh_counters i u a b _ hnh :=
    twoPassStep2_counters_nonHigh B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
      i.val i.isLt u a b hnh
  high_counters i u a b hcan hh hu := by
    classical
    have hch_ok : u.ch.val + 1 ≤ chCap := by
      have h := hcan.2.2.2.2.1
      simpa [hh] using h
    have hcb_ok : u.cb.val + biasDelta (massOf (fun x => M a x = b) (condDistX
        (twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
          i.val (Nat.le_of_lt i.isLt) u))) ≤ cbCap := by
      have h := hcan.2.2.2.2.2.1
      simpa [hh] using h
    have hp : 0 < massOf (fun x => M a x = b) (condDistX
        (twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
          i.val (Nat.le_of_lt i.isLt) u)) := hcan.2.2.2.2.2.2
    rcases twoPassStep2_counters_high B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
        i.val i.isLt u a b hh hch_ok hcb_ok with ⟨hch_eq, hcb_eq⟩
    refine ⟨hch_eq, ?_, ?_, ?_⟩
    · rw [hcb_eq]; omega
    · have h1 : (u.cb.val + biasDelta (massOf (fun x => M a x = b) (condDistX
          (twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
            i.val (Nat.le_of_lt i.isLt) u))) : ℝ) ≤ (cbCap : ℝ) := by exact_mod_cast hcb_ok
      have h2 : (0 : ℝ) ≤ (u.cb.val : ℝ) := Nat.cast_nonneg _
      rw [hcb_eq]; push_cast; linarith
    · have hp1 : massOf (fun x => M a x = b) (condDistX
          (twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
            i.val (Nat.le_of_lt i.isLt) u)) ≤ 1 :=
        (massOf_le_sum _ (condDistX_nonneg _)).trans (le_of_eq (sum_condDistX hu))
      have hdiff : ((twoPassStep2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
          i.val i.isLt u a b).cb.val : ℝ) - (u.cb.val : ℝ) =
        (biasDelta (massOf (fun x => M a x = b) (condDistX
          (twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
            i.val (Nat.le_of_lt i.isLt) u))) : ℝ) := by
        rw [hcb_eq]; push_cast; ring
      rw [hdiff]
      have hlt := two_rpow_neg_biasDelta_sub_one_lt hp hp1
      rw [show -(biasDelta (massOf (fun x => M a x = b) (condDistX
          (twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
            i.val (Nat.le_of_lt i.isLt) u))) : ℝ) - 1 =
          -((biasDelta (massOf (fun x => M a x = b) (condDistX
            (twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
              i.val (Nat.le_of_lt i.isLt) u))) : ℝ) + 1) by ring]
      exact le_of_lt hlt
  ch_le _ u _ := (Nat.cast_le.mpr (Nat.le_of_lt_succ u.ch.isLt)).trans hchCap
  cb_le _ u _ := (Nat.cast_le.mpr (Nat.le_of_lt_succ u.cb.isLt)).trans hcbCap

theorem twoPassTruncatedPass_j {T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    {k_ext r_ext ell_s1 ell_s2 ell_sigv ell_high ell_bias : ℝ}
    (hs1_le_s2 : ell_s1 ≤ ell_s2) (chCap cbCap : ℕ)
    (hchCap : (chCap : ℝ) ≤ ell_high) (hcbCap : (cbCap : ℝ) ≤ ell_bias) (v₁ : V) :
    (twoPassTruncatedPass B M (k_ext := k_ext) (r_ext := r_ext) (ell_sigv := ell_sigv)
      hs1_le_s2 chCap cbCap hchCap hcbCap v₁).j = 2 := by
  rfl

theorem twoPassTruncatedPass_reach {T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    {k_ext r_ext ell_s1 ell_s2 ell_sigv ell_high ell_bias : ℝ}
    (hs1_le_s2 : ell_s1 ≤ ell_s2) (chCap cbCap : ℕ)
    (hchCap : (chCap : ℝ) ≤ ell_high) (hcbCap : (cbCap : ℝ) ≤ ell_bias) (v₁ : V)
    (i : Fin (T + 1)) (u : TwoPassVert V chCap cbCap) :
    (twoPassTruncatedPass B M (k_ext := k_ext) (r_ext := r_ext) (ell_sigv := ell_sigv)
      hs1_le_s2 chCap cbCap hchCap hcbCap v₁).reach i u =
      twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
        i.val (Nat.le_of_lt_succ i.isLt) u := by
  rfl

/-- Instantiate `CoupledPasses` pairing pass 1 (`reach₁`) and pass 2 (`reach₂`) for fixed `v₁`,
with pass-1 denominator error `η₁ = 2^(-r_ext) + 2^(2 ℓ_s^(1) - ℓ_sigv)`. -/
noncomputable def twoPassCoupledPasses {T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    {k_ext r_ext ell_s1 ell_s2 ell_sigv ell_high ell_bias η₁ : ℝ}
    (hη₁ : (2 : ℝ) ^ (-r_ext) + (2 : ℝ) ^ (2 * ell_s1 - ell_sigv) ≤ η₁)
    (chCap cbCap : ℕ)
    (hchCap : (chCap : ℝ) ≤ ell_high)
    (v₁ : V) :
    CoupledPasses T V (TwoPassVert V chCap cbCap) A X M r_ext η₁ ell_high ell_bias where
  start₁ := B.start
  start₂ := ⟨B.start, v₁, ⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩⟩
  step₁ i u' a b := B.step ⟨0, by omega⟩ i u' a b
  step₂ i u a b :=
    twoPassStep2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ i.val i.isLt u a b
  proj _ u := u.v1Cur
  cb₁ _ _ := 0
  ch₂ _ u := u.ch.val
  cb₂ _ u := u.cb.val
  reach₁ i u' := twoPassReach1 B M r_ext ell_s1 ell_sigv i.val (Nat.le_of_lt_succ i.isLt) u'
  reach₂ i u :=
    twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
      i.val (Nat.le_of_lt_succ i.isLt) u
  high₂ i u a :=
    twoPassHigh2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ i.val i.isLt u a
  potEdgeOK i u a b :=
    let R1 := twoPassReach1 B M r_ext ell_s1 ell_sigv i.val (Nat.le_of_lt i.isLt) u.v1Cur
    let R2 := twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
      i.val (Nat.le_of_lt i.isLt) u
    let Pu1 := condDistX R1
    let Pu2 := condDistX R2
    let isHigh :=
      twoPassHigh2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ i.val i.isLt u a
    let isBad2 :=
      2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
        |innerX (fun x => signReal (M a x)) Pu2|
    let chNext := by classical exact if isHigh then u.ch.val + 1 else u.ch.val
    l2Norm Pu1 < (2 : ℝ) ^ ell_s1 * (Fintype.card X : ℝ)⁻¹ ∧
    |innerX (fun x => signReal (M a x)) Pu1| < 2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ∧
    l2Norm Pu2 < (2 : ℝ) ^ ell_s2 * (Fintype.card X : ℝ)⁻¹ ∧
    ¬ (isBad2 ∧ ¬ isHigh) ∧
    chNext ≤ chCap
  edgeReach₁ i u' a b p :=
    let R1 := twoPassReach1 B M r_ext ell_s1 ell_sigv i.val (Nat.le_of_lt i.isLt) u'
    let Pu1 := condDistX R1
    R1 p ∧
    l2Norm Pu1 < (2 : ℝ) ^ ell_s1 * (Fintype.card X : ℝ)⁻¹ ∧
    Pu1 p.1 < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ∧
    |innerX (fun x => signReal (M a x)) Pu1| < 2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ∧
    p.2 i = a ∧ M a p.1 = b
  edgeReach₂ i u a b p :=
    let R1 := twoPassReach1 B M r_ext ell_s1 ell_sigv i.val (Nat.le_of_lt i.isLt) u.v1Cur
    let R2 := twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
      i.val (Nat.le_of_lt i.isLt) u
    let Pu1 := condDistX R1
    let Pu2 := condDistX R2
    let isHigh :=
      twoPassHigh2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ i.val i.isLt u a
    let isBad2 :=
      2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
        |innerX (fun x => signReal (M a x)) Pu2|
    let Δ := biasDelta (massOf (fun x => M a x = b) Pu2)
    let chNext := by classical exact if isHigh then u.ch.val + 1 else u.ch.val
    let cbNext := by classical exact if isHigh then u.cb.val + Δ else u.cb.val
    R2 p ∧
    l2Norm Pu1 < (2 : ℝ) ^ ell_s1 * (Fintype.card X : ℝ)⁻¹ ∧
    Pu1 p.1 < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ∧
    |innerX (fun x => signReal (M a x)) Pu1| < 2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ∧
    l2Norm Pu2 < (2 : ℝ) ^ ell_s2 * (Fintype.card X : ℝ)⁻¹ ∧
    Pu2 p.1 < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ∧
    ¬ (isBad2 ∧ ¬ isHigh) ∧
    chNext ≤ chCap ∧ cbNext ≤ cbCap ∧
    p.2 i = a ∧ M a p.1 = b
  proj_start := rfl
  proj_step i u a b := twoPassStep2_v1Cur B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
    i.val i.isLt u a b
  cb₁_zero := rfl
  ch₂_zero := rfl
  cb₂_zero := rfl
  reach₁_zero u' p := twoPassReach1_zero B M r_ext ell_s1 ell_sigv _ u' p
  reach₂_zero u p := twoPassReach2_zero B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ _ u p
  reach₁_disjoint i u₁ u₂ p h1 h2 :=
    twoPassReach1_disjoint B M r_ext ell_s1 ell_sigv i.val _ u₁ u₂ p h1 h2
  reach₂_disjoint i u₁ u₂ p h1 h2 :=
    twoPassReach2_disjoint B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ i.val _ u₁ u₂ p h1
      h2
  reach₂_prefix i u x a₁ a₂ h :=
    twoPassReach2_prefix B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ i.val _ u x a₁ a₂ h
  reach₂_implies_reach₁ i u p h :=
    twoPassReach2_implies_reach1 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ i.val _ u p h
  edgeReach₁_disjoint i e₁ e₂ hne p := by
    rintro ⟨⟨h1, _, _, _, ha1, hM1⟩, ⟨h2, _, _, _, ha2, hM2⟩⟩
    apply hne
    have hu : e₁.1 = e₂.1 :=
      twoPassReach1_disjoint B M r_ext ell_s1 ell_sigv i.val _ e₁.1 e₂.1 p h1 h2
    have ha : e₁.2.1 = e₂.2.1 := ha1.symm.trans ha2
    have hb : e₁.2.2 = e₂.2.2 := by rw [← hM1, ha, hM2]
    exact Prod.ext hu (Prod.ext ha hb)
  reach₁_succ i v' p := by
    refine (twoPassReach1_succ B M r_ext ell_s1 ell_sigv i.val i.isLt v' p).trans ?_
    constructor
    · rintro ⟨u', hru', hl2, hv, hbad, hst⟩
      exact ⟨u', p.2 i, M (p.2 i) p.1, ⟨hru', hl2, hv, hbad, rfl, rfl⟩, hst⟩
    · rintro ⟨u', a, b, ⟨hru', hl2, hv, hbad, ha, hM⟩, hst⟩
      subst ha; subst hM
      exact ⟨u', hru', hl2, hv, hbad, hst⟩
  edgeReach₂_disjoint i e₁ e₂ hne p := by
    rintro ⟨⟨h1, _, _, _, _, _, _, _, _, ha1, hM1⟩, ⟨h2, _, _, _, _, _, _, _, _, ha2, hM2⟩⟩
    apply hne
    have hu : e₁.1 = e₂.1 :=
      twoPassReach2_disjoint B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ i.val _ e₁.1
        e₂.1 p h1 h2
    have ha : e₁.2.1 = e₂.2.1 := ha1.symm.trans ha2
    have hb : e₁.2.2 = e₂.2.2 := by rw [← hM1, ha, hM2]
    exact Prod.ext hu (Prod.ext ha hb)
  reach₂_succ i v p := by
    refine (twoPassReach2_succ B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
      i.val i.isLt v p).trans ?_
    constructor
    · rintro ⟨u, hru, h1l2, h1v, h1b, h2l2, h2v, h2b, hch, hcb, hst⟩
      exact ⟨u, p.2 i, M (p.2 i) p.1,
        ⟨hru, h1l2, h1v, h1b, h2l2, h2v, h2b, hch, hcb, rfl, rfl⟩, hst⟩
    · rintro ⟨u, a, b, ⟨hru, h1l2, h1v, h1b, h2l2, h2v, h2b, hch, hcb, ha, hM⟩, hst⟩
      subst ha; subst hM
      exact ⟨u, hru, h1l2, h1v, h1b, h2l2, h2v, h2b, hch, hcb, hst⟩
  edgeReach₂_spec i u a b p he := by
    rcases he with ⟨hru, h1l2, h1v, h1b, h2l2, _, h2b, hch, _, ha, hM⟩
    exact ⟨hru, ha, hM, ⟨h1l2, h1b, h2l2, h2b, hch⟩,
      twoPassReach2_implies_reach1 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ i.val _ u
        p hru, h1l2, h1v, h1b, ha, hM⟩
  edgeReach₁_lower i u' a' b' hepos := by
    classical
    rcases (unifProb_pos_iff _).mp hepos with ⟨p₀, hru₀, hl2, _, hbad, _, _⟩
    set R1 := twoPassReach1 B M r_ext ell_s1 ell_sigv i.val (Nat.le_of_lt i.isLt) u'
    have hu' : 0 < unifProb R1 := (unifProb_pos_iff _).mpr ⟨p₀, hru₀⟩
    set P1 := condDistX R1
    have hprob_eq : unifProb (fun p : X × (Fin T → A) =>
          R1 p ∧ l2Norm P1 < (2 : ℝ) ^ ell_s1 * (Fintype.card X : ℝ)⁻¹ ∧
            P1 p.1 < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ∧
            |innerX (fun x => signReal (M a' x)) P1| <
              2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ∧
            p.2 i = a' ∧ M a' p.1 = b') =
        (Fintype.card A : ℝ)⁻¹ * unifProb R1 *
          massOf (fun x => P1 x < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ∧ M a' x = b')
            P1 := by
      have hc : unifProb (fun p : X × (Fin T → A) =>
            R1 p ∧ l2Norm P1 < (2 : ℝ) ^ ell_s1 * (Fintype.card X : ℝ)⁻¹ ∧
              P1 p.1 < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ∧
              |innerX (fun x => signReal (M a' x)) P1| <
                2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ∧
              p.2 i = a' ∧ M a' p.1 = b') =
          unifProb (fun p : X × (Fin T → A) =>
            R1 p ∧ (P1 p.1 < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ∧ M a' p.1 = b') ∧
              p.2 i = a') :=
        unifProb_congr fun _ => by simp only [hl2, hbad, true_and]; tauto
      rw [hc, unifProb_prefix_and_coord i R1
        (twoPassReach1_prefix B M r_ext ell_s1 ell_sigv i.val (Nat.le_of_lt i.isLt) u')
        (fun x => P1 x < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ∧ M a' x = b') a',
        unifProb_and_of_X_pred_massOf R1
          (fun x => P1 x < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ∧ M a' x = b'), mul_assoc]
    have hsplit : massOf (fun x => M a' x = b') P1 -
        massOf (fun x => (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤ P1 x) P1 ≤
        massOf (fun x => P1 x < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ∧ M a' x = b') P1 := by
      rw [massOf_eq_sum, massOf_eq_sum, massOf_eq_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have hnn := condDistX_nonneg R1 x
      by_cases h1 : M a' x = b' <;> by_cases h2 : (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤ P1 x
      · have hnot : ¬ (P1 x < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹) := not_lt.mpr h2
        simp [h1, h2, hnot]
      · have hlt : P1 x < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ := not_le.mp h2
        simp [h1, h2, hlt]
      · simp [h1, h2]; linarith
      · simp [h1, h2]
    have hM_lo := (innerX_sign_to_massOf_bounds (sum_condDistX hu') b' hbad).1
    have hsig_tail : massOf (fun x => (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤ P1 x) P1 ≤
        (2 : ℝ) ^ (2 * ell_s1 - ell_sigv) := by
      have h1 := claim_v1_sig_value_stop (X := X) (j := 1) (ell_s := ell_s1) (ell_sigv := ell_sigv)
        le_rfl (condDistX_nonneg _) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (le_of_lt hl2)
        (fun t => Fin.elim0 t)
      have h1' : massOf (fun x : X =>
          (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤ P1 x ∨
          ∃ t : Fin (1 - 1),
            (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ≤ (Fin.elim0 t : X → ℝ) x) P1 ≤
          (2 : ℝ) ^ (2 * ell_s1 - ell_sigv) := by simpa only [Nat.cast_one, one_mul] using h1
      exact (massOf_mono (fun _ h => Or.inl h) (condDistX_nonneg _)).trans h1'
    have hmass_ge : (1 / 2 : ℝ) - η₁ ≤
        massOf (fun x => P1 x < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ∧ M a' x = b') P1 := by
      linarith
    simp only [Nat.cast_zero, Real.rpow_zero, mul_one]
    have hcast : twoPassReach1 B M r_ext ell_s1 ell_sigv i.castSucc.val
        (Nat.le_of_lt_succ i.castSucc.isLt) u' = R1 := rfl
    rw [hcast, hprob_eq]
    have hfac : (0 : ℝ) ≤ (Fintype.card A : ℝ)⁻¹ * unifProb R1 :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (unifProb_nonneg _)
    calc (Fintype.card A : ℝ)⁻¹ * ((1 / 2 : ℝ) - η₁) * unifProb R1
        = ((Fintype.card A : ℝ)⁻¹ * unifProb R1) * ((1 / 2 : ℝ) - η₁) := by ring
      _ ≤ ((Fintype.card A : ℝ)⁻¹ * unifProb R1) *
            massOf (fun x => P1 x < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ∧ M a' x = b')
              P1 := mul_le_mul_of_nonneg_left hmass_ge hfac
  nonHigh₂_upper i u a b hok hnh hu := by
    have hnbad : |innerX (fun x => signReal (M a x))
        (condDistX (twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
          i.val (Nat.le_of_lt i.isLt) u))| <
        2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ := by
      by_contra hge
      push Not at hge
      exact hok.2.2.2.1 ⟨hge, hnh⟩
    exact (innerX_sign_to_massOf_bounds (sum_condDistX hu) b hnbad).2
  nonHigh₂_counters i u a b _ hnh _ :=
    twoPassStep2_counters_nonHigh B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
      i.val i.isLt u a b hnh
  high₂_counters i u a b _ hh hepos := by
    classical
    rcases (unifProb_pos_iff _).mp hepos with ⟨_, _, _, _, _, _, _, _, hch_ok, hcb_ok, _, _⟩
    have hch_ok' : u.ch.val + 1 ≤ chCap := by simpa [hh] using hch_ok
    have hcb_ok' : u.cb.val + biasDelta (massOf (fun x => M a x = b) (condDistX
        (twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
          i.val (Nat.le_of_lt i.isLt) u))) ≤ cbCap := by simpa [hh] using hcb_ok
    exact twoPassStep2_counters_high B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
      i.val i.isLt u a b hh hch_ok' hcb_ok'
  ch₂_le _ u _ := (Nat.cast_le.mpr (Nat.le_of_lt_succ u.ch.isLt)).trans hchCap

theorem twoPassCoupledPasses_cb1 {T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    {k_ext r_ext ell_s1 ell_s2 ell_sigv ell_high ell_bias η₁ : ℝ}
    (hη₁ : (2 : ℝ) ^ (-r_ext) + (2 : ℝ) ^ (2 * ell_s1 - ell_sigv) ≤ η₁)
    (chCap cbCap : ℕ) (hchCap : (chCap : ℝ) ≤ ell_high) (v₁ : V)
    (i : Fin (T + 1)) (v' : V) :
    (twoPassCoupledPasses B M (k_ext := k_ext) (ell_s2 := ell_s2) (ell_bias := ell_bias)
      hη₁ chCap cbCap hchCap v₁).cb₁ i v' = 0 := by
  rfl

theorem twoPassCoupledPasses_cb2 {T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    {k_ext r_ext ell_s1 ell_s2 ell_sigv ell_high ell_bias η₁ : ℝ}
    (hη₁ : (2 : ℝ) ^ (-r_ext) + (2 : ℝ) ^ (2 * ell_s1 - ell_sigv) ≤ η₁)
    (chCap cbCap : ℕ) (hchCap : (chCap : ℝ) ≤ ell_high) (v₁ : V)
    (i : Fin (T + 1)) (u : TwoPassVert V chCap cbCap) :
    (twoPassCoupledPasses B M (k_ext := k_ext) (ell_s2 := ell_s2) (ell_bias := ell_bias)
      hη₁ chCap cbCap hchCap v₁).cb₂ i u = u.cb.val := by
  rfl

theorem twoPassCoupledPasses_proj {T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    {k_ext r_ext ell_s1 ell_s2 ell_sigv ell_high ell_bias η₁ : ℝ}
    (hη₁ : (2 : ℝ) ^ (-r_ext) + (2 : ℝ) ^ (2 * ell_s1 - ell_sigv) ≤ η₁)
    (chCap cbCap : ℕ) (hchCap : (chCap : ℝ) ≤ ell_high) (v₁ : V)
    (i : Fin (T + 1)) (u : TwoPassVert V chCap cbCap) :
    (twoPassCoupledPasses B M (k_ext := k_ext) (ell_s2 := ell_s2) (ell_bias := ell_bias)
      hη₁ chCap cbCap hchCap v₁).proj i u = u.v1Cur := by
  rfl

theorem twoPassCoupledPasses_step1 {T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    {k_ext r_ext ell_s1 ell_s2 ell_sigv ell_high ell_bias η₁ : ℝ}
    (hη₁ : (2 : ℝ) ^ (-r_ext) + (2 : ℝ) ^ (2 * ell_s1 - ell_sigv) ≤ η₁)
    (chCap cbCap : ℕ) (hchCap : (chCap : ℝ) ≤ ell_high) (v₁ : V)
    (i : Fin T) (u' : V) (a : A) (b : ℤˣ) :
    (twoPassCoupledPasses B M (k_ext := k_ext) (ell_s2 := ell_s2) (ell_bias := ell_bias)
      hη₁ chCap cbCap hchCap v₁).step₁ i u' a b = B.step ⟨0, by omega⟩ i u' a b := by
  rfl

theorem twoPassCoupledPasses_reach1 {T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    {k_ext r_ext ell_s1 ell_s2 ell_sigv ell_high ell_bias η₁ : ℝ}
    (hη₁ : (2 : ℝ) ^ (-r_ext) + (2 : ℝ) ^ (2 * ell_s1 - ell_sigv) ≤ η₁)
    (chCap cbCap : ℕ) (hchCap : (chCap : ℝ) ≤ ell_high) (v₁ : V)
    (i : Fin (T + 1)) (u' : V) :
    (twoPassCoupledPasses B M (k_ext := k_ext) (ell_s2 := ell_s2) (ell_bias := ell_bias)
      hη₁ chCap cbCap hchCap v₁).reach₁ i u' =
      twoPassReach1 B M r_ext ell_s1 ell_sigv i.val (Nat.le_of_lt_succ i.isLt) u' := by
  rfl

theorem twoPassCoupledPasses_reach2 {T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    {k_ext r_ext ell_s1 ell_s2 ell_sigv ell_high ell_bias η₁ : ℝ}
    (hη₁ : (2 : ℝ) ^ (-r_ext) + (2 : ℝ) ^ (2 * ell_s1 - ell_sigv) ≤ η₁)
    (chCap cbCap : ℕ) (hchCap : (chCap : ℝ) ≤ ell_high) (v₁ : V)
    (i : Fin (T + 1)) (u : TwoPassVert V chCap cbCap) :
    (twoPassCoupledPasses B M (k_ext := k_ext) (ell_s2 := ell_s2) (ell_bias := ell_bias)
      hη₁ chCap cbCap hchCap v₁).reach₂ i u =
      twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
        i.val (Nat.le_of_lt_succ i.isLt) u := by
  rfl

theorem twoPassCoupledPasses_high2 {T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    {k_ext r_ext ell_s1 ell_s2 ell_sigv ell_high ell_bias η₁ : ℝ}
    (hη₁ : (2 : ℝ) ^ (-r_ext) + (2 : ℝ) ^ (2 * ell_s1 - ell_sigv) ≤ η₁)
    (chCap cbCap : ℕ) (hchCap : (chCap : ℝ) ≤ ell_high) (v₁ : V)
    (i : Fin T) (u : TwoPassVert V chCap cbCap) (a : A) :
    (twoPassCoupledPasses B M (k_ext := k_ext) (ell_s2 := ell_s2) (ell_bias := ell_bias)
      hη₁ chCap cbCap hchCap v₁).high₂ i u a ↔
      twoPassHigh2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ i.val i.isLt u a := by
  rfl

theorem twoPassCoupledPasses_labelProb {T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    {k_ext r_ext ell_s1 ell_s2 ell_sigv ell_high ell_bias η₁ : ℝ}
    (hη₁ : (2 : ℝ) ^ (-r_ext) + (2 : ℝ) ^ (2 * ell_s1 - ell_sigv) ≤ η₁)
    (chCap cbCap : ℕ) (hchCap : (chCap : ℝ) ≤ ell_high) (v₁ : V)
    (i : Fin T) (u : TwoPassVert V chCap cbCap) (a : A) (b : ℤˣ) :
    (twoPassCoupledPasses B M (k_ext := k_ext) (ell_s2 := ell_s2) (ell_bias := ell_bias)
      hη₁ chCap cbCap hchCap v₁).labelProb i u a b =
      massOf (fun x => M a x = b) (condDistX (twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv
        chCap cbCap v₁ i.val (Nat.le_of_lt i.isLt) u)) := by
  rw [CoupledPasses.labelProb_eq]; rfl

theorem twoPassCoupledPasses_edgeReach1_iff {T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    {k_ext r_ext ell_s1 ell_s2 ell_sigv ell_high ell_bias η₁ : ℝ}
    (hη₁ : (2 : ℝ) ^ (-r_ext) + (2 : ℝ) ^ (2 * ell_s1 - ell_sigv) ≤ η₁)
    (chCap cbCap : ℕ) (hchCap : (chCap : ℝ) ≤ ell_high) (v₁ : V)
    (i : Fin T) (u' : V) (a : A) (b : ℤˣ) (p : X × (Fin T → A)) :
    (twoPassCoupledPasses B M (k_ext := k_ext) (ell_s2 := ell_s2) (ell_bias := ell_bias)
      hη₁ chCap cbCap hchCap v₁).edgeReach₁ i u' a b p ↔
      let R1 := twoPassReach1 B M r_ext ell_s1 ell_sigv i.val (Nat.le_of_lt i.isLt) u'
      let Pu1 := condDistX R1
      R1 p ∧
      l2Norm Pu1 < (2 : ℝ) ^ ell_s1 * (Fintype.card X : ℝ)⁻¹ ∧
      Pu1 p.1 < (2 : ℝ) ^ ell_sigv * (Fintype.card X : ℝ)⁻¹ ∧
      |innerX (fun x => signReal (M a x)) Pu1| < 2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ∧
      p.2 i = a ∧ M a p.1 = b := by
  rfl

theorem twoPassCoupledPasses_potEdgeOK_iff {T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    {k_ext r_ext ell_s1 ell_s2 ell_sigv ell_high ell_bias η₁ : ℝ}
    (hη₁ : (2 : ℝ) ^ (-r_ext) + (2 : ℝ) ^ (2 * ell_s1 - ell_sigv) ≤ η₁)
    (chCap cbCap : ℕ) (hchCap : (chCap : ℝ) ≤ ell_high) (v₁ : V)
    (i : Fin T) (u : TwoPassVert V chCap cbCap) (a : A) (b : ℤˣ) :
    (twoPassCoupledPasses B M (k_ext := k_ext) (ell_s2 := ell_s2) (ell_bias := ell_bias)
      hη₁ chCap cbCap hchCap v₁).potEdgeOK i u a b ↔
      let R1 := twoPassReach1 B M r_ext ell_s1 ell_sigv i.val (Nat.le_of_lt i.isLt) u.v1Cur
      let R2 := twoPassReach2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁
        i.val (Nat.le_of_lt i.isLt) u
      let Pu1 := condDistX R1
      let Pu2 := condDistX R2
      let isHigh :=
        twoPassHigh2 B M k_ext r_ext ell_s1 ell_s2 ell_sigv chCap cbCap v₁ i.val i.isLt u a
      let isBad2 :=
        2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
          |innerX (fun x => signReal (M a x)) Pu2|
      let chNext := by classical exact if isHigh then u.ch.val + 1 else u.ch.val
      l2Norm Pu1 < (2 : ℝ) ^ ell_s1 * (Fintype.card X : ℝ)⁻¹ ∧
      |innerX (fun x => signReal (M a x)) Pu1| < 2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ∧
      l2Norm Pu2 < (2 : ℝ) ^ ell_s2 * (Fintype.card X : ℝ)⁻¹ ∧
      ¬ (isBad2 ∧ ¬ isHigh) ∧
      chNext ≤ chCap := by
  rfl

/-! ### Stopping-Rule Bounds 1–3 (`two-pass-analysis.tex`) -/

/-- Auxiliary polynomial-vs-exponential bound: for `15 ≤ ell`,
`(⌊ell⌋₊ + 1) * (⌊15 * ell⌋₊ + 1) ≤ 2^(2 * ell)`. -/
theorem twoPass_counter_card_le {ell : ℝ} (hell : 15 ≤ ell) :
    (((Nat.floor ell + 1 : ℕ) : ℝ) * ((Nat.floor (15 * ell) + 1 : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (2 * ell) := by
  have h1 : ((Nat.floor ell + 1 : ℕ) : ℝ) ≤ 2 * ell := by
    have := Nat.floor_le (by linarith : (0 : ℝ) ≤ ell)
    push_cast; linarith
  have h2 : ((Nat.floor (15 * ell) + 1 : ℕ) : ℝ) ≤ 16 * ell := by
    have := Nat.floor_le (by linarith : (0 : ℝ) ≤ 15 * ell)
    push_cast; linarith
  have hexp1 : ell / 4 ≤ Real.exp (ell / 4) := by
    linarith [Real.add_one_le_exp (ell / 4)]
  have hsq : ell ^ 2 ≤ 16 * Real.exp (ell / 2) := by
    have h16 : (ell / 4) ^ 2 ≤ (Real.exp (ell / 4)) ^ 2 :=
      sq_le_sq' (by linarith [Real.exp_pos (ell / 4)]) hexp1
    rw [← Real.exp_nat_mul] at h16
    have heq : (2 : ℕ) * (ell / 4) = ell / 2 := by push_cast; ring
    rw [heq] at h16
    linarith
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h512 : (512 : ℝ) = (2 : ℝ) ^ (9 : ℝ) := by norm_num
  have h2ell : Real.exp (ell * Real.log 2) = (2 : ℝ) ^ ell := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  calc ((Nat.floor ell + 1 : ℕ) : ℝ) * ((Nat.floor (15 * ell) + 1 : ℕ) : ℝ)
      ≤ (2 * ell) * (16 * ell) := mul_le_mul h1 h2 (by positivity) (by linarith)
    _ = 32 * ell ^ 2 := by ring
    _ ≤ 32 * (16 * Real.exp (ell / 2)) := by linarith
    _ = (2 : ℝ) ^ (9 : ℝ) * Real.exp (ell / 2) := by rw [← h512]; ring
    _ ≤ (2 : ℝ) ^ (9 : ℝ) * Real.exp (ell * Real.log 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
          (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (9 : ℝ) * (2 : ℝ) ^ ell := by rw [h2ell]
    _ = (2 : ℝ) ^ (9 + ell) := (Real.rpow_add (by norm_num) 9 ell).symm
    _ ≤ (2 : ℝ) ^ (2 * ell) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- Bound 1 (`two-pass-analysis.tex:16-18`): Pass-1 stopping probability is at most
`(3 / 64) · 2^(-(2/3) ℓ)`. -/
theorem twoPass_stopPass1_le {T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    {k_ext ell_ext r_ext ell r_len : ℝ}
    (hM : IsL2Extractor M k_ext ell_ext r_ext)
    (hr_ge1 : 1 ≤ r_len) (hr_rext : 2 * r_len ≤ r_ext) (hr_ell : 3 * r_len + 12 ≤ ell)
    (hell_ext : 100 * ell + 4 ≤ ell_ext) (hk_ext : 8 * ell ≤ k_ext)
    (hcardV : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((1 / 32 : ℝ) * k_ext * ell))
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ r_len) :
    let R1 := twoPassReach1 B M r_ext ell (50 * ell)
    unifProb (fun p =>
      (∃ i : Fin (T + 1), ∃ v' : V, R1 i.val (Nat.le_of_lt_succ i.isLt) v' p ∧
        (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ≤
          l2Norm (condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v'))) ∨
      (∃ i : Fin (T + 1), ∃ v' : V, R1 i.val (Nat.le_of_lt_succ i.isLt) v' p ∧
        l2Norm (condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v')) <
          (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ∧
        (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ ≤
          condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v') p.1) ∨
      (∃ i : Fin T, ∃ v' : V, R1 i.val (Nat.le_of_lt i.isLt) v' p ∧
        l2Norm (condDistX (R1 i.val (Nat.le_of_lt i.isLt) v')) <
          (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ∧
        2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
          |innerX (fun x => signReal (M (p.2 i) x))
            (condDistX (R1 i.val (Nat.le_of_lt i.isLt) v'))|)) ≤
      (3 / 64 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell) := by
  classical
  dsimp only
  set R1 := twoPassReach1 B M r_ext ell (50 * ell)
  set TP1 := onePassTruncatedPass (pass1BP B) M k_ext r_ext ell (50 * ell)
  have hell_ge15 : 15 ≤ ell := by linarith
  have hT1_le : (T : ℝ) + 1 ≤ (2 : ℝ) ^ (r_len + 1) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
    have : (1 : ℝ) ≤ (2 : ℝ) ^ r_len := Real.one_le_rpow (by norm_num) (by linarith)
    linarith
  -- Sub-bound 1a: Pass-1 significant state.
  have hb1 : unifProb (fun p => ∃ i : Fin (T + 1), ∃ v' : V,
      R1 i.val (Nat.le_of_lt_succ i.isLt) v' p ∧
        (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ≤
          l2Norm (condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v'))) ≤
      (1 / 64 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell) := by
    have hunion : unifProb (fun p => ∃ i : Fin (T + 1), ∃ v' : V,
          R1 i.val (Nat.le_of_lt_succ i.isLt) v' p ∧
            (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ≤
              l2Norm (condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v'))) ≤
        ∑ i : Fin (T + 1), ∑ v' : V, unifProb (fun p =>
          R1 i.val (Nat.le_of_lt_succ i.isLt) v' p ∧
            (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ≤
              l2Norm (condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v'))) := by
      calc _ = unifProb (fun p => ∃ iv ∈ (Finset.univ : Finset (Fin (T + 1) × V)),
            R1 iv.1.val (Nat.le_of_lt_succ iv.1.isLt) iv.2 p ∧
              (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ≤
                l2Norm (condDistX (R1 iv.1.val (Nat.le_of_lt_succ iv.1.isLt) iv.2))) :=
            unifProb_congr fun _ => by simp
        _ ≤ _ := unifProb_exists_le Finset.univ _
        _ = _ := Fintype.sum_prod_type _
    have hsigv1 : (TP1.j : ℝ) * (2 : ℝ) ^ (2 * ell + 0 + 2 * r_len + 5) ≤
        (2 : ℝ) ^ (50 * ell) := by
      rw [show TP1.j = 1 from onePassTruncatedPass_j (pass1BP B) M k_ext r_ext ell (50 * ell),
        Nat.cast_one, one_mul]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hper : ∀ i : Fin (T + 1), ∀ v' : V,
        unifProb (fun p => R1 i.val (Nat.le_of_lt_succ i.isLt) v' p ∧
          (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ≤
            l2Norm (condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v'))) ≤
        (2 : ℝ) ^ (-(1 / 2 : ℝ) * k_ext * (ell - 0 - 0 - 5)) := by
      intro i v'
      have hreach_eq : TP1.reach i v' = R1 i.val (Nat.le_of_lt_succ i.isLt) v' := by
        rw [onePassTruncatedPass_reach, ← twoPassReach1_eq]
      by_cases hs : (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ≤
          l2Norm (condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v'))
      · have hle : unifProb (fun p => R1 i.val (Nat.le_of_lt_succ i.isLt) v' p ∧
            (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ≤
              l2Norm (condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v'))) ≤
            unifProb (TP1.reach i v') := by
          rw [hreach_eq]; exact unifProb_mono fun _ h => h.1
        have hs' : (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ≤ l2Norm (condDistX (TP1.reach i v')) :=
          by rwa [hreach_eq]
        exact hle.trans (TP1.lemma_sig_state_multi_pass hM hr_ge1 hT (by linarith) le_rfl
          (by linarith) hsigv1 (by linarith) (by linarith) i v' hs')
      · have h0 : unifProb (fun p => R1 i.val (Nat.le_of_lt_succ i.isLt) v' p ∧
            (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ≤
              l2Norm (condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v'))) = 0 := by
          rw [unifProb_eq_zero_iff]; intro _ h; exact hs h.2
        rw [h0]; positivity
    calc _ ≤ ∑ _i : Fin (T + 1), ∑ _v' : V,
            (2 : ℝ) ^ (-(1 / 2 : ℝ) * k_ext * (ell - 0 - 0 - 5)) :=
          hunion.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun v' _ => hper i v')
      _ = ((T : ℝ) + 1) * ((Fintype.card V : ℝ) *
            (2 : ℝ) ^ (-(1 / 2 : ℝ) * k_ext * (ell - 0 - 0 - 5))) := by
          simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      _ ≤ (2 : ℝ) ^ (r_len + 1) * ((2 : ℝ) ^ ((1 / 32 : ℝ) * k_ext * ell) *
            (2 : ℝ) ^ (-(1 / 2 : ℝ) * k_ext * (ell - 0 - 0 - 5))) :=
          mul_le_mul hT1_le (mul_le_mul_of_nonneg_right hcardV (Real.rpow_nonneg (by norm_num) _))
            (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (r_len + 1 + (1 / 32 : ℝ) * k_ext * ell -
            (1 / 2 : ℝ) * k_ext * (ell - 5)) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell - 6) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have h1 : (2 / 3 : ℝ) * ell ≤ ell - 5 := by linarith
          have h2 : (1 / 2 : ℝ) * k_ext * ((2 / 3 : ℝ) * ell) ≤
              (1 / 2 : ℝ) * k_ext * (ell - 5) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
          have h3 : 120 * ell ≤ k_ext * ell := by nlinarith
          nlinarith
      _ = (1 / 64 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell) := by
          rw [Real.rpow_sub (by norm_num)]; norm_num; ring
  -- Sub-bound 1b: Pass-1 significant value.
  have hb2 : unifProb (fun p => ∃ i : Fin (T + 1), ∃ v' : V,
      R1 i.val (Nat.le_of_lt_succ i.isLt) v' p ∧
        l2Norm (condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v')) <
          (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ∧
        (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ ≤
          condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v') p.1) ≤
      (1 / 64 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell) := by
    have hunion : unifProb (fun p => ∃ i : Fin (T + 1), ∃ v' : V,
          R1 i.val (Nat.le_of_lt_succ i.isLt) v' p ∧
            l2Norm (condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v')) <
              (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ∧
            (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ ≤
              condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v') p.1) ≤
        ∑ i : Fin (T + 1), ∑ v' : V, unifProb (fun p =>
          R1 i.val (Nat.le_of_lt_succ i.isLt) v' p ∧
            l2Norm (condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v')) <
              (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ∧
            (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ ≤
              condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v') p.1) := by
      calc _ = unifProb (fun p => ∃ iv ∈ (Finset.univ : Finset (Fin (T + 1) × V)),
            R1 iv.1.val (Nat.le_of_lt_succ iv.1.isLt) iv.2 p ∧
              l2Norm (condDistX (R1 iv.1.val (Nat.le_of_lt_succ iv.1.isLt) iv.2)) <
                (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ∧
              (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ ≤
                condDistX (R1 iv.1.val (Nat.le_of_lt_succ iv.1.isLt) iv.2) p.1) :=
            unifProb_congr fun _ => by simp
        _ ≤ _ := unifProb_exists_le Finset.univ _
        _ = _ := Fintype.sum_prod_type _
    have hlayer : ∀ i : Fin (T + 1),
        ∑ v' : V, unifProb (fun p =>
          R1 i.val (Nat.le_of_lt_succ i.isLt) v' p ∧
            l2Norm (condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v')) <
              (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ∧
            (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ ≤
              condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v') p.1) ≤
        (2 : ℝ) ^ (-48 * ell) := by
      intro i
      have hper : ∀ v' : V, unifProb (fun p =>
          R1 i.val (Nat.le_of_lt_succ i.isLt) v' p ∧
            l2Norm (condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v')) <
              (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ∧
            (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ ≤
              condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v') p.1) ≤
          unifProb (R1 i.val (Nat.le_of_lt_succ i.isLt) v') * (2 : ℝ) ^ (-48 * ell) := by
        intro v'
        by_cases hl2 : l2Norm (condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v')) <
            (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹
        · have heq : unifProb (fun p => R1 i.val (Nat.le_of_lt_succ i.isLt) v' p ∧
              l2Norm (condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v')) <
                (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ∧
              (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ ≤
                condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v') p.1) =
            unifProb (fun p => R1 i.val (Nat.le_of_lt_succ i.isLt) v' p ∧
              (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ ≤
                condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v') p.1) :=
            unifProb_congr fun _ => by simp [hl2]
          rw [heq, unifProb_and_of_X_pred_massOf (R1 i.val (Nat.le_of_lt_succ i.isLt) v')
            (fun x => (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ ≤
              condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v') x)]
          refine mul_le_mul_of_nonneg_left ?_ (unifProb_nonneg _)
          have h1 := claim_v1_sig_value_stop (X := X) (j := 1) (ell_s := ell)
            (ell_sigv := 50 * ell) le_rfl (condDistX_nonneg _) (fun t => Fin.elim0 t)
            (fun t => Fin.elim0 t) (le_of_lt hl2) (fun t => Fin.elim0 t)
          have h1' : massOf (fun x : X =>
              (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ ≤
                condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v') x ∨
              ∃ t : Fin (1 - 1),
                (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ ≤ (Fin.elim0 t : X → ℝ) x)
              (condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v')) ≤
              (2 : ℝ) ^ (-48 * ell) := by
            have he : 2 * ell - 50 * ell = -48 * ell := by ring
            simpa only [Nat.cast_one, one_mul, he] using h1
          exact (massOf_mono (fun _ h => Or.inl h) (condDistX_nonneg _)).trans h1'
        · have h0 : unifProb (fun p => R1 i.val (Nat.le_of_lt_succ i.isLt) v' p ∧
              l2Norm (condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v')) <
                (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ∧
              (2 : ℝ) ^ (50 * ell) * (Fintype.card X : ℝ)⁻¹ ≤
                condDistX (R1 i.val (Nat.le_of_lt_succ i.isLt) v') p.1) = 0 := by
            rw [unifProb_eq_zero_iff]; intro _ h; exact hl2 h.2.1
          rw [h0]
          exact mul_nonneg (unifProb_nonneg _) (Real.rpow_nonneg (by norm_num) _)
      have hsum : ∑ v' : V, unifProb (R1 i.val (Nat.le_of_lt_succ i.isLt) v') ≤ 1 := by
        rw [← unifProb_sum_disjoint Finset.univ _
          (fun u₁ _ u₂ _ hne p ⟨h1, h2⟩ =>
            hne (twoPassReach1_disjoint B M r_ext ell (50 * ell) i.val _ u₁ u₂ p h1 h2))]
        exact unifProb_le_one _
      calc _ ≤ ∑ v' : V, unifProb (R1 i.val (Nat.le_of_lt_succ i.isLt) v') *
              (2 : ℝ) ^ (-48 * ell) := Finset.sum_le_sum fun v' _ => hper v'
        _ = (∑ v' : V, unifProb (R1 i.val (Nat.le_of_lt_succ i.isLt) v')) *
              (2 : ℝ) ^ (-48 * ell) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (2 : ℝ) ^ (-48 * ell) :=
            mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ (-48 * ell) := one_mul _
    calc _ ≤ ∑ _i : Fin (T + 1), (2 : ℝ) ^ (-48 * ell) :=
          hunion.trans (Finset.sum_le_sum fun i _ => hlayer i)
      _ = ((T : ℝ) + 1) * (2 : ℝ) ^ (-48 * ell) := by simp [Nat.cast_add, Nat.cast_one]
      _ ≤ (2 : ℝ) ^ (r_len + 1) * (2 : ℝ) ^ (-48 * ell) :=
          mul_le_mul_of_nonneg_right hT1_le (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (r_len + 1 - 48 * ell) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell - 6) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (1 / 64 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell) := by
          rw [Real.rpow_sub (by norm_num)]; norm_num; ring
  -- Sub-bound 1c: Pass-1 bad edge.
  have hb3 : unifProb (fun p => ∃ i : Fin T, ∃ v' : V,
      R1 i.val (Nat.le_of_lt i.isLt) v' p ∧
        l2Norm (condDistX (R1 i.val (Nat.le_of_lt i.isLt) v')) <
          (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ∧
        2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
          |innerX (fun x => signReal (M (p.2 i) x))
            (condDistX (R1 i.val (Nat.le_of_lt i.isLt) v'))|) ≤
      (1 / 64 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell) := by
    have hunion : unifProb (fun p => ∃ i : Fin T, ∃ v' : V,
          R1 i.val (Nat.le_of_lt i.isLt) v' p ∧
            l2Norm (condDistX (R1 i.val (Nat.le_of_lt i.isLt) v')) <
              (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ∧
            2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
              |innerX (fun x => signReal (M (p.2 i) x))
                (condDistX (R1 i.val (Nat.le_of_lt i.isLt) v'))|) ≤
        ∑ i : Fin T, ∑ v' : V, unifProb (fun p =>
          R1 i.val (Nat.le_of_lt i.isLt) v' p ∧
            l2Norm (condDistX (R1 i.val (Nat.le_of_lt i.isLt) v')) <
              (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ∧
            2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
              |innerX (fun x => signReal (M (p.2 i) x))
                (condDistX (R1 i.val (Nat.le_of_lt i.isLt) v'))|) := by
      calc _ = unifProb (fun p => ∃ iv ∈ (Finset.univ : Finset (Fin T × V)),
            R1 iv.1.val (Nat.le_of_lt iv.1.isLt) iv.2 p ∧
              l2Norm (condDistX (R1 iv.1.val (Nat.le_of_lt iv.1.isLt) iv.2)) <
                (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ∧
              2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
                |innerX (fun x => signReal (M (p.2 iv.1) x))
                  (condDistX (R1 iv.1.val (Nat.le_of_lt iv.1.isLt) iv.2))|) :=
            unifProb_congr fun _ => by simp
        _ ≤ _ := unifProb_exists_le Finset.univ _
        _ = _ := Fintype.sum_prod_type _
    have hlayer : ∀ i : Fin T,
        ∑ v' : V, unifProb (fun p =>
          R1 i.val (Nat.le_of_lt i.isLt) v' p ∧
            l2Norm (condDistX (R1 i.val (Nat.le_of_lt i.isLt) v')) <
              (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ∧
            2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
              |innerX (fun x => signReal (M (p.2 i) x))
                (condDistX (R1 i.val (Nat.le_of_lt i.isLt) v'))|) ≤
        (2 : ℝ) ^ (-k_ext) := by
      intro i
      have hper : ∀ v' : V, unifProb (fun p =>
          R1 i.val (Nat.le_of_lt i.isLt) v' p ∧
            l2Norm (condDistX (R1 i.val (Nat.le_of_lt i.isLt) v')) <
              (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ∧
            2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
              |innerX (fun x => signReal (M (p.2 i) x))
                (condDistX (R1 i.val (Nat.le_of_lt i.isLt) v'))|) ≤
          unifProb (R1 i.val (Nat.le_of_lt i.isLt) v') * (2 : ℝ) ^ (-k_ext) := by
        intro v'
        by_cases hv : 0 < unifProb (R1 i.val (Nat.le_of_lt i.isLt) v')
        · by_cases hl2 : l2Norm (condDistX (R1 i.val (Nat.le_of_lt i.isLt) v')) <
              (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹
          · set Pv := condDistX (R1 i.val (Nat.le_of_lt i.isLt) v')
            let badA : A → Prop := fun a =>
              2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
                |innerX (fun x => signReal (M a x)) Pv|
            have hbadA : unifProb badA ≤ (2 : ℝ) ^ (-k_ext) := by
              have hl1_eq : l1Norm Pv = (Fintype.card X : ℝ)⁻¹ := l1Norm_condDistX hv
              have hl1_pos : 0 < l1Norm Pv := by
                rw [hl1_eq]; exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
              have hl2_ext : l2Norm Pv ≤ (2 : ℝ) ^ ell_ext * l1Norm Pv := by
                rw [hl1_eq]
                exact (le_of_lt hl2).trans (mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
                  (inv_nonneg.mpr (Nat.cast_nonneg _)))
              refine (unifProb_mono fun a ha => ?_).trans
                (hM.apply Pv (condDistX_nonneg _) hl1_pos hl2_ext)
              rw [hl1_eq]
              dsimp only [badA] at ha
              have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ := by positivity
              linarith
            have hfac : unifProb (fun p => R1 i.val (Nat.le_of_lt i.isLt) v' p ∧
                l2Norm Pv < (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ∧ badA (p.2 i)) =
                unifProb (R1 i.val (Nat.le_of_lt i.isLt) v') * unifProb badA := by
              have hsum_a : unifProb (fun p => R1 i.val (Nat.le_of_lt i.isLt) v' p ∧
                  l2Norm Pv < (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ∧ badA (p.2 i)) =
                  ∑ a ∈ Finset.univ.filter badA,
                    unifProb (fun p : X × (Fin T → A) =>
                      R1 i.val (Nat.le_of_lt i.isLt) v' p ∧ p.2 i = a) := by
                rw [← unifProb_sum_disjoint]
                · refine unifProb_congr fun p => ?_
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · rintro ⟨hr, _, hb⟩; exact ⟨p.2 i, hb, hr, rfl⟩
                  · rintro ⟨a, hb, hr, rfl⟩; exact ⟨hr, hl2, hb⟩
                · intro a₁ _ a₂ _ hne p ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
                  exact hne (h1.symm.trans h2)
              rw [hsum_a]
              have hper_a : ∀ a : A, unifProb (fun p : X × (Fin T → A) =>
                    R1 i.val (Nat.le_of_lt i.isLt) v' p ∧ p.2 i = a) =
                  (Fintype.card A : ℝ)⁻¹ * unifProb (R1 i.val (Nat.le_of_lt i.isLt) v') := by
                intro a
                have h := unifProb_prefix_and_coord i (R1 i.val (Nat.le_of_lt i.isLt) v')
                  (twoPassReach1_prefix B M r_ext ell (50 * ell) i.val (Nat.le_of_lt i.isLt) v')
                  (fun _ => True) a
                simpa using h
              simp_rw [hper_a, Finset.sum_const, nsmul_eq_mul, unifProb_eq_card_div,
                div_eq_mul_inv]
              ring
            rw [hfac]
            exact mul_le_mul_of_nonneg_left hbadA (le_of_lt hv)
          · have h0 : unifProb (fun p => R1 i.val (Nat.le_of_lt i.isLt) v' p ∧
                l2Norm (condDistX (R1 i.val (Nat.le_of_lt i.isLt) v')) <
                  (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ∧
                2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
                  |innerX (fun x => signReal (M (p.2 i) x))
                    (condDistX (R1 i.val (Nat.le_of_lt i.isLt) v'))|) = 0 := by
              rw [unifProb_eq_zero_iff]; intro _ h; exact hl2 h.2.1
            rw [h0]
            exact mul_nonneg (unifProb_nonneg _) (Real.rpow_nonneg (by norm_num) _)
        · have h0 : unifProb (fun p => R1 i.val (Nat.le_of_lt i.isLt) v' p ∧
              l2Norm (condDistX (R1 i.val (Nat.le_of_lt i.isLt) v')) <
                (2 : ℝ) ^ ell * (Fintype.card X : ℝ)⁻¹ ∧
              2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
                |innerX (fun x => signReal (M (p.2 i) x))
                  (condDistX (R1 i.val (Nat.le_of_lt i.isLt) v'))|) = 0 :=
            le_antisymm ((unifProb_mono fun _ h => h.1).trans (not_lt.mp hv)) (unifProb_nonneg _)
          rw [h0]
          exact mul_nonneg (unifProb_nonneg _) (Real.rpow_nonneg (by norm_num) _)
      have hsum : ∑ v' : V, unifProb (R1 i.val (Nat.le_of_lt i.isLt) v') ≤ 1 := by
        rw [← unifProb_sum_disjoint Finset.univ _
          (fun u₁ _ u₂ _ hne p ⟨h1, h2⟩ =>
            hne (twoPassReach1_disjoint B M r_ext ell (50 * ell) i.val _ u₁ u₂ p h1 h2))]
        exact unifProb_le_one _
      calc _ ≤ ∑ v' : V, unifProb (R1 i.val (Nat.le_of_lt i.isLt) v') * (2 : ℝ) ^ (-k_ext) :=
            Finset.sum_le_sum fun v' _ => hper v'
        _ = (∑ v' : V, unifProb (R1 i.val (Nat.le_of_lt i.isLt) v')) * (2 : ℝ) ^ (-k_ext) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (2 : ℝ) ^ (-k_ext) :=
            mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ (-k_ext) := one_mul _
    calc _ ≤ ∑ _i : Fin T, (2 : ℝ) ^ (-k_ext) :=
          hunion.trans (Finset.sum_le_sum fun i _ => hlayer i)
      _ = (T : ℝ) * (2 : ℝ) ^ (-k_ext) := by simp
      _ ≤ (2 : ℝ) ^ r_len * (2 : ℝ) ^ (-k_ext) :=
          mul_le_mul_of_nonneg_right hT (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (r_len - k_ext) := by rw [← Real.rpow_add (by norm_num), sub_eq_add_neg]
      _ ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell - 6) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (1 / 64 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell) := by
          rw [Real.rpow_sub (by norm_num)]; norm_num; ring
  refine (unifProb_or_le _ _).trans ?_
  refine (add_le_add hb1 ((unifProb_or_le _ _).trans (add_le_add hb2 hb3))).trans ?_
  linarith

/-- Bound 2 (`two-pass-analysis.tex:33-58`): High-probability edge counter overflow probability
in pass 2 is at most `(1 / 64) · 2^(-(2/3) ℓ)`. -/
theorem twoPass_stopChOv_le {T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    {k_ext r_ext ell r_len : ℝ}
    (hr_ge1 : 1 ≤ r_len) (hr_ell : 3 * r_len + 12 ≤ ell) (hk_ext : 8 * ell ≤ k_ext)
    (hcardV : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((1 / 32 : ℝ) * k_ext * ell))
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ r_len) :
    let chCap := Nat.floor ell
    let cbCap := Nat.floor (15 * ell)
    unifProb (fun p : X × (Fin T → A) =>
      ∃ v₁ : V, ∃ i : Fin T, ∃ u : TwoPassVert V chCap cbCap,
        twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
          i.val (Nat.le_of_lt i.isLt) u p ∧
        twoPassHigh2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
          i.val i.isLt u (p.2 i) ∧
        chCap < u.ch.val + 1) ≤
      (1 / 64 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell) := by
  classical
  dsimp only
  set chCap : ℕ := Nat.floor ell
  set cbCap : ℕ := Nat.floor (15 * ell)
  have hell_ge15 : 15 ≤ ell := by linarith
  have hm_gt : ell < ((chCap + 1 : ℕ) : ℝ) := by
    simpa [chCap] using Nat.lt_floor_add_one ell
  have hm_pos : (0 : ℝ) < ((chCap + 1 : ℕ) : ℝ) := by linarith
  let evOfV1 : V → X × (Fin T → A) → Prop := fun v₁ p =>
    ∃ i : Fin T, ∃ u : TwoPassVert V chCap cbCap,
      twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
        i.val (Nat.le_of_lt i.isLt) u p ∧
      twoPassHigh2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
        i.val i.isLt u (p.2 i) ∧
      chCap < u.ch.val + 1
  have hper_v1 : ∀ v₁ : V,
      unifProb (evOfV1 v₁) ≤
        (T : ℝ) ^ (chCap + 1) * (2 : ℝ) ^ (-(k_ext / 2) * ((chCap + 1 : ℕ) : ℝ)) := by
    intro v₁
    have hcov : unifProb (evOfV1 v₁) ≤
        unifProb (fun p : X × (Fin T → A) =>
          ∃ (k : ℕ) (hk : k < T) (u : TwoPassVert V chCap cbCap),
            twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
              k (Nat.le_of_lt hk) u p ∧
            twoPassHigh2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
              k hk u (p.2 ⟨k, hk⟩) ∧
            chCap ≤ u.ch.val) :=
      unifProb_mono fun p ⟨i, u, hru, hhu, hgt⟩ => ⟨i.val, i.isLt, u, hru, hhu, by omega⟩
    refine hcov.trans (highProb_overflow_le
      (twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁)
      (fun _ _ u => u.ch.val)
      (twoPassHigh2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁) chCap
      (twoPassReach2_prefix B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁)
      (twoPassReach2_disjoint B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁)
      (fun h0 u p hr => by
        rw [twoPassReach2_zero] at hr; subst hr; rfl)
      (fun k hk v p hr => by
        rw [twoPassReach2_succ] at hr
        rcases hr with ⟨u, hru, _, _, _, _, _, _, hch, hcb, hst⟩
        refine ⟨u, hru, ?_⟩
        by_cases hh : twoPassHigh2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
            k hk u (p.2 ⟨k, hk⟩)
        · right
          have hch' : u.ch.val + 1 ≤ chCap := by simpa [hh] using hch
          have hcb' : u.cb.val + biasDelta (massOf
              (fun x => M (p.2 ⟨k, hk⟩) x = M (p.2 ⟨k, hk⟩) p.1)
              (condDistX (twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
                k (Nat.le_of_succ_le hk) u))) ≤ cbCap := by simpa [hh] using hcb
          have hc := (twoPassStep2_counters_high B M k_ext r_ext ell (17 * ell) (50 * ell) chCap
            cbCap v₁ k hk u (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1) hh hch' hcb').1
          exact ⟨hh, by rw [← hst, hc]⟩
        · left
          have hc := (twoPassStep2_counters_nonHigh B M k_ext r_ext ell (17 * ell) (50 * ell) chCap
            cbCap v₁ k hk u (p.2 ⟨k, hk⟩) (M (p.2 ⟨k, hk⟩) p.1) hh).1
          rw [← hst, hc])
      (fun k hk u =>
        twoPassHigh2_unifProb_le B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁ k hk u))
  have hTm : (T : ℝ) ^ (chCap + 1) ≤ (2 : ℝ) ^ (r_len * ((chCap + 1 : ℕ) : ℝ)) := by
    calc (T : ℝ) ^ (chCap + 1)
        ≤ ((2 : ℝ) ^ r_len) ^ (chCap + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hT _
      _ = (2 : ℝ) ^ (r_len * ((chCap + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ r_len), ← Real.rpow_mul (by norm_num)]
  have hterm_le : (T : ℝ) ^ (chCap + 1) * (2 : ℝ) ^ (-(k_ext / 2) * ((chCap + 1 : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (-(11 / 24 : ℝ) * k_ext * ell) := by
    calc (T : ℝ) ^ (chCap + 1) * (2 : ℝ) ^ (-(k_ext / 2) * ((chCap + 1 : ℕ) : ℝ))
        ≤ (2 : ℝ) ^ (r_len * ((chCap + 1 : ℕ) : ℝ)) *
            (2 : ℝ) ^ (-(k_ext / 2) * ((chCap + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hTm (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ ((r_len - k_ext / 2) * ((chCap + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (-(11 / 24 : ℝ) * k_ext * ell) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hr_k : r_len ≤ k_ext / 24 := by linarith
          have h1 : r_len - k_ext / 2 ≤ -(11 / 24 : ℝ) * k_ext := by linarith
          have h2 : (r_len - k_ext / 2) * ((chCap + 1 : ℕ) : ℝ) ≤
              (-(11 / 24 : ℝ) * k_ext) * ((chCap + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt hm_pos)
          have h3 : (-(11 / 24 : ℝ) * k_ext) * ((chCap + 1 : ℕ) : ℝ) ≤
              (-(11 / 24 : ℝ) * k_ext) * ell := by nlinarith
          linarith
  calc unifProb (fun p => ∃ v₁ : V, evOfV1 v₁ p)
      = unifProb (fun p => ∃ v₁ ∈ (Finset.univ : Finset V), evOfV1 v₁ p) :=
        unifProb_congr fun _ => by simp
    _ ≤ ∑ v₁ : V, unifProb (evOfV1 v₁) := unifProb_exists_le Finset.univ _
    _ ≤ ∑ _v₁ : V, (2 : ℝ) ^ (-(11 / 24 : ℝ) * k_ext * ell) :=
        Finset.sum_le_sum fun v₁ _ => (hper_v1 v₁).trans hterm_le
    _ = (Fintype.card V : ℝ) * (2 : ℝ) ^ (-(11 / 24 : ℝ) * k_ext * ell) := by simp
    _ ≤ (2 : ℝ) ^ ((1 / 32 : ℝ) * k_ext * ell) * (2 : ℝ) ^ (-(11 / 24 : ℝ) * k_ext * ell) :=
        mul_le_mul_of_nonneg_right hcardV (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (-(41 / 96 : ℝ) * k_ext * ell) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    _ ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell - 6) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hke : 120 * ell ≤ k_ext * ell := by nlinarith
        nlinarith
    _ = (1 / 64 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell) := by
        rw [Real.rpow_sub (by norm_num)]; norm_num; ring

/-- Bound 3 (`two-pass-analysis.tex:61-71`): Stopping on a bad non-high edge in pass 2 has
probability at most `(1 / 64) · 2^(-(2/3) ℓ)`. -/
theorem twoPass_stopBad2_le {T : ℕ} {V A X : Type*}
    [Fintype V] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (B : LearningBP 2 T V A X) (M : A → X → ℤˣ)
    {k_ext ell_ext r_ext ell r_len : ℝ}
    (hM : IsL2Extractor M k_ext ell_ext r_ext)
    (hr_ge1 : 1 ≤ r_len) (hr_ell : 3 * r_len + 12 ≤ ell)
    (hell_ext : 100 * ell + 4 ≤ ell_ext) (hk_ext : 8 * ell ≤ k_ext)
    (hT : (T : ℝ) ≤ (2 : ℝ) ^ r_len) :
    let chCap := Nat.floor ell
    let cbCap := Nat.floor (15 * ell)
    unifProb (fun p : X × (Fin T → A) =>
      ∃ i : Fin T, ∃ v₁ : V, ∃ u : TwoPassVert V chCap cbCap,
        twoPassFullReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
          i.val (Nat.le_of_lt i.isLt) u p ∧
        l2Norm (condDistX (twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
          i.val (Nat.le_of_lt i.isLt) u)) < (2 : ℝ) ^ (17 * ell) * (Fintype.card X : ℝ)⁻¹ ∧
        2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
          |innerX (fun x => signReal (M (p.2 i) x))
            (condDistX (twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
              i.val (Nat.le_of_lt i.isLt) u))| ∧
        ¬ twoPassHigh2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
            i.val i.isLt u (p.2 i)) ≤
      (1 / 64 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell) := by
  classical
  dsimp only
  set chCap : ℕ := Nat.floor ell
  set cbCap : ℕ := Nat.floor (15 * ell)
  have hell_ge15 : 15 ≤ ell := by linarith
  let badLayer : Fin T → X × (Fin T → A) → Prop := fun i p =>
    ∃ v₁ : V, ∃ u : TwoPassVert V chCap cbCap,
      twoPassFullReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
        i.val (Nat.le_of_lt i.isLt) u p ∧
      l2Norm (condDistX (twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
        i.val (Nat.le_of_lt i.isLt) u)) < (2 : ℝ) ^ (17 * ell) * (Fintype.card X : ℝ)⁻¹ ∧
      2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
        |innerX (fun x => signReal (M (p.2 i) x))
          (condDistX (twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
            i.val (Nat.le_of_lt i.isLt) u))| ∧
      ¬ twoPassHigh2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap v₁
          i.val i.isLt u (p.2 i)
  have hlayer : ∀ i : Fin T, unifProb (badLayer i) ≤ (2 : ℝ) ^ (-(k_ext / 2)) := by
    intro i
    let FR := fun (vu : V × TwoPassVert V chCap cbCap) =>
      twoPassFullReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap vu.1
        i.val (Nat.le_of_lt i.isLt) vu.2
    have hdisj : ∀ vu₁ ∈ (Finset.univ : Finset (V × TwoPassVert V chCap cbCap)),
        ∀ vu₂ ∈ (Finset.univ : Finset (V × TwoPassVert V chCap cbCap)),
        vu₁ ≠ vu₂ → ∀ p, ¬ (FR vu₁ p ∧ FR vu₂ p) := by
      intro vu₁ _ vu₂ _ hne p ⟨h1, h2⟩
      apply hne
      dsimp only [FR] at h1 h2
      rw [twoPassFullReach2_iff] at h1 h2
      have hv1 : vu₁.1 = vu₂.1 :=
        twoPassReach1_disjoint B M r_ext ell (50 * ell) T le_rfl vu₁.1 vu₂.1 p h1.1 h2.1
      rcases vu₁ with ⟨v₁, u₁⟩; rcases vu₂ with ⟨v₂, u₂⟩
      dsimp only at hv1; subst hv1
      exact Prod.ext rfl (twoPassReach2_disjoint B M k_ext r_ext ell (17 * ell) (50 * ell)
        chCap cbCap v₁ i.val (Nat.le_of_lt i.isLt) u₁ u₂ p h1.2 h2.2)
    have hsum_FR : ∑ vu : V × TwoPassVert V chCap cbCap, unifProb (FR vu) ≤ 1 := by
      rw [← unifProb_sum_disjoint Finset.univ FR hdisj]
      exact unifProb_le_one _
    have hper : ∀ vu : V × TwoPassVert V chCap cbCap,
        unifProb (fun p => FR vu p ∧
          l2Norm (condDistX (twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap
            vu.1 i.val (Nat.le_of_lt i.isLt) vu.2)) <
            (2 : ℝ) ^ (17 * ell) * (Fintype.card X : ℝ)⁻¹ ∧
          2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
            |innerX (fun x => signReal (M (p.2 i) x))
              (condDistX (twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap
                vu.1 i.val (Nat.le_of_lt i.isLt) vu.2))| ∧
          ¬ twoPassHigh2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap vu.1
              i.val i.isLt vu.2 (p.2 i)) ≤
        unifProb (FR vu) * (2 : ℝ) ^ (-(k_ext / 2)) := by
      intro vu
      set R2 := twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap vu.1
        i.val (Nat.le_of_lt i.isLt) vu.2
      set Pu := condDistX R2
      by_cases hFR : 0 < unifProb (FR vu)
      · by_cases hl2 : l2Norm Pu < (2 : ℝ) ^ (17 * ell) * (Fintype.card X : ℝ)⁻¹
        · have hR2 : 0 < unifProb R2 :=
            lt_of_lt_of_le hFR (unifProb_mono fun p hp => ((twoPassFullReach2_iff ..).mp hp).2)
          let badA : A → Prop := fun a =>
            2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
              |innerX (fun x => signReal (M a x)) Pu|
          have hbadA : unifProb badA ≤ (2 : ℝ) ^ (-k_ext) := by
            have hl1_eq : l1Norm Pu = (Fintype.card X : ℝ)⁻¹ := l1Norm_condDistX hR2
            have hl1_pos : 0 < l1Norm Pu := by
              rw [hl1_eq]; exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
            have hl2_ext : l2Norm Pu ≤ (2 : ℝ) ^ ell_ext * l1Norm Pu := by
              rw [hl1_eq]
              exact (le_of_lt hl2).trans (mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
                (inv_nonneg.mpr (Nat.cast_nonneg _)))
            refine (unifProb_mono fun a ha => ?_).trans
              (hM.apply Pu (condDistX_nonneg _) hl1_pos hl2_ext)
            rw [hl1_eq]
            dsimp only [badA] at ha
            have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ := by positivity
            linarith
          let S := Finset.univ.filter (fun a : A => badA a ∧
            ¬ twoPassHigh2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap vu.1
                i.val i.isLt vu.2 a)
          have hpart_a : unifProb (fun p => FR vu p ∧
                l2Norm Pu < (2 : ℝ) ^ (17 * ell) * (Fintype.card X : ℝ)⁻¹ ∧ badA (p.2 i) ∧
                ¬ twoPassHigh2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap vu.1
                    i.val i.isLt vu.2 (p.2 i)) =
              ∑ a ∈ S, unifProb (fun p => p.2 i = a ∧ FR vu p) := by
            rw [← unifProb_sum_disjoint S]
            · refine unifProb_congr fun p => ?_
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨h1, _, h3, h4⟩; exact ⟨p.2 i, ⟨h3, h4⟩, rfl, h1⟩
              · rintro ⟨a, ⟨h3, h4⟩, rfl, h1⟩; exact ⟨h1, hl2, h3, h4⟩
            · intro a₁ _ a₂ _ hne p ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
              exact hne (h1.symm.trans h2)
          have hcard_S : (S.card : ℝ) * (Fintype.card A : ℝ)⁻¹ ≤ (2 : ℝ) ^ (-k_ext) := by
            have hsub : S ⊆ Finset.univ.filter badA := fun a ha =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.1⟩
            calc (S.card : ℝ) * (Fintype.card A : ℝ)⁻¹
                ≤ ((Finset.univ.filter badA).card : ℝ) * (Fintype.card A : ℝ)⁻¹ :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
                    (inv_nonneg.mpr (Nat.cast_nonneg _))
              _ = unifProb badA := by rw [unifProb_eq_card_div, div_eq_mul_inv]
              _ ≤ (2 : ℝ) ^ (-k_ext) := hbadA
          rw [hpart_a]
          calc ∑ a ∈ S, unifProb (fun p => p.2 i = a ∧ FR vu p)
              = ∑ a ∈ S, condProb (fun p => p.2 i = a) (FR vu) * unifProb (FR vu) := by
                refine Finset.sum_congr rfl fun a _ => unifProb_and_eq_condProb_mul _ _
            _ ≤ ∑ _a ∈ S, ((2 : ℝ) ^ (k_ext / 2) * (Fintype.card A : ℝ)⁻¹) * unifProb (FR vu) := by
                refine Finset.sum_le_sum fun a ha => ?_
                have hnh := (Finset.mem_filter.mp ha).2.2
                rw [twoPassHigh2_iff] at hnh
                exact mul_le_mul_of_nonneg_right (le_of_lt (not_le.mp hnh)) (le_of_lt hFR)
            _ = unifProb (FR vu) * ((2 : ℝ) ^ (k_ext / 2) *
                  ((S.card : ℝ) * (Fintype.card A : ℝ)⁻¹)) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ unifProb (FR vu) * ((2 : ℝ) ^ (k_ext / 2) * (2 : ℝ) ^ (-k_ext)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hcard_S (Real.rpow_nonneg (by norm_num) _))
                  (le_of_lt hFR)
            _ = unifProb (FR vu) * (2 : ℝ) ^ (-(k_ext / 2)) := by
                rw [← Real.rpow_add (by norm_num)]; congr 2; ring
        · have h0 : unifProb (fun p => FR vu p ∧
              l2Norm Pu < (2 : ℝ) ^ (17 * ell) * (Fintype.card X : ℝ)⁻¹ ∧
              2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
                |innerX (fun x => signReal (M (p.2 i) x)) Pu| ∧
              ¬ twoPassHigh2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap vu.1
                  i.val i.isLt vu.2 (p.2 i)) = 0 := by
            rw [unifProb_eq_zero_iff]; intro _ h; exact hl2 h.2.1
          rw [h0]; exact mul_nonneg (unifProb_nonneg _) (Real.rpow_nonneg (by norm_num) _)
      · have h0 : unifProb (fun p => FR vu p ∧
            l2Norm Pu < (2 : ℝ) ^ (17 * ell) * (Fintype.card X : ℝ)⁻¹ ∧
            2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
              |innerX (fun x => signReal (M (p.2 i) x)) Pu| ∧
            ¬ twoPassHigh2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap vu.1
                i.val i.isLt vu.2 (p.2 i)) = 0 :=
          le_antisymm ((unifProb_mono fun _ h => h.1).trans (not_lt.mp hFR)) (unifProb_nonneg _)
        rw [h0]; exact mul_nonneg (unifProb_nonneg _) (Real.rpow_nonneg (by norm_num) _)
    calc unifProb (badLayer i)
        = unifProb (fun p => ∃ vu ∈ (Finset.univ : Finset (V × TwoPassVert V chCap cbCap)),
            FR vu p ∧
            l2Norm (condDistX (twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap
              vu.1 i.val (Nat.le_of_lt i.isLt) vu.2)) <
              (2 : ℝ) ^ (17 * ell) * (Fintype.card X : ℝ)⁻¹ ∧
            2 * (2 : ℝ) ^ (-r_ext) * (Fintype.card X : ℝ)⁻¹ ≤
              |innerX (fun x => signReal (M (p.2 i) x))
                (condDistX (twoPassReach2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap
                  vu.1 i.val (Nat.le_of_lt i.isLt) vu.2))| ∧
            ¬ twoPassHigh2 B M k_ext r_ext ell (17 * ell) (50 * ell) chCap cbCap vu.1
                i.val i.isLt vu.2 (p.2 i)) :=
          unifProb_congr fun _ => ⟨fun ⟨v₁, u, h⟩ => ⟨(v₁, u), Finset.mem_univ _, h⟩,
            fun ⟨vu, _, h⟩ => ⟨vu.1, vu.2, h⟩⟩
      _ ≤ ∑ vu : V × TwoPassVert V chCap cbCap, unifProb (FR vu) * (2 : ℝ) ^ (-(k_ext / 2)) :=
          (unifProb_exists_le Finset.univ _).trans (Finset.sum_le_sum fun vu _ => hper vu)
      _ = (∑ vu : V × TwoPassVert V chCap cbCap, unifProb (FR vu)) * (2 : ℝ) ^ (-(k_ext / 2)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (2 : ℝ) ^ (-(k_ext / 2)) :=
          mul_le_mul_of_nonneg_right hsum_FR (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (-(k_ext / 2)) := one_mul _
  calc unifProb (fun p => ∃ i : Fin T, badLayer i p)
      = unifProb (fun p => ∃ i ∈ (Finset.univ : Finset (Fin T)), badLayer i p) :=
        unifProb_congr fun _ => by simp
    _ ≤ ∑ i : Fin T, (2 : ℝ) ^ (-(k_ext / 2)) :=
        (unifProb_exists_le Finset.univ _).trans (Finset.sum_le_sum fun i _ => hlayer i)
    _ = (T : ℝ) * (2 : ℝ) ^ (-(k_ext / 2)) := by simp
    _ ≤ (2 : ℝ) ^ r_len * (2 : ℝ) ^ (-(k_ext / 2)) :=
        mul_le_mul_of_nonneg_right hT (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (r_len - k_ext / 2) := by rw [← Real.rpow_add (by norm_num), sub_eq_add_neg]
    _ ≤ (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell - 6) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = (1 / 64 : ℝ) * (2 : ℝ) ^ (-(2 / 3 : ℝ) * ell) := by
        rw [Real.rpow_sub (by norm_num)]; norm_num; ring

end

end Papers.arxiv_2310_08070
