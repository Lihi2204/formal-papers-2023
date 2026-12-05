module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shibsankar Das, Adrish Banerjee, and Zilong Liu, "Root Cross Z-Complementary Pairs with Large ZCZ
Width", arXiv:2308.06687 (v1), https://arxiv.org/abs/2308.06687v1, published in 2022 IEEE
International Symposium on Information Theory (ISIT), Espoo, Finland, 2022, pp. 522-527,
https://doi.org/10.1109/ISIT50566.2022.9834651. Original paper copyright (c) 2022-2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2308_06687.Defs
import Mathlib.Tactic.FinCases

/-!
# Golay–Huang Pairing Involution and Correlation Cancellation (`arXiv:2308.06687v1`)

This module proves the general linear-phase correlation cancellation theorem underlying Lemma 1
(Huang et al. 2021) and Algorithm 1 (Section III-A) of Shibsankar Das, Adrish Banerjee, and Zilong
Liu, *"Root Cross $Z$-Complementary Pairs with Large ZCZ Width"* (`arXiv:2308.06687v1`), under
standard Lean axioms and on the canonical `InformationTheory` carriers from
`PaperLib.InformationTheory.ComplementaryCode.CrossZComplementary`.

## Main declarations

* `Papers.arxiv_2308_06687.aacf_sum_genRCZCP_eq_zero_nat`,
  `Papers.arxiv_2308_06687.aacf_sum_genRCZCP_eq_zero`: vanishing of the AACF sum for the
  truncated general linear-phase pair (`genRCZCPF`, `genRCZCPG`) on `frontZCZ Z ∪ tailZCZ N Z`.
* `Papers.arxiv_2308_06687.accf_sum_genRCZCP_eq_zero_nat`,
  `Papers.arxiv_2308_06687.accf_sum_genRCZCP_eq_zero`: vanishing of the ACCF sum on
  `tailZCZ N Z`.
* `Papers.arxiv_2308_06687.isCrossZComplementaryPair_genRCZCP`: the truncated pair
  `psiQ hq (gbfTruncSeq (genRCZCPF ...) ...)` and `psiQ hq (gbfTruncSeq (genRCZCPG ...) ...)`
  satisfies `InformationTheory.IsCrossZComplementaryPair`.
-/

public section

namespace Papers.arxiv_2308_06687

open PaperLib.InformationTheory

/-! ## Section 1: Root-of-Unity Factorization for `genRCZCPF` and `genRCZCPG` -/

private theorem zmod2_cases (u : ZMod 2) : u = 0 ∨ u = 1 := by
  fin_cases u <;> [left; right] <;> rfl

private theorem rootOfUnity_half_eq_neg_one {q : ℕ} (hq : 0 < q) (heven : Even q) :
    rootOfUnity q hq ((q / 2 : ℕ) : ZMod q) = -1 := by
  have h := rootOfUnity_mul_div (p := 2) (q := q) (by decide) hq (even_iff_two_dvd.mp heven) 1
  rw [Int.cast_one, mul_one] at h
  rw [h, rootOfUnity_intCast]
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ) =
      (Real.pi : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_pi_mul_I]

private theorem rootOfUnity_half_mul_zmod2_sub {q : ℕ} (hq : 0 < q) (heven : Even q)
    (u v : ZMod 2) :
    rootOfUnity q hq (((q / 2 : ℕ) : ZMod q) * (((u.val : ZMod q) - (v.val : ZMod q)))) =
      if u = v then 1 else -1 := by
  have h2 := two_mul_half_natCast_eq_zero heven
  have h0 : (0 : ZMod 2).val = 0 := rfl; have h1 : (1 : ZMod 2).val = 1 := rfl
  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl
  · simp [rootOfUnity_zero]
  · have harg : ((q / 2 : ℕ) : ZMod q) * (((0 : ZMod 2).val : ZMod q) - ((1 : ZMod 2).val : ZMod q))
        = ((q / 2 : ℕ) : ZMod q) := by rw [h0, h1]; push_cast; linear_combination -h2
    rw [harg, rootOfUnity_half_eq_neg_one hq heven, ite_eq_right_iff.mpr (by decide)]
  · have harg : ((q / 2 : ℕ) : ZMod q) * (((1 : ZMod 2).val : ZMod q) - ((0 : ZMod 2).val : ZMod q))
        = ((q / 2 : ℕ) : ZMod q) := by rw [h0, h1]; push_cast; ring
    rw [harg, rootOfUnity_half_eq_neg_one hq heven, ite_eq_right_iff.mpr (by decide)]
  · simp [rootOfUnity_zero]

private theorem rootOfUnity_half_mul_zmod2_sub_of_add_one {q : ℕ} (hq : 0 < q) (heven : Even q)
    {a b c d : ZMod 2} (h : a - b = (c - d) + 1) :
    rootOfUnity q hq (((q / 2 : ℕ) : ZMod q) * (((a.val : ZMod q) - (b.val : ZMod q)))) =
      -rootOfUnity q hq (((q / 2 : ℕ) : ZMod q) * (((c.val : ZMod q) - (d.val : ZMod q)))) := by
  rw [rootOfUnity_half_mul_zmod2_sub hq heven, rootOfUnity_half_mul_zmod2_sub hq heven]
  have hiff : a = b ↔ c ≠ d := by
    rw [← sub_eq_zero (a := a), ← sub_ne_zero (a := c), h]
    rcases zmod2_cases (c - d) with hc | hc <;> rw [hc] <;> decide
  split_ifs with h1 h2 <;> simp_all

private def linDiffZMod {n q : ℕ} (d : Fin n → ZMod q) (x y : Fin n → ZMod 2) : ZMod q :=
  ∑ i : Fin n, d i * (((x i).val : ZMod q) - ((y i).val : ZMod q))

private noncomputable def quadTerm {n q : ℕ} (hn : 4 ≤ n) (hq : 0 < q)
    (π : Equiv.Perm (Fin (n - 2))) (d : Fin n → ZMod q) (x y : Fin n → ZMod 2) : ℂ :=
  rootOfUnity q hq (((q / 2 : ℕ) : ZMod q) *
      (((huangQuad hn π x).val : ZMod q) - ((huangQuad hn π y).val : ZMod q))) *
    rootOfUnity q hq (linDiffZMod d x y)

private theorem rootOfUnity_genRCZCPF_sub {n q : ℕ} (hn : 4 ≤ n) (hq : 0 < q)
    (π : Equiv.Perm (Fin (n - 2))) (d : Fin n → ZMod q) (d₀ : ZMod q) (x y : Fin n → ZMod 2) :
    rootOfUnity q hq (genRCZCPF hn q π d d₀ x - genRCZCPF hn q π d d₀ y) =
      quadTerm hn hq π d x y := by
  have hsub : genRCZCPF hn q π d d₀ x - genRCZCPF hn q π d d₀ y =
      ((q / 2 : ℕ) : ZMod q) *
          (((huangQuad hn π x).val : ZMod q) - ((huangQuad hn π y).val : ZMod q)) +
        linDiffZMod d x y := by
    rw [genRCZCPF_apply, genRCZCPF_apply]; unfold linDiffZMod
    have hsum :
        (∑ i : Fin n, d i * ((x i).val : ZMod q)) - (∑ i : Fin n, d i * ((y i).val : ZMod q)) =
          ∑ i : Fin n, d i * (((x i).val : ZMod q) - ((y i).val : ZMod q)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    linear_combination hsum
  rw [hsub, rootOfUnity_add]; rfl

private theorem rootOfUnity_genRCZCPG_sub {n q : ℕ} (hn : 4 ≤ n) (hq : 0 < q) (heven : Even q)
    (π : Equiv.Perm (Fin (n - 2))) (d : Fin n → ZMod q) (d₀ : ZMod q) (x y : Fin n → ZMod 2) :
    rootOfUnity q hq (genRCZCPG hn q π d d₀ x - genRCZCPG hn q π d d₀ y) =
      (if x ⟨n - 1, by omega⟩ = y ⟨n - 1, by omega⟩ then (1 : ℂ) else -1) *
        quadTerm hn hq π d x y := by
  have hsub : genRCZCPG hn q π d d₀ x - genRCZCPG hn q π d d₀ y =
      ((q / 2 : ℕ) : ZMod q) *
          (((x ⟨n - 1, by omega⟩).val : ZMod q) - ((y ⟨n - 1, by omega⟩).val : ZMod q)) +
        (genRCZCPF hn q π d d₀ x - genRCZCPF hn q π d d₀ y) := by
    rw [genRCZCPG_apply, genRCZCPG_apply]; ring
  rw [hsub, rootOfUnity_add, rootOfUnity_half_mul_zmod2_sub hq heven,
    rootOfUnity_genRCZCPF_sub hn hq]

private theorem rootOfUnity_genRCZCP_cross_add_eq_zero {n q : ℕ} (hn : 4 ≤ n) (hq : 0 < q)
    (heven : Even q) (π : Equiv.Perm (Fin (n - 2))) (d : Fin n → ZMod q) (d₀ : ZMod q)
    {x y : Fin n → ZMod 2} (hne : x ⟨n - 1, by omega⟩ ≠ y ⟨n - 1, by omega⟩) :
    rootOfUnity q hq (genRCZCPF hn q π d d₀ x - genRCZCPG hn q π d d₀ y) +
      rootOfUnity q hq (genRCZCPG hn q π d d₀ x - genRCZCPF hn q π d d₀ y) = 0 := by
  have h1 : genRCZCPF hn q π d d₀ x - genRCZCPG hn q π d d₀ y =
      ((q / 2 : ℕ) : ZMod q) *
          ((((0 : ZMod 2).val : ZMod q) - ((y ⟨n - 1, by omega⟩).val : ZMod q))) +
        (genRCZCPF hn q π d d₀ x - genRCZCPF hn q π d d₀ y) := by
    rw [genRCZCPG_apply, ZMod.val_zero, Nat.cast_zero]; ring
  have h2 : genRCZCPG hn q π d d₀ x - genRCZCPF hn q π d d₀ y =
      ((q / 2 : ℕ) : ZMod q) *
          ((((x ⟨n - 1, by omega⟩).val : ZMod q) - ((0 : ZMod 2).val : ZMod q))) +
        (genRCZCPF hn q π d d₀ x - genRCZCPF hn q π d d₀ y) := by
    rw [genRCZCPG_apply, ZMod.val_zero, Nat.cast_zero]; ring
  rw [h1, h2, rootOfUnity_add, rootOfUnity_add, rootOfUnity_half_mul_zmod2_sub hq heven,
    rootOfUnity_half_mul_zmod2_sub hq heven, rootOfUnity_genRCZCPF_sub hn hq]
  generalize x ⟨n - 1, by omega⟩ = u at hne ⊢; generalize y ⟨n - 1, by omega⟩ = v at hne ⊢
  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;> simp_all

/-! ## Section 2: Tail Zone `tailZCZ` Pointwise Cancellation -/

private theorem two_pow_relations {n ν : ℕ} (hn : 4 ≤ n) (hν : ν ≤ n - 3) :
    2 ^ ν ≤ 2 ^ (n - 3) ∧ 2 ^ (n - 2) = 2 * 2 ^ (n - 3) ∧
      2 ^ (n - 1) = 4 * 2 ^ (n - 3) ∧ 2 ^ n = 8 * 2 ^ (n - 3) ∧ 0 < 2 ^ (n - 3) := by
  refine ⟨Nat.pow_le_pow_right (by decide) hν, ?_, ?_, ?_, by positivity⟩
  · have h : n - 2 = (n - 3) + 1 := by omega
    (conv_lhs => rw [h, Nat.pow_succ]); ring
  · have h : n - 1 = (n - 3) + 2 := by omega
    (conv_lhs => rw [h, Nat.pow_add]); ring
  · have h : n = (n - 3) + 3 := by omega
    (conv_lhs => rw [h, Nat.pow_add]); ring

private theorem binVec_last_ne_of_tail {n : ℕ} (hn : 4 ≤ n) (ν : ℕ) (hν : ν ≤ n - 3)
    (π : Equiv.Perm (Fin (n - 2))) {τ k : ℕ}
    (hτ1 : (2 ^ n - 2 * rczcpTruncLen n ν) - rczcpZCZWidth hn ν hν π ≤ τ)
    (hτ2 : τ < 2 ^ n - 2 * rczcpTruncLen n ν)
    (hk : k < (2 ^ n - 2 * rczcpTruncLen n ν) - τ) :
    binVec n (k + rczcpTruncLen n ν) ⟨n - 1, by omega⟩ ≠
      binVec n (k + τ + rczcpTruncLen n ν) ⟨n - 1, by omega⟩ := by
  have hZ := rczcpZCZWidth_le_two_pow_add hn ν hν π
  have hL : rczcpTruncLen n ν = 2 ^ (n - 2) - 2 ^ ν := rczcpTruncLen_def n ν
  rcases two_pow_relations hn hν with ⟨hpow_ν, hpow_n2, hpow_n1, hpow_n, hpos⟩
  intro heq; have hval := congrArg ZMod.val heq; simp only [binVec_val] at hval
  have hx_div : (k + rczcpTruncLen n ν) / 2 ^ (n - 1) = 0 := Nat.div_eq_of_lt (by omega)
  have hy_div : (k + τ + rczcpTruncLen n ν) / 2 ^ (n - 1) = 1 :=
    Nat.div_eq_of_lt_le (by simpa using (by omega : 2 ^ (n - 1) ≤ k + τ + rczcpTruncLen n ν))
      (by simpa [two_mul] using (by omega : k + τ + rczcpTruncLen n ν < 2 * 2 ^ (n - 1)))
  rw [hx_div, hy_div] at hval; norm_num at hval

/-! ## Section 3: Binary Arithmetic and Bit-Flip Operations -/

private theorem div_two_pow_mod_two_of_lt {l m : ℕ} (hl : l < m) (z : ℕ) :
    ((z % 2 ^ m) / 2 ^ l) % 2 = (z / 2 ^ l) % 2 := by
  have hpow : 2 ^ m = (2 * 2 ^ (m - l - 1)) * 2 ^ l := by
    have hm : m = l + 1 + (m - l - 1) := by omega
    (conv_lhs => rw [hm, Nat.pow_add, Nat.pow_succ]); ring
  have hdiv : z = z % 2 ^ m + (2 * (2 ^ (m - l - 1) * (z / 2 ^ m))) * 2 ^ l := by
    calc z = 2 ^ m * (z / 2 ^ m) + z % 2 ^ m := (Nat.div_add_mod z (2 ^ m)).symm
      _ = ((2 * 2 ^ (m - l - 1)) * 2 ^ l) * (z / 2 ^ m) + z % 2 ^ m := by rw [← hpow]
      _ = z % 2 ^ m + (2 * (2 ^ (m - l - 1) * (z / 2 ^ m))) * 2 ^ l := by ring
  conv_rhs => rw [hdiv, Nat.add_mul_div_right _ _ (by positivity)]
  omega

private theorem mod_two_pow_eq_of_forall_lt {m z w : ℕ}
    (h : ∀ l < m, (z / 2 ^ l) % 2 = (w / 2 ^ l) % 2) : z % 2 ^ m = w % 2 ^ m := by
  apply binVec_injOn m (Nat.mod_lt z (by positivity)) (Nat.mod_lt w (by positivity))
  ext l; apply ZMod.val_injective
  rw [binVec_val, binVec_val, div_two_pow_mod_two_of_lt l.isLt, div_two_pow_mod_two_of_lt l.isLt]
  exact h l.val l.isLt

private theorem exists_pi_diff_of_pos_lt {n : ℕ} (π : Equiv.Perm (Fin (n - 2))) (x : ℕ)
    {τ : ℕ} (hτ1 : 1 ≤ τ) (hτ2 : τ < 2 ^ (n - 2)) :
    ∃ k : Fin (n - 2), binVec n x (embedIdx (π k)) - binVec n (x + τ) (embedIdx (π k)) ≠ 0 := by
  by_contra hnone; push Not at hnone
  have hmod : x % 2 ^ (n - 2) = (x + τ) % 2 ^ (n - 2) := by
    apply mod_two_pow_eq_of_forall_lt; intro l hl
    have hk := sub_eq_zero.mp (hnone (π.symm ⟨l, hl⟩)); rw [π.apply_symm_apply] at hk
    simpa [binVec_val, embedIdx_val] using congrArg ZMod.val hk
  set M := 2 ^ (n - 2); have h1 := Nat.div_add_mod x M; have h2 := Nat.div_add_mod (x + τ) M
  have hle : x / M < (x + τ) / M := (Nat.mul_lt_mul_left (by positivity : 0 < M)).mp (by omega)
  have hge := Nat.mul_le_mul_left M hle; rw [Nat.mul_succ] at hge; omega

private def flipBitNat (b x : ℕ) : ℕ :=
  if (x / 2 ^ b) % 2 = 0 then x + 2 ^ b else x - 2 ^ b

private theorem flipBitNat_decomp (b x : ℕ) :
    flipBitNat b x =
      (2 * ((x / 2 ^ b) / 2) + (1 - (x / 2 ^ b) % 2)) * 2 ^ b + x % 2 ^ b := by
  unfold flipBitNat
  have h1 := Nat.div_add_mod (x / 2 ^ b) 2; have h2 := Nat.div_add_mod x (2 ^ b)
  have hr : (x / 2 ^ b) % 2 < 2 := Nat.mod_lt _ (by decide)
  generalize (x / 2 ^ b) / 2 = q at h1 ⊢; generalize (x / 2 ^ b) % 2 = r at h1 hr ⊢
  generalize x / 2 ^ b = d at h1 h2; generalize x % 2 ^ b = s at h2 ⊢
  generalize 2 ^ b = A at h2 ⊢; subst h1; split_ifs with hr0
  · subst hr0; nlinarith
  · have hr1 : r = 1 := by omega
    subst hr1
    have h3 : (2 * q + (1 - 1)) * A = 2 * q * A := by ring
    have h4 : A * (2 * q + 1) = 2 * q * A + A := by ring
    omega

private theorem flipBitNat_div_self (b x : ℕ) :
    flipBitNat b x / 2 ^ b = 2 * ((x / 2 ^ b) / 2) + (1 - (x / 2 ^ b) % 2) := by
  have hA : 0 < 2 ^ b := by positivity
  rw [flipBitNat_decomp b x, Nat.add_comm _ (x % 2 ^ b), Nat.add_mul_div_right _ _ hA,
    Nat.div_eq_of_lt (Nat.mod_lt x hA), zero_add]

private theorem flipBitNat_mod_self (b x : ℕ) : flipBitNat b x % 2 ^ b = x % 2 ^ b := by
  rw [flipBitNat_decomp b x, Nat.add_comm _ (x % 2 ^ b), Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (Nat.mod_lt x (by positivity))]

private theorem flipBitNat_div_two_pow_of_gt {b m : ℕ} (hbm : b < m) (x : ℕ) :
    flipBitNat b x / 2 ^ m = x / 2 ^ m := by
  have hpow : 2 ^ m = 2 ^ b * 2 * 2 ^ (m - b - 1) := by
    have hm : m = b + 1 + (m - b - 1) := by omega
    conv_lhs => rw [hm, Nat.pow_add, Nat.pow_succ]
  have hdiv2 : (flipBitNat b x / 2 ^ b) / 2 = (x / 2 ^ b) / 2 := by
    rw [flipBitNat_div_self]; omega
  rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul (flipBitNat b x) (2 ^ b) 2,
    hdiv2, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← mul_assoc]

private theorem flipBitNat_involutive (b x : ℕ) : flipBitNat b (flipBitNat b x) = x := by
  have h1 := flipBitNat_decomp b (flipBitNat b x)
  rw [flipBitNat_div_self b x, flipBitNat_mod_self] at h1
  have h2 : 2 * ((2 * ((x / 2 ^ b) / 2) + (1 - (x / 2 ^ b) % 2)) / 2) +
      (1 - (2 * ((x / 2 ^ b) / 2) + (1 - (x / 2 ^ b) % 2)) % 2) = x / 2 ^ b := by
    have := Nat.div_add_mod (x / 2 ^ b) 2; omega
  rw [h2, mul_comm _ (2 ^ b), Nat.div_add_mod] at h1; exact h1

private theorem flipBitNat_add_of_mod_eq {b x τ : ℕ}
    (h : (x / 2 ^ b) % 2 = ((x + τ) / 2 ^ b) % 2) : flipBitNat b x + τ = flipBitNat b (x + τ) := by
  unfold flipBitNat; rw [← h]; split_ifs with h0
  · omega
  · have : 2 ^ b ≤ x := by
      by_contra hlt; have := Nat.div_eq_of_lt (by omega : x < 2 ^ b); omega
    omega

private def singleBitVec {n : ℕ} (b : Fin n) : Fin n → ZMod 2 := fun l ↦ if l = b then 1 else 0

private theorem binVec_flipBitNat {n : ℕ} (b : Fin n) (x : ℕ) (l : Fin n) :
    binVec n (flipBitNat b.val x) l = binVec n x l + singleBitVec b l := by
  unfold singleBitVec; split_ifs with hlb
  · subst hlb
    have hval : (binVec n (flipBitNat l.val x) l).val = 1 - (binVec n x l).val := by
      rw [binVec_val, binVec_val, flipBitNat_div_self]; omega
    generalize binVec n (flipBitNat l.val x) l = u at hval ⊢
    generalize binVec n x l = v at hval ⊢
    rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
      first | rfl | (exfalso; revert hval; decide)
  · rw [add_zero]; apply ZMod.val_injective; rw [binVec_val, binVec_val]
    rcases lt_trichotomy l.val b.val with hlt | heq | hgt
    · rw [← div_two_pow_mod_two_of_lt hlt (flipBitNat b.val x), flipBitNat_mod_self,
        div_two_pow_mod_two_of_lt hlt x]
    · exact absurd (Fin.ext heq) hlb
    · rw [flipBitNat_div_two_pow_of_gt hgt]

/-! ## Section 4: First Disagreement Index and `huangQuad` Sign Flip -/

private def diffSet {n : ℕ} (π : Equiv.Perm (Fin (n - 2)))
    (u w : Fin n → ZMod 2) : Finset (Fin (n - 2)) :=
  Finset.univ.filter fun k : Fin (n - 2) ↦ u (embedIdx (π k)) - w (embedIdx (π k)) ≠ 0

private def firstDiffIdx {n : ℕ} (hn : 4 ≤ n) (π : Equiv.Perm (Fin (n - 2)))
    (u w : Fin n → ZMod 2) : Fin (n - 2) :=
  if h : (diffSet π u w).Nonempty then (diffSet π u w).min' h else ⟨0, by omega⟩

private theorem firstDiffIdx_eq_of_sub_eq {n : ℕ} (hn : 4 ≤ n) (π : Equiv.Perm (Fin (n - 2)))
    {u w u' w' : Fin n → ZMod 2} (h : ∀ l : Fin n, u' l - w' l = u l - w l) :
    firstDiffIdx hn π u' w' = firstDiffIdx hn π u w := by
  have hd : diffSet π u' w' = diffSet π u w := by
    unfold diffSet; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, h]
  unfold firstDiffIdx; simp only [hd]

private theorem firstDiffIdx_spec {n : ℕ} (hn : 4 ≤ n) (π : Equiv.Perm (Fin (n - 2)))
    {u w : Fin n → ZMod 2} (hex : ∃ k : Fin (n - 2), u (embedIdx (π k)) - w (embedIdx (π k)) ≠ 0) :
    u (embedIdx (π (firstDiffIdx hn π u w))) - w (embedIdx (π (firstDiffIdx hn π u w))) = 1 := by
  rcases hex with ⟨k, hk⟩
  have hne : (diffSet π u w).Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  have hmem : firstDiffIdx hn π u w ∈ diffSet π u w := by
    unfold firstDiffIdx; split_ifs; exact Finset.min'_mem _ hne
  rcases zmod2_cases (u (embedIdx (π (firstDiffIdx hn π u w))) -
    w (embedIdx (π (firstDiffIdx hn π u w)))) with h0 | h1
  · exact absurd h0 (Finset.mem_filter.mp hmem).2
  · exact h1

private theorem eq_of_lt_firstDiffIdx {n : ℕ} (hn : 4 ≤ n) (π : Equiv.Perm (Fin (n - 2)))
    {u w : Fin n → ZMod 2} {k : Fin (n - 2)} (hk : k < firstDiffIdx hn π u w) :
    u (embedIdx (π k)) = w (embedIdx (π k)) := by
  apply sub_eq_zero.mp; by_contra hne0
  have hmem : k ∈ diffSet π u w := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne0⟩
  have hle : firstDiffIdx hn π u w ≤ k := by
    have : (diffSet π u w).Nonempty := ⟨k, hmem⟩
    unfold firstDiffIdx; split_ifs; exact Finset.min'_le _ k hmem
  exact not_le_of_gt hk hle

private def huangSummand (z x y : ZMod 2) : ZMod 2 := x * y + (1 - z) * (1 - x - y)

private theorem huangQuad_eq_sum {n : ℕ} (hn : 4 ≤ n) (π : Equiv.Perm (Fin (n - 2)))
    (z : Fin n → ZMod 2) :
    huangQuad hn π z =
      (∑ i : Fin (n - 3),
        huangSummand (z ⟨n - 1, by omega⟩) (z (embedIdx (π ⟨i.val, by omega⟩)))
          (z (embedIdx (π ⟨i.val + 1, by omega⟩)))) +
        z ⟨n - 1, by omega⟩ * z (embedIdx (π ⟨0, by omega⟩)) := by
  rw [huangQuad_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold huangSummand; rw [bitComp_def, bitComp_def, bitComp_def]
  rcases zmod2_cases (z ⟨n - 1, by omega⟩) with ha | ha <;>
    rcases zmod2_cases (z (embedIdx (π ⟨i.val, by omega⟩))) with hb | hb <;>
    rcases zmod2_cases (z (embedIdx (π ⟨i.val + 1, by omega⟩))) with hc | hc <;>
    (rw [ha, hb, hc]; decide)

private theorem huangQuad_sub_comp_bitComp {n : ℕ} (hn : 4 ≤ n) (π : Equiv.Perm (Fin (n - 2)))
    {u w : Fin n → ZMod 2} (hlast : u ⟨n - 1, by omega⟩ = w ⟨n - 1, by omega⟩)
    (h0 : u (embedIdx (π ⟨0, by omega⟩)) - w (embedIdx (π ⟨0, by omega⟩)) = 1) :
    huangQuad hn π (fun l ↦ bitComp (w l)) - huangQuad hn π (fun l ↦ bitComp (u l)) =
      (huangQuad hn π u - huangQuad hn π w) + 1 := by
  have hcomp : ∀ z : Fin n → ZMod 2,
      huangQuad hn π (fun l ↦ bitComp (z l)) =
        huangQuad hn π z + (1 - z ⟨n - 1, by omega⟩) * (1 - z (embedIdx (π ⟨0, by omega⟩))) -
          z ⟨n - 1, by omega⟩ * z (embedIdx (π ⟨0, by omega⟩)) := fun z ↦ by
    rw [huangQuad_def, huangQuad_def]; simp only [bitComp_bitComp]
    rw [bitComp_def (z ⟨n - 1, by omega⟩), bitComp_def (z (embedIdx (π ⟨0, by omega⟩)))]; ring
  rw [hcomp w, hcomp u, hlast]
  have h1 :
      (huangQuad hn π w +
          (1 - w ⟨n - 1, by omega⟩) * (1 - w (embedIdx (π ⟨0, by omega⟩))) -
          w ⟨n - 1, by omega⟩ * w (embedIdx (π ⟨0, by omega⟩))) -
        (huangQuad hn π u +
          (1 - w ⟨n - 1, by omega⟩) * (1 - u (embedIdx (π ⟨0, by omega⟩))) -
          w ⟨n - 1, by omega⟩ * u (embedIdx (π ⟨0, by omega⟩))) =
        (huangQuad hn π w - huangQuad hn π u) +
          (u (embedIdx (π ⟨0, by omega⟩)) - w (embedIdx (π ⟨0, by omega⟩))) := by ring
  rw [h1, h0]
  rcases zmod2_cases (huangQuad hn π u) with ha | ha <;>
    rcases zmod2_cases (huangQuad hn π w) with hb | hb <;> simp [ha, hb]

private theorem huangQuad_sub_add_singleBitVec {n : ℕ} (hn : 4 ≤ n) (π : Equiv.Perm (Fin (n - 2)))
    {u w : Fin n → ZMod 2} (hlast : u ⟨n - 1, by omega⟩ = w ⟨n - 1, by omega⟩)
    (hex : ∃ k : Fin (n - 2), u (embedIdx (π k)) - w (embedIdx (π k)) ≠ 0)
    (hv : 0 < (firstDiffIdx hn π u w).val) :
    let v := firstDiffIdx hn π u w
    let b := embedIdx (π ⟨v.val - 1, by omega⟩)
    huangQuad hn π (fun l ↦ u l + singleBitVec b l) -
      huangQuad hn π (fun l ↦ w l + singleBitVec b l) =
      (huangQuad hn π u - huangQuad hn π w) + 1 := by
  intro v b; have hv_lt : v.val < n - 2 := v.isLt
  have hδ_last : singleBitVec b ⟨n - 1, by omega⟩ = 0 := by
    unfold singleBitVec; split_ifs with heq
    · have hval : n - 1 = (π ⟨v.val - 1, by omega⟩).val := congrArg Fin.val heq
      have := (π ⟨v.val - 1, by omega⟩).isLt; omega
    · rfl
  have hsb : ∀ j : Fin (n - 2),
      singleBitVec b (embedIdx (π j)) = if j = ⟨v.val - 1, by omega⟩ then 1 else 0 := fun j ↦ by
    unfold singleBitVec
    have hinj : embedIdx (π j) = b ↔ j = ⟨v.val - 1, by omega⟩ :=
      ⟨fun h ↦ π.injective (Fin.ext (by simpa [b, embedIdx_val] using congrArg Fin.val h)),
        fun h ↦ by simp [b, h]⟩
    simp only [hinj]
  let idx0 (i : Fin (n - 3)) : Fin n := embedIdx (π ⟨i.val, by omega⟩)
  let idx1 (i : Fin (n - 3)) : Fin n := embedIdx (π ⟨i.val + 1, by omega⟩)
  have hsum1 : (∑ i : Fin (n - 3), singleBitVec b (idx0 i) * (u (idx1 i) - w (idx1 i))) = 1 := by
    let i₀ : Fin (n - 3) := ⟨v.val - 1, by omega⟩
    rw [Finset.sum_eq_single i₀]
    · dsimp only [idx0, idx1, i₀]; rw [hsb]; split_ifs with heq
      · rw [one_mul]
        have hi₀ : (⟨v.val - 1 + 1, by omega⟩ : Fin (n - 2)) = v := Fin.ext (by dsimp; omega)
        rw [hi₀]; exact firstDiffIdx_spec hn π hex
      · exact absurd rfl heq
    · intro i _ hi; dsimp only [idx0]; rw [hsb]; split_ifs with heq
      · have hval : i.val = v.val - 1 := congrArg Fin.val heq
        exact absurd (Fin.ext hval) hi
      · rw [zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  have hsum2 : (∑ i : Fin (n - 3), singleBitVec b (idx1 i) * (u (idx0 i) - w (idx0 i))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    dsimp only [idx0, idx1]; rw [hsb]; split_ifs with heq
    · have hval : i.val + 1 = v.val - 1 := congrArg Fin.val heq
      have hi_lt : (⟨i.val, by omega⟩ : Fin (n - 2)) < v := by change i.val < v.val; omega
      rw [sub_eq_zero.mpr (eq_of_lt_firstDiffIdx hn π hi_lt), mul_zero]
    · rw [zero_mul]
  rw [huangQuad_eq_sum hn π (fun l ↦ u l + singleBitVec b l),
    huangQuad_eq_sum hn π (fun l ↦ w l + singleBitVec b l),
    huangQuad_eq_sum hn π u, huangQuad_eq_sum hn π w, hlast, hδ_last, add_zero, ← hsum1]
  let wlast := w ⟨n - 1, by omega⟩
  have hdiff :
      (∑ i : Fin (n - 3), huangSummand wlast (u (idx0 i) + singleBitVec b (idx0 i))
          (u (idx1 i) + singleBitVec b (idx1 i))) -
        (∑ i : Fin (n - 3), huangSummand wlast (w (idx0 i) + singleBitVec b (idx0 i))
          (w (idx1 i) + singleBitVec b (idx1 i))) -
        ((∑ i : Fin (n - 3), huangSummand wlast (u (idx0 i)) (u (idx1 i))) -
          (∑ i : Fin (n - 3), huangSummand wlast (w (idx0 i)) (w (idx1 i)))) =
        (∑ i : Fin (n - 3), singleBitVec b (idx0 i) * (u (idx1 i) - w (idx1 i))) +
          (∑ i : Fin (n - 3), singleBitVec b (idx1 i) * (u (idx0 i) - w (idx0 i))) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by unfold huangSummand; ring
  linear_combination hdiff + hsum2

/-! ## Section 5: Golay–Huang Pairing Involution and Front Zone `frontZCZ` Cancellation -/

private theorem no_boundary_cross_of_lt_firstDiffIdx {n : ℕ} (hn : 4 ≤ n)
    (ν : ℕ) (hν : ν ≤ n - 3) (π : Equiv.Perm (Fin (n - 2))) (hπ : IsPrefixPerm ν π)
    {x τ : ℕ} (hτ1 : 1 ≤ τ) (hτ2 : τ ≤ rczcpZCZWidth hn ν hν π)
    (hv : ν + 1 ≤ (firstDiffIdx hn π (binVec n x) (binVec n (x + τ))).val)
    {k : ℕ} (hk : 1 ≤ k) :
    ¬ (k * 2 ^ (n - 2) - 2 ^ ν ≤ x ∧ x < k * 2 ^ (n - 2)) ∧
      ¬ (k * 2 ^ (n - 2) ≤ x + τ ∧ x + τ < k * 2 ^ (n - 2) + 2 ^ ν) := by
  let v := firstDiffIdx hn π (binVec n x) (binVec n (x + τ))
  have hmod : x % 2 ^ ν = (x + τ) % 2 ^ ν := by
    apply mod_two_pow_eq_of_forall_lt; intro l hl
    let j : Fin (n - 2) := π.symm ⟨l, by omega⟩
    have hj_lt : j < v := by
      have hjν : j.val < ν := by
        by_contra hge
        have hle := le_apply_of_isPrefixPerm hπ (j := j) (by omega)
        rw [π.apply_symm_apply] at hle; dsimp at hle; omega
      change j.val < v.val; omega
    have heq := eq_of_lt_firstDiffIdx hn π hj_lt; rw [π.apply_symm_apply] at heq
    simpa [binVec_val, embedIdx_val] using congrArg ZMod.val heq
  let p_idx : Fin (n - 2) := π ⟨ν, by omega⟩; let p := p_idx.val
  have hνp : ν ≤ p := le_apply_of_isPrefixPerm hπ (j := ⟨ν, by omega⟩) (le_refl ν)
  have hp_lt : p < n - 2 := p_idx.isLt
  have hτ_bounds : 2 ^ ν ≤ τ ∧ τ ≤ 2 ^ p := by
    have hτ2' : τ ≤ 2 ^ p + 2 ^ ν - 1 := by simpa [rczcpZCZWidth_def, p, p_idx] using hτ2
    have h1 := Nat.div_add_mod' x (2 ^ ν); have h2 := Nat.div_add_mod' (x + τ) (2 ^ ν)
    have hτ_eq : τ = ((x + τ) / 2 ^ ν - x / 2 ^ ν) * 2 ^ ν := by rw [Nat.sub_mul]; omega
    set q := (x + τ) / 2 ^ ν - x / 2 ^ ν
    have hq_pos : 1 ≤ q := by
      by_contra hq0; have : q = 0 := by omega
      rw [this, zero_mul] at hτ_eq; omega
    have hpow : 2 ^ p = 2 ^ (p - ν) * 2 ^ ν := by
      have hp : p = (p - ν) + ν := by omega
      conv_lhs => rw [hp, Nat.pow_add]
    have hq_le : q ≤ 2 ^ (p - ν) := by
      by_contra hgt
      have hge := Nat.mul_le_mul_right (2 ^ ν) (by omega : 2 ^ (p - ν) + 1 ≤ q)
      rw [Nat.add_mul, one_mul, ← hpow, ← hτ_eq] at hge; omega
    exact ⟨by rw [hτ_eq]; exact Nat.le_mul_of_pos_left _ hq_pos,
      by rw [hτ_eq, hpow]; exact Nat.mul_le_mul_right _ hq_le⟩
  have hp_eq : (x / 2 ^ p) % 2 = ((x + τ) / 2 ^ p) % 2 := by
    have hν_lt_v : (⟨ν, by omega⟩ : Fin (n - 2)) < v := by change ν < v.val; omega
    simpa [binVec_val, embedIdx_val, p, p_idx] using
      congrArg ZMod.val (eq_of_lt_firstDiffIdx hn π hν_lt_v)
  let K := k * 2 ^ (n - 3 - p)
  have hK : 1 ≤ K := by
    dsimp [K]; have := Nat.one_le_pow (n - 3 - p) 2 (by decide); nlinarith
  have hM : k * 2 ^ (n - 2) = (2 * K) * 2 ^ p := by
    dsimp [K]; have hn2 : n - 2 = (n - 3 - p) + 1 + p := by omega
    rw [hn2, Nat.pow_add, Nat.pow_succ]; ring
  have hpow_le : 2 ^ ν ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hνp
  have hstraddle : (2 * K) * 2 ^ p - 2 ^ p ≤ x → x < (2 * K) * 2 ^ p →
      (2 * K) * 2 ^ p ≤ x + τ → x + τ < (2 * K) * 2 ^ p + 2 ^ p → False := by
    intro hx1 hx2 hy1 hy2
    have hdx : x / 2 ^ p = 2 * K - 1 := Nat.div_eq_of_lt_le
      (by rw [Nat.sub_mul, one_mul]; omega)
      (by have : (2 * K - 1 + 1) * 2 ^ p = (2 * K) * 2 ^ p := by congr 1; omega
          omega)
    have hdy : (x + τ) / 2 ^ p = 2 * K :=
      Nat.div_eq_of_lt_le hy1 (by simpa [Nat.add_mul, one_mul] using hy2)
    rw [hdx, hdy] at hp_eq; omega
  exact ⟨fun ⟨hx1, hx2⟩ ↦ hstraddle (by omega) (by omega) (by omega) (by omega),
    fun ⟨hy1, hy2⟩ ↦ hstraddle (by omega) (by omega) (by omega) (by omega)⟩

private def activeSet {n : ℕ} (hn : 4 ≤ n) (ν τ : ℕ) : Finset ℕ :=
  (Finset.Ico (rczcpTruncLen n ν) (2 ^ n - rczcpTruncLen n ν - τ)).filter fun x ↦
    binVec n x ⟨n - 1, by omega⟩ = binVec n (x + τ) ⟨n - 1, by omega⟩

private theorem mem_activeSet_iff {n : ℕ} (hn : 4 ≤ n) {ν : ℕ} (hν : ν ≤ n - 3) {τ x : ℕ} :
    x ∈ activeSet hn ν τ ↔
      (2 ^ (n - 2) - 2 ^ ν ≤ x ∧ x + τ < 2 ^ (n - 1)) ∨
        (2 ^ (n - 1) ≤ x ∧ x + τ < 3 * 2 ^ (n - 2) + 2 ^ ν) := by
  unfold activeSet; simp only [Finset.mem_filter, Finset.mem_Ico, rczcpTruncLen_def]
  rcases two_pow_relations hn hν with ⟨hpow_ν, hpow_n2, hpow_n1, hpow_n, hpos⟩
  constructor
  · rintro ⟨⟨hx1, hx2⟩, hlast⟩
    have hval := congrArg ZMod.val hlast; simp only [binVec_val] at hval
    by_cases hlt : x + τ < 2 ^ (n - 1)
    · exact Or.inl ⟨hx1, hlt⟩
    · by_cases hge : 2 ^ (n - 1) ≤ x
      · exact Or.inr ⟨hge, by omega⟩
      · exfalso
        have hx_div : x / 2 ^ (n - 1) = 0 := Nat.div_eq_of_lt (by omega)
        have hy_div : (x + τ) / 2 ^ (n - 1) = 1 :=
          Nat.div_eq_of_lt_le (by simpa using (by omega : 2 ^ (n - 1) ≤ x + τ))
            (by simpa [two_mul] using (by omega : x + τ < 2 * 2 ^ (n - 1)))
        rw [hx_div, hy_div] at hval; norm_num at hval
  · rintro (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
    · refine ⟨⟨hx1, by omega⟩, ?_⟩
      apply ZMod.val_injective; simp only [binVec_val]
      rw [Nat.div_eq_of_lt (by omega : x < 2 ^ (n - 1)), Nat.div_eq_of_lt hx2]
    · refine ⟨⟨by omega, by omega⟩, ?_⟩
      apply ZMod.val_injective; simp only [binVec_val]
      have hx_div : x / 2 ^ (n - 1) = 1 :=
        Nat.div_eq_of_lt_le (by simpa using hx1)
          (by simpa [two_mul] using (by omega : x < 2 * 2 ^ (n - 1)))
      have hy_div : (x + τ) / 2 ^ (n - 1) = 1 :=
        Nat.div_eq_of_lt_le (by simpa using (by omega : 2 ^ (n - 1) ≤ x + τ))
          (by simpa [two_mul] using (by omega : x + τ < 2 * 2 ^ (n - 1)))
      rw [hx_div, hy_div]

private def pairMap {n : ℕ} (hn : 4 ≤ n) (π : Equiv.Perm (Fin (n - 2))) (τ x : ℕ) : ℕ :=
  let v := firstDiffIdx hn π (binVec n x) (binVec n (x + τ))
  if v.val = 0 then 2 ^ n - 1 - (x + τ) else flipBitNat (π ⟨v.val - 1, by omega⟩).val x

private theorem pairMap_mem_activeSet {n : ℕ} (hn : 4 ≤ n) (ν : ℕ) (hν : ν ≤ n - 3)
    (π : Equiv.Perm (Fin (n - 2))) (hπ : IsPrefixPerm ν π)
    {τ x : ℕ} (hτ1 : 1 ≤ τ) (hτ2 : τ ≤ rczcpZCZWidth hn ν hν π) (hx : x ∈ activeSet hn ν τ) :
    pairMap hn π τ x ∈ activeSet hn ν τ := by
  rcases two_pow_relations hn hν with ⟨hpow_ν, hpow_n2, hpow_n1, hpow_n, hpos⟩
  have hpos_ν : 0 < 2 ^ ν := by positivity
  rw [mem_activeSet_iff hn hν] at hx ⊢
  let v := firstDiffIdx hn π (binVec n x) (binVec n (x + τ))
  by_cases hv0 : v.val = 0
  · have hφ : pairMap hn π τ x = 2 ^ n - 1 - (x + τ) := by
      unfold pairMap; dsimp only; exact ite_eq_left_iff.mpr fun h ↦ absurd hv0 h
    rw [hφ]; rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> [right; left] <;> omega
  · have hv_pos : 0 < v.val := Nat.pos_of_ne_zero hv0
    let k₀ : Fin (n - 2) := ⟨v.val - 1, by omega⟩; let b := (π k₀).val
    have hφ : pairMap hn π τ x = flipBitNat b x := by
      unfold pairMap; dsimp only; exact ite_eq_right_iff.mpr fun h ↦ absurd h hv0
    have hb_lt_n2 : b < n - 2 := (π k₀).isLt
    have hb_eq : (x / 2 ^ b) % 2 = ((x + τ) / 2 ^ b) % 2 := by
      have hk₀_lt_v : k₀ < v := by change v.val - 1 < v.val; omega
      simpa [binVec_val, embedIdx_val, b, k₀] using
        congrArg ZMod.val (eq_of_lt_firstDiffIdx hn π hk₀_lt_v)
    have hle_iff : ∀ {m c z}, b < m → (c * 2 ^ m ≤ flipBitNat b z ↔ c * 2 ^ m ≤ z) :=
      fun hbm ↦ by
        rw [← Nat.le_div_iff_mul_le (by positivity), ← Nat.le_div_iff_mul_le (by positivity),
          flipBitNat_div_two_pow_of_gt hbm]
    have hlt_iff : ∀ {m c z}, b < m → (flipBitNat b z < c * 2 ^ m ↔ z < c * 2 ^ m) :=
      fun hbm ↦ by
        rw [← Nat.div_lt_iff_lt_mul (by positivity), ← Nat.div_lt_iff_lt_mul (by positivity),
          flipBitNat_div_two_pow_of_gt hbm]
    rw [hφ, flipBitNat_add_of_mod_eq hb_eq]
    by_cases hlt_ν : v.val - 1 < ν
    · have hb_lt_ν : b < ν := (isPrefixPerm_iff ν π).mp hπ k₀ hlt_ν
      have hc1 : 2 ^ (n - 2) - 2 ^ ν = (2 ^ (n - 2 - ν) - 1) * 2 ^ ν := by
        rw [Nat.sub_mul, one_mul, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have hc2 : 2 ^ (n - 1) = 2 ^ (n - 1 - ν) * 2 ^ ν := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have hc3 : 3 * 2 ^ (n - 2) + 2 ^ ν = (3 * 2 ^ (n - 2 - ν) + 1) * 2 ^ ν := by
        rw [Nat.add_mul, one_mul, mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · left; rw [hc1] at hx1 ⊢; rw [hc2] at hx2 ⊢
        exact ⟨(hle_iff hb_lt_ν).mpr hx1, (hlt_iff hb_lt_ν).mpr hx2⟩
      · right; rw [hc2] at hx1 ⊢; rw [hc3] at hx2 ⊢
        exact ⟨(hle_iff hb_lt_ν).mpr hx1, (hlt_iff hb_lt_ν).mpr hx2⟩
    · have hv_ge : ν + 1 ≤ v.val := by omega
      rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · left
        have hno := (no_boundary_cross_of_lt_firstDiffIdx hn ν hν π hπ hτ1 hτ2 hv_ge
          (k := 1) (by decide)).1
        rw [one_mul] at hno
        have := (hle_iff hb_lt_n2 (c := 1) (z := x)).mpr (by omega)
        have := (hlt_iff hb_lt_n2 (c := 2) (z := x + τ)).mpr (by omega); omega
      · right
        have hno := (no_boundary_cross_of_lt_firstDiffIdx hn ν hν π hπ hτ1 hτ2 hv_ge
          (k := 3) (by decide)).2
        have := (hle_iff hb_lt_n2 (c := 2) (z := x)).mpr (by omega)
        have := (hlt_iff hb_lt_n2 (c := 3) (z := x + τ)).mpr (by omega); omega

private theorem pairMap_properties {n q : ℕ} (hn : 4 ≤ n) (hq : 0 < q) (heven : Even q)
    (ν : ℕ) (hν : ν ≤ n - 3) (π : Equiv.Perm (Fin (n - 2))) (d : Fin n → ZMod q)
    {τ x : ℕ} (hτ1 : 1 ≤ τ) (hτ2 : τ ≤ rczcpZCZWidth hn ν hν π) (hx : x ∈ activeSet hn ν τ) :
    pairMap hn π τ x ≠ x ∧
      pairMap hn π τ (pairMap hn π τ x) = x ∧
      quadTerm hn hq π d (binVec n x) (binVec n (x + τ)) +
        quadTerm hn hq π d (binVec n (pairMap hn π τ x)) (binVec n (pairMap hn π τ x + τ)) = 0 :=
  by
  have hex := exists_pi_diff_of_pos_lt π x hτ1
    (lt_of_le_of_lt hτ2 (rczcpZCZWidth_lt_two_pow hn ν hν π))
  have hx_mem := Finset.mem_filter.mp hx
  have hx_lt : x < 2 ^ n := by have := (Finset.mem_Ico.mp hx_mem.1).2; omega
  have hy_lt : x + τ < 2 ^ n := by have := (Finset.mem_Ico.mp hx_mem.1).2; omega
  let v := firstDiffIdx hn π (binVec n x) (binVec n (x + τ))
  have hcore :
      (∀ l : Fin n,
        ((binVec n (pairMap hn π τ x) l).val : ℤ) - ((binVec n (pairMap hn π τ x + τ) l).val : ℤ) =
          ((binVec n x l).val : ℤ) - ((binVec n (x + τ) l).val : ℤ)) ∧
        pairMap hn π τ (pairMap hn π τ x) = x ∧
        huangQuad hn π (binVec n (pairMap hn π τ x)) -
          huangQuad hn π (binVec n (pairMap hn π τ x + τ)) =
          (huangQuad hn π (binVec n x) - huangQuad hn π (binVec n (x + τ))) + 1 := by
    by_cases hv0 : v.val = 0
    · have hφ : pairMap hn π τ x = 2 ^ n - 1 - (x + τ) := by
        unfold pairMap; dsimp only; exact ite_eq_left_iff.mpr fun h ↦ absurd hv0 h
      have hφ_add : pairMap hn π τ x + τ = 2 ^ n - 1 - x := by rw [hφ]; omega
      have hu' : ∀ l, binVec n (pairMap hn π τ x) l = bitComp (binVec n (x + τ) l) :=
        fun l ↦ by rw [hφ, binVec_sub_one_comp n hy_lt l]
      have hw' : ∀ l, binVec n (pairMap hn π τ x + τ) l = bitComp (binVec n x l) :=
        fun l ↦ by rw [hφ_add, binVec_sub_one_comp n hx_lt l]
      have hsub_zmod : ∀ l, binVec n (pairMap hn π τ x) l - binVec n (pairMap hn π τ x + τ) l =
          binVec n x l - binVec n (x + τ) l :=
        fun l ↦ by rw [hu' l, hw' l, bitComp_def, bitComp_def]; ring
      have hv' : (firstDiffIdx hn π (binVec n (pairMap hn π τ x))
          (binVec n (pairMap hn π τ x + τ))).val = 0 := by
        rw [firstDiffIdx_eq_of_sub_eq hn π hsub_zmod]; exact hv0
      refine ⟨fun l ↦ ?_, ?_, ?_⟩
      · rw [hu' l, hw' l, bitComp_val, bitComp_val]
        have := (binVec n x l).val_lt; have := (binVec n (x + τ) l).val_lt; omega
      · have : pairMap hn π τ (pairMap hn π τ x) = 2 ^ n - 1 - (pairMap hn π τ x + τ) := by
          set y := pairMap hn π τ x
          unfold pairMap; dsimp only; exact ite_eq_left_iff.mpr fun h ↦ absurd hv' h
        rw [this, hφ_add]; omega
      · rw [funext hu', funext hw']
        refine huangQuad_sub_comp_bitComp hn π hx_mem.2 ?_
        have hv_eq : v = ⟨0, by omega⟩ := Fin.ext hv0
        simpa [v, hv_eq] using firstDiffIdx_spec hn π hex
    · have hv_pos : 0 < v.val := Nat.pos_of_ne_zero hv0
      let k₀ : Fin (n - 2) := ⟨v.val - 1, by omega⟩; let b : Fin n := embedIdx (π k₀)
      have hφ : pairMap hn π τ x = flipBitNat b.val x := by
        unfold pairMap; dsimp only; exact ite_eq_right_iff.mpr fun h ↦ absurd h hv0
      have hb_eq : binVec n x b = binVec n (x + τ) b :=
        eq_of_lt_firstDiffIdx hn π (show k₀ < v by change v.val - 1 < v.val; omega)
      have hφ_add : pairMap hn π τ x + τ = flipBitNat b.val (x + τ) := by
        rw [hφ]; exact flipBitNat_add_of_mod_eq (by
          simpa [binVec_val] using congrArg ZMod.val hb_eq)
      have hu' : ∀ l, binVec n (pairMap hn π τ x) l = binVec n x l + singleBitVec b l :=
        fun l ↦ by rw [hφ, binVec_flipBitNat b x l]
      have hw' : ∀ l, binVec n (pairMap hn π τ x + τ) l = binVec n (x + τ) l + singleBitVec b l :=
        fun l ↦ by rw [hφ_add, binVec_flipBitNat b (x + τ) l]
      have hv'_eq : firstDiffIdx hn π (binVec n (pairMap hn π τ x))
          (binVec n (pairMap hn π τ x + τ)) = v :=
        firstDiffIdx_eq_of_sub_eq hn π fun l ↦ by rw [hu' l, hw' l]; ring
      refine ⟨fun l ↦ ?_, ?_, ?_⟩
      · rw [hu' l, hw' l]; unfold singleBitVec
        split_ifs with hlb <;> [ (subst hlb; rw [hb_eq, sub_self, sub_self]); simp only [add_zero] ]
      · have h1 : pairMap hn π τ (pairMap hn π τ x) = flipBitNat b.val (pairMap hn π τ x) := by
          set y := pairMap hn π τ x
          unfold pairMap; dsimp only; simp only [hv'_eq]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hv0
        rw [h1, hφ, flipBitNat_involutive]
      · rw [funext hu', funext hw']; exact huangQuad_sub_add_singleBitVec hn π hx_mem.2 hex hv_pos
  rcases hcore with ⟨hsub_int, hinv, hquad_sub⟩
  have hne : pairMap hn π τ x ≠ x := by
    intro hfix; rw [hfix] at hquad_sub
    have h01 : (0 : ZMod 2) = 1 := by linear_combination hquad_sub
    exact absurd h01 (by decide)
  have hlin : linDiffZMod d (binVec n (pairMap hn π τ x)) (binVec n (pairMap hn π τ x + τ)) =
      linDiffZMod d (binVec n x) (binVec n (x + τ)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hc := congrArg (Int.cast (R := ZMod q)) (hsub_int i)
    simp only [Int.cast_sub, Int.cast_natCast] at hc; rw [hc]
  refine ⟨hne, hinv, ?_⟩
  unfold quadTerm
  rw [hlin, rootOfUnity_half_mul_zmod2_sub_of_add_one hq heven hquad_sub]; ring

/-! ## Section 6: Public Correlation-Cancellation and CZCP Theorems -/

/-- Vanishing of the AACF sum for the truncated general linear-phase pair (`genRCZCPF`,
`genRCZCPG`) at natural-number shifts in the front or tail zero-correlation zone. -/
theorem aacf_sum_genRCZCP_eq_zero_nat {n q : ℕ} (hn : 4 ≤ n) (hq : 0 < q) (heven : Even q)
    (ν : ℕ) (hν : ν ≤ n - 3) (π : Equiv.Perm (Fin (n - 2))) (hπ : IsPrefixPerm ν π)
    (d : Fin n → ZMod q) (d₀ : ZMod q) {τ : ℕ}
    (hτ : (1 ≤ τ ∧ τ ≤ rczcpZCZWidth hn ν hν π) ∨
      ((2 ^ n - 2 * rczcpTruncLen n ν) - rczcpZCZWidth hn ν hν π ≤ τ ∧
        τ < 2 ^ n - 2 * rczcpTruncLen n ν)) :
    zmodAutoCorr hq (gbfTruncSeq (genRCZCPF hn q π d d₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν)) (τ : ℤ) +
      zmodAutoCorr hq (gbfTruncSeq (genRCZCPG hn q π d d₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν)) (τ : ℤ) = 0 := by
  rcases hτ with ⟨hτ1, hτ2⟩ | ⟨hτ1, hτ2⟩
  · have hτ_lt : τ < 2 ^ n - 2 * rczcpTruncLen n ν :=
      lt_of_le_of_lt hτ2 (rczcpZCZWidth_lt_trunc_len hn ν hν π)
    rw [zmodAutoCorr_def, zmodAutoCorr_def, zmodCrossCorr_of_nonneg_fin hq _ _ hτ_lt,
      zmodCrossCorr_of_nonneg_fin hq _ _ hτ_lt, ← Finset.sum_add_distrib]
    set L := rczcpTruncLen n ν
    let term : ℕ → ℂ := fun x ↦
      ((1 : ℂ) + (if binVec n x ⟨n - 1, by omega⟩ = binVec n (x + τ) ⟨n - 1, by omega⟩
          then (1 : ℂ) else -1)) *
        quadTerm hn hq π d (binVec n x) (binVec n (x + τ))
    trans ∑ k : Fin ((2 ^ n - 2 * L) - τ), term (k.val + L)
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [gbfTruncSeq_apply, term]
      rw [rootOfUnity_genRCZCPF_sub hn hq, rootOfUnity_genRCZCPG_sub hn hq heven]
      have hadd : k.val + τ + L = k.val + L + τ := by omega
      rw [hadd]; ring
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ term (k + L)),
      show (2 ^ n - 2 * L) - τ = (2 ^ n - L - τ) - L by omega,
      Finset.sum_congr rfl (fun k _ ↦ by rw [add_comm k L]),
      ← Finset.sum_Ico_eq_sum_range term L (2 ^ n - L - τ)]
    have hfilter : (∑ x ∈ Finset.Ico L (2 ^ n - L - τ), term x) =
        ∑ x ∈ activeSet hn ν τ, (2 : ℂ) * quadTerm hn hq π d (binVec n x) (binVec n (x + τ)) := by
      unfold activeSet; rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ ↦ by dsimp only [term]; split_ifs <;> ring
    have hzero :
        (∑ x ∈ activeSet hn ν τ, quadTerm hn hq π d (binVec n x) (binVec n (x + τ))) = 0 :=
      sum_eq_zero_of_invol (activeSet hn ν τ)
        (fun x ↦ quadTerm hn hq π d (binVec n x) (binVec n (x + τ))) (pairMap hn π τ)
        (fun _ hx ↦ pairMap_mem_activeSet hn ν hν π hπ hτ1 hτ2 hx)
        (fun _ hx ↦ (pairMap_properties hn hq heven ν hν π d hτ1 hτ2 hx).1)
        (fun _ hx ↦ (pairMap_properties hn hq heven ν hν π d hτ1 hτ2 hx).2.1)
        (fun _ hx ↦ (pairMap_properties hn hq heven ν hν π d hτ1 hτ2 hx).2.2)
    rw [hfilter, ← Finset.mul_sum, hzero, mul_zero]
  · rw [zmodAutoCorr_def, zmodAutoCorr_def, zmodCrossCorr_of_nonneg_fin hq _ _ hτ2,
      zmodCrossCorr_of_nonneg_fin hq _ _ hτ2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [gbfTruncSeq_apply]
    rw [rootOfUnity_genRCZCPF_sub hn hq, rootOfUnity_genRCZCPG_sub hn hq heven,
      ite_eq_right_iff.mpr (fun heq ↦ absurd heq (binVec_last_ne_of_tail hn ν hν π hτ1 hτ2 k.isLt))]
    ring

/-- Vanishing of the ACCF sum for the truncated general linear-phase pair (`genRCZCPF`,
`genRCZCPG`) at natural-number shifts in the tail zero-correlation zone. -/
theorem accf_sum_genRCZCP_eq_zero_nat {n q : ℕ} (hn : 4 ≤ n) (hq : 0 < q) (heven : Even q)
    (ν : ℕ) (hν : ν ≤ n - 3) (π : Equiv.Perm (Fin (n - 2)))
    (d : Fin n → ZMod q) (d₀ : ZMod q) {τ : ℕ}
    (hτ : (2 ^ n - 2 * rczcpTruncLen n ν) - rczcpZCZWidth hn ν hν π ≤ τ ∧
      τ < 2 ^ n - 2 * rczcpTruncLen n ν) :
    zmodCrossCorr hq
        (gbfTruncSeq (genRCZCPF hn q π d d₀) (rczcpTruncLen n ν) (two_mul_rczcpTruncLen_le hn hν))
        (gbfTruncSeq (genRCZCPG hn q π d d₀) (rczcpTruncLen n ν) (two_mul_rczcpTruncLen_le hn hν))
        (τ : ℤ) +
      zmodCrossCorr hq
        (gbfTruncSeq (genRCZCPG hn q π d d₀) (rczcpTruncLen n ν) (two_mul_rczcpTruncLen_le hn hν))
        (gbfTruncSeq (genRCZCPF hn q π d d₀) (rczcpTruncLen n ν) (two_mul_rczcpTruncLen_le hn hν))
        (τ : ℤ) = 0 := by
  rw [zmodCrossCorr_of_nonneg_fin hq _ _ hτ.2, zmodCrossCorr_of_nonneg_fin hq _ _ hτ.2,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp only [gbfTruncSeq_apply]
  exact rootOfUnity_genRCZCP_cross_add_eq_zero hn hq heven π d d₀
    (binVec_last_ne_of_tail hn ν hν π hτ.1 hτ.2 k.isLt)

/-- Master CZCP theorem for the general linear-phase $q$-ary GBF pair (`genRCZCPF`, `genRCZCPG`):
for any $n \ge 4$, $\nu \le n - 3$, prefix-preserving permutation $\pi \in S_{n-2}$, even modulus
$q > 0$, linear coefficient vector $d \in \mathbb{Z}_q^n$, and constant $d_0 \in \mathbb{Z}_q$,
truncating `genRCZCPF` and `genRCZCPG` by $L = 2^{n-2} - 2^\nu$ yields a modulated $q$-ary
$(N, Z)$-CZCP of length $N = 2^n - 2L = 2^{n-1} + 2^{\nu+1}$ and ZCZ width
$Z = 2^{\pi(\nu+1)-1} + 2^\nu - 1$. -/
theorem isCrossZComplementaryPair_genRCZCP {n q : ℕ} (hn : 4 ≤ n) (hq : 0 < q) (heven : Even q)
    (ν : ℕ) (hν : ν ≤ n - 3) (π : Equiv.Perm (Fin (n - 2))) (hπ : IsPrefixPerm ν π)
    (d : Fin n → ZMod q) (d₀ : ZMod q) :
    IsCrossZComplementaryPair (2 ^ n - 2 * rczcpTruncLen n ν) (rczcpZCZWidth hn ν hν π)
      (psiQ hq (gbfTruncSeq (genRCZCPF hn q π d d₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν)))
      (psiQ hq (gbfTruncSeq (genRCZCPG hn q π d d₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν))) := by
  rw [isCrossZComplementaryPair_psiQ_iff_nat hq (le_of_lt (rczcpZCZWidth_lt_trunc_len hn ν hν π))]
  exact ⟨fun _ hτ ↦ aacf_sum_genRCZCP_eq_zero_nat hn hq heven ν hν π hπ d d₀ hτ,
    fun _ hτ ↦ accf_sum_genRCZCP_eq_zero_nat hn hq heven ν hν π d d₀ hτ⟩

/-- Vanishing of the AACF sum for the truncated general linear-phase pair (`genRCZCPF`,
`genRCZCPG`) at all integer shifts $\tau \in \mathbb{Z}$ with
$|\tau| \in \mathcal{T}_1 \cup \mathcal{T}_2$. -/
theorem aacf_sum_genRCZCP_eq_zero {n q : ℕ} (hn : 4 ≤ n) (hq : 0 < q) (heven : Even q)
    (ν : ℕ) (hν : ν ≤ n - 3) (π : Equiv.Perm (Fin (n - 2))) (hπ : IsPrefixPerm ν π)
    (d : Fin n → ZMod q) (d₀ : ZMod q) {τ : ℤ}
    (hτ : |τ| ∈ frontZCZ (rczcpZCZWidth hn ν hν π) ∪
      tailZCZ (2 ^ n - 2 * rczcpTruncLen n ν) (rczcpZCZWidth hn ν hν π)) :
    zmodAutoCorr hq (gbfTruncSeq (genRCZCPF hn q π d d₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν)) τ +
      zmodAutoCorr hq (gbfTruncSeq (genRCZCPG hn q π d d₀) (rczcpTruncLen n ν)
        (two_mul_rczcpTruncLen_le hn hν)) τ = 0 :=
  ((isCrossZComplementaryPair_psiQ_iff hq _ _).mp
    (isCrossZComplementaryPair_genRCZCP hn hq heven ν hν π hπ d d₀)).1 τ hτ

/-- Vanishing of the ACCF sum for the truncated general linear-phase pair (`genRCZCPF`,
`genRCZCPG`) at all integer shifts $\tau \in \mathbb{Z}$ with $|\tau| \in \mathcal{T}_2$. -/
theorem accf_sum_genRCZCP_eq_zero {n q : ℕ} (hn : 4 ≤ n) (hq : 0 < q) (heven : Even q)
    (ν : ℕ) (hν : ν ≤ n - 3) (π : Equiv.Perm (Fin (n - 2))) (hπ : IsPrefixPerm ν π)
    (d : Fin n → ZMod q) (d₀ : ZMod q) {τ : ℤ}
    (hτ : |τ| ∈ tailZCZ (2 ^ n - 2 * rczcpTruncLen n ν) (rczcpZCZWidth hn ν hν π)) :
    zmodCrossCorr hq
        (gbfTruncSeq (genRCZCPF hn q π d d₀) (rczcpTruncLen n ν) (two_mul_rczcpTruncLen_le hn hν))
        (gbfTruncSeq (genRCZCPG hn q π d d₀) (rczcpTruncLen n ν) (two_mul_rczcpTruncLen_le hn hν))
        τ +
      zmodCrossCorr hq
        (gbfTruncSeq (genRCZCPG hn q π d d₀) (rczcpTruncLen n ν) (two_mul_rczcpTruncLen_le hn hν))
        (gbfTruncSeq (genRCZCPF hn q π d d₀) (rczcpTruncLen n ν) (two_mul_rczcpTruncLen_le hn hν))
        τ = 0 :=
  ((isCrossZComplementaryPair_psiQ_iff hq _ _).mp
    (isCrossZComplementaryPair_genRCZCP hn hq heven ν hν π hπ d d₀)).2 τ hτ

end Papers.arxiv_2308_06687
