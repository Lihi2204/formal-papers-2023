module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "On the characters of a
   certain series of N=4 superconformal modules", arXiv:2301.04028,
   https://arxiv.org/abs/2301.04028. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Lie.AffineA11.AffineA11
public import PaperLib.Algebra.Lie.AffineA11.AffineA11Loop
public import PaperLib.Algebra.Vertex.SmallN4Module
public import PaperLib.NumberTheory.ModularForms.JacobiTheta.AppellLerch
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Formal Disproof of Verbatim Proposition 5.1 `2)(iv)` (`arXiv:2301.04028v2`)

Proves the rigorous series-bound counterexample strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) to verbatim Proposition 5.1 `2)(iv)`
(`main.tex:1909–1917`), where superscript $[1, m_2 + 1]$ is
printed instead of $[m, m_2 + 1]$, refuted at $(M, m, m_2, k_1, k_2) = (2, 3, 0, 1, 0)$
($\heartsuit = \mathrm{IV}$) and $(\tau, z) = (i/4, -i/16) \in \mathcal{S}_{N=4}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_04028

open Complex ModularForm PaperLib.Algebra.Lie.AffineA11 PaperLib.Algebra.Vertex.SmallN4
open scoped Real ModularForm

private lemma hasSum_one_half_pow_natAbs :
    HasSum (fun j : ℤ ↦ (1 / 2 : ℝ) ^ j.natAbs) 3 := by
  let f₁ : ℤ → ℝ := fun j ↦ if 0 ≤ j then (1 / 2 : ℝ) ^ j.natAbs else 0
  let f₂ : ℤ → ℝ := fun j ↦ if j < 0 then (1 / 2 : ℝ) ^ j.natAbs else 0
  have hgeo : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) 2 := by
    convert hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) using 1
    norm_num
  have hf₁ : HasSum f₁ 2 := by
    refine (Function.Injective.hasSum_iff Int.ofNat_injective ?_).mp
      (hgeo.congr_fun fun n ↦ by simp [f₁])
    intro x hx
    have hneg : x < 0 := by
      by_contra hge
      refine hx ⟨x.toNat, ?_⟩
      change (x.toNat : ℤ) = x; exact Int.toNat_of_nonneg (Int.not_lt.mp hge)
    simp [f₁, not_le.mpr hneg]
  have hf₂ : HasSum f₂ 1 := by
    refine (Function.Injective.hasSum_iff (f := f₂) (g := Int.negSucc)
      (fun _ _ h ↦ Int.negSucc.inj h) ?_).mp ?_
    · intro x hx
      have hnn : 0 ≤ x := by
        by_contra hlt
        refine hx ⟨(-x - 1).toNat, ?_⟩
        have : x < 0 := Int.not_le.mp hlt
        rw [Int.negSucc_eq, Int.toNat_of_nonneg (by omega)]; ring
      simp [f₂, not_lt.mpr hnn]
    · refine ((hgeo.mul_left (1 / 2)).congr_fun fun n ↦ ?_).trans_eq (by norm_num)
      have hlt : Int.negSucc n < 0 := Int.negSucc_lt_zero n
      dsimp [f₂]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), pow_succ']
  refine (hf₁.add hf₂).congr_fun (fun j ↦ ?_) |>.trans_eq (by norm_num)
  by_cases hj : 0 ≤ j
  · simp [f₁, f₂, hj, not_lt.mpr hj]
  · simp [f₁, f₂, hj, lt_of_not_ge hj]

private lemma abs_tsum_sub_Icc_one_le {f : ℤ → ℝ} (hf : Summable fun j : ℤ ↦ |f j|)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ j : ℤ, 2 ≤ j.natAbs → |f j| ≤ C * (1 / 2 : ℝ) ^ j.natAbs) :
    |(∑' j : ℤ, f j) - (f (-1) + f 0 + f 1)| ≤ 3 * C := by
  let s : Finset ℤ := {-1, 0, 1}
  let p : ℤ → Prop := fun x ↦ x ∈ (s : Set ℤ)ᶜ
  have hG : HasSum (fun j : ℤ ↦ C * (1 / 2 : ℝ) ^ j.natAbs) (3 * C) := by
    simpa [mul_comm] using hasSum_one_half_pow_natAbs.mul_left C
  have hf_sum : Summable f :=
    (show Summable fun j : ℤ ↦ ‖f j‖ by simpa [Real.norm_eq_abs] using hf).of_norm
  have hsplit := hf_sum.sum_add_tsum_compl (s := s)
  rw [show ∑ j ∈ s, f j = f (-1) + f 0 + f 1 by simp [s, add_assoc]] at hsplit
  rw [sub_eq_of_eq_add' hsplit.symm]
  have hf_abs : Summable fun x : ↥(s : Set ℤ)ᶜ ↦ |f x| := hf.subtype p
  have hf_norm : Summable fun x : ↥(s : Set ℤ)ᶜ ↦ ‖f x‖ :=
    hf_abs.congr fun x ↦ (Real.norm_eq_abs (f x)).symm
  have hnorm_le : |∑' x : ↥(s : Set ℤ)ᶜ, f x| ≤ ∑' x : ↥(s : Set ℤ)ᶜ, |f x| := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hf_norm
  have htail_le : ∑' x : ↥(s : Set ℤ)ᶜ, |f x| ≤
      ∑' x : ↥(s : Set ℤ)ᶜ, C * (1 / 2 : ℝ) ^ (x : ℤ).natAbs := by
    refine Summable.tsum_le_tsum (fun x ↦ hbound x ?_) hf_abs (hG.summable.subtype p)
    have hx : (x : ℤ) ∉ s := x.2
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx; omega
  have hcompl_le : ∑' x : ↥(s : Set ℤ)ᶜ, C * (1 / 2 : ℝ) ^ (x : ℤ).natAbs ≤ 3 * C := by
    have hsG := hG.summable.sum_add_tsum_compl (s := s)
    rw [hG.tsum_eq] at hsG
    have hnn : 0 ≤ ∑ j ∈ s, C * (1 / 2 : ℝ) ^ j.natAbs :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  exact hnorm_le.trans (htail_le.trans hcompl_le)

private def e8 : ℝ := Real.exp (π / 8)
private def e4 : ℝ := Real.exp (π / 4)
private lemma e8_pos : 0 < e8 := Real.exp_pos _
private lemma e4_pos : 0 < e4 := Real.exp_pos _
private lemma e8_zpow_pos (k : ℤ) : 0 < e8 ^ k := zpow_pos e8_pos k

private lemma e4_eq_e8_sq : e4 = e8 ^ 2 := by
  dsimp [e4, e8]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

private lemma e8_gt : (37 / 25 : ℝ) < e8 := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (31415 / 80000 : ℝ)) (by norm_num) 5
  have hexp : Real.exp (31415 / 80000 : ℝ) ≤ e8 :=
    Real.exp_le_exp.mpr (by linarith [Real.pi_gt_d4])
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial] at hsum
  norm_num at hsum; linarith

private lemma e8_lt : e8 < (741 / 500 : ℝ) := by
  have hexp : e8 ≤ Real.exp (31416 / 80000 : ℝ) :=
    Real.exp_le_exp.mpr (by linarith [Real.pi_lt_d4])
  have hbd := Real.exp_bound' (x := (31416 / 80000 : ℝ)) (by norm_num) (by norm_num)
    (n := 5) (by decide)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial] at hbd
  norm_num at hbd; linarith

private lemma e4_gt : (219 / 100 : ℝ) < e4 := by
  rw [e4_eq_e8_sq]; have h1 := e8_gt; nlinarith

private lemma exp_neg_pi_div_four_lt_half : Real.exp (-(π / 4)) < 1 / 2 := by
  rw [Real.exp_neg, one_div]
  exact (inv_lt_inv₀ e4_pos (by norm_num)).mpr (lt_trans (by norm_num) e4_gt)

private lemma exp_neg_pi_div_four_mul_nat_le (n : ℕ) :
    Real.exp (-(π / 4) * (n : ℝ)) ≤ (1 / 2 : ℝ) ^ n := by
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_pi_div_four_lt_half.le n

private lemma exp_int_mul_pi_div_eight (k : ℤ) :
    Real.exp ((k : ℝ) * (π / 8)) = e8 ^ k := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simp [e8, Real.exp_nat_mul]
  · simp [e8, Real.exp_neg, Real.exp_nat_mul, zpow_neg]

private lemma e8_neg_pow_le_half_pow (k : ℕ) {a : ℕ} (ha : 2 * k ≤ a) :
    e8 ^ (-(a : ℤ)) ≤ (1 / 2 : ℝ) ^ k := by
  have h1 : e8 ^ (-(a : ℤ)) ≤ e8 ^ (-((2 * k : ℕ) : ℤ)) :=
    zpow_le_zpow_right₀ (by linarith only [e8_gt]) (by omega)
  have h2 : e8 ^ (-((2 * k : ℕ) : ℤ)) = (e8 ^ (-2 : ℤ)) ^ k := by
    rw [show -((2 * k : ℕ) : ℤ) = (-2 : ℤ) * (k : ℤ) by omega, zpow_mul, zpow_natCast]
  have h3 : e8 ^ (-2 : ℤ) ≤ 1 / 2 := by
    rw [← exp_int_mul_pi_div_eight (-2),
      show ((-2 : ℤ) : ℝ) * (π / 8) = -(π / 4) by push_cast; ring]
    exact exp_neg_pi_div_four_lt_half.le
  exact h1.trans (h2 ▸ pow_le_pow_left₀ (e8_zpow_pos (-2)).le h3 k)

private lemma e8_inv_le : e8 ^ (-1 : ℤ) ≤ (25 / 37 : ℝ) := by
  rw [zpow_neg, zpow_one, show (25 / 37 : ℝ) = (37 / 25 : ℝ)⁻¹ by norm_num]
  exact (inv_le_inv₀ e8_pos (by norm_num)).mpr e8_gt.le

private lemma exp_le_half_pow18_mul {E : ℝ} {n : ℕ} (hE : 36 + 2 * (n : ℝ) ≤ E) :
    Real.exp (-(π / 8) * E) ≤ (1 / 2 : ℝ) ^ 18 * (1 / 2 : ℝ) ^ n := by
  have hpi : 0 < π := Real.pi_pos
  have h1 : -(π / 8) * E ≤ -(π / 4) * ((18 : ℕ) : ℝ) + -(π / 4) * (n : ℝ) := by nlinarith
  calc Real.exp (-(π / 8) * E)
      ≤ Real.exp (-(π / 4) * ((18 : ℕ) : ℝ) + -(π / 4) * (n : ℝ)) := Real.exp_le_exp.mpr h1
    _ = Real.exp (-(π / 4) * ((18 : ℕ) : ℝ)) * Real.exp (-(π / 4) * (n : ℝ)) := Real.exp_add _ _
    _ ≤ (1 / 2 : ℝ) ^ 18 * (1 / 2 : ℝ) ^ n :=
        mul_le_mul (exp_neg_pi_div_four_mul_nat_le 18) (exp_neg_pi_div_four_mul_nat_le n)
          (Real.exp_pos _).le (by positivity)

/-! ### Disproof of Verbatim Proposition 5.1 `2)(iv)` (`main.tex:1915`, `[1, m_2 + 1]`) -/

/-- Joint non-vacuity witness for Proposition 5.1 `2)(iv)` (`main.tex:1909–1917`):
$(M, m, m_2, k_1, k_2) = (2, 3, 0, 1, 0)$ for $\heartsuit = \mathrm{IV}$ (`2k₁ + k₂ = 2 ≤ 2`,
$\gcd(2, 3) = 1$, $0 \le m_2 \le m$) and $(\tau, z) = (i/4, -i/16) \in \mathcal{S}_{N=4}$. -/
theorem erratum_prop_5_1_2_iv_witness :
    0 < (2 : ℕ) ∧ 0 < (3 : ℕ) ∧ Nat.Coprime 2 3 ∧ (0 : ℕ) ≤ 3 ∧
      AdmissibleType.IV.paramRange 2 1 0 ∧ InSmallN4Strip (I / 4) (-I / 16) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · simp [AdmissibleType.paramRange_def]
  · rw [inSmallN4Strip_iff]; simp; norm_num

private def termB (m c₁ c₀ : ℝ) (j : ℤ) : ℝ :=
  Real.exp (-(π / 8) * (8 * m * (j : ℝ) ^ 2 + (8 - 2 * c₁ * m) * j + c₀)) /
    (1 - Real.exp (-(π / 8) * (8 * (j : ℝ) + c₀))) ^ 2

private lemma termB_nonneg (m c₁ c₀ : ℝ) (j : ℤ) : 0 ≤ termB m c₁ c₀ j := by
  dsimp [termB]; positivity

private lemma appellA11Term1_B_eq (m : ℝ) (j : ℤ) :
    appellA11Term1 m 1 (I / 2) (I / 16) (-3 * I / 16) j = (termB m 1 1 j : ℂ) := by
  rw [appellA11Term1_def]
  have hnum :
      2 * π * I * (m * (j : ℂ) * (I / 16 + -3 * I / 16) + ((1 : ℝ) : ℂ) * (I / 16)) +
          2 * π * I * (m * (j : ℂ) ^ 2 + ((1 : ℝ) : ℂ) * j) * (I / 2) =
        ((-(π / 8) * (8 * m * (j : ℝ) ^ 2 + (8 - 2 * 1 * m) * j + 1) : ℝ) : ℂ) := by
    push_cast
    calc _ = (2 * π * (m * (j : ℂ) * (-2 / 16) + 1 / 16 + (m * (j : ℂ) ^ 2 + j) / 2)) *
          (I * I) := by ring
      _ = _ := by rw [I_mul_I]; ring
  have hden :
      2 * π * I * (I / 16 + (j : ℂ) * (I / 2)) =
        ((-(π / 8) * (8 * (j : ℝ) + 1) : ℝ) : ℂ) := by
    push_cast
    calc _ = (2 * π * (1 / 16 + (j : ℂ) / 2)) * (I * I) := by ring
      _ = _ := by rw [I_mul_I]; ring
  rw [hnum, hden, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
  simp only [termB]; push_cast; rfl

private lemma appellA11Term2_B_eq (m : ℝ) (j : ℤ) :
    appellA11Term2 m 1 (I / 2) (I / 16) (-3 * I / 16) j = (termB m (-1) 3 j : ℂ) := by
  rw [appellA11Term2_def]
  have hnum :
      2 * π * I * (-m * (j : ℂ) * (I / 16 + -3 * I / 16) - ((1 : ℝ) : ℂ) * (-3 * I / 16)) +
          2 * π * I * (m * (j : ℂ) ^ 2 + ((1 : ℝ) : ℂ) * j) * (I / 2) =
        ((-(π / 8) * (8 * m * (j : ℝ) ^ 2 + (8 - 2 * (-1) * m) * j + 3) : ℝ) : ℂ) := by
    push_cast
    calc _ = (2 * π * (-m * (j : ℂ) * (-2 / 16) + 3 / 16 + (m * (j : ℂ) ^ 2 + j) / 2)) *
          (I * I) := by ring
      _ = _ := by rw [I_mul_I]; ring
  have hden :
      2 * π * I * (-(-3 * I / 16) + (j : ℂ) * (I / 2)) =
        ((-(π / 8) * (8 * (j : ℝ) + 3) : ℝ) : ℂ) := by
    push_cast
    calc _ = (2 * π * (3 / 16 + (j : ℂ) / 2)) * (I * I) := by ring
      _ = _ := by rw [I_mul_I]; ring
  rw [hnum, hden, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
  simp only [termB]; push_cast; rfl

private lemma termB_tail_le {m : ℝ} (hm : m = 1 ∨ m = 3) {c₁ : ℝ} {c₀N : ℕ}
    (hc : (c₁ = 1 ∧ c₀N = 1) ∨ (c₁ = -1 ∧ c₀N = 3)) {j : ℤ} (hj : 2 ≤ j.natAbs) :
    |termB m c₁ (c₀N : ℝ) j| ≤ 4 * (1 / 2 : ℝ) ^ 18 * (1 / 2 : ℝ) ^ j.natAbs := by
  rw [abs_of_nonneg (termB_nonneg m c₁ _ j)]; dsimp [termB]
  rcases Int.eq_nat_or_neg j with ⟨n, rfl | rfl⟩
  · have hn : 2 ≤ n := by simpa using hj
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hexp_d : Real.exp (-(π / 8) * (8 * (n : ℝ) + c₀N)) ≤ 1 / 2 := by
      have hle : -(π / 8) * (8 * (n : ℝ) + c₀N) ≤ -(π / 4) := by
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith [Real.pi_gt_three]
      exact (Real.exp_le_exp.mpr hle).trans exp_neg_pi_div_four_lt_half.le
    have hden_ge : (1 / 4 : ℝ) ≤ (1 - Real.exp (-(π / 8) * (8 * (n : ℝ) + c₀N))) ^ 2 := by
      have h1 : (1 / 2 : ℝ) ≤ 1 - Real.exp (-(π / 8) * (8 * (n : ℝ) + c₀N)) := by linarith
      nlinarith only [h1]
    have hnum_le : Real.exp (-(π / 8) * (8 * m * (n : ℝ) ^ 2 + (8 - 2 * c₁ * m) * n + c₀N)) ≤
        (1 / 2 : ℝ) ^ 18 * (1 / 2 : ℝ) ^ n := by
      refine exp_le_half_pow18_mul ?_
      rcases hm with rfl | rfl <;> rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num <;>
        nlinarith
    have hdiv :
        Real.exp (-(π / 8) * (8 * m * (n : ℝ) ^ 2 + (8 - 2 * c₁ * m) * n + c₀N)) /
            (1 - Real.exp (-(π / 8) * (8 * (n : ℝ) + c₀N))) ^ 2 ≤
          4 * Real.exp (-(π / 8) * (8 * m * (n : ℝ) ^ 2 + (8 - 2 * c₁ * m) * n + c₀N)) :=
      (div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) hden_ge).trans_eq (by ring)
    simp only [Int.cast_natCast, Int.natAbs_natCast]
    calc Real.exp (-(π / 8) * (8 * m * (n : ℝ) ^ 2 + (8 - 2 * c₁ * m) * n + c₀N)) /
          (1 - Real.exp (-(π / 8) * (8 * (n : ℝ) + c₀N))) ^ 2
        ≤ 4 * Real.exp (-(π / 8) * (8 * m * (n : ℝ) ^ 2 + (8 - 2 * c₁ * m) * n + c₀N)) := hdiv
      _ ≤ 4 * ((1 / 2 : ℝ) ^ 18 * (1 / 2 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left hnum_le (by norm_num)
      _ = 4 * (1 / 2 : ℝ) ^ 18 * (1 / 2 : ℝ) ^ n := by ring
  · have hn : 2 ≤ n := by simpa using hj
    have hc_le : c₀N ≤ 3 := by rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hpow_ge : (2 : ℝ) ≤ e8 ^ (8 * n - c₀N) := by
      have hle : e8 ^ 2 ≤ e8 ^ (8 * n - c₀N) :=
        pow_le_pow_right₀ (by linarith [e8_gt]) (by omega)
      have he2 : (2 : ℝ) < e8 ^ 2 := by rw [← e4_eq_e8_sq]; linarith [e4_gt]
      linarith
    have heq_d : Real.exp (-(π / 8) * (8 * (-(n : ℝ)) + c₀N)) = e8 ^ (8 * n - c₀N) := by
      have hex : -(π / 8) * (8 * (-(n : ℝ)) + c₀N) = ((8 * n - c₀N : ℕ) : ℝ) * (π / 8) := by
        rw [Nat.cast_sub (by omega : c₀N ≤ 8 * n)]; push_cast; ring
      rw [hex, Real.exp_nat_mul]; rfl
    have hden_ge : (1 / 4 : ℝ) * (e8 ^ (8 * n - c₀N)) ^ 2 ≤
        (1 - Real.exp (-(π / 8) * (8 * (-(n : ℝ)) + c₀N))) ^ 2 := by
      rw [heq_d]
      have h1 : (1 / 2 : ℝ) * e8 ^ (8 * n - c₀N) ≤ e8 ^ (8 * n - c₀N) - 1 := by linarith
      calc (1 / 4 : ℝ) * (e8 ^ (8 * n - c₀N)) ^ 2 = ((1 / 2 : ℝ) * e8 ^ (8 * n - c₀N)) ^ 2 := by
            ring
        _ ≤ (e8 ^ (8 * n - c₀N) - 1) ^ 2 := by nlinarith only [h1]
        _ = (1 - e8 ^ (8 * n - c₀N)) ^ 2 := by ring
    have he8_sq : (e8 ^ (8 * n - c₀N)) ^ 2 =
        Real.exp ((2 * (8 * n - c₀N : ℕ) : ℝ) * (π / 8)) := by
      dsimp [e8]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hbound :
        Real.exp (-(π / 8) * (8 * m * (-(n : ℝ)) ^ 2 + (8 - 2 * c₁ * m) * (-(n : ℝ)) + c₀N +
            2 * ((8 * n - c₀N : ℕ) : ℝ))) ≤ (1 / 2 : ℝ) ^ 18 * (1 / 2 : ℝ) ^ n := by
      refine exp_le_half_pow18_mul ?_
      rw [Nat.cast_sub (by omega : c₀N ≤ 8 * n)]
      have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
      rcases hm with rfl | rfl <;> rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast <;>
        nlinarith
    simp only [Int.cast_neg, Int.cast_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    calc Real.exp (-(π / 8) * (8 * m * (-(n : ℝ)) ^ 2 + (8 - 2 * c₁ * m) * (-(n : ℝ)) + c₀N)) /
          (1 - Real.exp (-(π / 8) * (8 * (-(n : ℝ)) + c₀N))) ^ 2
        ≤ Real.exp (-(π / 8) * (8 * m * (-(n : ℝ)) ^ 2 + (8 - 2 * c₁ * m) * (-(n : ℝ)) + c₀N)) /
            ((1 / 4 : ℝ) * (e8 ^ (8 * n - c₀N)) ^ 2) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hden_ge
      _ = 4 * (Real.exp (-(π / 8) * (8 * m * (-(n : ℝ)) ^ 2 +
              (8 - 2 * c₁ * m) * (-(n : ℝ)) + c₀N)) *
            (Real.exp ((2 * (8 * n - c₀N : ℕ) : ℝ) * (π / 8)))⁻¹) := by rw [he8_sq]; ring
      _ = 4 * Real.exp (-(π / 8) * (8 * m * (-(n : ℝ)) ^ 2 +
            (8 - 2 * c₁ * m) * (-(n : ℝ)) + c₀N + 2 * ((8 * n - c₀N : ℕ) : ℝ))) := by
          rw [← Real.exp_neg, ← Real.exp_add]; congr 2; ring
      _ ≤ 4 * ((1 / 2 : ℝ) ^ 18 * (1 / 2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hbound (by norm_num)
      _ = 4 * (1 / 2 : ℝ) ^ 18 * (1 / 2 : ℝ) ^ n := by ring

private lemma appellA11Phi_B_re (m : ℝ) (hm : 0 < m) :
    (appellA11Phi m 1 (I / 2) (I / 16) (-3 * I / 16) 0).re =
      (∑' j : ℤ, termB m 1 1 j) - ∑' j : ℤ, termB m (-1) 3 j := by
  have htau : 0 < (I / 2 : ℂ).im := by simp
  have hs1 := summable_appellA11Term1 hm htau 1 (I / 16) (-3 * I / 16)
  have hs2 := summable_appellA11Term2 hm htau 1 (I / 16) (-3 * I / 16)
  rw [appellA11Phi_def, appellA11Phi1_def, appellA11Phi2_def, mul_zero, Complex.exp_zero,
    one_mul, one_mul, Complex.sub_re]
  have hr1 : (∑' j : ℤ, appellA11Term1 m 1 (I / 2) (I / 16) (-3 * I / 16) j).re =
      ∑' j : ℤ, termB m 1 1 j := by
    have hm1 := Complex.reCLM.map_tsum hs1
    simp only [Complex.reCLM_apply] at hm1; rw [hm1]
    exact tsum_congr fun j ↦ by rw [appellA11Term1_B_eq, Complex.ofReal_re]
  have hr2 : (∑' j : ℤ, appellA11Term2 m 1 (I / 2) (I / 16) (-3 * I / 16) j).re =
      ∑' j : ℤ, termB m (-1) 3 j := by
    have hm2 := Complex.reCLM.map_tsum hs2
    simp only [Complex.reCLM_apply] at hm2; rw [hm2]
    exact tsum_congr fun j ↦ by rw [appellA11Term2_B_eq, Complex.ofReal_re]
  rw [hr1, hr2]

private lemma summable_term1B_abs {m : ℝ} (hm : 0 < m) :
    Summable fun j : ℤ ↦ |termB m 1 1 j| :=
  (summable_norm_appellA11Term1 hm (by simp : 0 < (I / 2 : ℂ).im) 1 (I / 16) (-3 * I / 16)).congr
    fun j ↦ by rw [appellA11Term1_B_eq, Complex.norm_real, Real.norm_eq_abs]

private lemma summable_term2B_abs {m : ℝ} (hm : 0 < m) :
    Summable fun j : ℤ ↦ |termB m (-1) 3 j| :=
  (summable_norm_appellA11Term2 hm (by simp : 0 < (I / 2 : ℂ).im) 1 (I / 16) (-3 * I / 16)).congr
    fun j ↦ by rw [appellA11Term2_B_eq, Complex.norm_real, Real.norm_eq_abs]

private lemma termB_eq_e8 (m c₁ c₀ : ℝ) (j a b : ℤ)
    (ha : -(8 * m * (j : ℝ) ^ 2 + (8 - 2 * c₁ * m) * j + c₀) = (a : ℝ))
    (hb : -(8 * (j : ℝ) + c₀) = (b : ℝ)) :
    termB m c₁ c₀ j = e8 ^ a / (1 - e8 ^ b) ^ 2 := by
  dsimp [termB]
  rw [← exp_int_mul_pi_div_eight a, ← exp_int_mul_pi_div_eight b, ← ha, ← hb,
    show -(π / 8) * (8 * m * (j : ℝ) ^ 2 + (8 - 2 * c₁ * m) * j + c₀) =
      -(8 * m * (j : ℝ) ^ 2 + (8 - 2 * c₁ * m) * j + c₀) * (π / 8) by ring,
    show -(π / 8) * (8 * (j : ℝ) + c₀) = -(8 * (j : ℝ) + c₀) * (π / 8) by ring]

private lemma termB_1_1_1_0_gt : (6 : ℝ) < termB 1 1 1 0 := by
  rw [termB_eq_e8 _ _ _ 0 (-1) (-1) (by norm_num) (by norm_num), zpow_neg, zpow_one]
  have hnum : (500 / 741 : ℝ) < e8⁻¹ := by
    rw [show (500 / 741 : ℝ) = (741 / 500 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (by norm_num) e8_pos).mpr e8_lt
  have hden_pos : 0 < 1 - e8⁻¹ := by
    have : e8⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith only [e8_gt]); linarith only [this]
  have hden_le : (1 - e8⁻¹) ^ 2 ≤ (1 - 500 / 741 : ℝ) ^ 2 := by
    have : 1 - e8⁻¹ ≤ 1 - 500 / 741 := by linarith only [hnum]
    nlinarith only [this, hden_pos]
  have hdiv := div_lt_div₀ hnum hden_le (inv_nonneg.mpr e8_pos.le) (pow_pos hden_pos 2)
  linarith only [hdiv, show (6 : ℝ) < (500 / 741 : ℝ) / (1 - 500 / 741 : ℝ) ^ 2 by norm_num]

private lemma termB_1_neg1_3_0_lt : termB 1 (-1) 3 0 < (7 / 10 : ℝ) := by
  rw [termB_eq_e8 _ _ _ 0 (-3) (-3) (by norm_num) (by norm_num)]
  have ha : e8 ^ (-3 : ℤ) ≤ (25 / 37 : ℝ) ^ 3 := by
    rw [show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_natCast, ← inv_pow,
      show (25 / 37 : ℝ) = (37 / 25 : ℝ)⁻¹ by norm_num]
    exact pow_le_pow_left₀ (inv_nonneg.mpr e8_pos.le)
      ((inv_le_inv₀ e8_pos (by norm_num)).mpr e8_gt.le) 3
  have hden : (1 - (25 / 37 : ℝ) ^ 3) ^ 2 ≤ (1 - e8 ^ (-3 : ℤ)) ^ 2 := by
    have h1 : 1 - (25 / 37 : ℝ) ^ 3 ≤ 1 - e8 ^ (-3 : ℤ) := by linarith only [ha]
    have h2 : 0 < 1 - (25 / 37 : ℝ) ^ 3 := by norm_num
    nlinarith only [h1, h2]
  have hdiv := div_le_div₀ (by norm_num) ha (by linarith only [ha]) hden
  linarith only [hdiv, show (25 / 37 : ℝ) ^ 3 / (1 - (25 / 37 : ℝ) ^ 3) ^ 2 < 7 / 10 by norm_num]

private lemma termB_1_1_1_neg1_lt : termB 1 1 1 (-1) < 2 / 1000 := by
  rw [termB_eq_e8 _ _ _ (-1) (-3) 7 (by norm_num) (by norm_num)]
  have ha : e8 ^ (-3 : ℤ) ≤ (25 / 74 : ℝ) := by
    have h1 : e8 ^ (-2 : ℤ) ≤ (1 / 2 : ℝ) :=
      (e8_neg_pow_le_half_pow 1 (a := 2) (by decide)).trans_eq (pow_one _)
    rw [show (-3 : ℤ) = -2 + (-1 : ℤ) by norm_num, zpow_add₀ (by linarith only [e8_gt] : e8 ≠ 0)]
    exact (mul_le_mul h1 e8_inv_le (e8_zpow_pos _).le (by norm_num)).trans_eq (by norm_num)
  have hb : (15 : ℝ) ≤ e8 ^ (7 : ℤ) := by
    rw [show e8 ^ (7 : ℤ) = e4 ^ 3 * e8 by
      rw [e4_eq_e8_sq, show (7 : ℤ) = (7 : ℕ) by rfl, zpow_natCast]; ring]
    have h3 : (219 / 100 : ℝ) ^ 3 < e4 ^ 3 := pow_lt_pow_left₀ e4_gt (by norm_num) (by decide)
    have hmul := mul_lt_mul h3 e8_gt.le (by norm_num : (0 : ℝ) < 37 / 25) (pow_pos e4_pos 3).le
    linarith only [hmul, show (15 : ℝ) ≤ (219 / 100 : ℝ) ^ 3 * (37 / 25) by norm_num]
  have hden : (196 : ℝ) ≤ (1 - e8 ^ (7 : ℤ)) ^ 2 := by
    have h1 : (14 : ℝ) ≤ e8 ^ (7 : ℤ) - 1 := by linarith only [hb]
    nlinarith only [h1]
  have hdiv := div_le_div₀ (by norm_num) ha (by linarith only [hb]) hden
  linarith only [hdiv, show (25 / 74 : ℝ) / 196 < 2 / 1000 by norm_num]

private lemma termB_1_1_1_1_lt : termB 1 1 1 1 < 7 / 1000 := by
  rw [termB_eq_e8 _ _ _ 1 (-15) (-9) (by norm_num) (by norm_num)]
  have ha : e8 ^ (-15 : ℤ) ≤ (25 / 4736 : ℝ) := by
    have h14 := e8_neg_pow_le_half_pow 7 (a := 14) (by decide)
    rw [show (-15 : ℤ) = -14 + (-1 : ℤ) by norm_num, zpow_add₀ (by linarith only [e8_gt] : e8 ≠ 0)]
    exact (mul_le_mul h14 e8_inv_le (e8_zpow_pos _).le (by norm_num)).trans_eq (by norm_num)
  have hb : e8 ^ (-9 : ℤ) ≤ (1 / 16 : ℝ) :=
    (e8_neg_pow_le_half_pow 4 (a := 9) (by decide)).trans_eq (by norm_num)
  have hden : (225 / 256 : ℝ) ≤ (1 - e8 ^ (-9 : ℤ)) ^ 2 := by
    have h1 : (15 / 16 : ℝ) ≤ 1 - e8 ^ (-9 : ℤ) := by linarith only [hb]
    nlinarith only [h1]
  have hdiv := div_le_div₀ (by norm_num) ha (by linarith only [hb]) hden
  linarith only [hdiv, show (25 / 4736 : ℝ) / (225 / 256) < 7 / 1000 by norm_num]

private lemma termB_1_neg1_3_neg1_bounds :
    (17 / 1000 : ℝ) < termB 1 (-1) 3 (-1) ∧ termB 1 (-1) 3 (-1) < 1 / 10 := by
  have heq := termB_eq_e8 1 (-1) 3 (-1) (-1) 5 (by norm_num) (by norm_num)
  constructor
  · rw [heq, zpow_neg, zpow_one, show (5 : ℤ) = (5 : ℕ) by rfl, zpow_natCast]
    have hnum : (741 / 500 : ℝ)⁻¹ < e8⁻¹ := (inv_lt_inv₀ (by norm_num) e8_pos).mpr e8_lt
    have h5 : e8 ^ 5 < (741 / 500 : ℝ) ^ 5 := pow_lt_pow_left₀ e8_lt e8_pos.le (by decide)
    have h1_lt : (1 : ℝ) < e8 ^ 5 := one_lt_pow₀ (by linarith only [e8_gt]) (by decide)
    have hden_pos : 0 < (1 - e8 ^ 5) ^ 2 := by
      rw [show (1 - e8 ^ 5) ^ 2 = (e8 ^ 5 - 1) ^ 2 by ring]; exact pow_pos (sub_pos.mpr h1_lt) 2
    have hden : (1 - e8 ^ 5) ^ 2 ≤ ((741 / 500 : ℝ) ^ 5 - 1) ^ 2 := by
      have h2 : e8 ^ 5 - 1 ≤ (741 / 500 : ℝ) ^ 5 - 1 := by linarith only [h5]
      have h3 : 0 ≤ e8 ^ 5 - 1 := by linarith only [h1_lt]
      calc (1 - e8 ^ 5) ^ 2 = (e8 ^ 5 - 1) ^ 2 := by ring
        _ ≤ ((741 / 500 : ℝ) ^ 5 - 1) ^ 2 := by nlinarith only [h2, h3]
    have hdiv := div_lt_div₀ hnum hden (inv_nonneg.mpr e8_pos.le) hden_pos
    linarith only [hdiv, show (17 / 1000 : ℝ) <
      (741 / 500 : ℝ)⁻¹ / ((741 / 500 : ℝ) ^ 5 - 1) ^ 2 by norm_num]
  · rw [heq]
    have ha : e8 ^ (-1 : ℤ) ≤ 1 := by
      rw [zpow_neg, zpow_one]; exact inv_le_one_of_one_le₀ (by linarith only [e8_gt])
    have h5 : (5 : ℝ) < e8 ^ (5 : ℤ) := by
      rw [show e8 ^ (5 : ℤ) = e4 ^ 2 * e8 by
        rw [e4_eq_e8_sq, show (5 : ℤ) = (5 : ℕ) by rfl, zpow_natCast]; ring]
      have h2 : (219 / 100 : ℝ) ^ 2 < e4 ^ 2 := pow_lt_pow_left₀ e4_gt (by norm_num) (by decide)
      have hmul := mul_lt_mul h2 e8_gt.le (by norm_num : (0 : ℝ) < 37 / 25) (pow_pos e4_pos 2).le
      linarith only [hmul, show (5 : ℝ) ≤ (219 / 100 : ℝ) ^ 2 * (37 / 25) by norm_num]
    have hden : (16 : ℝ) ≤ (1 - e8 ^ (5 : ℤ)) ^ 2 := by
      have h1 : (4 : ℝ) ≤ e8 ^ (5 : ℤ) - 1 := by linarith only [h5]
      nlinarith only [h1]
    have hdiv := div_le_div₀ (by norm_num) ha (by linarith only [h5]) hden
    linarith only [hdiv]

private lemma termB_1_neg1_3_1_lt : termB 1 (-1) 3 1 < 4 / 1000 := by
  rw [termB_eq_e8 _ _ _ 1 (-21) (-11) (by norm_num) (by norm_num)]
  have ha := e8_neg_pow_le_half_pow 10 (a := 21) (by decide)
  have hb : e8 ^ (-11 : ℤ) ≤ (1 / 2 : ℝ) :=
    (e8_neg_pow_le_half_pow 1 (a := 11) (by decide)).trans_eq (pow_one _)
  have hden : (1 / 4 : ℝ) ≤ (1 - e8 ^ (-11 : ℤ)) ^ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ 1 - e8 ^ (-11 : ℤ) := by linarith only [hb]
    nlinarith only [h1]
  have hdiv := div_le_div₀ (by norm_num) ha (by norm_num) hden
  linarith only [hdiv, show (1 / 2 : ℝ) ^ 10 / (1 / 4) < 4 / 1000 by norm_num]

private lemma termB_3_neg1_3_neg1_lt : termB 3 (-1) 3 (-1) < 1 / 1000 := by
  rw [termB_eq_e8 _ _ _ (-1) (-13) 5 (by norm_num) (by norm_num)]
  have ha := e8_neg_pow_le_half_pow 6 (a := 13) (by decide)
  have h5 : (28 / 5 : ℝ) < e8 ^ (5 : ℤ) := by
    rw [show e8 ^ (5 : ℤ) = e4 ^ 2 * e8 by
      rw [e4_eq_e8_sq, show (5 : ℤ) = (5 : ℕ) by rfl, zpow_natCast]; ring]
    have h2 : (219 / 100 : ℝ) ^ 2 < e4 ^ 2 := pow_lt_pow_left₀ e4_gt (by norm_num) (by decide)
    have hmul := mul_lt_mul h2 e8_gt.le (by norm_num : (0 : ℝ) < 37 / 25) (pow_pos e4_pos 2).le
    linarith only [hmul, show (28 / 5 : ℝ) ≤ (219 / 100 : ℝ) ^ 2 * (37 / 25) by norm_num]
  have hden : (20 : ℝ) ≤ (1 - e8 ^ (5 : ℤ)) ^ 2 := by
    have h1 : (23 / 5 : ℝ) ≤ e8 ^ (5 : ℤ) - 1 := by linarith only [h5]
    nlinarith only [h1]
  have hdiv := div_le_div₀ (by norm_num) ha (by linarith only [h5]) hden
  linarith only [hdiv, show (1 / 2 : ℝ) ^ 6 / 20 < 1 / 1000 by norm_num]

private lemma termB_3_neg1_3_1_lt : termB 3 (-1) 3 1 < 1 / 1000 := by
  rw [termB_eq_e8 _ _ _ 1 (-41) (-11) (by norm_num) (by norm_num)]
  have ha := e8_neg_pow_le_half_pow 12 (a := 41) (by decide)
  have hb : e8 ^ (-11 : ℤ) ≤ (1 / 2 : ℝ) :=
    (e8_neg_pow_le_half_pow 1 (a := 11) (by decide)).trans_eq (pow_one _)
  have hden : (1 / 4 : ℝ) ≤ (1 - e8 ^ (-11 : ℤ)) ^ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ 1 - e8 ^ (-11 : ℤ) := by linarith only [hb]
    nlinarith only [h1]
  have hdiv := div_le_div₀ (by norm_num) ha (by norm_num) hden
  linarith only [hdiv, show (1 / 2 : ℝ) ^ 12 / (1 / 4) < 1 / 1000 by norm_num]

/-- Rigorous series comparison showing $4 < \Phi^{(A(1|1))[1, 1]}(i/2, i/16, -3i/16, 0) <
\Phi^{(A(1|1))[3, 1]}(i/2, i/16, -3i/16, 0)$ under standard Lean axioms. -/
theorem appellA11Phi_three_one_ne_one_one :
    (4 : ℝ) < (appellA11Phi 1 1 (I / 2) (I / 16) (-3 * I / 16) 0).re ∧
      (appellA11Phi 1 1 (I / 2) (I / 16) (-3 * I / 16) 0).re <
        (appellA11Phi 3 1 (I / 2) (I / 16) (-3 * I / 16) 0).re ∧
      appellA11Phi 3 1 (I / 2) (I / 16) (-3 * I / 16) 0 ≠
        appellA11Phi 1 1 (I / 2) (I / 16) (-3 * I / 16) 0 := by
  have ht1_1 := abs_tsum_sub_Icc_one_le (summable_term1B_abs one_pos)
    (C := 4 * (1 / 2 : ℝ) ^ 18) (by positivity) fun j hj ↦ by
      simpa only [Nat.cast_one] using termB_tail_le (Or.inl rfl) (Or.inl ⟨rfl, rfl⟩) hj
  have ht2_1 := abs_tsum_sub_Icc_one_le (summable_term2B_abs one_pos)
    (C := 4 * (1 / 2 : ℝ) ^ 18) (by positivity) fun j hj ↦ by
      simpa only [Nat.cast_ofNat] using termB_tail_le (Or.inl rfl) (Or.inr ⟨rfl, rfl⟩) hj
  have ht1_3 := abs_tsum_sub_Icc_one_le (summable_term1B_abs (m := 3) (by norm_num))
    (C := 4 * (1 / 2 : ℝ) ^ 18) (by positivity) fun j hj ↦ by
      simpa only [Nat.cast_one] using termB_tail_le (Or.inr rfl) (Or.inl ⟨rfl, rfl⟩) hj
  have ht2_3 := abs_tsum_sub_Icc_one_le (summable_term2B_abs (m := 3) (by norm_num))
    (C := 4 * (1 / 2 : ℝ) ^ 18) (by positivity) fun j hj ↦ by
      simpa only [Nat.cast_ofNat] using termB_tail_le (Or.inr rfl) (Or.inr ⟨rfl, rfl⟩) hj
  have ht0_1 : termB 3 1 1 0 = termB 1 1 1 0 := by
    simp only [termB, Int.cast_zero, sq, mul_zero, add_zero, zero_add]
  have ht0_2 : termB 3 (-1) 3 0 = termB 1 (-1) 3 0 := by
    simp only [termB, Int.cast_zero, sq, mul_zero, add_zero, zero_add]
  have h1_re : (4 : ℝ) < (appellA11Phi 1 1 (I / 2) (I / 16) (-3 * I / 16) 0).re := by
    rw [appellA11Phi_B_re 1 one_pos]
    obtain ⟨h1a, _⟩ := abs_le.mp ht1_1
    obtain ⟨_, h2b⟩ := abs_le.mp ht2_1
    have htail : 3 * (4 * (1 / 2 : ℝ) ^ 18) < 1 / 1000 := by norm_num
    linarith only [h1a, h2b, htail, termB_nonneg 1 1 1 (-1), termB_nonneg 1 1 1 1,
      termB_1_1_1_0_gt, termB_1_neg1_3_0_lt, termB_1_neg1_3_neg1_bounds.2, termB_1_neg1_3_1_lt]
  have hdiff_re : (appellA11Phi 1 1 (I / 2) (I / 16) (-3 * I / 16) 0).re <
      (appellA11Phi 3 1 (I / 2) (I / 16) (-3 * I / 16) 0).re := by
    rw [appellA11Phi_B_re 1 one_pos, appellA11Phi_B_re 3 (by norm_num)]
    obtain ⟨_, h11b⟩ := abs_le.mp ht1_1; obtain ⟨h21a, _⟩ := abs_le.mp ht2_1
    obtain ⟨h13a, _⟩ := abs_le.mp ht1_3; obtain ⟨_, h23b⟩ := abs_le.mp ht2_3
    have htail : 3 * (4 * (1 / 2 : ℝ) ^ 18) < 1 / 1000 := by norm_num
    linarith only [h11b, h21a, h13a, h23b, htail, termB_nonneg 3 1 1 (-1),
      termB_nonneg 3 1 1 1, termB_nonneg 1 (-1) 3 1, ht0_1, ht0_2,
      termB_1_1_1_neg1_lt, termB_1_1_1_1_lt, termB_1_neg1_3_neg1_bounds.1,
      termB_3_neg1_3_neg1_lt, termB_3_neg1_3_1_lt]
  refine ⟨h1_re, hdiff_re, fun h ↦ ?_⟩
  linarith only [congrArg Complex.re h, hdiff_re]

/-- **Disproof of verbatim Proposition 5.1 `2)(iv)` (`main.tex:1909–1917`, `arXiv:2301.04028v2`)**:
at the valid admissible parameters $(M, m, m_2, k_1, k_2) = (2, 3, 0, 1, 0)$ ($\heartsuit =
\mathrm{IV}$) and $(\tau, z) = (i/4, -i/16) \in \mathcal{S}_{N=4}$, the printed superscript
$[1, m_2 + 1]$ yields $\Phi^{(A(1|1))[1, 1]}(i/2, i/16, -3i/16, 0) \ne
\pm \Phi^{(A(1|1))[3, 1]}(i/2, i/16, -3i/16, 0)$, refuting Proposition 5.1 `2)(iv)` both verbatim
(without `-`) and even after restoring the leading `-` sign. -/
theorem not_prop_5_1_2_iv_verbatim :
    let τ : ℂ := I / 4
    let z : ℂ := -I / 16
    let pre : ℂ :=
      cexp (-2 * π * I * (3 : ℕ) / (2 : ℕ) * (0 : ℤ) * z) *
        cexp (-2 * π * I * τ *
          (((3 : ℕ) : ℂ) / (2 : ℕ) * ((1 : ℤ) - 1 / 2) * ((1 : ℤ) + (0 : ℤ) - 1 / 2)))
    let w₁ : ℂ := z + ((1 : ℤ) - 1 / 2) * τ
    let w₂ : ℂ := z - ((1 : ℤ) + (0 : ℤ) - 1 / 2) * τ
    (-1 * pre * appellA11Phi 3 ((0 : ℕ) + 1) ((2 : ℕ) * τ) w₁ w₂ 0 ≠
        pre * appellA11Phi 1 ((0 : ℕ) + 1) ((2 : ℕ) * τ) w₁ w₂ 0) ∧
      (-1 * pre * appellA11Phi 3 ((0 : ℕ) + 1) ((2 : ℕ) * τ) w₁ w₂ 0 ≠
        -1 * pre * appellA11Phi 1 ((0 : ℕ) + 1) ((2 : ℕ) * τ) w₁ w₂ 0) := by
  dsimp only
  set τ : ℂ := I / 4; set z : ℂ := -I / 16
  set pre : ℂ :=
    cexp (-2 * π * I * (3 : ℕ) / (2 : ℕ) * (0 : ℤ) * z) *
      cexp (-2 * π * I * τ *
        (((3 : ℕ) : ℂ) / (2 : ℕ) * ((1 : ℤ) - 1 / 2) * ((1 : ℤ) + (0 : ℤ) - 1 / 2)))
  have hpre0 : pre ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hw1 : z + ((1 : ℤ) - 1 / 2) * τ = I / 16 := by dsimp [τ, z]; push_cast; ring
  have hw2 : z - ((1 : ℤ) + (0 : ℤ) - 1 / 2) * τ = -3 * I / 16 := by dsimp [τ, z]; push_cast; ring
  have h2τ : (2 : ℕ) * τ = I / 2 := by dsimp [τ]; ring
  have hs0 : ((0 : ℕ) : ℝ) + 1 = 1 := by norm_num
  rw [hw1, hw2, h2τ, hs0]
  obtain ⟨h1_gt, h_lt, hne⟩ := appellA11Phi_three_one_ne_one_one
  constructor
  · intro heq
    have hneg : -appellA11Phi 3 1 (I / 2) (I / 16) (-3 * I / 16) 0 =
        appellA11Phi 1 1 (I / 2) (I / 16) (-3 * I / 16) 0 :=
      mul_left_cancel₀ hpre0 (by linear_combination heq)
    have hr := congrArg Complex.re hneg; rw [Complex.neg_re] at hr; linarith
  · intro heq
    exact hne (mul_left_cancel₀ hpre0 (by linear_combination -heq))

end Papers.arxiv_2301_04028
