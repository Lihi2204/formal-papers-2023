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
# Formal Disproof of Verbatim Proposition 8.2 `2)(i)` (`arXiv:2301.04028v2`)

Proves the rigorous series-bound counterexample strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) to verbatim Proposition 8.2 `2)(i)`
(`main.tex:3361–3365`), where superscript $[M, 1, 0; 0]$ is
printed instead of $[M, m, m; 0]$, refuted at $(M, m, m_2, k_1, k_2) = (1, 2, 1, 0, 0)$
($\heartsuit = \mathrm{I}$) and $(\tau, z) = (i/2, -i/8) \in \mathcal{S}_{N=4}$.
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

private lemma e4_lt : e4 < (11 / 5 : ℝ) := by
  rw [e4_eq_e8_sq]; have h1 := e8_gt; have h2 := e8_lt; nlinarith

private lemma exp_neg_pi_div_four_lt_half : Real.exp (-(π / 4)) < 1 / 2 := by
  rw [Real.exp_neg, one_div]
  exact (inv_lt_inv₀ e4_pos (by norm_num)).mpr (lt_trans (by norm_num) e4_gt)

private lemma exp_neg_pi_div_four_mul_nat_le (n : ℕ) :
    Real.exp (-(π / 4) * (n : ℝ)) ≤ (1 / 2 : ℝ) ^ n := by
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_pi_div_four_lt_half.le n

private lemma exp_int_mul_pi_div_four (k : ℤ) :
    Real.exp ((k : ℝ) * (π / 4)) = e4 ^ k := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simp [e4, Real.exp_nat_mul]
  · simp [e4, Real.exp_neg, Real.exp_nat_mul, zpow_neg]

private lemma exp_le_half_pow9_mul {E : ℝ} {n : ℕ} (hE : 9 + (n : ℝ) ≤ E) :
    Real.exp (-(π / 4) * E) ≤ (1 / 2 : ℝ) ^ 9 * (1 / 2 : ℝ) ^ n := by
  have hpi : 0 < π := Real.pi_pos
  have h1 : -(π / 4) * E ≤ -(π / 4) * ((9 : ℕ) : ℝ) + -(π / 4) * (n : ℝ) := by nlinarith
  calc Real.exp (-(π / 4) * E)
      ≤ Real.exp (-(π / 4) * ((9 : ℕ) : ℝ) + -(π / 4) * (n : ℝ)) := Real.exp_le_exp.mpr h1
    _ = Real.exp (-(π / 4) * ((9 : ℕ) : ℝ)) * Real.exp (-(π / 4) * (n : ℝ)) := Real.exp_add _ _
    _ ≤ (1 / 2 : ℝ) ^ 9 * (1 / 2 : ℝ) ^ n :=
        mul_le_mul (exp_neg_pi_div_four_mul_nat_le 9) (exp_neg_pi_div_four_mul_nat_le n)
          (Real.exp_pos _).le (by positivity)

/-! ### Disproof of Verbatim Proposition 8.2 `2)(i)` (`main.tex:3364`, `[M, 1, 0; 0]`) -/

/-- Joint non-vacuity witness for Proposition 8.2 `2)(i)` (`main.tex:3361–3365`) at $m = 2$:
$(M, m, m_2, k_1, k_2) = (1, 2, 1, 0, 0)$ ($2k_1 + k_2 = M - 1$, $m_2 = m - 1 = 1$,
$\gcd(1, 2) = 1$) and $(\tau, z) = (i/2, -i/8) \in \mathcal{S}_{N=4}$. -/
theorem erratum_prop_8_2_2_i_m2_witness :
    0 < (1 : ℕ) ∧ 0 < (2 : ℕ) ∧ Nat.Coprime 1 2 ∧
      AdmissibleType.I.paramRange 1 0 0 ∧ 2 * (0 : ℤ) + 0 = (1 : ℤ) - 1 ∧
      InSmallN4Strip (I / 2) (-I / 8) := by
  refine ⟨Nat.one_pos, by decide, Nat.coprime_one_left 2, ?_, by omega, ?_⟩
  · simp [AdmissibleType.paramRange_def]
  · rw [inSmallN4Strip_iff]; simp; norm_num

private def termC (m s c₁ c₀ : ℝ) (j : ℤ) : ℝ :=
  Real.exp (-(π / 4) * (4 * m * (j : ℝ) ^ 2 + (4 * s - 2 * c₁ * m) * j + c₀ * s)) /
    (1 - Real.exp (-(π / 4) * (4 * (j : ℝ) + c₀)))

private lemma appellPhiTerm1_C_eq (m s : ℝ) (j : ℤ) :
    appellPhiTerm1 m s (I / 2) (I / 8) (-3 * I / 8) j = (termC m s 1 1 j : ℂ) := by
  rw [appellPhiTerm1_def]
  have hnum :
      2 * π * I * (m * (j : ℂ) * (I / 8 + -3 * I / 8) + s * (I / 8)) +
          2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * (I / 2) =
        ((-(π / 4) * (4 * m * (j : ℝ) ^ 2 + (4 * s - 2 * 1 * m) * j + 1 * s) : ℝ) : ℂ) := by
    push_cast
    calc _ = (2 * π * (m * (j : ℂ) * (-2 / 8) + s / 8 + (m * (j : ℂ) ^ 2 + s * j) / 2)) *
          (I * I) := by ring
      _ = _ := by rw [I_mul_I]; ring
  have hden :
      2 * π * I * (I / 8 + (j : ℂ) * (I / 2)) =
        ((-(π / 4) * (4 * (j : ℝ) + 1) : ℝ) : ℂ) := by
    push_cast
    calc _ = (2 * π * (1 / 8 + (j : ℂ) / 2)) * (I * I) := by ring
      _ = _ := by rw [I_mul_I]; ring
  rw [hnum, hden, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
  simp only [termC]; push_cast; rfl

private lemma appellPhiTerm2_C_eq (m s : ℝ) (j : ℤ) :
    appellPhiTerm2 m s (I / 2) (I / 8) (-3 * I / 8) j = (termC m s (-1) 3 j : ℂ) := by
  rw [appellPhiTerm2_def]
  have hnum :
      2 * π * I * (-m * (j : ℂ) * (I / 8 + -3 * I / 8) - s * (-3 * I / 8)) +
          2 * π * I * (m * (j : ℂ) ^ 2 + s * j) * (I / 2) =
        ((-(π / 4) * (4 * m * (j : ℝ) ^ 2 + (4 * s - 2 * (-1) * m) * j + 3 * s) : ℝ) : ℂ) := by
    push_cast
    calc _ = (2 * π * (-m * (j : ℂ) * (-2 / 8) + 3 * s / 8 + (m * (j : ℂ) ^ 2 + s * j) / 2)) *
          (I * I) := by ring
      _ = _ := by rw [I_mul_I]; ring
  have hden :
      2 * π * I * (-(-3 * I / 8) + (j : ℂ) * (I / 2)) =
        ((-(π / 4) * (4 * (j : ℝ) + 3) : ℝ) : ℂ) := by
    push_cast
    calc _ = (2 * π * (3 / 8 + (j : ℂ) / 2)) * (I * I) := by ring
      _ = _ := by rw [I_mul_I]; ring
  rw [hnum, hden, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
  simp only [termC]; push_cast; rfl

private lemma termC_tail_le {m s : ℝ} (hms : (m = 1 ∧ s = 0) ∨ (m = 2 ∧ s = 2))
    {c₁ : ℝ} {c₀N : ℕ} (hc : (c₁ = 1 ∧ c₀N = 1) ∨ (c₁ = -1 ∧ c₀N = 3))
    {j : ℤ} (hj : 2 ≤ j.natAbs) :
    |e4 ^ m * termC m s c₁ (c₀N : ℝ) j| ≤ 2 * (1 / 2 : ℝ) ^ 9 * (1 / 2 : ℝ) ^ j.natAbs := by
  have he4_gt2 : (2 : ℝ) < e4 := lt_trans (by norm_num) e4_gt
  have hm_eq : e4 ^ m = Real.exp (m * (π / 4)) := by
    rcases hms with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [e4]
    · dsimp [e4]; rw [Real.rpow_two, ← Real.exp_nat_mul]; norm_num
  rcases Int.eq_nat_or_neg j with ⟨n, rfl | rfl⟩
  · have hn : 2 ≤ n := by simpa using hj
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hexp_d : Real.exp (-(π / 4) * (4 * (n : ℝ) + c₀N)) ≤ 1 / 2 := by
      have hle : -(π / 4) * (4 * (n : ℝ) + c₀N) ≤ -(π / 4) := by
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith [Real.pi_gt_three]
      exact (Real.exp_le_exp.mpr hle).trans exp_neg_pi_div_four_lt_half.le
    have hden_ge : (1 / 2 : ℝ) ≤ 1 - Real.exp (-(π / 4) * (4 * (n : ℝ) + c₀N)) := by linarith
    have hnonneg : 0 ≤ e4 ^ m * termC m s c₁ c₀N n := by
      dsimp [termC]; simp only [Int.cast_natCast]
      exact mul_nonneg (by positivity) (div_nonneg (Real.exp_pos _).le (by linarith))
    rw [abs_of_nonneg hnonneg, hm_eq]; dsimp [termC]; rw [mul_div_assoc', ← Real.exp_add]
    have hnum_le : Real.exp (m * (π / 4) +
            -(π / 4) * (4 * m * (n : ℝ) ^ 2 + (4 * s - 2 * c₁ * m) * n + c₀N * s)) ≤
        (1 / 2 : ℝ) ^ 9 * (1 / 2 : ℝ) ^ n := by
      rw [show m * (π / 4) +
            -(π / 4) * (4 * m * (n : ℝ) ^ 2 + (4 * s - 2 * c₁ * m) * n + c₀N * s) =
          -(π / 4) * (4 * m * (n : ℝ) ^ 2 + (4 * s - 2 * c₁ * m) * n + c₀N * s - m) by ring]
      refine exp_le_half_pow9_mul ?_
      rcases hms with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        norm_num <;> nlinarith
    have hdiv :
        Real.exp (m * (π / 4) +
            -(π / 4) * (4 * m * (n : ℝ) ^ 2 + (4 * s - 2 * c₁ * m) * n + c₀N * s)) /
          (1 - Real.exp (-(π / 4) * (4 * (n : ℝ) + c₀N))) ≤
        2 * Real.exp (m * (π / 4) +
            -(π / 4) * (4 * m * (n : ℝ) ^ 2 + (4 * s - 2 * c₁ * m) * n + c₀N * s)) :=
      (div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) hden_ge).trans_eq (by ring)
    calc Real.exp (m * (π / 4) +
            -(π / 4) * (4 * m * (n : ℝ) ^ 2 + (4 * s - 2 * c₁ * m) * n + c₀N * s)) /
          (1 - Real.exp (-(π / 4) * (4 * (n : ℝ) + c₀N)))
        ≤ 2 * Real.exp (m * (π / 4) +
            -(π / 4) * (4 * m * (n : ℝ) ^ 2 + (4 * s - 2 * c₁ * m) * n + c₀N * s)) := hdiv
      _ ≤ 2 * ((1 / 2 : ℝ) ^ 9 * (1 / 2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hnum_le (by norm_num)
      _ = 2 * (1 / 2 : ℝ) ^ 9 * (1 / 2 : ℝ) ^ n := by ring
  · have hn : 2 ≤ n := by simpa using hj
    have hc_le : c₀N ≤ 3 := by rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hpow_ge : (2 : ℝ) ≤ e4 ^ (4 * n - c₀N) :=
      le_trans (by linarith) (pow_le_pow_right₀ (by linarith) (by omega : 1 ≤ 4 * n - c₀N))
    have heq_d : Real.exp (-(π / 4) * (4 * (-(n : ℝ)) + c₀N)) = e4 ^ (4 * n - c₀N) := by
      have hex : -(π / 4) * (4 * (-(n : ℝ)) + c₀N) = ((4 * n - c₀N : ℕ) : ℝ) * (π / 4) := by
        rw [Nat.cast_sub (by omega : c₀N ≤ 4 * n)]; push_cast; ring
      rw [hex, Real.exp_nat_mul]; rfl
    have hden_ge : (1 / 2 : ℝ) * e4 ^ (4 * n - c₀N) ≤
        |1 - Real.exp (-(π / 4) * (4 * (-(n : ℝ)) + c₀N))| := by
      rw [heq_d, abs_sub_comm, abs_of_pos (by linarith)]; linarith
    dsimp [termC]
    rw [abs_mul, abs_div, abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _), hm_eq,
      mul_div_assoc', ← Real.exp_add]
    have he4_exp : e4 ^ (4 * n - c₀N) = Real.exp (((4 * n - c₀N : ℕ) : ℝ) * (π / 4)) := by
      dsimp [e4]; rw [← Real.exp_nat_mul]
    have hbound :
        Real.exp (m * (π / 4) +
            -(π / 4) * (4 * m * (-(n : ℝ)) ^ 2 + (4 * s - 2 * c₁ * m) * (-(n : ℝ)) + c₀N * s) -
            ((4 * n - c₀N : ℕ) : ℝ) * (π / 4)) ≤ (1 / 2 : ℝ) ^ 9 * (1 / 2 : ℝ) ^ n := by
      rw [show m * (π / 4) +
            -(π / 4) * (4 * m * (-(n : ℝ)) ^ 2 + (4 * s - 2 * c₁ * m) * (-(n : ℝ)) + c₀N * s) -
            ((4 * n - c₀N : ℕ) : ℝ) * (π / 4) =
          -(π / 4) * (4 * m * (-(n : ℝ)) ^ 2 + (4 * s - 2 * c₁ * m) * (-(n : ℝ)) + c₀N * s +
            ((4 * n - c₀N : ℕ) : ℝ) - m) by ring]
      refine exp_le_half_pow9_mul ?_
      rw [Nat.cast_sub (by omega : c₀N ≤ 4 * n)]
      have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
      rcases hms with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        push_cast <;> nlinarith
    simp only [Int.cast_neg, Int.cast_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    calc Real.exp (m * (π / 4) +
            -(π / 4) * (4 * m * (-(n : ℝ)) ^ 2 + (4 * s - 2 * c₁ * m) * (-(n : ℝ)) + c₀N * s)) /
          |1 - Real.exp (-(π / 4) * (4 * (-(n : ℝ)) + c₀N))|
        ≤ Real.exp (m * (π / 4) +
            -(π / 4) * (4 * m * (-(n : ℝ)) ^ 2 + (4 * s - 2 * c₁ * m) * (-(n : ℝ)) + c₀N * s)) /
          ((1 / 2 : ℝ) * e4 ^ (4 * n - c₀N)) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hden_ge
      _ = 2 * (Real.exp (m * (π / 4) +
            -(π / 4) * (4 * m * (-(n : ℝ)) ^ 2 + (4 * s - 2 * c₁ * m) * (-(n : ℝ)) + c₀N * s)) *
            (Real.exp (((4 * n - c₀N : ℕ) : ℝ) * (π / 4)))⁻¹) := by rw [he4_exp]; ring
      _ = 2 * Real.exp (m * (π / 4) +
            -(π / 4) * (4 * m * (-(n : ℝ)) ^ 2 + (4 * s - 2 * c₁ * m) * (-(n : ℝ)) + c₀N * s) -
            ((4 * n - c₀N : ℕ) : ℝ) * (π / 4)) := by
          rw [← Real.exp_neg, ← Real.exp_add, ← sub_eq_add_neg]
      _ ≤ 2 * ((1 / 2 : ℝ) ^ 9 * (1 / 2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hbound (by norm_num)
      _ = 2 * (1 / 2 : ℝ) ^ 9 * (1 / 2 : ℝ) ^ n := by ring

private lemma appellPsi_C_re (m s : ℝ) (hm : 0 < m) (hm_nat : m = 1 ∨ m = 2) :
    (appellPsi 1 m s 0 (1 / 2) (-1 / 2) (I / 2) (-I / 8) (-I / 8) 0).re =
      (∑' j : ℤ, e4 ^ m * termC m s 1 1 j) - ∑' j : ℤ, e4 ^ m * termC m s (-1) 3 j := by
  have htau : 0 < (I / 2 : ℂ).im := by simp
  have hs1 := summable_appellPhiTerm1 hm htau s (I / 8) (-3 * I / 8)
  have hs2 := summable_appellPhiTerm2 hm htau s (I / 8) (-3 * I / 8)
  rw [appellPsi_def]
  have hw1 : -I / 8 + ((1 / 2 : ℝ) : ℂ) * (I / 2) + (0 : ℝ) = I / 8 := by push_cast; ring
  have hw2 : -I / 8 + ((-1 / 2 : ℝ) : ℂ) * (I / 2) - (0 : ℝ) = -3 * I / 8 := by push_cast; ring
  have hpre :
      cexp (2 * π * I * ((m : ℂ) / (1 : ℕ)) * (((1 / 2 : ℝ) : ℂ) * ((-1 / 2 : ℝ) : ℂ)) * (I / 2) +
          2 * π * I * ((m : ℂ) / (1 : ℕ)) *
            (((-1 / 2 : ℝ) : ℂ) * (-I / 8) + ((1 / 2 : ℝ) : ℂ) * (-I / 8))) =
        ((e4 ^ m : ℝ) : ℂ) := by
    have hexp :
        2 * π * I * ((m : ℂ) / (1 : ℕ)) * (((1 / 2 : ℝ) : ℂ) * ((-1 / 2 : ℝ) : ℂ)) * (I / 2) +
            2 * π * I * ((m : ℂ) / (1 : ℕ)) *
              (((-1 / 2 : ℝ) : ℂ) * (-I / 8) + ((1 / 2 : ℝ) : ℂ) * (-I / 8)) =
          ((m * (π / 4) : ℝ) : ℂ) := by
      push_cast; calc _ = (m * (π / 4)) * -(I * I) := by ring
        _ = _ := by rw [I_mul_I]; ring
    rw [hexp, ← Complex.ofReal_exp]; congr 1
    rcases hm_nat with rfl | rfl
    · simp [e4]
    · dsimp [e4]; rw [Real.rpow_two, ← Real.exp_nat_mul]; norm_num
  rw [hw1, hw2, hpre, Nat.cast_one, one_mul, appellPhi_def, appellPhi1_def, appellPhi2_def,
    div_one, mul_zero, Complex.exp_zero, one_mul, one_mul, mul_sub, Complex.sub_re]
  have hr1 :
      (((e4 ^ m : ℝ) : ℂ) * ∑' j : ℤ, appellPhiTerm1 m s (I / 2) (I / 8) (-3 * I / 8) j).re =
        ∑' j : ℤ, e4 ^ m * termC m s 1 1 j := by
    rw [← tsum_mul_left]
    have hm1 := Complex.reCLM.map_tsum (hs1.mul_left ((e4 ^ m : ℝ) : ℂ))
    simp only [Complex.reCLM_apply] at hm1; rw [hm1]
    exact tsum_congr fun j ↦ by rw [appellPhiTerm1_C_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hr2 :
      (((e4 ^ m : ℝ) : ℂ) * ∑' j : ℤ, appellPhiTerm2 m s (I / 2) (I / 8) (-3 * I / 8) j).re =
        ∑' j : ℤ, e4 ^ m * termC m s (-1) 3 j := by
    rw [← tsum_mul_left]
    have hm2 := Complex.reCLM.map_tsum (hs2.mul_left ((e4 ^ m : ℝ) : ℂ))
    simp only [Complex.reCLM_apply] at hm2; rw [hm2]
    exact tsum_congr fun j ↦ by rw [appellPhiTerm2_C_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hr1, hr2]

private lemma summable_term1C_abs (m s : ℝ) (hm : 0 < m) :
    Summable fun j : ℤ ↦ |e4 ^ m * termC m s 1 1 j| :=
  ((summable_norm_appellPhiTerm1 hm (by simp : 0 < (I / 2 : ℂ).im) s (I / 8)
    (-3 * I / 8)).mul_left |e4 ^ m|).congr fun j ↦ by
      rw [appellPhiTerm1_C_eq, Complex.norm_real, Real.norm_eq_abs, abs_mul]

private lemma summable_term2C_abs (m s : ℝ) (hm : 0 < m) :
    Summable fun j : ℤ ↦ |e4 ^ m * termC m s (-1) 3 j| :=
  ((summable_norm_appellPhiTerm2 hm (by simp : 0 < (I / 2 : ℂ).im) s (I / 8)
    (-3 * I / 8)).mul_left |e4 ^ m|).congr fun j ↦ by
      rw [appellPhiTerm2_C_eq, Complex.norm_real, Real.norm_eq_abs, abs_mul]

private lemma termC_eq_e4 (m s c₁ c₀ : ℝ) (j a b : ℤ)
    (ha : -(4 * m * (j : ℝ) ^ 2 + (4 * s - 2 * c₁ * m) * j + c₀ * s) = (a : ℝ))
    (hb : -(4 * (j : ℝ) + c₀) = (b : ℝ)) :
    termC m s c₁ c₀ j = e4 ^ a / (1 - e4 ^ b) := by
  dsimp [termC]
  rw [← exp_int_mul_pi_div_four a, ← exp_int_mul_pi_div_four b, ← ha, ← hb,
    show -(π / 4) * (4 * m * (j : ℝ) ^ 2 + (4 * s - 2 * c₁ * m) * j + c₀ * s) =
      -(4 * m * (j : ℝ) ^ 2 + (4 * s - 2 * c₁ * m) * j + c₀ * s) * (π / 4) by ring,
    show -(π / 4) * (4 * (j : ℝ) + c₀) = -(4 * (j : ℝ) + c₀) * (π / 4) by ring]

private lemma appellPsi_one_two_two_re_gt :
    (258 / 100 : ℝ) < (appellPsi 1 2 2 0 (1 / 2) (-1 / 2) (I / 2) (-I / 8) (-I / 8) 0).re := by
  have he4_gt1 : (1 : ℝ) < e4 := by linarith only [e4_gt]
  have he43_gt1 : (1 : ℝ) < e4 ^ 3 := one_lt_pow₀ he4_gt1 (by decide)
  have h1_2 := abs_tsum_sub_Icc_one_le (summable_term1C_abs 2 2 (by norm_num))
    (C := 2 * (1 / 2 : ℝ) ^ 9) (by positivity) fun j hj ↦ by
      simpa only [Nat.cast_one] using termC_tail_le (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hj
  have h2_2 := abs_tsum_sub_Icc_one_le (summable_term2C_abs 2 2 (by norm_num))
    (C := 2 * (1 / 2 : ℝ) ^ 9) (by positivity) fun j hj ↦ by
      simpa only [Nat.cast_ofNat] using termC_tail_le (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) hj
  have h_220_1 : e4 ^ (2 : ℝ) * termC 2 2 1 1 0 = e4 / (e4 - 1) := by
    rw [termC_eq_e4 _ _ _ _ 0 (-2) (-1) (by norm_num) (by norm_num), Real.rpow_two,
      zpow_neg, zpow_neg, zpow_two, zpow_one]; field_simp [e4_pos.ne']
  have h_220_2 : e4 ^ (2 : ℝ) * termC 2 2 (-1) 3 0 = 1 / (e4 ^ 4 - e4) := by
    rw [termC_eq_e4 _ _ _ _ 0 (-6) (-3) (by norm_num) (by norm_num), Real.rpow_two, zpow_neg,
      zpow_neg, show (6 : ℤ) = (6 : ℕ) by rfl, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast,
      zpow_natCast]; field_simp [e4_pos.ne']
  have h_22m1_1 : e4 ^ (2 : ℝ) * termC 2 2 1 1 (-1) = -(e4 ^ (-4 : ℤ) / (e4 ^ 3 - 1)) := by
    rw [termC_eq_e4 _ _ _ _ (-1) (-6) 3 (by norm_num) (by norm_num), Real.rpow_two,
      show (-6 : ℤ) = -4 + (-2 : ℤ) by ring, zpow_add₀ e4_pos.ne']
    simp only [zpow_neg, show (4 : ℤ) = (4 : ℕ) by rfl, show (2 : ℤ) = (2 : ℕ) by rfl,
      show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast]
    field_simp [e4_pos.ne', show 1 - e4 ^ 3 ≠ 0 by linarith only [he43_gt1],
      show e4 ^ 3 - 1 ≠ 0 by linarith only [he43_gt1]]; ring
  have h_22m1_2 : e4 ^ (2 : ℝ) * termC 2 2 (-1) 3 (-1) = -(1 / (e4 - 1)) := by
    rw [termC_eq_e4 _ _ _ _ (-1) (-2) 1 (by norm_num) (by norm_num), Real.rpow_two,
      show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, zpow_one]
    field_simp [e4_pos.ne', show 1 - e4 ≠ 0 by linarith only [he4_gt1],
      show e4 - 1 ≠ 0 by linarith only [he4_gt1]]; ring
  have h_221_diff : 0 ≤ e4 ^ (2 : ℝ) * termC 2 2 1 1 1 - e4 ^ (2 : ℝ) * termC 2 2 (-1) 3 1 := by
    dsimp [termC]
    have h1n : Real.exp (-(π / 4) * (4 * ((1 : ℤ) : ℝ) + 1)) < 1 :=
      Real.exp_lt_one_iff.mpr (by norm_num; linarith only [Real.pi_gt_three])
    have hnum_le : Real.exp (-(π / 4) * (4 * 2 * ((1 : ℤ) : ℝ) ^ 2 +
        (4 * 2 - 2 * (-1) * 2) * (1 : ℤ) + 3 * 2)) ≤
        Real.exp (-(π / 4) * (4 * 2 * ((1 : ℤ) : ℝ) ^ 2 +
        (4 * 2 - 2 * 1 * 2) * (1 : ℤ) + 1 * 2)) :=
      Real.exp_le_exp.mpr (by norm_num; linarith only [Real.pi_gt_three])
    have hden_le : 1 - Real.exp (-(π / 4) * (4 * ((1 : ℤ) : ℝ) + 1)) ≤
        1 - Real.exp (-(π / 4) * (4 * ((1 : ℤ) : ℝ) + 3)) := by
      have : Real.exp (-(π / 4) * (4 * ((1 : ℤ) : ℝ) + 3)) ≤
          Real.exp (-(π / 4) * (4 * ((1 : ℤ) : ℝ) + 1)) :=
        Real.exp_le_exp.mpr (by norm_num; linarith only [Real.pi_gt_three])
      linarith only [this]
    rw [← mul_sub]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr
      (div_le_div₀ (Real.exp_pos _).le hnum_le (by linarith only [h1n]) hden_le))
  rw [appellPsi_C_re 2 2 (by norm_num) (Or.inr rfl)]
  rw [h_220_1, h_22m1_1] at h1_2; rw [h_220_2, h_22m1_2] at h2_2
  obtain ⟨h1a, _⟩ := abs_le.mp h1_2; obtain ⟨_, h2b⟩ := abs_le.mp h2_2
  have htail : 3 * (2 * (1 / 2 : ℝ) ^ 9) < 12 / 1000 := by norm_num
  have hsum_id : e4 / (e4 - 1) - -(1 / (e4 - 1)) = 1 + 2 / (e4 - 1) := by
    have : e4 - 1 ≠ 0 := by linarith only [he4_gt1]
    field_simp [this]; ring
  have h_part1 : (1 : ℝ) + 2 / (11 / 5 - 1 : ℝ) < e4 / (e4 - 1) - -(1 / (e4 - 1)) := by
    rw [hsum_id]
    have hinv := (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 11 / 5 - 1)
      (by linarith only [he4_gt1] : (0 : ℝ) < e4 - 1)).mpr (by linarith only [e4_lt])
    rw [show (1 : ℝ) + 2 / (11 / 5 - 1 : ℝ) = 1 + 2 * (11 / 5 - 1 : ℝ)⁻¹ by ring,
      show 1 + 2 / (e4 - 1) = 1 + 2 * (e4 - 1)⁻¹ by ring]
    linarith only [hinv]
  have h_part2 : 1 / (e4 ^ 4 - e4) < 1 / ((219 / 100 : ℝ) ^ 4 - 11 / 5) :=
    one_div_lt_one_div_of_lt (by norm_num)
      (by linarith only [pow_lt_pow_left₀ e4_gt (by norm_num) (n := 4) (by decide), e4_lt])
  have h_part3 : e4 ^ (-4 : ℤ) / (e4 ^ 3 - 1) <
      ((219 / 100 : ℝ)⁻¹ ^ 4) / ((219 / 100 : ℝ) ^ 3 - 1) := by
    have he4_m4 : e4 ^ (-4 : ℤ) < (219 / 100 : ℝ)⁻¹ ^ 4 := by
      rw [zpow_neg, show (4 : ℤ) = (4 : ℕ) by rfl, zpow_natCast, ← inv_pow]
      exact pow_lt_pow_left₀ ((inv_lt_inv₀ e4_pos (by norm_num)).mpr e4_gt)
        (inv_nonneg.mpr e4_pos.le) (by decide)
    have he4_3 : (219 / 100 : ℝ) ^ 3 < e4 ^ 3 := pow_lt_pow_left₀ e4_gt (by norm_num) (by decide)
    exact div_lt_div₀ he4_m4 (by linarith only [he4_3]) (by norm_num) (by norm_num)
  have hnum_calc : (258 / 100 : ℝ) < 1 + 2 / (11 / 5 - 1 : ℝ) -
      1 / ((219 / 100 : ℝ) ^ 4 - 11 / 5) -
      ((219 / 100 : ℝ)⁻¹ ^ 4) / ((219 / 100 : ℝ) ^ 3 - 1) - 24 / 1000 := by norm_num
  linarith only [h1a, h2b, htail, h_221_diff, h_part1, h_part2, h_part3, hnum_calc]

private lemma appellPsi_one_one_zero_re_bounds :
    (0 : ℝ) < (appellPsi 1 1 0 0 (1 / 2) (-1 / 2) (I / 2) (-I / 8) (-I / 8) 0).re ∧
      (appellPsi 1 1 0 0 (1 / 2) (-1 / 2) (I / 2) (-I / 8) (-I / 8) 0).re < (257 / 100 : ℝ) := by
  have he4_gt1 : (1 : ℝ) < e4 := by linarith only [e4_gt]
  have he43_gt1 : (1 : ℝ) < e4 ^ 3 := one_lt_pow₀ he4_gt1 (by decide)
  have he47_gt1 : (1 : ℝ) < e4 ^ 7 := one_lt_pow₀ he4_gt1 (by decide)
  have h1_1 := abs_tsum_sub_Icc_one_le (summable_term1C_abs 1 0 one_pos)
    (C := 2 * (1 / 2 : ℝ) ^ 9) (by positivity) fun j hj ↦ by
      simpa only [Nat.cast_one] using termC_tail_le (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hj
  have h2_1 := abs_tsum_sub_Icc_one_le (summable_term2C_abs 1 0 one_pos)
    (C := 2 * (1 / 2 : ℝ) ^ 9) (by positivity) fun j hj ↦ by
      simpa only [Nat.cast_ofNat] using termC_tail_le (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) hj
  have h_100_1 : e4 ^ (1 : ℝ) * termC 1 0 1 1 0 = e4 ^ 2 / (e4 - 1) := by
    rw [termC_eq_e4 _ _ _ _ 0 0 (-1) (by norm_num) (by norm_num), Real.rpow_one,
      zpow_zero, zpow_neg, zpow_one]; field_simp [e4_pos.ne']
  have h_100_2 : e4 ^ (1 : ℝ) * termC 1 0 (-1) 3 0 = e4 ^ 4 / (e4 ^ 3 - 1) := by
    rw [termC_eq_e4 _ _ _ _ 0 0 (-3) (by norm_num) (by norm_num), Real.rpow_one,
      zpow_zero, zpow_neg, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast]; field_simp [e4_pos.ne']
  have h_10m1_1_bounds : -(1 / 100 : ℝ) < e4 ^ (1 : ℝ) * termC 1 0 1 1 (-1) ∧
      e4 ^ (1 : ℝ) * termC 1 0 1 1 (-1) ≤ 0 := by
    rw [termC_eq_e4 _ _ _ _ (-1) (-6) 3 (by norm_num) (by norm_num), Real.rpow_one,
      show (-6 : ℤ) = -(6 : ℕ) by rfl, zpow_neg, zpow_natCast,
      show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast]
    have heq : e4 * ((e4 ^ 6)⁻¹ / (1 - e4 ^ 3)) = -(1 / (e4 ^ 5 * (e4 ^ 3 - 1))) := by
      field_simp [e4_pos.ne', show 1 - e4 ^ 3 ≠ 0 by linarith only [he43_gt1],
        show e4 ^ 3 - 1 ≠ 0 by linarith only [he43_gt1]]; ring
    rw [heq]
    have hprod : (100 : ℝ) < e4 ^ 5 * (e4 ^ 3 - 1) := by
      have h3 := pow_lt_pow_left₀ e4_gt (by norm_num) (n := 3) (by decide)
      have h5 := pow_lt_pow_left₀ e4_gt (by norm_num) (n := 5) (by decide)
      have h3' : (219 / 100 : ℝ) ^ 3 - 1 ≤ e4 ^ 3 - 1 := by linarith only [h3]
      have hmul := mul_lt_mul h5 h3' (by norm_num) (pow_pos e4_pos 5).le
      linarith only [hmul, show (100 : ℝ) < (219 / 100 : ℝ) ^ 5 * ((219 / 100 : ℝ) ^ 3 - 1) by
        norm_num]
    exact ⟨by linarith only [one_div_lt_one_div_of_lt (by norm_num) hprod],
      by rw [neg_nonpos]; positivity⟩
  have h_10m1_2 : e4 ^ (1 : ℝ) * termC 1 0 (-1) 3 (-1) = -(1 / (e4 * (e4 - 1))) := by
    rw [termC_eq_e4 _ _ _ _ (-1) (-2) 1 (by norm_num) (by norm_num), Real.rpow_one,
      show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, zpow_one]
    field_simp [e4_pos.ne', show 1 - e4 ≠ 0 by linarith only [he4_gt1],
      show e4 - 1 ≠ 0 by linarith only [he4_gt1]]; ring
  have h_101_1 : e4 ^ (1 : ℝ) * termC 1 0 1 1 1 = e4 ^ 4 / (e4 ^ 5 - 1) := by
    rw [termC_eq_e4 _ _ _ _ 1 (-2) (-5) (by norm_num) (by norm_num), Real.rpow_one,
      show (-2 : ℤ) = -(2 : ℕ) by rfl, show (-5 : ℤ) = -(5 : ℕ) by rfl,
      zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]; field_simp [e4_pos.ne']
  have h_101_2_bounds : 0 ≤ e4 ^ (1 : ℝ) * termC 1 0 (-1) 3 1 ∧
      e4 ^ (1 : ℝ) * termC 1 0 (-1) 3 1 < 3 / 100 := by
    rw [termC_eq_e4 _ _ _ _ 1 (-6) (-7) (by norm_num) (by norm_num), Real.rpow_one,
      show (-6 : ℤ) = -(6 : ℕ) by rfl, show (-7 : ℤ) = -(7 : ℕ) by rfl,
      zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    have heq : e4 * ((e4 ^ 6)⁻¹ / (1 - (e4 ^ 7)⁻¹)) = e4 ^ 2 / (e4 ^ 7 - 1) := by
      field_simp [e4_pos.ne', show e4 ^ 7 - 1 ≠ 0 by linarith only [he47_gt1]]
    rw [heq]
    have h2 := pow_lt_pow_left₀ e4_lt e4_pos.le (n := 2) (by decide)
    have h7 := pow_lt_pow_left₀ e4_gt (by norm_num) (n := 7) (by decide)
    have hlt := div_lt_div₀ h2 (by linarith only [h7] : (219 / 100 : ℝ) ^ 7 - 1 ≤ e4 ^ 7 - 1)
      (by norm_num) (by norm_num : (0 : ℝ) < (219 / 100 : ℝ) ^ 7 - 1)
    exact ⟨div_nonneg (pow_pos e4_pos 2).le (by linarith only [he47_gt1]), hlt.trans (by norm_num)⟩
  rw [appellPsi_C_re 1 0 one_pos (Or.inl rfl)]
  rw [h_100_1, h_101_1] at h1_1
  rw [h_100_2, h_10m1_2] at h2_1
  obtain ⟨h1a, h1b⟩ := abs_le.mp h1_1; obtain ⟨h2a, h2b⟩ := abs_le.mp h2_1
  have htail : 3 * (2 * (1 / 2 : ℝ) ^ 9) < 12 / 1000 := by norm_num
  have h1_lt : e4 ^ 2 / (e4 - 1) < (11 / 5 : ℝ) ^ 2 / (219 / 100 - 1) :=
    div_lt_div₀ (pow_lt_pow_left₀ e4_lt e4_pos.le (by decide)) (by linarith only [e4_gt])
      (by norm_num) (by norm_num)
  have h1_gt : (219 / 100 : ℝ) ^ 2 / (11 / 5 - 1) < e4 ^ 2 / (e4 - 1) :=
    div_lt_div₀ (pow_lt_pow_left₀ e4_gt (by norm_num) (by decide)) (by linarith only [e4_lt])
      (pow_pos e4_pos 2).le (by linarith only [he4_gt1])
  have h2_gt : (219 / 100 : ℝ) ^ 4 / ((11 / 5 : ℝ) ^ 3 - 1) < e4 ^ 4 / (e4 ^ 3 - 1) :=
    div_lt_div₀ (pow_lt_pow_left₀ e4_gt (by norm_num) (by decide))
      (by linarith only [pow_lt_pow_left₀ e4_lt e4_pos.le (n := 3) (by decide)])
      (pow_pos e4_pos 4).le (by linarith only [he43_gt1])
  have h2_lt : e4 ^ 4 / (e4 ^ 3 - 1) < (11 / 5 : ℝ) ^ 4 / ((219 / 100 : ℝ) ^ 3 - 1) :=
    div_lt_div₀ (pow_lt_pow_left₀ e4_lt e4_pos.le (by decide))
      (by linarith only [pow_lt_pow_left₀ e4_gt (by norm_num) (n := 3) (by decide)])
      (by norm_num) (by norm_num)
  have h3_lt : 1 / (e4 * (e4 - 1)) < 1 / ((219 / 100 : ℝ) * (219 / 100 - 1)) :=
    one_div_lt_one_div_of_lt (by norm_num)
      (mul_lt_mul e4_gt (by linarith only [e4_gt]) (by norm_num) e4_pos.le)
  have h4_lt : e4 ^ 4 / (e4 ^ 5 - 1) < (11 / 5 : ℝ) ^ 4 / ((219 / 100 : ℝ) ^ 5 - 1) :=
    div_lt_div₀ (pow_lt_pow_left₀ e4_lt e4_pos.le (by decide))
      (by linarith only [pow_lt_pow_left₀ e4_gt (by norm_num) (n := 5) (by decide)])
      (by norm_num) (by norm_num)
  have hlo_calc : (0 : ℝ) < (219 / 100 : ℝ) ^ 2 / (11 / 5 - 1) -
      (11 / 5 : ℝ) ^ 4 / ((219 / 100 : ℝ) ^ 3 - 1) - 1 / 100 - 3 / 100 - 24 / 1000 := by norm_num
  have hhi_calc : (11 / 5 : ℝ) ^ 2 / (219 / 100 - 1) -
      (219 / 100 : ℝ) ^ 4 / ((11 / 5 : ℝ) ^ 3 - 1) +
      1 / ((219 / 100 : ℝ) * (219 / 100 - 1)) +
      (11 / 5 : ℝ) ^ 4 / ((219 / 100 : ℝ) ^ 5 - 1) + 24 / 1000 < 257 / 100 := by norm_num
  have h4_nn : 0 ≤ e4 ^ 4 / (e4 ^ 5 - 1) :=
    div_nonneg (pow_pos e4_pos 4).le (by linarith only [pow_le_pow_left₀ (by norm_num) e4_gt.le 5])
  have h3_nn : 0 ≤ 1 / (e4 * (e4 - 1)) :=
    one_div_nonneg.mpr (mul_nonneg e4_pos.le (by linarith only [he4_gt1]))
  exact ⟨by linarith only [h1a, h2b, htail, h1_gt, h2_lt, h3_nn, h4_nn, hlo_calc,
      h_10m1_1_bounds.1, h_101_2_bounds.2],
    by linarith only [h1b, h2a, htail, h1_lt, h2_gt, h3_lt, h4_lt, hhi_calc,
      h_10m1_1_bounds.2, h_101_2_bounds.1]⟩

/-- Rigorous series comparison showing $0 < \Psi^{[1, 1, 0; 0]}_{1/2, -1/2; 1/2}(i/2, -i/8, -i/8, 0)
< \Psi^{[1, 2, 2; 0]}_{1/2, -1/2; 1/2}(i/2, -i/8, -i/8, 0)$ under standard Lean axioms. -/
theorem appellPsi_one_two_two_ne_pm_one_one_zero :
    let τ : ℂ := I / 2
    let z : ℂ := -I / 8
    let psiTrue := appellPsi 1 2 2 0 (1 / 2) (-1 / 2) τ z z 0
    let psiWrong := appellPsi 1 1 0 0 (1 / 2) (-1 / 2) τ z z 0
    (0 : ℝ) < psiWrong.re ∧ psiWrong.re < psiTrue.re ∧
      (-psiTrue ≠ psiWrong ∧ psiTrue ≠ psiWrong) := by
  dsimp only
  have h_psiTrue_gt := appellPsi_one_two_two_re_gt
  obtain ⟨h_lo, h_hi⟩ := appellPsi_one_one_zero_re_bounds
  refine ⟨h_lo, lt_trans h_hi (lt_trans (by norm_num) h_psiTrue_gt), ?_, ?_⟩
  · intro heq; have hr := congrArg Complex.re heq; rw [Complex.neg_re] at hr
    linarith only [hr, h_psiTrue_gt, h_lo]
  · intro heq; have hr := congrArg Complex.re heq; linarith only [hr, h_psiTrue_gt, h_hi]

/-- **Disproof of verbatim Proposition 8.2 `2)(i)` (`main.tex:3361–3365`, `arXiv:2301.04028v2`)**:
at the valid parameters $(M, m, m_2, k_1, k_2) = (1, 2, 1, 0, 0)$ ($\heartsuit = \mathrm{I}$,
$2k_1 + k_2 = M - 1$, $m_2 = m - 1 = 1$) and $(\tau, z) = (i/2, -i/8) \in \mathcal{S}_{N=4}$,
the printed superscript $[M, 1, 0; 0]$ yields $-\Psi^{[1, 2, 2; 0]}_{1/2, -1/2; 1/2}(i/2, -i/8,
-i/8, 0) \ne \pm \Psi^{[1, 1, 0; 0]}_{1/2, -1/2; 1/2}(i/2, -i/8, -i/8, 0)$, refuting Proposition
8.2 `2)(i)` both verbatim (without `-`) and even after restoring the leading `-` sign. -/
theorem not_prop_8_2_2_i_superscript_verbatim :
    let τ : ℂ := I / 2
    let z : ℂ := -I / 8
    let k₁ : ℤ := 0
    let k₂ : ℤ := 0
    let psiTrue :=
      -1 * appellPsi 1 2 2 0 ((k₁ : ℝ) + 1 / 2) (-((k₁ : ℝ) + k₂ + 1 / 2)) τ z z 0
    let psiWrong :=
      appellPsi 1 1 0 0 ((k₁ : ℝ) + 1 / 2) (-((k₁ : ℝ) + k₂ + 1 / 2)) τ z z 0
    psiTrue ≠ psiWrong ∧ psiTrue ≠ -psiWrong := by
  dsimp only; simp only [Int.cast_zero, zero_add, neg_mul, one_mul]
  rw [show -(1 / 2 : ℝ) = -1 / 2 by ring]
  obtain ⟨_, _, hneg, hpos⟩ := appellPsi_one_two_two_ne_pm_one_one_zero
  refine ⟨hneg, fun h ↦ hpos ?_⟩; linear_combination -h

end Papers.arxiv_2301_04028
