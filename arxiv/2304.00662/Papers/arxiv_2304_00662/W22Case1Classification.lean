module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Laraiedh, Sergei Silvestrov,
   "Averaging operators on $q$-deformed Witt and $q$-deformed $W(2,2)$ algebras",
   arXiv:2304.00662 (v1), https://arxiv.org/abs/2304.00662, DOI:
   https://doi.org/10.1080/00927872.2025.2460101. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See Papers/arxiv-2304.00662/README.md. -/

public import Papers.arxiv_2304_00662.W22Case2Classification

import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic

/-!
# Section 4 Case 1 Homogeneous Averaging Classification on $\mathcal{W}^q$

Formalizes twist commutativity and the complete Section 4 Case 1 ($q \neq 0, \pm 1$, $q^d = 1$)
classification `isAveragingOp_w22ShiftedOp_case1_iff` on $\mathcal{W}^q$ across all generic and
root-of-unity regimes (`main.tex:1308–1667`, `arXiv:2304.00662v1`:
`\label{lemma3}`, `\label{prop1:q neq 1,-1}`–`\label{prop3:q neq 1,-1}`,
`\label{classification 2}`, `\label{thm:Leibniz1}`, `\label{multiplic:i1}`–`\label{multiplic:v}`),
together with repairs and counterexamples over $\mathbb{Q}$ ($d = 0, -2$) and $\mathbb{Q}(i)$
($q = i$, $d = 4$). -/

public section

namespace Papers.arxiv_2304_00662
namespace QDeformedWitt

section TwistCommutativityAndCase1
variable {K : Type*} [Field K]

private lemma w22_twist_shift_eq_iff {q : K} (hq0 : q ≠ 0) (m d : ℤ) :
    q ^ (m + d) + q ^ (-(m + d)) = q ^ m + q ^ (-m) ↔ q ^ d = 1 ∨ q ^ (2 * m + d) = 1 := by
  have hdiff : (q ^ (m + d) + q ^ (-(m + d))) - (q ^ m + q ^ (-m)) =
      q ^ (-(m + d)) * (q ^ d - 1) * (q ^ (2 * m + d) - 1) := by
    have h1 : q ^ (2 * m + d) = q ^ m * q ^ m * q ^ d := by
      rw [show 2 * m + d = m + m + d by omega, zpow_add₀ hq0, zpow_add₀ hq0]
    rw [h1, zpow_add₀ hq0 m d, zpow_neg, zpow_add₀ hq0 m d, zpow_neg]
    have hqm := zpow_ne_zero m hq0; have hqd := zpow_ne_zero d hq0; field_simp [hqm, hqd]; ring
  rw [← sub_eq_zero, hdiff, mul_eq_zero, mul_eq_zero,
    or_iff_right (zpow_ne_zero (-(m + d)) hq0), sub_eq_zero, sub_eq_zero]
private lemma mul_w22_twist_shift_eq_iff {q : K} (hq0 : q ≠ 0) (a : K) (m d : ℤ) :
    a * (q ^ (m + d) + q ^ (-(m + d))) = (q ^ m + q ^ (-m)) * a ↔
      a = 0 ∨ q ^ d = 1 ∨ q ^ (2 * m + d) = 1 := by
  rw [← sub_eq_zero, show a * (q ^ (m + d) + q ^ (-(m + d))) - (q ^ m + q ^ (-m)) * a =
    a * ((q ^ (m + d) + q ^ (-(m + d))) - (q ^ m + q ^ (-m))) by ring, mul_eq_zero, sub_eq_zero,
    w22_twist_shift_eq_iff hq0 m d]
/-- Exact characterization of when `w22ShiftedOp` commutes with `w22Twist K q` ($q \neq 0$). -/
theorem commute_w22Twist_w22ShiftedOp_iff {q : K} (hq0 : q ≠ 0) (d : ℤ) (f₁ g₁ f₂ g₂ : ℤ → K) :
    (w22Twist K q).comp (w22ShiftedOp K d f₁ g₁ f₂ g₂) =
        (w22ShiftedOp K d f₁ g₁ f₂ g₂).comp (w22Twist K q) ↔
      q ^ d = 1 ∨ ∀ m : ℤ, q ^ (2 * m + d) ≠ 1 →
        f₁ (m + d) = 0 ∧ g₁ (m + d) = 0 ∧ f₂ (m + d) = 0 ∧ g₂ (m + d) = 0 := by
  refine ⟨fun hcomm ↦ or_iff_not_imp_left.mpr fun hqd m hm ↦ ?_, fun h ↦ ?_⟩
  · have hL := LinearMap.congr_fun hcomm (w22L m); have hW := LinearMap.congr_fun hcomm (w22W m)
    simp only [LinearMap.comp_apply, w22ShiftedOp_L, w22ShiftedOp_W, w22Twist_L, w22Twist_W,
      map_add, map_smul, smul_add, smul_smul, w22_smul_L_add_smul_W_eq_iff,
      mul_w22_twist_shift_eq_iff hq0] at hL hW
    exact ⟨hL.1.resolve_right (not_or.mpr ⟨hqd, hm⟩), hL.2.resolve_right (not_or.mpr ⟨hqd, hm⟩),
      hW.1.resolve_right (not_or.mpr ⟨hqd, hm⟩), hW.2.resolve_right (not_or.mpr ⟨hqd, hm⟩)⟩
  · have hr {a : K} {m : ℤ} (ha : q ^ d ≠ 1 → q ^ (2 * m + d) ≠ 1 → a = 0) :
        a = 0 ∨ q ^ d = 1 ∨ q ^ (2 * m + d) = 1 :=
      or_iff_not_imp_right.mpr fun hn ↦ ha (not_or.mp hn).1 (not_or.mp hn).2
    refine w22_ext_L_W (fun m ↦ ?_) (fun m ↦ ?_) <;>
      simp only [LinearMap.comp_apply, w22ShiftedOp_L, w22ShiftedOp_W, w22Twist_L, w22Twist_W,
        map_add, map_smul, smul_add, smul_smul, w22_smul_L_add_smul_W_eq_iff,
        mul_w22_twist_shift_eq_iff hq0]
    · exact ⟨hr fun hqd hm ↦ ((h.resolve_left hqd) m hm).1,
        hr fun hqd hm ↦ ((h.resolve_left hqd) m hm).2.1⟩
    · exact ⟨hr fun hqd hm ↦ ((h.resolve_left hqd) m hm).2.2.1,
        hr fun hqd hm ↦ ((h.resolve_left hqd) m hm).2.2.2⟩
/-- Outside the single-mode resonance $q^{2m + d} = 1$, `w22Twist` commutes iff $q^d = 1$. -/
theorem commute_w22Twist_w22ShiftedOp_iff_zpow_eq_one_of_exists {q : K} (hq0 : q ≠ 0) {d : ℤ}
    {f₁ g₁ f₂ g₂ : ℤ → K} (hex : ∃ m : ℤ, q ^ (2 * m + d) ≠ 1 ∧
      (f₁ (m + d) ≠ 0 ∨ g₁ (m + d) ≠ 0 ∨ f₂ (m + d) ≠ 0 ∨ g₂ (m + d) ≠ 0)) :
    (w22Twist K q).comp (w22ShiftedOp K d f₁ g₁ f₂ g₂) =
        (w22ShiftedOp K d f₁ g₁ f₂ g₂).comp (w22Twist K q) ↔ q ^ d = 1 := by
  rw [commute_w22Twist_w22ShiftedOp_iff hq0]
  refine ⟨fun h ↦ h.resolve_right fun hvan ↦ ?_, Or.inl⟩
  rcases hex with ⟨m, hm, h1 | h2 | h3 | h4⟩
  exacts [h1 (hvan m hm).1, h2 (hvan m hm).2.1, h3 (hvan m hm).2.2.1, h4 (hvan m hm).2.2.2]
/-- When $q \neq 0, \pm 1$ and $q^d = 1$, `w22ShiftedOp` is averaging iff `w22DegZeroOp` is. -/
theorem isAveragingOp_w22ShiftedOp_iff_w22DegZeroOp {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hqm1 : q ≠ -1) {d : ℤ} (hqd : q ^ d = 1) (f₁ g₁ f₂ g₂ : ℤ → K) :
    HomBracket.IsAveragingOp (w22Bracket K q) (w22Twist K q) (w22ShiftedOp K d f₁ g₁ f₂ g₂) ↔
      HomBracket.IsAveragingOp (w22Bracket K q) (w22Twist K q) (w22DegZeroOp K f₁ g₁ f₂ g₂) := by
  have hcd := (commute_w22Twist_w22ShiftedOp_iff hq0 d f₁ g₁ f₂ g₂).mpr (Or.inl hqd)
  have hc0 := w22Twist_comm_w22DegZeroOp q f₁ g₁ f₂ g₂; rw [w22DegZeroOp_def] at hc0 ⊢
  rw [isAveragingOp_w22ShiftedOp_iff_scalarEqs, isAveragingOp_w22ShiftedOp_iff_scalarEqs,
    and_iff_right hcd, and_iff_right hc0]
  have hp (m n : ℤ) : qBracket q (m + d - n) = qBracket q (m + 0 - n) := by
    rw [add_zero, show m + d - n = (m - n) + d by omega,
      qBracket_add_of_zpow_eq_one hq0 hq1 hqm1 hqd]
  exact ⟨fun ⟨a, b, c, d', e, f, g, h⟩ ↦ ⟨fun m n ↦ hp m n ▸ a m n, fun m n ↦ hp m n ▸ b m n,
      fun m n ↦ hp m n ▸ c m n, fun m n ↦ hp m n ▸ d' m n, fun m n ↦ hp m n ▸ e m n,
      fun m n ↦ hp m n ▸ f m n, fun m n ↦ hp m n ▸ g m n, fun m n ↦ hp m n ▸ h m n⟩,
    fun ⟨a, b, c, d', e, f, g, h⟩ ↦ ⟨fun m n ↦ (hp m n).symm ▸ a m n,
      fun m n ↦ (hp m n).symm ▸ b m n, fun m n ↦ (hp m n).symm ▸ c m n,
      fun m n ↦ (hp m n).symm ▸ d' m n, fun m n ↦ (hp m n).symm ▸ e m n,
      fun m n ↦ (hp m n).symm ▸ f m n, fun m n ↦ (hp m n).symm ▸ g m n,
      fun m n ↦ (hp m n).symm ▸ h m n⟩⟩
/-- Any $(f_1, g_1, f_2, g_2)$ supported on $\{m \mid q^{2m} = 1\}$ is averaging ($q^d = 1$). -/
theorem isAveragingOp_w22ShiftedOp_of_supp_zpow_two_eq_one {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hqm1 : q ≠ -1) {d : ℤ} (hqd : q ^ d = 1) {f₁ g₁ f₂ g₂ : ℤ → K}
    (hsupp : ∀ m : ℤ, q ^ (2 * m) ≠ 1 → f₁ m = 0 ∧ g₁ m = 0 ∧ f₂ m = 0 ∧ g₂ m = 0) :
    HomBracket.IsAveragingOp (w22Bracket K q) (w22Twist K q) (w22ShiftedOp K d f₁ g₁ f₂ g₂) := by
  have hc0 := w22Twist_comm_w22DegZeroOp q f₁ g₁ f₂ g₂
  rw [isAveragingOp_w22ShiftedOp_iff_w22DegZeroOp hq0 hq1 hqm1 hqd]
  rw [w22DegZeroOp_def] at hc0 ⊢; rw [isAveragingOp_w22ShiftedOp_iff_scalarEqs, and_iff_right hc0]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro m n <;> rw [add_zero]
  all_goals
    by_cases hm : q ^ (2 * m) = 1
    · by_cases hn : q ^ (2 * n) = 1
      · have hbr0 : qBracket q (m - n) = 0 := by
          rw [qBracket_eq_zero_iff hq0 hq1 hqm1, show 2 * (m - n) = 2 * m - 2 * n by omega,
            zpow_sub₀ hq0, hm, hn, div_one]
        simp [hbr0]
      · obtain ⟨h1, h2, h3, h4⟩ := hsupp n hn
        obtain ⟨h5, h6, h7, h8⟩ := hsupp (m + n) (by
          rw [show 2 * (m + n) = 2 * m + 2 * n by omega, zpow_add₀ hq0, hm, one_mul]; exact hn)
        simp [h1, h2, h3, h4, h5, h6, h7, h8]
    · obtain ⟨h1, h2, h3, h4⟩ := hsupp m hm; simp [h1, h2, h3, h4]
/-- Every $(\nu_1, \nu_2, \nu_3, \nu_4) \in K^4$ is realized at $q^{2m} = 1$ when $q^d = 1$. -/
theorem exists_w22ShiftedOp_values_at_zpow_two_eq_one {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hqm1 : q ≠ -1) {d m : ℤ} (hqd : q ^ d = 1) (hqm : q ^ (2 * m) = 1) (ν₁ ν₂ ν₃ ν₄ : K) :
    ∃ f₁ g₁ f₂ g₂ : ℤ → K,
      HomBracket.IsAveragingOp (w22Bracket K q) (w22Twist K q) (w22ShiftedOp K d f₁ g₁ f₂ g₂) ∧
        f₁ m = ν₁ ∧ f₂ m = ν₂ ∧ g₁ m = ν₃ ∧ g₂ m = ν₄ :=
  ⟨fun k ↦ if k = m then ν₁ else 0, fun k ↦ if k = m then ν₃ else 0,
    fun k ↦ if k = m then ν₂ else 0, fun k ↦ if k = m then ν₄ else 0,
    isAveragingOp_w22ShiftedOp_of_supp_zpow_two_eq_one hq0 hq1 hqm1 hqd fun k hk ↦ by
      have hkm : k ≠ m := fun h ↦ hk (h ▸ hqm); simp [hkm], by simp, by simp, by simp, by simp⟩
/-- Complete seven-family classification `(W1)`–`(W7)` when $q \neq 0, \pm 1$, $q^d = 1$, and
$\forall n \in \mathbb{Z},\; q^{2n} = 1 \leftrightarrow n = 0$ in characteristic zero. -/
theorem isAveragingOp_w22ShiftedOp_case1_generic_iff [CharZero K] {q : K} (hq0 : q ≠ 0)
    (hq1 : q ≠ 1) (hqm1 : q ≠ -1) {d : ℤ} (hqd : q ^ d = 1)
    (hroot : ∀ n : ℤ, q ^ (2 * n) = 1 ↔ n = 0) (f₁ g₁ f₂ g₂ : ℤ → K) :
    HomBracket.IsAveragingOp (w22Bracket K q) (w22Twist K q) (w22ShiftedOp K d f₁ g₁ f₂ g₂) ↔
      (f₁ = 0 ∧ f₂ = 0 ∧ g₂ = 0) ∨ (∀ m ≠ 0, f₁ m = 0 ∧ g₁ m = 0 ∧ f₂ m = 0 ∧ g₂ m = 0) ∨
      (∃ (c b : K) (a : ℤ), c ≠ 0 ∧ a ≠ 0 ∧ (∀ m, f₁ m = if m = 0 then c else 0) ∧
        (∀ m, g₁ m = if m = a then b else 0) ∧ f₂ = 0 ∧ (∀ m, g₂ m = if m = a then c else 0)) ∨
      (∃ (c₂ a s : K) (S : AddSubgroup ℤ), c₂ ≠ 0 ∧ S ≠ ⊥ ∧
        (∀ m, f₁ m = @ite _ (m ∈ S) (Classical.propDecidable _) (a - s * (m : K)) 0) ∧
        (∀ m, g₁ m = @ite _ (m ∈ S) (Classical.propDecidable _)
          ((a - s * (m : K)) * (s * (m : K)) / c₂) 0) ∧
        (∀ m, f₂ m = @ite _ (m ∈ S) (Classical.propDecidable _) c₂ 0) ∧
        (∀ m, g₂ m = @ite _ (m ∈ S) (Classical.propDecidable _) (s * (m : K)) 0)) ∨
      (∃ (c₁ b : K) (S : AddSubgroup ℤ), c₁ ≠ 0 ∧ S ≠ ⊥ ∧
        (∀ m, f₁ m = @ite _ (m ∈ S) (Classical.propDecidable _) c₁ 0) ∧
        (∀ m, g₁ m = @ite _ (m ∈ S) (Classical.propDecidable _) b 0) ∧ f₂ = 0 ∧
        (∀ m, g₂ m = @ite _ (m ∈ S) (Classical.propDecidable _) c₁ 0)) ∨
      (∃ (c₁ s : K) (S : AddSubgroup ℤ), c₁ ≠ 0 ∧ S ≠ ⊥ ∧
        (∀ m, f₁ m = @ite _ (m ∈ S) (Classical.propDecidable _) c₁ 0) ∧
        (∀ m, g₁ m = @ite _ (m ∈ S) (Classical.propDecidable _) (s * (m : K)) 0) ∧ f₂ = 0 ∧
        g₂ = 0) ∨
      (∃ (c₁ s b : K) (S : AddSubgroup ℤ) (a : ℤ), c₁ ≠ 0 ∧ S ≠ ⊥ ∧ a ∉ S ∧
        (∀ m, f₁ m = @ite _ (m ∈ S) (Classical.propDecidable _) c₁ 0) ∧
        (∀ m, g₁ m = @ite _ (m ∈ S) (Classical.propDecidable _) (s * (m : K))
          (@ite _ (m - a ∈ S) (Classical.propDecidable _) (b - s * ((m - a : ℤ) : K)) 0)) ∧
        f₂ = 0 ∧ (∀ m, g₂ m = @ite _ (m - a ∈ S) (Classical.propDecidable _) c₁ 0)) :=
  (isAveragingOp_w22ShiftedOp_iff_w22DegZeroOp hq0 hq1 hqm1 hqd f₁ g₁ f₂ g₂).trans
    (isAveragingOp_w22DegZeroOp_iff
      (fun n ↦ (qBracket_eq_zero_iff hq0 hq1 hqm1 n).trans (hroot n)) f₁ g₁ f₂ g₂)

private def W22Case1NeEqs (q : K) (f₁ g₁ f₂ g₂ : ℤ → K) : Prop :=
  (∀ {m n : ℤ}, q ^ (2 * (m - n)) ≠ 1 → f₁ m * f₁ n = f₁ m * f₁ (m + n) + g₁ m * f₂ (m + n)) ∧
  (∀ {m n : ℤ}, q ^ (2 * (m - n)) ≠ 1 →
    f₁ m * g₁ n + g₁ m * f₁ n = f₁ m * g₁ (m + n) + g₁ m * g₂ (m + n)) ∧
  (∀ {m n : ℤ}, q ^ (2 * (m - n)) ≠ 1 → f₁ m * f₂ n = f₁ m * f₂ (m + n)) ∧
  (∀ {m n : ℤ}, q ^ (2 * (m - n)) ≠ 1 → f₁ m * g₂ n + g₁ m * f₂ n = f₁ m * g₂ (m + n)) ∧
  (∀ {m n : ℤ}, q ^ (2 * (m - n)) ≠ 1 → f₂ m * f₁ n = f₂ m * f₁ (m + n) + g₂ m * f₂ (m + n)) ∧
  (∀ {m n : ℤ}, q ^ (2 * (m - n)) ≠ 1 →
    f₂ m * g₁ n + g₂ m * f₁ n = f₂ m * g₁ (m + n) + g₂ m * g₂ (m + n)) ∧
  (∀ {m n : ℤ}, q ^ (2 * (m - n)) ≠ 1 → f₂ m * f₂ n = f₂ m * f₂ (m + n)) ∧
  (∀ {m n : ℤ}, q ^ (2 * (m - n)) ≠ 1 → f₂ m * g₂ n + g₂ m * f₂ n = f₂ m * g₂ (m + n))

private abbrev W22Case1Classified (q : K) (f₁ g₁ f₂ g₂ : ℤ → K) : Prop :=
  (∀ m : ℤ, q ^ (2 * m) ≠ 1 → f₁ m = 0 ∧ g₁ m = 0 ∧ f₂ m = 0 ∧ g₂ m = 0) ∨
  (f₁ = 0 ∧ f₂ = 0 ∧ (∀ m : ℤ, q ^ (2 * m) ≠ 1 → g₂ m = 0) ∧
    (g₂ = 0 ∨ ∀ m : ℤ, q ^ (4 * m) ≠ 1 → g₁ m = 0)) ∨
  (∃ (c₂ a : K) (S : Set ℤ) (g : ℤ → K), c₂ ≠ 0 ∧ 0 ∈ S ∧ (∃ m₀ ∈ S, q ^ (2 * m₀) ≠ 1) ∧
    (∀ m ∈ S, ∀ n : ℤ, q ^ (2 * (m - n)) ≠ 1 → (n ∈ S ↔ m + n ∈ S)) ∧
    (∀ m ∉ S, g m = 0) ∧
    (∀ m ∈ S, ∀ n ∈ S, q ^ (2 * (m - n)) ≠ 1 → g (m + n) = g m + g n) ∧
    (∀ m, f₁ m = @ite _ (m ∈ S) (Classical.propDecidable _) (a - g m) 0) ∧
    (∀ m, g₁ m = @ite _ (m ∈ S) (Classical.propDecidable _) ((a - g m) * g m / c₂) 0) ∧
    (∀ m, f₂ m = @ite _ (m ∈ S) (Classical.propDecidable _) c₂ 0) ∧ g₂ = g) ∨
  (f₂ = 0 ∧ ∃ (c₁ : K) (S T : Set ℤ), c₁ ≠ 0 ∧ 0 ∈ S ∧
    ((∃ m₁ ∈ S, q ^ (2 * m₁) ≠ 1) ∨ (∃ m₀ ∈ T, q ^ (2 * m₀) ≠ 1)) ∧
    (∀ m ∈ S, ∀ n : ℤ, q ^ (2 * (m - n)) ≠ 1 → (n ∈ S ↔ m + n ∈ S)) ∧
    (∀ m ∈ S, ∀ n : ℤ, q ^ (2 * (m - n)) ≠ 1 → (n ∈ T ↔ m + n ∈ T)) ∧
    (∀ m ∈ T, ∀ n : ℤ, q ^ (2 * (m - n)) ≠ 1 → (n ∈ S ↔ m + n ∈ T)) ∧
    (∀ m, f₁ m = @ite _ (m ∈ S) (Classical.propDecidable _) c₁ 0) ∧
    (∀ m, g₂ m = @ite _ (m ∈ T) (Classical.propDecidable _) c₁ 0) ∧
    (∀ m ∉ S ∪ T, g₁ m = 0) ∧
    (∀ m n : ℤ, q ^ (2 * (m - n)) ≠ 1 →
      f₁ m * g₁ n + g₁ m * f₁ n = f₁ m * g₁ (m + n) + g₁ m * g₂ (m + n)))

private theorem isAveragingOp_w22ShiftedOp_case1_iff_neEqs {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hqm1 : q ≠ -1) {d : ℤ} (hqd : q ^ d = 1) (f₁ g₁ f₂ g₂ : ℤ → K) :
    HomBracket.IsAveragingOp (w22Bracket K q) (w22Twist K q) (w22ShiftedOp K d f₁ g₁ f₂ g₂) ↔
      W22Case1NeEqs q f₁ g₁ f₂ g₂ := by
  classical
  rw [isAveragingOp_w22ShiftedOp_iff_w22DegZeroOp hq0 hq1 hqm1 hqd]
  have hc0 := w22Twist_comm_w22DegZeroOp q f₁ g₁ f₂ g₂
  rw [w22DegZeroOp_def] at hc0 ⊢
  rw [isAveragingOp_w22ShiftedOp_iff_scalarEqs, and_iff_right hc0]
  have hc (A B : K) (m n : ℤ) :
      A * qBracket q (m - n) = B * qBracket q (m + 0 - n) ↔
        (q ^ (2 * (m - n)) ≠ 1 → A = B) := by
    rw [add_zero]
    exact ⟨fun h hmn ↦ mul_right_cancel₀
        (fun hz ↦ hmn ((qBracket_eq_zero_iff hq0 hq1 hqm1 _).mp hz)) h,
      fun h ↦ if hmn : q ^ (2 * (m - n)) = 1 then
        by rw [(qBracket_eq_zero_iff hq0 hq1 hqm1 _).mpr hmn, mul_zero, mul_zero]
        else by rw [h hmn]⟩
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨fun {m n} ↦ (hc _ _ m n).mp (h1 m n),
      fun {m n} ↦ (hc _ _ m n).mp (h2 m n), fun {m n} ↦ (hc _ _ m n).mp (h3 m n),
      fun {m n} ↦ (hc _ _ m n).mp (h4 m n), fun {m n} ↦ (hc _ _ m n).mp (h5 m n),
      fun {m n} ↦ (hc _ _ m n).mp (h6 m n), fun {m n} ↦ (hc _ _ m n).mp (h7 m n),
      fun {m n} ↦ (hc _ _ m n).mp (h8 m n)⟩,
    fun ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ ↦ ⟨fun m n ↦ (hc _ _ m n).mpr e1,
      fun m n ↦ (hc _ _ m n).mpr e2, fun m n ↦ (hc _ _ m n).mpr e3,
      fun m n ↦ (hc _ _ m n).mpr e4, fun m n ↦ (hc _ _ m n).mpr e5,
      fun m n ↦ (hc _ _ m n).mpr e6, fun m n ↦ (hc _ _ m n).mpr e7,
      fun m n ↦ (hc _ _ m n).mpr e8⟩⟩

private lemma zpow_two_mul_add_ne_one_of_eq_one {q : K} (hq0 : q ≠ 0) {m k : ℤ}
    (hm : q ^ (2 * m) ≠ 1) (hk : q ^ (2 * k) = 1) : q ^ (2 * (m + k)) ≠ 1 := by
  rw [show 2 * (m + k) = 2 * m + 2 * k by omega, zpow_add₀ hq0, hk, mul_one]; exact hm

private lemma zpow_two_mul_sub_ne_one_of_eq_one {q : K} (hq0 : q ≠ 0) {m k : ℤ}
    (hm : q ^ (2 * m) ≠ 1) (hk : q ^ (2 * k) = 1) : q ^ (2 * (m - k)) ≠ 1 := by
  rw [show 2 * (m - k) = 2 * m - 2 * k by omega, zpow_sub₀ hq0, hk, div_one]; exact hm

private lemma zpow_two_mul_sub_ne_one_of_eq_one_left {q : K} (hq0 : q ≠ 0) {k m : ℤ}
    (hk : q ^ (2 * k) = 1) (hm : q ^ (2 * m) ≠ 1) : q ^ (2 * (k - m)) ≠ 1 := by
  rw [show 2 * (k - m) = 2 * k - 2 * m by omega, zpow_sub₀ hq0, hk, one_div]
  exact inv_ne_one.mpr hm

private lemma zpow_two_mul_ne_one_of_sub_of_eq_one {q : K} (hq0 : q ≠ 0) {m n : ℤ}
    (hmn : q ^ (2 * (m - n)) ≠ 1) (hm : q ^ (2 * m) = 1) :
    q ^ (2 * n) ≠ 1 ∧ q ^ (2 * (m + n)) ≠ 1 := by
  refine ⟨fun hn ↦ hmn ?_, fun hadd ↦ hmn ?_⟩
  · rw [show 2 * (m - n) = 2 * m - 2 * n by omega, zpow_sub₀ hq0, hm, hn, div_one]
  · have hn : q ^ (2 * n) = 1 := by
      rw [show 2 * n = 2 * (m + n) - 2 * m by omega, zpow_sub₀ hq0, hadd, hm, div_one]
    rw [show 2 * (m - n) = 2 * m - 2 * n by omega, zpow_sub₀ hq0, hm, hn, div_one]

private lemma case1_neEqs_of_classified {q : K} (hq0 : q ≠ 0) {f₁ g₁ f₂ g₂ : ℤ → K}
    (hC : W22Case1Classified q f₁ g₁ f₂ g₂) : W22Case1NeEqs q f₁ g₁ f₂ g₂ := by
  classical
  rcases hC with hC1 | ⟨rfl, rfl, hg₂, hg⟩ |
      ⟨c₂, a, S, g, hc₂, _, _, hS, hg_out, hg_add, hf₁, hg₁, hf₂, rfl⟩ |
      ⟨rfl, c₁, S, T, hc₁, _, _, hSS, hST, hTS, hf₁, hg₂, _, heq2⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro m n hmn
    all_goals
      by_cases hm : q ^ (2 * m) = 1
      · obtain ⟨hn, hadd⟩ := zpow_two_mul_ne_one_of_sub_of_eq_one hq0 hmn hm
        obtain ⟨hf₁n, hg₁n, hf₂n, hg₂n⟩ := hC1 n hn
        obtain ⟨hf₁a, hg₁a, hf₂a, hg₂a⟩ := hC1 (m + n) hadd
        simp [hf₁n, hg₁n, hf₂n, hg₂n, hf₁a, hg₁a, hf₂a, hg₂a]
      · obtain ⟨hf₁m, hg₁m, hf₂m, hg₂m⟩ := hC1 m hm; simp [hf₁m, hg₁m, hf₂m, hg₂m]
  · refine ⟨fun _ ↦ by simp, fun {m n} hmn ↦ ?_, fun _ ↦ by simp, fun _ ↦ by simp,
        fun _ ↦ by simp, fun {m n} hmn ↦ ?_, fun _ ↦ by simp, fun _ ↦ by simp⟩
    · simp only [Pi.zero_apply, mul_zero, zero_mul, add_zero]
      rcases hg with rfl | hg₁
      · simp
      · by_cases hadd : q ^ (2 * (m + n)) = 1
        · have h4 : q ^ (4 * m) ≠ 1 := fun h4 ↦ hmn <| by
            rw [show 2 * (m - n) = 4 * m - 2 * (m + n) by omega, zpow_sub₀ hq0, h4, hadd, div_one]
          simp [hg₁ m h4]
        · simp [hg₂ (m + n) hadd]
    · simp only [Pi.zero_apply, zero_mul, zero_add]
      by_cases hm : q ^ (2 * m) = 1
      · simp [hg₂ (m + n) (zpow_two_mul_ne_one_of_sub_of_eq_one hq0 hmn hm).2]
      · simp [hg₂ m hm]
  · refine ⟨fun {m n} hmn ↦ ?_, fun {m n} hmn ↦ ?_, fun {m n} hmn ↦ by
        simp only [hf₁, hf₂]
        by_cases hm : m ∈ S
        · by_cases hn : n ∈ S
          · simp [hm, hn, (hS m hm n hmn).mp hn]
          · simp [hm, hn, show m + n ∉ S from fun h ↦ hn ((hS m hm n hmn).mpr h)]
        · simp [hm],
      fun {m n} hmn ↦ ?_, fun {m n} hmn ↦ ?_, fun {m n} hmn ↦ ?_, fun {m n} hmn ↦ by
        simp only [hf₂]
        by_cases hm : m ∈ S
        · by_cases hn : n ∈ S
          · simp [hm, hn, (hS m hm n hmn).mp hn]
          · simp [hm, hn, show m + n ∉ S from fun h ↦ hn ((hS m hm n hmn).mpr h)]
        · simp [hm],
      fun {m n} hmn ↦ ?_⟩
    all_goals
      simp only [hf₁, hg₁, hf₂]
      by_cases hm : m ∈ S
      · by_cases hn : n ∈ S
        · have haddS : m + n ∈ S := (hS m hm n hmn).mp hn
          have hgadd : g₂ (m + n) = g₂ m + g₂ n := hg_add m hm n hn hmn
          simp only [hm, hn, haddS, ↓reduceIte, hgadd]; field_simp [hc₂]; ring
        · have haddS : m + n ∉ S := fun h ↦ hn ((hS m hm n hmn).mpr h)
          simp [hm, hn, haddS, hg_out n hn, hg_out (m + n) haddS]
      · simp [hm, hg_out m hm]
  · refine ⟨fun {m n} hmn ↦ ?_, fun {m n} ↦ heq2 m n, fun _ ↦ by simp, fun {m n} hmn ↦ ?_,
        fun _ ↦ by simp, fun {m n} hmn ↦ ?_, fun _ ↦ by simp, fun _ ↦ by simp⟩
    · simp only [hf₁, Pi.zero_apply, mul_zero, add_zero]
      by_cases hm : m ∈ S
      · simp [hm, hSS m hm n hmn]
      · simp [hm]
    · simp only [hf₁, hg₂, Pi.zero_apply, mul_zero, add_zero]
      by_cases hm : m ∈ S
      · simp [hm, hST m hm n hmn]
      · simp [hm]
    · simp only [hf₁, hg₂, Pi.zero_apply, zero_mul, zero_add]
      by_cases hm : m ∈ T
      · simp [hm, hTS m hm n hmn]
      · simp [hm]

private lemma case1_subcase_f₂_ne {q : K} (hq0 : q ≠ 0) {f₁ g₁ f₂ g₂ : ℤ → K}
    (he : W22Case1NeEqs q f₁ g₁ f₂ g₂) {m₀ : ℤ} (hm₀ : q ^ (2 * m₀) ≠ 1) (hfm₀ : f₂ m₀ ≠ 0) :
    W22Case1Classified q f₁ g₁ f₂ g₂ := by
  classical
  rcases he with ⟨he1, -, he3, he4, he5, -, he7, he8⟩
  have hc0 : f₂ 0 = f₂ m₀ :=
    mul_left_cancel₀ hfm₀ (by simpa using he7 (by simpa using hm₀ : q ^ (2 * (m₀ - 0)) ≠ 1))
  set c₂ := f₂ 0
  have hc₂ : c₂ ≠ 0 := hc0.symm ▸ hfm₀
  let S : Set ℤ := {k : ℤ | f₂ k ≠ 0}
  have hm₀S : m₀ ∈ S := hfm₀
  have hS_ne : ∀ {k : ℤ}, q ^ (2 * k) ≠ 1 → f₂ k ≠ 0 → f₂ k = c₂ := fun {k} hqk hfk ↦
    (mul_left_cancel₀ hfk (by simpa using he7 (by simpa using hqk : q ^ (2 * (k - 0)) ≠ 1))).symm
  have hS_val : ∀ {k : ℤ}, f₂ k ≠ 0 → f₂ k = c₂ := fun {k} hfk ↦ by
    by_cases hqk : q ^ (2 * k) = 1
    · have hmk := zpow_two_mul_sub_ne_one_of_eq_one hq0 hm₀ hqk
      have heq : f₂ k = f₂ (m₀ + k) := mul_left_cancel₀ hfm₀ (he7 hmk)
      exact heq.trans (hS_ne (zpow_two_mul_add_ne_one_of_eq_one hq0 hm₀ hqk) (heq ▸ hfk))
    · exact hS_ne hqk hfk
  have hf₂_eq : ∀ k : ℤ, f₂ k = @ite _ (k ∈ S) (Classical.propDecidable _) c₂ 0 := fun k ↦
    if hk : k ∈ S then by simp [hk, hS_val hk] else by simp [hk, not_not.mp hk]
  have hS_cl : ∀ m ∈ S, ∀ n : ℤ, q ^ (2 * (m - n)) ≠ 1 → (n ∈ S ↔ m + n ∈ S) :=
      fun m hm n hmn ↦ by
    change f₂ n ≠ 0 ↔ f₂ (m + n) ≠ 0; rw [mul_left_cancel₀ hm (he7 hmn)]
  have hg₂_ne_out {k : ℤ} (hkS : k ∉ S) (hqk : q ^ (2 * k) ≠ 1) : g₂ k = 0 := by
    have hfk : f₂ k = 0 := not_not.mp hkS
    have h := he8 (by simpa using hqk : q ^ (2 * (k - 0)) ≠ 1)
    simp only [add_zero, hfk, zero_mul, zero_add, show f₂ 0 = c₂ from rfl] at h
    exact (mul_eq_zero.mp h).resolve_right hc₂
  have hg₂_out : ∀ k ∉ S, g₂ k = 0 := fun k hkS ↦ by
    by_cases hqk : q ^ (2 * k) = 1
    · have hmk := zpow_two_mul_sub_ne_one_of_eq_one hq0 hm₀ hqk
      have hmkS : m₀ + k ∉ S := fun h ↦ hkS ((hS_cl m₀ hm₀S k hmk).mpr h)
      have hgm := hg₂_ne_out hmkS (zpow_two_mul_add_ne_one_of_eq_one hq0 hm₀ hqk)
      have h := he8 hmk; have hfk : f₂ k = 0 := not_not.mp hkS
      simp only [hf₂_eq m₀, hm₀S, ↓reduceIte, hfk, mul_zero, add_zero, hgm] at h
      exact (mul_eq_zero.mp h).resolve_left hc₂
    · exact hg₂_ne_out hkS hqk
  have hg₂_add : ∀ m ∈ S, ∀ n ∈ S, q ^ (2 * (m - n)) ≠ 1 → g₂ (m + n) = g₂ m + g₂ n :=
      fun m hm n hn hmn ↦ by
    have h := he8 hmn
    simp only [hf₂_eq m, hm, hf₂_eq n, hn, ↓reduceIte] at h
    exact mul_left_cancel₀ hc₂ (by linear_combination -h)
  set a := f₁ 0
  have hf₁_ne_out {k : ℤ} (hkS : k ∉ S) (hqk : q ^ (2 * k) ≠ 1) : f₁ k = 0 := by
    have hfk : f₂ k = 0 := not_not.mp hkS
    have h := he3 (by simpa using hqk : q ^ (2 * (k - 0)) ≠ 1)
    simp only [add_zero, hfk, mul_zero, show f₂ 0 = c₂ from rfl] at h
    exact (mul_eq_zero.mp h).resolve_right hc₂
  have hf₁_ne_in {k : ℤ} (hkS : k ∈ S) (hqk : q ^ (2 * k) ≠ 1) : f₁ k = a - g₂ k := by
    have h := he5 (by simpa using hqk : q ^ (2 * (k - 0)) ≠ 1)
    simp only [add_zero, hf₂_eq k, hkS, ↓reduceIte] at h
    exact mul_left_cancel₀ hc₂ (by linear_combination -h)
  have hf₁_eq : ∀ m : ℤ, f₁ m = @ite _ (m ∈ S) (Classical.propDecidable _) (a - g₂ m) 0 :=
      fun m ↦ by
    by_cases hmS : m ∈ S
    · simp only [hmS, ↓reduceIte]
      by_cases hqm : q ^ (2 * m) = 1
      · have hmk := zpow_two_mul_sub_ne_one_of_eq_one hq0 hm₀ hqm
        have hmm₀ : m₀ + m ∈ S := (hS_cl m₀ hm₀S m hmk).mp hmS
        have hqm' := zpow_two_mul_add_ne_one_of_eq_one hq0 hm₀ hqm
        have h := he5 hmk
        simp only [hf₂_eq m₀, hm₀S, hf₂_eq (m₀ + m), hmm₀, ↓reduceIte, hf₁_ne_in hmm₀ hqm',
          hg₂_add m₀ hm₀S m hmS hmk] at h
        exact mul_left_cancel₀ hc₂ (by linear_combination h)
      · exact hf₁_ne_in hmS hqm
    · simp only [hmS, ↓reduceIte]
      by_cases hqm : q ^ (2 * m) = 1
      · have hkm := zpow_two_mul_sub_ne_one_of_eq_one_left hq0 hqm hm₀
        have hmk := zpow_two_mul_sub_ne_one_of_eq_one hq0 hm₀ hqm
        have hmm₀ : m + m₀ ∉ S := fun h ↦ hmS ((hS_cl m₀ hm₀S m hmk).mpr (add_comm m m₀ ▸ h))
        have h := he3 hkm
        simp only [hf₂_eq m₀, hm₀S, hf₂_eq (m + m₀), hmm₀, ↓reduceIte, mul_zero] at h
        exact (mul_eq_zero.mp h).resolve_right hc₂
      · exact hf₁_ne_out hmS hqm
  have hg₁_eq :
      ∀ m : ℤ, g₁ m = @ite _ (m ∈ S) (Classical.propDecidable _) ((a - g₂ m) * g₂ m / c₂) 0 :=
      fun m ↦ by
    by_cases hmS : m ∈ S
    · simp only [hmS, ↓reduceIte]
      by_cases hqm : q ^ (2 * m) = 1
      · have hkm := zpow_two_mul_sub_ne_one_of_eq_one_left hq0 hqm hm₀
        have hmk := zpow_two_mul_sub_ne_one_of_eq_one hq0 hm₀ hqm
        have hmm₀ : m + m₀ ∈ S := add_comm m m₀ ▸ (hS_cl m₀ hm₀S m hmk).mp hmS
        have hgadd : g₂ (m + m₀) = g₂ m + g₂ m₀ := by
          rw [add_comm m m₀, hg₂_add m₀ hm₀S m hmS hmk, add_comm]
        have h := he1 hkm
        simp only [hf₁_eq m, hmS, hf₁_eq m₀, hm₀S, hf₁_eq (m + m₀), hmm₀, hf₂_eq (m + m₀),
          ↓reduceIte, hgadd] at h
        rw [eq_div_iff hc₂]; linear_combination -h
      · have h := he1 (by simpa using hqm : q ^ (2 * (m - 0)) ≠ 1)
        simp only [add_zero, hf₁_eq m, hmS, hf₂_eq m, ↓reduceIte] at h
        rw [eq_div_iff hc₂]; linear_combination -h
    · simp only [hmS, ↓reduceIte]
      by_cases hqm : q ^ (2 * m) = 1
      · have hkm := zpow_two_mul_sub_ne_one_of_eq_one_left hq0 hqm hm₀
        have hmk := zpow_two_mul_sub_ne_one_of_eq_one hq0 hm₀ hqm
        have hmm₀ : m + m₀ ∉ S := fun h ↦ hmS ((hS_cl m₀ hm₀S m hmk).mpr (add_comm m m₀ ▸ h))
        have h := he4 hkm
        simp only [hf₁_eq m, hmS, hf₂_eq m₀, hm₀S, ↓reduceIte, zero_mul, zero_add,
          hg₂_out (m + m₀) hmm₀] at h
        exact (mul_eq_zero.mp h).resolve_right hc₂
      · have h := he4 (by simpa using hqm : q ^ (2 * (m - 0)) ≠ 1)
        simp only [add_zero, hf₁_eq m, hmS, ↓reduceIte, zero_mul, zero_add,
          show f₂ 0 = c₂ from rfl] at h
        exact (mul_eq_zero.mp h).resolve_right hc₂
  exact Or.inr (Or.inr (Or.inl ⟨c₂, a, S, g₂, hc₂, hc₂, ⟨m₀, hm₀S, hm₀⟩, hS_cl, hg₂_out,
    hg₂_add, hf₁_eq, hg₁_eq, hf₂_eq, rfl⟩))

private lemma case1_subcase_f₂_zero_ST {q : K} (hq0 : q ≠ 0) {f₁ g₁ f₂ g₂ : ℤ → K}
    (he : W22Case1NeEqs q f₁ g₁ f₂ g₂) (hf₂ : f₂ = 0)
    (hdisj : (∃ m₁ : ℤ, q ^ (2 * m₁) ≠ 1 ∧ f₁ m₁ ≠ 0) ∨
      (∃ m₀ : ℤ, q ^ (2 * m₀) ≠ 1 ∧ g₂ m₀ ≠ 0)) : W22Case1Classified q f₁ g₁ f₂ g₂ := by
  classical
  rcases he with ⟨he1, he2, -, he4, -, he6, -, -⟩
  have hf₂_at (m : ℤ) : f₂ m = 0 := congrFun hf₂ m
  have hf₁0 : f₁ 0 ≠ 0 := by
    rcases hdisj with ⟨m₁, hm₁, hfm₁⟩ | ⟨m₀, hm₀, hgm₀⟩
    · have hc := mul_left_cancel₀ hfm₁ (by simpa [hf₂_at] using he1 (by simpa using hm₁ :
        q ^ (2 * (m₁ - 0)) ≠ 1))
      exact hc.symm ▸ hfm₁
    · have hc := mul_left_cancel₀ hgm₀ (by simpa [hf₂_at] using he6 (by simpa using hm₀ :
        q ^ (2 * (m₀ - 0)) ≠ 1))
      exact hc ▸ hgm₀
  set c₁ := f₁ 0
  let S : Set ℤ := {k : ℤ | f₁ k ≠ 0}
  let T : Set ℤ := {k : ℤ | g₂ k ≠ 0}
  have hf₁_ne : ∀ {k : ℤ}, q ^ (2 * k) ≠ 1 → f₁ k ≠ 0 → f₁ k = c₁ := fun {k} hqk hfk ↦
    (mul_left_cancel₀ hfk (by simpa [hf₂_at] using he1 (by simpa using hqk :
      q ^ (2 * (k - 0)) ≠ 1))).symm
  have hg₂_ne : ∀ {k : ℤ}, q ^ (2 * k) ≠ 1 → g₂ k ≠ 0 → g₂ k = c₁ := fun {k} hqk hgk ↦
    (mul_left_cancel₀ hgk (by simpa [hf₂_at] using he6 (by simpa using hqk :
      q ^ (2 * (k - 0)) ≠ 1))).symm
  have hf₁_eq : ∀ k : ℤ, f₁ k = @ite _ (k ∈ S) (Classical.propDecidable _) c₁ 0 := by
    rcases hdisj with ⟨m₁, hm₁, hfm₁⟩ | ⟨m₀, hm₀, hgm₀⟩
    · intro k; by_cases hkS : k ∈ S
      · simp only [hkS, ↓reduceIte]
        by_cases hqk : q ^ (2 * k) = 1
        · have hmk := zpow_two_mul_sub_ne_one_of_eq_one hq0 hm₁ hqk
          have heq := mul_left_cancel₀ hfm₁ (by simpa [hf₂_at] using he1 hmk)
          exact heq.trans (hf₁_ne (zpow_two_mul_add_ne_one_of_eq_one hq0 hm₁ hqk) (heq ▸ hkS))
        · exact hf₁_ne hqk hkS
      · simp only [hkS, ↓reduceIte]; exact not_not.mp hkS
    · intro k; by_cases hkS : k ∈ S
      · simp only [hkS, ↓reduceIte]
        by_cases hqk : q ^ (2 * k) = 1
        · have hmk := zpow_two_mul_sub_ne_one_of_eq_one hq0 hm₀ hqk
          have heq := mul_left_cancel₀ hgm₀ (by simpa [hf₂_at] using he6 hmk)
          exact heq.trans (hg₂_ne (zpow_two_mul_add_ne_one_of_eq_one hq0 hm₀ hqk) (heq ▸ hkS))
        · exact hf₁_ne hqk hkS
      · simp only [hkS, ↓reduceIte]; exact not_not.mp hkS
  have hg₂_eq : ∀ k : ℤ, g₂ k = @ite _ (k ∈ T) (Classical.propDecidable _) c₁ 0 := by
    rcases hdisj with ⟨m₁, hm₁, hfm₁⟩ | ⟨m₀, hm₀, hgm₀⟩
    · intro k; by_cases hkT : k ∈ T
      · simp only [hkT, ↓reduceIte]
        by_cases hqk : q ^ (2 * k) = 1
        · have hmk := zpow_two_mul_sub_ne_one_of_eq_one hq0 hm₁ hqk
          have heq := mul_left_cancel₀ hfm₁ (by simpa [hf₂_at] using he4 hmk)
          exact heq.trans (hg₂_ne (zpow_two_mul_add_ne_one_of_eq_one hq0 hm₁ hqk) (heq ▸ hkT))
        · exact hg₂_ne hqk hkT
      · simp only [hkT, ↓reduceIte]; exact not_not.mp hkT
    · intro k; by_cases hkT : k ∈ T
      · simp only [hkT, ↓reduceIte]
        by_cases hqk : q ^ (2 * k) = 1
        · by_cases hall : ∀ m : ℤ, q ^ (2 * m) ≠ 1 → f₁ m = 0
          · have hm₀k := zpow_two_mul_sub_ne_one_of_eq_one hq0 hm₀ hqk
            have hm' : q ^ (2 * (k - (m₀ - k))) ≠ 1 := by
              rw [show 2 * (k - (m₀ - k)) = 4 * k - 2 * m₀ by omega,
                show (4 * k : ℤ) = 2 * k + 2 * k by omega, zpow_sub₀ hq0, zpow_add₀ hq0, hqk,
                one_mul, one_div]; exact inv_ne_one.mpr hm₀
            have h := he6 hm'
            simp only [hf₂_at, zero_mul, zero_add, hall _ hm₀k, mul_zero,
              show k + (m₀ - k) = m₀ by omega] at h
            exact absurd ((mul_eq_zero.mp h.symm).resolve_left hkT) hgm₀
          · push Not at hall; rcases hall with ⟨m₁, hm₁, hfm₁⟩
            have hmk := zpow_two_mul_sub_ne_one_of_eq_one hq0 hm₁ hqk
            have heq := mul_left_cancel₀ hfm₁ (by simpa [hf₂_at] using he4 hmk)
            exact heq.trans (hg₂_ne (zpow_two_mul_add_ne_one_of_eq_one hq0 hm₁ hqk) (heq ▸ hkT))
        · exact hg₂_ne hqk hkT
      · simp only [hkT, ↓reduceIte]; exact not_not.mp hkT
  have hSS : ∀ m ∈ S, ∀ n : ℤ, q ^ (2 * (m - n)) ≠ 1 → (n ∈ S ↔ m + n ∈ S) :=
      fun m hm n hmn ↦ by
    have heq : f₁ m * f₁ n = f₁ m * f₁ (m + n) := by simpa [hf₂_at] using he1 hmn
    change f₁ n ≠ 0 ↔ f₁ (m + n) ≠ 0; rw [mul_left_cancel₀ hm heq]
  have hST : ∀ m ∈ S, ∀ n : ℤ, q ^ (2 * (m - n)) ≠ 1 → (n ∈ T ↔ m + n ∈ T) :=
      fun m hm n hmn ↦ by
    have heq : f₁ m * g₂ n = f₁ m * g₂ (m + n) := by simpa [hf₂_at] using he4 hmn
    change g₂ n ≠ 0 ↔ g₂ (m + n) ≠ 0; rw [mul_left_cancel₀ hm heq]
  have hTS : ∀ m ∈ T, ∀ n : ℤ, q ^ (2 * (m - n)) ≠ 1 → (n ∈ S ↔ m + n ∈ T) :=
      fun m hm n hmn ↦ by
    have heq : g₂ m * f₁ n = g₂ m * g₂ (m + n) := by simpa [hf₂_at] using he6 hmn
    change f₁ n ≠ 0 ↔ g₂ (m + n) ≠ 0; rw [mul_left_cancel₀ hm heq]
  have hg₁_out : ∀ m ∉ S ∪ T, g₁ m = 0 := fun m hm ↦ by
    have hmS : m ∉ S := fun h ↦ hm (Or.inl h)
    have hmT : m ∉ T := fun h ↦ hm (Or.inr h)
    have hfm : f₁ m = 0 := not_not.mp hmS
    by_cases hqm : q ^ (2 * m) = 1
    · rcases hdisj with ⟨m₁, hm₁, hfm₁⟩ | ⟨m₀, hm₀, hgm₀⟩
      · have hm₁S : m₁ ∈ S := hfm₁
        have hkm := zpow_two_mul_sub_ne_one_of_eq_one_left hq0 hqm hm₁
        have hmk := zpow_two_mul_sub_ne_one_of_eq_one hq0 hm₁ hqm
        have hmm₁ : m + m₁ ∉ T := fun h ↦ hmT ((hST m₁ hm₁S m hmk).mpr (add_comm m m₁ ▸ h))
        have hgm : g₂ (m + m₁) = 0 := not_not.mp hmm₁
        have h := he2 hkm
        simp only [hfm, zero_mul, zero_add, hgm, mul_zero, hf₁_eq m₁, hm₁S, ↓reduceIte] at h
        exact (mul_eq_zero.mp h).resolve_right hf₁0
      · by_cases hall : ∀ k : ℤ, q ^ (2 * k) ≠ 1 → f₁ k = 0
        · have hm₀T : m₀ ∈ T := hgm₀
          have hm₀m := zpow_two_mul_sub_ne_one_of_eq_one hq0 hm₀ hqm
          have hm' : q ^ (2 * (m - (m₀ - m))) ≠ 1 := by
            rw [show 2 * (m - (m₀ - m)) = 4 * m - 2 * m₀ by omega,
              show (4 * m : ℤ) = 2 * m + 2 * m by omega, zpow_sub₀ hq0, zpow_add₀ hq0, hqm,
              one_mul, one_div]; exact inv_ne_one.mpr hm₀
          have h := he2 hm'
          simp only [hfm, zero_mul, zero_add, hall _ hm₀m, mul_zero,
            show m + (m₀ - m) = m₀ by omega, hg₂_eq m₀, hm₀T, ↓reduceIte] at h
          exact (mul_eq_zero.mp h.symm).resolve_right hf₁0
        · push Not at hall; rcases hall with ⟨m₁, hm₁, hfm₁⟩
          have hm₁S : m₁ ∈ S := hfm₁
          have hkm := zpow_two_mul_sub_ne_one_of_eq_one_left hq0 hqm hm₁
          have hmk := zpow_two_mul_sub_ne_one_of_eq_one hq0 hm₁ hqm
          have hmm₁ : m + m₁ ∉ T := fun h ↦ hmT ((hST m₁ hm₁S m hmk).mpr (add_comm m m₁ ▸ h))
          have hgm : g₂ (m + m₁) = 0 := not_not.mp hmm₁
          have h := he2 hkm
          simp only [hfm, zero_mul, zero_add, hgm, mul_zero, hf₁_eq m₁, hm₁S, ↓reduceIte] at h
          exact (mul_eq_zero.mp h).resolve_right hf₁0
    · have hgm : g₂ m = 0 := not_not.mp hmT
      have h := he2 (by simpa using hqm : q ^ (2 * (m - 0)) ≠ 1)
      simp only [add_zero, hfm, zero_mul, zero_add, hgm, mul_zero, show f₁ 0 = c₁ from rfl] at h
      exact (mul_eq_zero.mp h).resolve_right hf₁0
  exact Or.inr (Or.inr (Or.inr ⟨hf₂, c₁, S, T, hf₁0, hf₁0,
    hdisj.imp (fun ⟨m₁, hm₁, h⟩ ↦ ⟨m₁, h, hm₁⟩) (fun ⟨m₀, hm₀, h⟩ ↦ ⟨m₀, h, hm₀⟩),
    hSS, hST, hTS, hf₁_eq, hg₂_eq, hg₁_out, fun m n hmn ↦ he2 hmn⟩))

private lemma case1_subcase_f₂_eq_zero {q : K} (hq0 : q ≠ 0) {f₁ g₁ f₂ g₂ : ℤ → K}
    (he : W22Case1NeEqs q f₁ g₁ f₂ g₂) (hf₂_ex : ∀ m : ℤ, q ^ (2 * m) ≠ 1 → f₂ m = 0) :
    W22Case1Classified q f₁ g₁ f₂ g₂ := by
  by_cases hC1 : ∀ m : ℤ, q ^ (2 * m) ≠ 1 → f₁ m = 0 ∧ g₁ m = 0 ∧ f₂ m = 0 ∧ g₂ m = 0
  · exact Or.inl hC1
  · have hf₂ : f₂ = 0 := funext fun r ↦ by_contra fun hfr ↦ hC1 fun m hm ↦ by
      have hqr : q ^ (2 * r) = 1 := not_not.mp fun hn ↦ hfr (hf₂_ex r hn)
      have hmr := zpow_two_mul_sub_ne_one_of_eq_one hq0 hm hqr
      have hfr' := hf₂_ex (m + r) (zpow_two_mul_add_ne_one_of_eq_one hq0 hm hqr)
      have hf₁m := (mul_eq_zero.mp (by simpa [hfr'] using he.2.2.1 hmr)).resolve_right hfr
      have hg₂m := (mul_eq_zero.mp
        (by simpa [hf₂_ex m hm, hfr'] using he.2.2.2.2.2.2.2 hmr)).resolve_right hfr
      have hg₁m := (mul_eq_zero.mp
        (by simpa [hf₁m, hfr'] using he.2.2.2.1 hmr)).resolve_right hfr
      exact ⟨hf₁m, hg₁m, hf₂_ex m hm, hg₂m⟩
    have hf₂_at (m : ℤ) : f₂ m = 0 := congrFun hf₂ m
    by_cases hdisj : (∃ m₁ : ℤ, q ^ (2 * m₁) ≠ 1 ∧ f₁ m₁ ≠ 0) ∨
        (∃ m₀ : ℤ, q ^ (2 * m₀) ≠ 1 ∧ g₂ m₀ ≠ 0)
    · exact case1_subcase_f₂_zero_ST hq0 he hf₂ hdisj
    · push Not at hdisj
      by_cases hf₁ : f₁ = 0
      · refine Or.inr (Or.inl ⟨hf₁, hf₂, hdisj.2, ?_⟩)
        by_cases hg₂ : g₂ = 0
        · exact Or.inl hg₂
        · refine Or.inr fun m hm ↦ ?_
          obtain ⟨r, hgr⟩ : ∃ r : ℤ, g₂ r ≠ 0 := not_forall.mp (mt funext hg₂)
          have hqr : q ^ (2 * r) = 1 := not_not.mp fun hn ↦ hgr (hdisj.2 r hn)
          have hmr : q ^ (2 * (m - (r - m))) ≠ 1 := by
            rw [show 2 * (m - (r - m)) = 4 * m - 2 * r by omega, zpow_sub₀ hq0, hqr, div_one]
            exact hm
          have h := he.2.1 hmr
          simp only [hf₁, Pi.zero_apply, zero_mul, mul_zero, zero_add, add_zero,
            show m + (r - m) = r by omega] at h
          exact (mul_eq_zero.mp h.symm).resolve_right hgr
      · obtain ⟨r, hfr⟩ : ∃ r : ℤ, f₁ r ≠ 0 := not_forall.mp (mt funext hf₁)
        have hqr : q ^ (2 * r) = 1 := not_not.mp fun hn ↦ hfr (hdisj.1 r hn)
        refine Or.inl fun m hm ↦ ?_
        have hmr := zpow_two_mul_sub_ne_one_of_eq_one hq0 hm hqr
        have hgr := hdisj.2 (m + r) (zpow_two_mul_add_ne_one_of_eq_one hq0 hm hqr)
        have hg₁m := (mul_eq_zero.mp
          (by simpa [hdisj.1 m hm, hgr] using he.2.1 hmr)).resolve_right hfr
        exact ⟨hdisj.1 m hm, hg₁m, hf₂_at m, hdisj.2 m hm⟩

/-- Complete classification of homogeneous degree-$d$ averaging operators
`w22ShiftedOp K d f₁ g₁ f₂ g₂` on $\mathcal{W}^q$ across all $q \neq 0, \pm 1$ and
$d \in \mathbb{Z}$ with $q^d = 1$, covering both generic parameters and roots of unity. -/
theorem isAveragingOp_w22ShiftedOp_case1_iff {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1)
    {d : ℤ} (hqd : q ^ d = 1) (f₁ g₁ f₂ g₂ : ℤ → K) :
    HomBracket.IsAveragingOp (w22Bracket K q) (w22Twist K q) (w22ShiftedOp K d f₁ g₁ f₂ g₂) ↔
      (∀ m : ℤ, q ^ (2 * m) ≠ 1 → f₁ m = 0 ∧ g₁ m = 0 ∧ f₂ m = 0 ∧ g₂ m = 0) ∨
      (f₁ = 0 ∧ f₂ = 0 ∧ (∀ m : ℤ, q ^ (2 * m) ≠ 1 → g₂ m = 0) ∧
        (g₂ = 0 ∨ ∀ m : ℤ, q ^ (4 * m) ≠ 1 → g₁ m = 0)) ∨
      (∃ (c₂ a : K) (S : Set ℤ) (g : ℤ → K), c₂ ≠ 0 ∧ 0 ∈ S ∧ (∃ m₀ ∈ S, q ^ (2 * m₀) ≠ 1) ∧
        (∀ m ∈ S, ∀ n : ℤ, q ^ (2 * (m - n)) ≠ 1 → (n ∈ S ↔ m + n ∈ S)) ∧
        (∀ m ∉ S, g m = 0) ∧
        (∀ m ∈ S, ∀ n ∈ S, q ^ (2 * (m - n)) ≠ 1 → g (m + n) = g m + g n) ∧
        (∀ m, f₁ m = @ite _ (m ∈ S) (Classical.propDecidable _) (a - g m) 0) ∧
        (∀ m, g₁ m = @ite _ (m ∈ S) (Classical.propDecidable _) ((a - g m) * g m / c₂) 0) ∧
        (∀ m, f₂ m = @ite _ (m ∈ S) (Classical.propDecidable _) c₂ 0) ∧ g₂ = g) ∨
      (f₂ = 0 ∧ ∃ (c₁ : K) (S T : Set ℤ), c₁ ≠ 0 ∧ 0 ∈ S ∧
        ((∃ m₁ ∈ S, q ^ (2 * m₁) ≠ 1) ∨ (∃ m₀ ∈ T, q ^ (2 * m₀) ≠ 1)) ∧
        (∀ m ∈ S, ∀ n : ℤ, q ^ (2 * (m - n)) ≠ 1 → (n ∈ S ↔ m + n ∈ S)) ∧
        (∀ m ∈ S, ∀ n : ℤ, q ^ (2 * (m - n)) ≠ 1 → (n ∈ T ↔ m + n ∈ T)) ∧
        (∀ m ∈ T, ∀ n : ℤ, q ^ (2 * (m - n)) ≠ 1 → (n ∈ S ↔ m + n ∈ T)) ∧
        (∀ m, f₁ m = @ite _ (m ∈ S) (Classical.propDecidable _) c₁ 0) ∧
        (∀ m, g₂ m = @ite _ (m ∈ T) (Classical.propDecidable _) c₁ 0) ∧
        (∀ m ∉ S ∪ T, g₁ m = 0) ∧
        (∀ m n : ℤ, q ^ (2 * (m - n)) ≠ 1 →
          f₁ m * g₁ n + g₁ m * f₁ n = f₁ m * g₁ (m + n) + g₁ m * g₂ (m + n))) := by
  rw [isAveragingOp_w22ShiftedOp_case1_iff_neEqs hq0 hq1 hqm1 hqd]
  refine ⟨fun he ↦ ?_, case1_neEqs_of_classified hq0⟩
  by_cases hf₂_ex : ∃ m₀ : ℤ, q ^ (2 * m₀) ≠ 1 ∧ f₂ m₀ ≠ 0
  · rcases hf₂_ex with ⟨m₀, hm₀, hfm₀⟩; exact case1_subcase_f₂_ne hq0 he hm₀ hfm₀
  · push Not at hf₂_ex; exact case1_subcase_f₂_eq_zero hq0 he hf₂_ex
end TwistCommutativityAndCase1

section Case1OperatorsAndBrackets
section Defs
variable (K : Type*) [Field K]
/-- First resonant degree-$d$ operator family $P_d^1$. -/
noncomputable def paperW22Case1Op1 (q : K) (d : ℤ) (ν₁ ν₂ ν₃ ν₄ γ : K) :
    Module.End K (W22Space K) :=
  w22ShiftedOp K d (fun k ↦ @ite _ (q ^ (2 * (k - d)) = 1) (Classical.propDecidable _) ν₁ 0)
    (fun k ↦ @ite _ (q ^ (2 * (k - d)) = 1) (Classical.propDecidable _) ν₃ 0 + γ)
    (fun k ↦ @ite _ (q ^ (2 * (k - d)) = 1) (Classical.propDecidable _) ν₂ 0)
    (fun k ↦ @ite _ (q ^ (2 * (k - d)) = 1) (Classical.propDecidable _) ν₄ 0)
/-- Second resonant degree-$d$ operator family $P_d^2$. -/
noncomputable def paperW22Case1Op2 (q : K) (d : ℤ) (ν₁ ν₂ ν₃ ν₄ β γ : K) :
    Module.End K (W22Space K) :=
  w22ShiftedOp K d (fun k ↦ @ite _ (q ^ (2 * (k - d)) = 1) (Classical.propDecidable _) ν₁ 0 + β)
    (fun k ↦ @ite _ (q ^ (2 * (k - d)) = 1) (Classical.propDecidable _) ν₃ 0 + γ)
    (fun k ↦ @ite _ (q ^ (2 * (k - d)) = 1) (Classical.propDecidable _) ν₂ 0)
    (fun k ↦ @ite _ (q ^ (2 * (k - d)) = 1) (Classical.propDecidable _) ν₄ 0)
/-- Third resonant degree-$d$ operator family $P_d^3$. -/
noncomputable def paperW22Case1Op3 (q : K) (d : ℤ) (ν₁ ν₂ ν₃ ν₄ β : K) :
    Module.End K (W22Space K) :=
  w22ShiftedOp K d (fun k ↦ @ite _ (q ^ (2 * (k - d)) = 1) (Classical.propDecidable _) ν₁ 0 + β)
    (fun k ↦ @ite _ (q ^ (2 * (k - d)) = 1) (Classical.propDecidable _) ν₃ 0)
    (fun k ↦ @ite _ (q ^ (2 * (k - d)) = 1) (Classical.propDecidable _) ν₂ 0)
    (fun k ↦ @ite _ (q ^ (2 * (k - d)) = 1) (Classical.propDecidable _) ν₄ 0 + β)
/-- Fourth resonant degree-$d$ operator family $P_d^4$. -/
noncomputable def paperW22Case1Op4 (q : K) (d : ℤ) (ν₁ ν₂ ν₃ ν₄ γ β : K) :
    Module.End K (W22Space K) :=
  w22ShiftedOp K d (fun k ↦ @ite _ (q ^ (2 * (k - d)) = 1) (Classical.propDecidable _) ν₁ 0 + γ)
    (fun k ↦ @ite _ (q ^ (2 * (k - d)) = 1) (Classical.propDecidable _) ν₃ 0)
    (fun k ↦ @ite _ (q ^ (2 * (k - d)) = 1) (Classical.propDecidable _) ν₂ 0)
    (fun k ↦ @ite _ (q ^ (2 * (k - d)) = 1) (Classical.propDecidable _) ν₄ 0 + β)
/-- Fifth resonant degree-$d$ operator family $P_d^5$. -/
noncomputable def paperW22Case1Op5 (q : K) (d : ℤ) (ν₁ ν₂ ν₃ ν₄ γ θ β : K) :
    Module.End K (W22Space K) :=
  w22ShiftedOp K d (fun k ↦ @ite _ (q ^ (2 * (k - d)) = 1) (Classical.propDecidable _) ν₁ 0 + γ)
    (fun k ↦ @ite _ (q ^ (2 * (k - d)) = 1) (Classical.propDecidable _) ν₃ 0 +
      (γ * θ - γ ^ 2) / β)
    (fun k ↦ @ite _ (q ^ (2 * (k - d)) = 1) (Classical.propDecidable _) ν₂ 0 + β)
    (fun k ↦ @ite _ (q ^ (2 * (k - d)) = 1) (Classical.propDecidable _) ν₄ 0 + θ - γ)
/-- First resonant printed bracket family $\{\cdot, \cdot\}^1$ ($L_{m+n}$ on $(W_m, W_n)$). -/
noncomputable def paperW22Case1Leibniz1 (q ν₁ ν₂ ν₃ ν₄ γ : K) :
    W22Space K →ₗ[K] W22Space K →ₗ[K] W22Space K :=
  (w22Basis K).constr K fun i ↦ (w22Basis K).constr K fun j ↦ match i, j with
    | Sum.inl m, Sum.inl n =>
      (@ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₁ 0 * qBracket q (m - n)) •
          w22L (m + n) +
        ((@ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₃ 0 + γ) * qBracket q (m - n)) •
          w22W (m + n)
    | Sum.inl m, Sum.inr n =>
      (@ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₁ 0 * qBracket q (m - n)) •
        w22W (m + n)
    | Sum.inr m, Sum.inl n =>
      (@ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₂ 0 * qBracket q (m - n)) •
          w22L (m + n) +
        (@ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₄ 0 * qBracket q (m - n)) •
          w22W (m + n)
    | Sum.inr m, Sum.inr n =>
      (@ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₂ 0 * qBracket q (m - n)) •
        w22L (m + n)
/-- First resonant bracket family `[P_0^1(\cdot), \cdot]_q` (with $W_{m+n}$ on $(W_m, W_n)$). -/
noncomputable def paperW22Case1Leibniz1W (q ν₁ ν₂ ν₃ ν₄ γ : K) :
    W22Space K →ₗ[K] W22Space K →ₗ[K] W22Space K :=
  HomBracket.averagingBracket (w22Bracket K q) (paperW22Case1Op1 K q 0 ν₁ ν₂ ν₃ ν₄ γ)
/-- Second resonant bracket family $\{\cdot, \cdot\}^2$. -/
noncomputable def paperW22Case1Leibniz2 (q ν₁ ν₂ ν₃ ν₄ β γ : K) :
    W22Space K →ₗ[K] W22Space K →ₗ[K] W22Space K :=
  HomBracket.averagingBracket (w22Bracket K q) (paperW22Case1Op2 K q 0 ν₁ ν₂ ν₃ ν₄ β γ)
/-- Third resonant bracket family $\{\cdot, \cdot\}^3$. -/
noncomputable def paperW22Case1Leibniz3 (q ν₁ ν₂ ν₃ ν₄ β : K) :
    W22Space K →ₗ[K] W22Space K →ₗ[K] W22Space K :=
  HomBracket.averagingBracket (w22Bracket K q) (paperW22Case1Op3 K q 0 ν₁ ν₂ ν₃ ν₄ β)
/-- Fourth resonant bracket family $\{\cdot, \cdot\}^4$. -/
noncomputable def paperW22Case1Leibniz4 (q ν₁ ν₂ ν₃ ν₄ γ β : K) :
    W22Space K →ₗ[K] W22Space K →ₗ[K] W22Space K :=
  HomBracket.averagingBracket (w22Bracket K q) (paperW22Case1Op4 K q 0 ν₁ ν₂ ν₃ ν₄ γ β)
/-- Fifth resonant bracket family $\{\cdot, \cdot\}^5$. -/
noncomputable def paperW22Case1Leibniz5 (q ν₁ ν₂ ν₃ ν₄ γ θ β : K) :
    W22Space K →ₗ[K] W22Space K →ₗ[K] W22Space K :=
  HomBracket.averagingBracket (w22Bracket K q) (paperW22Case1Op5 K q 0 ν₁ ν₂ ν₃ ν₄ γ θ β)
end Defs

variable {K : Type*} [Field K]
@[simp, grind =] theorem paperW22Case1Op1_L (q : K) (d : ℤ) (ν₁ ν₂ ν₃ ν₄ γ : K) (m : ℤ) :
    paperW22Case1Op1 K q d ν₁ ν₂ ν₃ ν₄ γ (w22L m) =
      @ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₁ 0 • w22L (m + d) +
        (@ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₃ 0 + γ) • w22W (m + d) := by
  rw [paperW22Case1Op1, w22ShiftedOp_L, add_sub_cancel_right]
@[simp, grind =] theorem paperW22Case1Op1_W (q : K) (d : ℤ) (ν₁ ν₂ ν₃ ν₄ γ : K) (m : ℤ) :
    paperW22Case1Op1 K q d ν₁ ν₂ ν₃ ν₄ γ (w22W m) =
      @ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₂ 0 • w22L (m + d) +
        @ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₄ 0 • w22W (m + d) := by
  rw [paperW22Case1Op1, w22ShiftedOp_W, add_sub_cancel_right]
@[simp, grind =] theorem paperW22Case1Op2_L (q : K) (d : ℤ) (ν₁ ν₂ ν₃ ν₄ β γ : K) (m : ℤ) :
    paperW22Case1Op2 K q d ν₁ ν₂ ν₃ ν₄ β γ (w22L m) =
      (@ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₁ 0 + β) • w22L (m + d) +
        (@ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₃ 0 + γ) • w22W (m + d) := by
  rw [paperW22Case1Op2, w22ShiftedOp_L, add_sub_cancel_right]
@[simp, grind =] theorem paperW22Case1Op2_W (q : K) (d : ℤ) (ν₁ ν₂ ν₃ ν₄ β γ : K) (m : ℤ) :
    paperW22Case1Op2 K q d ν₁ ν₂ ν₃ ν₄ β γ (w22W m) =
      @ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₂ 0 • w22L (m + d) +
        @ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₄ 0 • w22W (m + d) := by
  rw [paperW22Case1Op2, w22ShiftedOp_W, add_sub_cancel_right]
@[simp, grind =] theorem paperW22Case1Op3_L (q : K) (d : ℤ) (ν₁ ν₂ ν₃ ν₄ β : K) (m : ℤ) :
    paperW22Case1Op3 K q d ν₁ ν₂ ν₃ ν₄ β (w22L m) =
      (@ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₁ 0 + β) • w22L (m + d) +
        @ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₃ 0 • w22W (m + d) := by
  rw [paperW22Case1Op3, w22ShiftedOp_L, add_sub_cancel_right]
@[simp, grind =] theorem paperW22Case1Op3_W (q : K) (d : ℤ) (ν₁ ν₂ ν₃ ν₄ β : K) (m : ℤ) :
    paperW22Case1Op3 K q d ν₁ ν₂ ν₃ ν₄ β (w22W m) =
      @ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₂ 0 • w22L (m + d) +
        (@ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₄ 0 + β) • w22W (m + d) := by
  rw [paperW22Case1Op3, w22ShiftedOp_W, add_sub_cancel_right]
@[simp, grind =] theorem paperW22Case1Op4_L (q : K) (d : ℤ) (ν₁ ν₂ ν₃ ν₄ γ β : K) (m : ℤ) :
    paperW22Case1Op4 K q d ν₁ ν₂ ν₃ ν₄ γ β (w22L m) =
      (@ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₁ 0 + γ) • w22L (m + d) +
        @ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₃ 0 • w22W (m + d) := by
  rw [paperW22Case1Op4, w22ShiftedOp_L, add_sub_cancel_right]
@[simp, grind =] theorem paperW22Case1Op4_W (q : K) (d : ℤ) (ν₁ ν₂ ν₃ ν₄ γ β : K) (m : ℤ) :
    paperW22Case1Op4 K q d ν₁ ν₂ ν₃ ν₄ γ β (w22W m) =
      @ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₂ 0 • w22L (m + d) +
        (@ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₄ 0 + β) • w22W (m + d) := by
  rw [paperW22Case1Op4, w22ShiftedOp_W, add_sub_cancel_right]
@[simp, grind =] theorem paperW22Case1Op5_L (q : K) (d : ℤ) (ν₁ ν₂ ν₃ ν₄ γ θ β : K) (m : ℤ) :
    paperW22Case1Op5 K q d ν₁ ν₂ ν₃ ν₄ γ θ β (w22L m) =
      (@ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₁ 0 + γ) • w22L (m + d) +
        (@ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₃ 0 + (γ * θ - γ ^ 2) / β) •
          w22W (m + d) := by rw [paperW22Case1Op5, w22ShiftedOp_L, add_sub_cancel_right]
@[simp, grind =] theorem paperW22Case1Op5_W (q : K) (d : ℤ) (ν₁ ν₂ ν₃ ν₄ γ θ β : K) (m : ℤ) :
    paperW22Case1Op5 K q d ν₁ ν₂ ν₃ ν₄ γ θ β (w22W m) =
      (@ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₂ 0 + β) • w22L (m + d) +
        (@ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₄ 0 + θ - γ) • w22W (m + d) := by
  rw [paperW22Case1Op5, w22ShiftedOp_W, add_sub_cancel_right]
@[simp, grind =] theorem paperW22Case1Leibniz1_L_L (q ν₁ ν₂ ν₃ ν₄ γ : K) (m n : ℤ) :
    paperW22Case1Leibniz1 K q ν₁ ν₂ ν₃ ν₄ γ (w22L m) (w22L n) =
      (@ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₁ 0 * qBracket q (m - n)) •
          w22L (m + n) +
        ((@ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₃ 0 + γ) * qBracket q (m - n)) •
          w22W (m + n) := by
  rw [paperW22Case1Leibniz1, ← w22Basis_inl K m, ← w22Basis_inl K n, (w22Basis K).constr_basis,
    (w22Basis K).constr_basis]
@[simp, grind =] theorem paperW22Case1Leibniz1_L_W (q ν₁ ν₂ ν₃ ν₄ γ : K) (m n : ℤ) :
    paperW22Case1Leibniz1 K q ν₁ ν₂ ν₃ ν₄ γ (w22L m) (w22W n) =
      (@ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₁ 0 * qBracket q (m - n)) •
        w22W (m + n) := by
  rw [paperW22Case1Leibniz1, ← w22Basis_inl K m, ← w22Basis_inr K n, (w22Basis K).constr_basis,
    (w22Basis K).constr_basis]
@[simp, grind =] theorem paperW22Case1Leibniz1_W_L (q ν₁ ν₂ ν₃ ν₄ γ : K) (m n : ℤ) :
    paperW22Case1Leibniz1 K q ν₁ ν₂ ν₃ ν₄ γ (w22W m) (w22L n) =
      (@ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₂ 0 * qBracket q (m - n)) •
          w22L (m + n) +
        (@ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₄ 0 * qBracket q (m - n)) •
          w22W (m + n) := by
  rw [paperW22Case1Leibniz1, ← w22Basis_inr K m, ← w22Basis_inl K n, (w22Basis K).constr_basis,
    (w22Basis K).constr_basis]
@[simp, grind =] theorem paperW22Case1Leibniz1_W_W (q ν₁ ν₂ ν₃ ν₄ γ : K) (m n : ℤ) :
    paperW22Case1Leibniz1 K q ν₁ ν₂ ν₃ ν₄ γ (w22W m) (w22W n) =
      (@ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) ν₂ 0 * qBracket q (m - n)) •
        w22L (m + n) := by
  rw [paperW22Case1Leibniz1, ← w22Basis_inr K m, ← w22Basis_inr K n, (w22Basis K).constr_basis,
    (w22Basis K).constr_basis]
@[simp, grind =] theorem paperW22Case1Leibniz1W_apply (q ν₁ ν₂ ν₃ ν₄ γ : K) (x y : W22Space K) :
    paperW22Case1Leibniz1W K q ν₁ ν₂ ν₃ ν₄ γ x y =
      w22Bracket K q (paperW22Case1Op1 K q 0 ν₁ ν₂ ν₃ ν₄ γ x) y := by
  rw [paperW22Case1Leibniz1W, HomBracket.averagingBracket_apply]
@[simp, grind =] theorem paperW22Case1Leibniz2_apply (q ν₁ ν₂ ν₃ ν₄ β γ : K) (x y : W22Space K) :
    paperW22Case1Leibniz2 K q ν₁ ν₂ ν₃ ν₄ β γ x y =
      w22Bracket K q (paperW22Case1Op2 K q 0 ν₁ ν₂ ν₃ ν₄ β γ x) y := by
  rw [paperW22Case1Leibniz2, HomBracket.averagingBracket_apply]
@[simp, grind =] theorem paperW22Case1Leibniz3_apply (q ν₁ ν₂ ν₃ ν₄ β : K) (x y : W22Space K) :
    paperW22Case1Leibniz3 K q ν₁ ν₂ ν₃ ν₄ β x y =
      w22Bracket K q (paperW22Case1Op3 K q 0 ν₁ ν₂ ν₃ ν₄ β x) y := by
  rw [paperW22Case1Leibniz3, HomBracket.averagingBracket_apply]
@[simp, grind =] theorem paperW22Case1Leibniz4_apply (q ν₁ ν₂ ν₃ ν₄ γ β : K) (x y : W22Space K) :
    paperW22Case1Leibniz4 K q ν₁ ν₂ ν₃ ν₄ γ β x y =
      w22Bracket K q (paperW22Case1Op4 K q 0 ν₁ ν₂ ν₃ ν₄ γ β x) y := by
  rw [paperW22Case1Leibniz4, HomBracket.averagingBracket_apply]
@[simp, grind =]
theorem paperW22Case1Leibniz5_apply (q ν₁ ν₂ ν₃ ν₄ γ θ β : K) (x y : W22Space K) :
    paperW22Case1Leibniz5 K q ν₁ ν₂ ν₃ ν₄ γ θ β x y =
      w22Bracket K q (paperW22Case1Op5 K q 0 ν₁ ν₂ ν₃ ν₄ γ θ β x) y := by
  rw [paperW22Case1Leibniz5, HomBracket.averagingBracket_apply]
/-- Coincidence of $P_0^1, \dots, P_0^5$ and $\{\cdot, \cdot\}^1, \dots, \{\cdot, \cdot\}^5$ with
`paperW22DegZero*` when $\forall n \in \mathbb{Z},\; q^{2n} = 1 \leftrightarrow n = 0$. -/
theorem paperW22Case1_eq_degZero_of_root {q : K} (hroot : ∀ n : ℤ, q ^ (2 * n) = 1 ↔ n = 0)
    (ν₁ ν₂ ν₃ ν₄ β γ θ : K) :
    paperW22Case1Op1 K q 0 ν₁ ν₂ ν₃ ν₄ γ = paperW22DegZeroOp1 K ν₁ ν₂ ν₃ ν₄ γ ∧
      paperW22Case1Op2 K q 0 ν₁ ν₂ ν₃ ν₄ β γ = paperW22DegZeroOp2 K ν₁ ν₂ ν₃ ν₄ β γ ∧
      paperW22Case1Op3 K q 0 ν₁ ν₂ ν₃ ν₄ β = paperW22DegZeroOp3 K ν₁ ν₂ ν₃ ν₄ β ∧
      paperW22Case1Op4 K q 0 ν₁ ν₂ ν₃ ν₄ γ β = paperW22DegZeroOp4 K ν₁ ν₂ ν₃ ν₄ γ β ∧
      paperW22Case1Op5 K q 0 ν₁ ν₂ ν₃ ν₄ γ θ β = paperW22DegZeroOp5 K ν₁ ν₂ ν₃ ν₄ γ θ β ∧
      paperW22Case1Leibniz1 K q ν₁ ν₂ ν₃ ν₄ γ = paperW22DegZeroLeibniz1 K q ν₁ ν₂ ν₃ ν₄ γ ∧
      paperW22Case1Leibniz1W K q ν₁ ν₂ ν₃ ν₄ γ = paperW22DegZeroLeibniz1W K q ν₁ ν₂ ν₃ ν₄ γ ∧
      paperW22Case1Leibniz2 K q ν₁ ν₂ ν₃ ν₄ β γ = paperW22DegZeroLeibniz2 K q ν₁ ν₂ ν₃ ν₄ β γ ∧
      paperW22Case1Leibniz3 K q ν₁ ν₂ ν₃ ν₄ β = paperW22DegZeroLeibniz3 K q ν₁ ν₂ ν₃ ν₄ β ∧
      paperW22Case1Leibniz4 K q ν₁ ν₂ ν₃ ν₄ γ β = paperW22DegZeroLeibniz4 K q ν₁ ν₂ ν₃ ν₄ γ β ∧
      paperW22Case1Leibniz5 K q ν₁ ν₂ ν₃ ν₄ γ θ β =
        paperW22DegZeroLeibniz5 K q ν₁ ν₂ ν₃ ν₄ γ θ β := by
  have hd (m : ℤ) (a : K) :
      @ite _ (q ^ (2 * m) = 1) (Classical.propDecidable _) a 0 = if m = 0 then a else 0 := by
    by_cases hm : m = 0 <;> simp [hm, hroot m]
  have ho1 : paperW22Case1Op1 K q 0 ν₁ ν₂ ν₃ ν₄ γ = paperW22DegZeroOp1 K ν₁ ν₂ ν₃ ν₄ γ :=
    w22_ext_L_W (by simp [hd]) (by simp [hd])
  have ho2 : paperW22Case1Op2 K q 0 ν₁ ν₂ ν₃ ν₄ β γ = paperW22DegZeroOp2 K ν₁ ν₂ ν₃ ν₄ β γ :=
    w22_ext_L_W (by simp [hd]) (by simp [hd])
  have ho3 : paperW22Case1Op3 K q 0 ν₁ ν₂ ν₃ ν₄ β = paperW22DegZeroOp3 K ν₁ ν₂ ν₃ ν₄ β :=
    w22_ext_L_W (by simp [hd]) (by simp [hd])
  have ho4 : paperW22Case1Op4 K q 0 ν₁ ν₂ ν₃ ν₄ γ β = paperW22DegZeroOp4 K ν₁ ν₂ ν₃ ν₄ γ β :=
    w22_ext_L_W (by simp [hd]) (by simp [hd])
  have ho5 : paperW22Case1Op5 K q 0 ν₁ ν₂ ν₃ ν₄ γ θ β = paperW22DegZeroOp5 K ν₁ ν₂ ν₃ ν₄ γ θ β :=
    w22_ext_L_W (by simp [hd]) (by simp [hd])
  exact ⟨ho1, ho2, ho3, ho4, ho5,
    w22_ext_L_W₂ (by simp [hd]) (by simp [hd]) (by simp [hd]) (by simp [hd]),
    by rw [paperW22Case1Leibniz1W, ho1]; rfl, by rw [paperW22Case1Leibniz2, ho2]; rfl,
    by rw [paperW22Case1Leibniz3, ho3]; rfl, by rw [paperW22Case1Leibniz4, ho4]; rfl,
    by rw [paperW22Case1Leibniz5, ho5]; rfl⟩
private theorem isAveragingOp_const_shiftedOp {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hqm1 : q ≠ -1) {d : ℤ} (hqd : q ^ d = 1) (a b c e : K) {P : Module.End K (W22Space K)}
    (hP : P = w22ShiftedOp K d (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ e))
    (h1 : b * c = 0 := by ring) (h2 : b * e = b * a := by ring)
    (h4 : e * c = 0 := by ring) (h5 : e * e = e * a := by ring) :
    HomBracket.IsAveragingOp (w22Bracket K q) (w22Twist K q) P := by
  rw [hP, isAveragingOp_w22ShiftedOp_iff_w22DegZeroOp hq0 hq1 hqm1 hqd]
  have hc := w22Twist_comm_w22DegZeroOp q (fun _ ↦ a) (fun _ ↦ b) (fun _ ↦ c) (fun _ ↦ e)
  rw [w22DegZeroOp_def] at hc ⊢; rw [isAveragingOp_w22ShiftedOp_iff_scalarEqs, and_iff_right hc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro m n <;> rw [add_zero]
  exacts [by linear_combination -h1 * qBracket q (m - n),
    by linear_combination -h2 * qBracket q (m - n), by linear_combination h1 * qBracket q (m - n),
    by linear_combination -h4 * qBracket q (m - n),
    by linear_combination -h5 * qBracket q (m - n), by linear_combination h4 * qBracket q (m - n)]
/-- Constant-mode subfamilies of `paperW22Case1Op1`–`5` are averaging when $q^d = 1$. -/
theorem isAveragingOp_paperW22Case1Op_zero_nu {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hqm1 : q ≠ -1) {d : ℤ} (hqd : q ^ d = 1) (γ β : K) :
    HomBracket.IsAveragingOp (w22Bracket K q) (w22Twist K q) (paperW22Case1Op1 K q d 0 0 0 0 γ) ∧
      HomBracket.IsAveragingOp (w22Bracket K q) (w22Twist K q)
        (paperW22Case1Op2 K q d 0 0 0 0 β 0) ∧
      HomBracket.IsAveragingOp (w22Bracket K q) (w22Twist K q)
        (paperW22Case1Op3 K q d 0 0 0 0 β) ∧
      HomBracket.IsAveragingOp (w22Bracket K q) (w22Twist K q)
        (paperW22Case1Op4 K q d 0 0 0 0 β β) ∧
      HomBracket.IsAveragingOp (w22Bracket K q) (w22Twist K q)
        (paperW22Case1Op5 K q d 0 0 0 0 γ γ β) := by
  have h0 : (γ * γ - γ ^ 2) / β = 0 := by rw [← sq, sub_self, zero_div]
  exact ⟨isAveragingOp_const_shiftedOp hq0 hq1 hqm1 hqd 0 γ 0 0 (w22_ext_L_W (by simp) (by simp)),
    isAveragingOp_const_shiftedOp hq0 hq1 hqm1 hqd β 0 0 0 (w22_ext_L_W (by simp) (by simp)),
    isAveragingOp_const_shiftedOp hq0 hq1 hqm1 hqd β 0 0 β (w22_ext_L_W (by simp) (by simp)),
    isAveragingOp_const_shiftedOp hq0 hq1 hqm1 hqd β 0 0 β (w22_ext_L_W (by simp) (by simp)),
    isAveragingOp_const_shiftedOp hq0 hq1 hqm1 hqd γ 0 β 0 (w22_ext_L_W (by simp [h0]) (by simp))⟩
/-- Constant-mode brackets `paperW22Case1Leibniz1W` and `2`–`5` are Hom-Leibniz. -/
theorem isHomLeibniz_paperW22Case1Leibniz_zero_nu {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hqm1 : q ≠ -1) (γ β : K) :
    HomBracket.IsHomLeibniz (paperW22Case1Leibniz1W K q 0 0 0 0 γ) (w22Twist K q) ∧
      HomBracket.IsHomLeibniz (paperW22Case1Leibniz2 K q 0 0 0 0 β 0) (w22Twist K q) ∧
      HomBracket.IsHomLeibniz (paperW22Case1Leibniz3 K q 0 0 0 0 β) (w22Twist K q) ∧
      HomBracket.IsHomLeibniz (paperW22Case1Leibniz4 K q 0 0 0 0 β β) (w22Twist K q) ∧
      HomBracket.IsHomLeibniz (paperW22Case1Leibniz5 K q 0 0 0 0 γ γ β) (w22Twist K q) := by
  have hlie := (isHomLie_w22 hq0).toIsHomLeibniz
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    isAveragingOp_paperW22Case1Op_zero_nu hq0 hq1 hqm1 (zpow_zero q) γ β
  exact ⟨h1.isHomLeibniz_averagingBracket, h2.isHomLeibniz_averagingBracket,
    h3.isHomLeibniz_averagingBracket, h4.isHomLeibniz_averagingBracket,
    h5.isHomLeibniz_averagingBracket⟩
end Case1OperatorsAndBrackets

section Case1Multiplicativity
variable {K : Type*} [Field K]
private lemma w22_mult_scalar_of_sq_eq_neg_one {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hqm1 : q ≠ -1) (hqsq : q ^ 2 = -1) {d : ℤ} (hqd : q ^ d = 1) (a : K) (m n : ℤ) :
    a * qBracket q (m - n) * (q ^ (m + n + d) + q ^ (-(m + n + d))) =
      (q ^ n + q ^ (-n)) * ((q ^ m + q ^ (-m)) * (a * qBracket q (m - n))) := by
  have hshift := (w22_twist_shift_eq_iff hq0 (m + n) d).mpr (Or.inl hqd)
  have hq2 : q ^ (2 : ℤ) = -1 := by simpa using hqsq
  have h2 : qBracket q (2 * (m - n)) = 0 := by
    rw [qBracket_eq_zero_iff hq0 hq1 hqm1, show 2 * (2 * (m - n)) = 2 * 2 * (m - n) by omega,
      zpow_mul, zpow_mul, hq2]; norm_num
  have hmul := qBracket_two_mul hq0 (m - n); rw [h2] at hmul
  have hdiff : (q ^ m + q ^ (-m)) * (q ^ n + q ^ (-n)) - (q ^ (m + n) + q ^ (-(m + n))) =
      q ^ (m - n) + q ^ (-(m - n)) := by
    rw [zpow_add₀ hq0 m n, show -(m + n) = -m + -n by omega, zpow_add₀ hq0 (-m) (-n),
      show m - n = m + -n by omega, zpow_add₀ hq0 m (-n),
      show -(m + -n) = -m + n by omega, zpow_add₀ hq0 (-m) n]; ring
  rw [hshift]; linear_combination -a * qBracket q (m - n) * hdiff + a * hmul
private theorem isMultiplicative_averagingBracket_shifted_of_sq_eq_neg_one {q : K} (hq0 : q ≠ 0)
    (hq1 : q ≠ 1) (hqm1 : q ≠ -1) (hqsq : q ^ 2 = -1) {d : ℤ} (hqd : q ^ d = 1)
    (f₁ g₁ f₂ g₂ : ℤ → K) : HomBracket.IsMultiplicative
      (HomBracket.averagingBracket (w22Bracket K q) (w22ShiftedOp K d f₁ g₁ f₂ g₂))
      (w22Twist K q) := by
  refine ⟨fun x y ↦ ?_⟩
  let B := HomBracket.averagingBracket (w22Bracket K q) (w22ShiftedOp K d f₁ g₁ f₂ g₂)
  let α := w22Twist K q; suffices hbil : B.compr₂ α = B.compl₁₂ α α from
    LinearMap.congr_fun (LinearMap.congr_fun hbil x) y
  refine w22_ext_L_W₂ (fun m n ↦ ?_) (fun m n ↦ ?_) (fun m n ↦ ?_) (fun m n ↦ ?_) <;>
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, B, α,
      HomBracket.averagingBracket_apply, w22ShiftedOp_L, w22ShiftedOp_W, w22Twist_L, w22Twist_W,
      map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, w22Bracket_L_L,
      w22Bracket_L_W, w22Bracket_W_L, w22Bracket_W_W, smul_zero, add_zero, smul_add, smul_smul,
      show m + d - n = m - n + d by omega, show m + d + n = m + n + d by omega,
      qBracket_add_of_zpow_eq_one hq0 hq1 hqm1 hqd,
      w22_mult_scalar_of_sq_eq_neg_one hq0 hq1 hqm1 hqsq hqd]
private lemma mult_eq_zero_of_eval_pair {q : K} (hq0 : q ≠ 0) (hqsq : q ^ 2 ≠ -1) {d : ℤ}
    (hqd : q ^ d = 1) {B : W22Space K →ₗ[K] W22Space K →ₗ[K] W22Space K}
    (hM : HomBracket.IsMultiplicative B (w22Twist K q)) (u v : W22Space K) (c₁ c₂ : K)
    {a b : K} (hB : B u v = a • w22L (1 + d) + b • w22W (1 + d))
    (hu : w22Twist K q u = c₁ • u := by simp) (hv : w22Twist K q v = c₂ • v := by simp)
    (hc : c₁ * c₂ = (q + q⁻¹) * (1 + 1) := by ring) : a = 0 ∧ b = 0 := by
  have hshift : q ^ (1 + d) + q ^ (-(1 + d)) = q + q⁻¹ := by
    simpa [zpow_one, zpow_neg_one] using (w22_twist_shift_eq_iff hq0 1 d).mpr (Or.inl hqd)
  have heq := hM.map_bracket u v; rw [hu, hv, hB, LinearMap.map_smul₂, map_smul, hB] at heq
  simp only [map_add, map_smul, w22Twist_L, w22Twist_W, hshift, smul_add, smul_smul,
    w22_smul_L_add_smul_W_eq_iff] at heq
  have hne : q + q⁻¹ ≠ 0 := fun h ↦ hqsq (by field_simp [hq0] at h; linear_combination h)
  have ha : a * (q + q⁻¹) = 0 := by linear_combination -heq.1 - a * hc
  have hb : b * (q + q⁻¹) = 0 := by linear_combination -heq.2 - b * hc
  exact ⟨(mul_eq_zero.mp ha).resolve_right hne, (mul_eq_zero.mp hb).resolve_right hne⟩
private theorem mult_shifted_iff_sq_eq_neg_one {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1)
    {d : ℤ} (hqd : q ^ d = 1) {β : K} (hβ : β ≠ 0) {f₁ g₁ f₂ g₂ : ℤ → K}
    {P : Module.End K (W22Space K)} (hP : P = w22ShiftedOp K d f₁ g₁ f₂ g₂) (u v : W22Space K)
    (hu : w22Twist K q u = (q + q⁻¹) • u) (hv : w22Twist K q v = (1 + 1 : K) • v)
    (huv : q ^ 2 ≠ 1 → qBracket q (1 + d) = 1 →
      HomBracket.averagingBracket (w22Bracket K q) P u v =
        (0 : K) • w22L (1 + d) + β • w22W (1 + d)) :
    HomBracket.IsMultiplicative (HomBracket.averagingBracket (w22Bracket K q) P) (w22Twist K q) ↔
      q ^ 2 = -1 := by
  refine ⟨fun hM ↦ by_contra fun hqsq ↦ ?_, fun hqsq ↦ hP ▸
    isMultiplicative_averagingBracket_shifted_of_sq_eq_neg_one hq0 hq1 hqm1 hqsq hqd _ _ _ _⟩
  have hq2 : q ^ 2 ≠ 1 := fun h ↦ (sq_eq_one_iff.mp h).elim hq1 hqm1
  have hbr1 : qBracket q (1 + d) = 1 := by
    rw [qBracket_add_of_zpow_eq_one hq0 hq1 hqm1 hqd, qBracket_one_index hq0]
  exact hβ (mult_eq_zero_of_eval_pair hq0 hqsq hqd hM u v (q + q⁻¹) (1 + 1)
    (huv hq2 hbr1) hu hv).2
private lemma mult_op1_params_eq_zero {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1)
    (hqsq : q ^ 2 ≠ -1) {d : ℤ} (hqd : q ^ d = 1) {ν₁ ν₂ ν₃ ν₄ γ : K}
    {B : W22Space K →ₗ[K] W22Space K →ₗ[K] W22Space K}
    (hM : HomBracket.IsMultiplicative B (w22Twist K q))
    (h10 : q ^ 2 ≠ 1 → qBracket q (1 + d) = 1 →
      B (w22L 1) (w22L 0) = (0 : K) • w22L (1 + d) + γ • w22W (1 + d))
    (h01 : γ = 0 → qBracket q (d - 1) = -1 →
      B (w22L 0) (w22L 1) = (-ν₁) • w22L (1 + d) + (-ν₃) • w22W (1 + d))
    (hw01 : qBracket q (d - 1) = -1 →
      B (w22W 0) (w22L 1) = (-ν₂) • w22L (1 + d) + (-ν₄) • w22W (1 + d)) :
    ν₁ = 0 ∧ ν₂ = 0 ∧ ν₃ = 0 ∧ ν₄ = 0 ∧ γ = 0 := by
  have hq2 : q ^ 2 ≠ 1 := fun h ↦ (sq_eq_one_iff.mp h).elim hq1 hqm1
  have hbr1 : qBracket q (1 + d) = 1 := by
    rw [qBracket_add_of_zpow_eq_one hq0 hq1 hqm1 hqd, qBracket_one_index hq0]
  have hbrm1 : qBracket q (d - 1) = -1 := by
    rw [show d - 1 = (-1) + d by omega, qBracket_add_of_zpow_eq_one hq0 hq1 hqm1 hqd,
      qBracket_neg, qBracket_one_index hq0]
  have hγ := (mult_eq_zero_of_eval_pair hq0 hqsq hqd hM (w22L 1) (w22L 0) (q + q⁻¹) (1 + 1)
    (h10 hq2 hbr1)).2
  have hp1 := mult_eq_zero_of_eval_pair hq0 hqsq hqd hM (w22L 0) (w22L 1) (1 + 1) (q + q⁻¹)
    (h01 hγ hbrm1)
  have hp2 := mult_eq_zero_of_eval_pair hq0 hqsq hqd hM (w22W 0) (w22L 1) (1 + 1) (q + q⁻¹)
    (hw01 hbrm1)
  exact ⟨neg_eq_zero.mp hp1.1, neg_eq_zero.mp hp2.1, neg_eq_zero.mp hp1.2,
    neg_eq_zero.mp hp2.2, hγ⟩
/-- Multiplicativity characterization for `paperW22Case1Leibniz1`. -/
theorem isMultiplicative_paperW22Case1Leibniz1_iff {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hqm1 : q ≠ -1) (ν₁ ν₂ ν₃ ν₄ γ : K) :
    HomBracket.IsMultiplicative (paperW22Case1Leibniz1 K q ν₁ ν₂ ν₃ ν₄ γ) (w22Twist K q) ↔
      q ^ 2 = -1 ∨ (ν₁ = 0 ∧ ν₂ = 0 ∧ ν₃ = 0 ∧ ν₄ = 0 ∧ γ = 0) := by
  refine ⟨fun hM ↦ or_iff_not_imp_left.mpr fun hqsq ↦
    mult_op1_params_eq_zero hq0 hq1 hqm1 hqsq (zpow_zero q) hM (fun hq2 _ ↦ by simp [hq2, hq0])
      (fun hγ hbrm1 ↦ by rw [zero_sub] at hbrm1; simp [hγ, hbrm1, neg_smul])
      (fun hbrm1 ↦ by rw [zero_sub] at hbrm1; simp [hbrm1, neg_smul]), ?_⟩
  rintro (hqsq | ⟨rfl, rfl, rfl, rfl, rfl⟩)
  · refine ⟨fun x y ↦ ?_⟩
    let B := paperW22Case1Leibniz1 K q ν₁ ν₂ ν₃ ν₄ γ; let α := w22Twist K q
    suffices hbil : B.compr₂ α = B.compl₁₂ α α from
      LinearMap.congr_fun (LinearMap.congr_fun hbil x) y
    have hs (a : K) (m n : ℤ) := by simpa only [add_zero] using
      w22_mult_scalar_of_sq_eq_neg_one hq0 hq1 hqm1 hqsq (zpow_zero q) a m n
    refine w22_ext_L_W₂ (fun m n ↦ ?_) (fun m n ↦ ?_) (fun m n ↦ ?_) (fun m n ↦ ?_) <;>
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, B, α,
        paperW22Case1Leibniz1_L_L, paperW22Case1Leibniz1_L_W, paperW22Case1Leibniz1_W_L,
        paperW22Case1Leibniz1_W_W, w22Twist_L, w22Twist_W, map_add, map_smul,
        LinearMap.smul_apply, smul_add, smul_smul, hs]
  · have h0 : paperW22Case1Leibniz1 K q 0 0 0 0 0 = 0 :=
      w22_ext_L_W₂ (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    rw [h0]; infer_instance
/-- Multiplicativity characterization for the degree-$d$ induced bracket of `paperW22Case1Op1`. -/
theorem isMultiplicative_averagingBracket_paperW22Case1Op1_iff {q : K} (hq0 : q ≠ 0)
    (hq1 : q ≠ 1) (hqm1 : q ≠ -1) {d : ℤ} (hqd : q ^ d = 1) (ν₁ ν₂ ν₃ ν₄ γ : K) :
    HomBracket.IsMultiplicative (HomBracket.averagingBracket (w22Bracket K q)
        (paperW22Case1Op1 K q d ν₁ ν₂ ν₃ ν₄ γ)) (w22Twist K q) ↔
      q ^ 2 = -1 ∨ (ν₁ = 0 ∧ ν₂ = 0 ∧ ν₃ = 0 ∧ ν₄ = 0 ∧ γ = 0) := by
  refine ⟨fun hM ↦ or_iff_not_imp_left.mpr fun hqsq ↦
    mult_op1_params_eq_zero hq0 hq1 hqm1 hqsq hqd hM (fun hq2 hbr1 ↦ by simp [hq2, hbr1])
      (fun hγ hbrm1 ↦ by simp [hγ, hbrm1, neg_smul, show d + 1 = 1 + d by omega])
      (fun hbrm1 ↦ by simp [hbrm1, neg_smul, show d + 1 = 1 + d by omega]), ?_⟩
  rintro (hqsq | ⟨rfl, rfl, rfl, rfl, rfl⟩)
  · rw [paperW22Case1Op1]
    exact isMultiplicative_averagingBracket_shifted_of_sq_eq_neg_one hq0 hq1 hqm1 hqsq hqd _ _ _ _
  · have h0 : HomBracket.averagingBracket (w22Bracket K q) (paperW22Case1Op1 K q d 0 0 0 0 0) =
        0 := w22_ext_L_W₂ (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
        (fun _ _ ↦ by simp); rw [h0]; infer_instance
/-- Multiplicativity characterization for `paperW22Case1Leibniz1W`. -/
theorem isMultiplicative_paperW22Case1Leibniz1W_iff {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hqm1 : q ≠ -1) (ν₁ ν₂ ν₃ ν₄ γ : K) :
    HomBracket.IsMultiplicative (paperW22Case1Leibniz1W K q ν₁ ν₂ ν₃ ν₄ γ) (w22Twist K q) ↔
      q ^ 2 = -1 ∨ (ν₁ = 0 ∧ ν₂ = 0 ∧ ν₃ = 0 ∧ ν₄ = 0 ∧ γ = 0) :=
  isMultiplicative_averagingBracket_paperW22Case1Op1_iff hq0 hq1 hqm1 (zpow_zero q) ν₁ ν₂ ν₃ ν₄ γ
/-- Multiplicativity characterization for the degree-$d$ induced bracket of `paperW22Case1Op2`. -/
theorem isMultiplicative_averagingBracket_paperW22Case1Op2_iff {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hqm1 : q ≠ -1) {d : ℤ} (hqd : q ^ d = 1) {β : K} (hβ : β ≠ 0) (ν₁ ν₂ ν₃ ν₄ γ : K) :
    HomBracket.IsMultiplicative (HomBracket.averagingBracket (w22Bracket K q)
      (paperW22Case1Op2 K q d ν₁ ν₂ ν₃ ν₄ β γ)) (w22Twist K q) ↔ q ^ 2 = -1 :=
  mult_shifted_iff_sq_eq_neg_one hq0 hq1 hqm1 hqd hβ rfl (w22L 1) (w22W 0) (by simp) (by simp)
    fun hq2 hbr1 ↦ by simp [hq2, hbr1]
/-- Multiplicativity characterization for `paperW22Case1Leibniz2` when $\beta \neq 0$. -/
theorem isMultiplicative_paperW22Case1Leibniz2_iff {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hqm1 : q ≠ -1) {β : K} (hβ : β ≠ 0) (ν₁ ν₂ ν₃ ν₄ γ : K) :
    HomBracket.IsMultiplicative (paperW22Case1Leibniz2 K q ν₁ ν₂ ν₃ ν₄ β γ) (w22Twist K q) ↔
      q ^ 2 = -1 :=
  isMultiplicative_averagingBracket_paperW22Case1Op2_iff hq0 hq1 hqm1 (zpow_zero q) hβ
    ν₁ ν₂ ν₃ ν₄ γ
/-- Multiplicativity characterization for the degree-$d$ induced bracket of `paperW22Case1Op3`. -/
theorem isMultiplicative_averagingBracket_paperW22Case1Op3_iff {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hqm1 : q ≠ -1) {d : ℤ} (hqd : q ^ d = 1) {β : K} (hβ : β ≠ 0) (ν₁ ν₂ ν₃ ν₄ : K) :
    HomBracket.IsMultiplicative (HomBracket.averagingBracket (w22Bracket K q)
      (paperW22Case1Op3 K q d ν₁ ν₂ ν₃ ν₄ β)) (w22Twist K q) ↔ q ^ 2 = -1 :=
  mult_shifted_iff_sq_eq_neg_one hq0 hq1 hqm1 hqd hβ rfl (w22L 1) (w22W 0) (by simp) (by simp)
    fun hq2 hbr1 ↦ by simp [hq2, hbr1]
/-- Multiplicativity characterization for `paperW22Case1Leibniz3` when $\beta \neq 0$. -/
theorem isMultiplicative_paperW22Case1Leibniz3_iff {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hqm1 : q ≠ -1) {β : K} (hβ : β ≠ 0) (ν₁ ν₂ ν₃ ν₄ : K) :
    HomBracket.IsMultiplicative (paperW22Case1Leibniz3 K q ν₁ ν₂ ν₃ ν₄ β) (w22Twist K q) ↔
      q ^ 2 = -1 :=
  isMultiplicative_averagingBracket_paperW22Case1Op3_iff hq0 hq1 hqm1 (zpow_zero q) hβ ν₁ ν₂ ν₃ ν₄
/-- Multiplicativity characterization for the degree-$d$ induced bracket of `paperW22Case1Op4`. -/
theorem isMultiplicative_averagingBracket_paperW22Case1Op4_iff {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hqm1 : q ≠ -1) {d : ℤ} (hqd : q ^ d = 1) {β : K} (hβ : β ≠ 0) (ν₁ ν₂ ν₃ ν₄ γ : K) :
    HomBracket.IsMultiplicative (HomBracket.averagingBracket (w22Bracket K q)
      (paperW22Case1Op4 K q d ν₁ ν₂ ν₃ ν₄ γ β)) (w22Twist K q) ↔ q ^ 2 = -1 :=
  mult_shifted_iff_sq_eq_neg_one hq0 hq1 hqm1 hqd hβ rfl (w22W 1) (w22L 0) (by simp) (by simp)
    fun hq2 hbr1 ↦ by simp [hq2, hbr1]
/-- Multiplicativity characterization for `paperW22Case1Leibniz4` when $\beta \neq 0$. -/
theorem isMultiplicative_paperW22Case1Leibniz4_iff {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hqm1 : q ≠ -1) {β : K} (hβ : β ≠ 0) (ν₁ ν₂ ν₃ ν₄ γ : K) :
    HomBracket.IsMultiplicative (paperW22Case1Leibniz4 K q ν₁ ν₂ ν₃ ν₄ γ β) (w22Twist K q) ↔
      q ^ 2 = -1 :=
  isMultiplicative_averagingBracket_paperW22Case1Op4_iff hq0 hq1 hqm1 (zpow_zero q) hβ
    ν₁ ν₂ ν₃ ν₄ γ
/-- Multiplicativity characterization for the degree-$d$ induced bracket of `paperW22Case1Op5`. -/
theorem isMultiplicative_averagingBracket_paperW22Case1Op5_iff {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hqm1 : q ≠ -1) {d : ℤ} (hqd : q ^ d = 1) {β : K} (hβ : β ≠ 0) (ν₁ ν₂ ν₃ ν₄ γ θ : K) :
    HomBracket.IsMultiplicative (HomBracket.averagingBracket (w22Bracket K q)
      (paperW22Case1Op5 K q d ν₁ ν₂ ν₃ ν₄ γ θ β)) (w22Twist K q) ↔ q ^ 2 = -1 :=
  mult_shifted_iff_sq_eq_neg_one hq0 hq1 hqm1 hqd hβ rfl (w22W 1) (w22W 0) (by simp) (by simp)
    fun hq2 hbr1 ↦ by simp [hq2, hbr1]
/-- Multiplicativity characterization for `paperW22Case1Leibniz5` when $\beta \neq 0$. -/
theorem isMultiplicative_paperW22Case1Leibniz5_iff {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hqm1 : q ≠ -1) {β : K} (hβ : β ≠ 0) (ν₁ ν₂ ν₃ ν₄ γ θ : K) :
    HomBracket.IsMultiplicative (paperW22Case1Leibniz5 K q ν₁ ν₂ ν₃ ν₄ γ θ β) (w22Twist K q) ↔
      q ^ 2 = -1 :=
  isMultiplicative_averagingBracket_paperW22Case1Op5_iff hq0 hq1 hqm1 (zpow_zero q) hβ
    ν₁ ν₂ ν₃ ν₄ γ θ
end Case1Multiplicativity

section Case1Counterexamples
private lemma two_zpow_two_mul_eq_one_iff (n : ℤ) : (2 : ℚ) ^ (2 * n) = 1 ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩; rcases lt_trichotomy n 0 with hn | rfl | hn
  · exact absurd h (ne_of_lt (zpow_lt_one_of_neg₀ (by norm_num : (1 : ℚ) < 2) (by omega)))
  · rfl
  · exact absurd h (ne_of_gt (one_lt_zpow₀ (by norm_num : (1 : ℚ) < 2) (by omega)))
private lemma not_isAveragingOp_two_of_ne {P : Module.End ℚ (W22Space ℚ)} (u v : W22Space ℚ)
    (idx : ℤ ⊕ ℤ) (hne : w22Bracket ℚ 2 (P u) (P v) idx ≠ P (w22Bracket ℚ 2 (P u) v) idx) :
    ¬ HomBracket.IsAveragingOp (w22Bracket ℚ 2) (w22Twist ℚ 2) P :=
  fun hP ↦ hne (congrArg (· idx) (hP.map_bracket_left u v))
private lemma not_isHomLeibniz_two_of_ne {B : W22Space ℚ →ₗ[ℚ] W22Space ℚ →ₗ[ℚ] W22Space ℚ}
    (u v w : W22Space ℚ) (idx : ℤ ⊕ ℤ) (hne : B (w22Twist ℚ 2 u) (B v w) idx ≠
      (B (B u v) (w22Twist ℚ 2 w) + B (w22Twist ℚ 2 v) (B u w)) idx := by
      simp [show qBracket (2 : ℚ) 2 = 5 / 2 by rw [qBracket_two_index (by norm_num)]; norm_num]
      norm_num) :
    ¬ HomBracket.IsHomLeibniz B (w22Twist ℚ 2) :=
  fun hL ↦ hne (congrArg (· idx) (hL.hom_leibniz u v w))
/-- Single-mode resonance counterexample on $\mathcal{W}^2$ at $d = -2$ ($2^{-2} \neq 1$). -/
theorem exists_w22ShiftedOp_averaging_zpow_ne_one :
    let P := w22ShiftedOp ℚ (-2) 0 (fun k ↦ if k = -1 then 1 else 0) 0 0
    P ≠ 0 ∧ HomBracket.IsHomogeneousOp (w22Piece ℚ) P (-2) ∧
      HomBracket.IsAveragingOp (w22Bracket ℚ 2) (w22Twist ℚ 2) P ∧ (2 : ℚ) ^ (-2 : ℤ) ≠ 1 := by
  dsimp only; refine ⟨fun h0 ↦ w22W_ne_zero (K := ℚ) (-1) ?_,
    isHomogeneousOp_w22ShiftedOp ℚ (-2) _ _ _ _, ?_, by norm_num⟩
  · have hL := LinearMap.congr_fun h0 (w22L 1)
    simp only [LinearMap.zero_apply, w22ShiftedOp_L, Pi.zero_apply, zero_smul, zero_add,
      show (1 : ℤ) + -2 = -1 by omega, ↓reduceIte, one_smul] at hL; exact hL
  · rw [isAveragingOp_w22ShiftedOp_iff_scalarEqs]
    refine ⟨(commute_w22Twist_w22ShiftedOp_iff (by norm_num : (2 : ℚ) ≠ 0) (-2) _ _ _ _).mpr
      (Or.inr fun m hm ↦ ?_), ?_⟩
    · have hm1 : m ≠ 1 := fun h ↦ hm (by subst h; norm_num); simp [show m + -2 ≠ -1 by omega]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro m n <;> simp
/-- Counterexample on $\mathcal{W}^2$ at $d = 0$ with $f_1 = \mathbf{1}_{2\mathbb{Z}}$. -/
theorem exists_w22Case1_prop2_counterexample : ∃ f₁ g₁ f₂ g₂ : ℤ → ℚ,
    HomBracket.IsAveragingOp (w22Bracket ℚ 2) (w22Twist ℚ 2) (w22ShiftedOp ℚ 0 f₁ g₁ f₂ g₂) ∧
      (2 : ℚ) ^ (2 * (1 : ℤ)) ≠ 1 ∧ f₂ 0 = 0 ∧ f₁ 0 ≠ 0 ∧ f₁ 1 ≠ f₁ 0 ∧ g₂ 1 ≠ f₁ 0 := by
  classical let S : AddSubgroup ℤ := AddSubgroup.zmultiples 2
  have hS : S ≠ ⊥ := fun h ↦ (by decide : (2 : ℤ) ≠ 0)
    (AddSubgroup.mem_bot.mp (h ▸ AddSubgroup.mem_zmultiples 2))
  have h1S : (1 : ℤ) ∉ S := fun h ↦ by
    rcases AddSubgroup.mem_zmultiples_iff.mp h with ⟨k, hk⟩; rw [zsmul_eq_mul] at hk; omega
  refine ⟨fun m ↦ if m ∈ S then 1 else 0, 0, 0, 0, ?_, by norm_num, rfl, by simp [S.zero_mem],
    by simp [h1S, S.zero_mem], by simp [S.zero_mem]⟩
  rw [isAveragingOp_w22ShiftedOp_case1_generic_iff (by norm_num) (by norm_num) (by norm_num)
    (zpow_zero _) two_zpow_two_mul_eq_one_iff]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 0, S, one_ne_zero, hS,
    fun _ ↦ rfl, fun m ↦ by simp, rfl, rfl⟩)))))
/-- Counterexample on $\mathcal{W}^2$ at $d = 0$ with $f_2 = \mathbf{1}_{\{0\}}$. -/
theorem exists_w22Case1_prop3_counterexample : ∃ f₁ g₁ f₂ g₂ : ℤ → ℚ,
    HomBracket.IsAveragingOp (w22Bracket ℚ 2) (w22Twist ℚ 2) (w22ShiftedOp ℚ 0 f₁ g₁ f₂ g₂) ∧
      (2 : ℚ) ^ (2 * (1 : ℤ)) ≠ 1 ∧ f₂ 0 ≠ 0 ∧ f₂ 1 ≠ f₂ 0 := by
  refine ⟨0, 0, fun m ↦ if m = 0 then 1 else 0, 0,
    isAveragingOp_w22ShiftedOp_of_supp_zpow_two_eq_one (by norm_num) (by norm_num) (by norm_num)
      (zpow_zero _) fun m hm ↦ ?_, by norm_num, by simp, by simp⟩
  have hm0 : m ≠ 0 := fun h ↦ hm (by subst h; norm_num); simp [hm0]
/-- `paperW22Case1Op1 ℚ 2 0 1 0 0 0 1` ($\nu_1 = 1, \gamma = 1$) is not an averaging operator. -/
theorem not_isAveragingOp_paperW22Case1Op1 : ¬ HomBracket.IsAveragingOp (w22Bracket ℚ 2)
    (w22Twist ℚ 2) (paperW22Case1Op1 ℚ 2 0 1 0 0 0 1) :=
  not_isAveragingOp_two_of_ne (w22L 1) (w22L 0) (Sum.inr 1) (by norm_num)
/-- `paperW22Case1Op2 ℚ 2 0 1 0 0 0 1 1` ($\nu_1 = 1, \beta = 1, \gamma = 1$) is not averaging. -/
theorem not_isAveragingOp_paperW22Case1Op2 : ¬ HomBracket.IsAveragingOp (w22Bracket ℚ 2)
    (w22Twist ℚ 2) (paperW22Case1Op2 ℚ 2 0 1 0 0 0 1 1) :=
  not_isAveragingOp_two_of_ne (w22L 1) (w22L 0) (Sum.inl 1) (by norm_num)
/-- `paperW22Case1Op3 ℚ 2 0 1 0 0 0 1` ($\nu_1 = 1, \beta = 1$) is not an averaging operator. -/
theorem not_isAveragingOp_paperW22Case1Op3 : ¬ HomBracket.IsAveragingOp (w22Bracket ℚ 2)
    (w22Twist ℚ 2) (paperW22Case1Op3 ℚ 2 0 1 0 0 0 1) :=
  not_isAveragingOp_two_of_ne (w22L 1) (w22L 0) (Sum.inl 1) (by norm_num)
/-- `paperW22Case1Op4 ℚ 2 0 1 0 0 0 0 1` ($\nu_1 = 1, \gamma = 0, \beta = 1$) is not averaging. -/
theorem not_isAveragingOp_paperW22Case1Op4 : ¬ HomBracket.IsAveragingOp (w22Bracket ℚ 2)
    (w22Twist ℚ 2) (paperW22Case1Op4 ℚ 2 0 1 0 0 0 0 1) :=
  not_isAveragingOp_two_of_ne (w22W 1) (w22L 2) (Sum.inr 3)
    (by simp [show (1 : ℤ) - 2 = -1 by omega]; norm_num)
/-- `paperW22Case1Op5 ℚ 2 0 1 0 0 0 2 3 1` is not an averaging operator. -/
theorem not_isAveragingOp_paperW22Case1Op5 : ¬ HomBracket.IsAveragingOp (w22Bracket ℚ 2)
    (w22Twist ℚ 2) (paperW22Case1Op5 ℚ 2 0 1 0 0 0 2 3 1) :=
  not_isAveragingOp_two_of_ne (w22W 1) (w22W 2) (Sum.inr 3)
    (by simp [show (1 : ℤ) - 2 = -1 by omega]; norm_num)
/-- Linear-mode averaging operator on $\mathcal{W}^2$ absent from $P_0^1, \dots, P_0^5$. -/
theorem isAveragingOp_w22Case1_linear_counterexample :
    let P := w22ShiftedOp ℚ 0 (fun _ ↦ 1) (fun m ↦ (m : ℚ)) 0 0
    HomBracket.IsAveragingOp (w22Bracket ℚ 2) (w22Twist ℚ 2) P ∧ ∀ ν₁ ν₂ ν₃ ν₄ γ θ β : ℚ,
      P ≠ paperW22Case1Op1 ℚ 2 0 ν₁ ν₂ ν₃ ν₄ γ ∧ P ≠ paperW22Case1Op2 ℚ 2 0 ν₁ ν₂ ν₃ ν₄ β γ ∧
        P ≠ paperW22Case1Op3 ℚ 2 0 ν₁ ν₂ ν₃ ν₄ β ∧ P ≠ paperW22Case1Op4 ℚ 2 0 ν₁ ν₂ ν₃ ν₄ γ β ∧
        P ≠ paperW22Case1Op5 ℚ 2 0 ν₁ ν₂ ν₃ ν₄ γ θ β := by
  refine ⟨?_, fun ν₁ ν₂ ν₃ ν₄ γ θ β ↦ ?_⟩
  · rw [isAveragingOp_w22ShiftedOp_case1_generic_iff (by norm_num) (by norm_num) (by norm_num)
      (zpow_zero _) two_zpow_two_mul_eq_one_iff]
    have htop : (⊤ : AddSubgroup ℤ) ≠ ⊥ := fun h ↦
      one_ne_zero (AddSubgroup.mem_bot.mp (h ▸ AddSubgroup.mem_top (1 : ℤ)))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨1, 1, ⊤, one_ne_zero, htop,
      fun m ↦ by simp, fun m ↦ by simp, rfl, rfl⟩)))))
  · have h12 : (w22ShiftedOp ℚ 0 (fun _ ↦ 1) (fun m ↦ (m : ℚ)) 0 0) (w22L 1) (Sum.inr 1) ≠
        (w22ShiftedOp ℚ 0 (fun _ ↦ 1) (fun m ↦ (m : ℚ)) 0 0) (w22L 2) (Sum.inr 2) := by norm_num
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> apply h12 <;> rw [h] <;> norm_num
/-- `paperW22Case1Op1` is averaging while printed `paperW22Case1Leibniz1` fails `IsHomLeibniz`. -/
theorem not_isHomLeibniz_paperW22Case1Leibniz1_of_averagingOp :
    HomBracket.IsAveragingOp (w22Bracket ℚ 2) (w22Twist ℚ 2)
        (paperW22Case1Op1 ℚ 2 0 1 1 1 0 0) ∧
      HomBracket.IsHomLeibniz (paperW22Case1Leibniz1W ℚ 2 1 1 1 0 0) (w22Twist ℚ 2) ∧
      ¬ HomBracket.IsHomLeibniz (paperW22Case1Leibniz1 ℚ 2 1 1 1 0 0) (w22Twist ℚ 2) := by
  have havg : HomBracket.IsAveragingOp (w22Bracket ℚ 2) (w22Twist ℚ 2)
      (paperW22Case1Op1 ℚ 2 0 1 1 1 0 0) := by
    rw [paperW22Case1Op1]; exact isAveragingOp_w22ShiftedOp_of_supp_zpow_two_eq_one
      (by norm_num) (by norm_num) (by norm_num) (zpow_zero _) fun m hm ↦ by simp [hm]
  have hlie := (isHomLie_w22 (K := ℚ) (q := 2) (by norm_num)).toIsHomLeibniz
  exact ⟨havg, havg.isHomLeibniz_averagingBracket,
    not_isHomLeibniz_two_of_ne (w22W 0) (w22L 0) (w22L 1) (Sum.inl 1) (by norm_num)⟩
/-- `paperW22Case1Leibniz1 ℚ 2 1 0 0 0 1` ($\nu_1 = 1, \gamma = 1$) fails `IsHomLeibniz`. -/
theorem not_isHomLeibniz_paperW22Case1Leibniz1 :
    ¬ HomBracket.IsHomLeibniz (paperW22Case1Leibniz1 ℚ 2 1 0 0 0 1) (w22Twist ℚ 2) :=
  not_isHomLeibniz_two_of_ne (w22L 1) (w22L 0) (w22L (-1)) (Sum.inr 0)
/-- `paperW22Case1Leibniz1W ℚ 2 1 0 0 0 1` ($\nu_1 = 1, \gamma = 1$) fails `IsHomLeibniz`. -/
theorem not_isHomLeibniz_paperW22Case1Leibniz1W :
    ¬ HomBracket.IsHomLeibniz (paperW22Case1Leibniz1W ℚ 2 1 0 0 0 1) (w22Twist ℚ 2) :=
  not_isHomLeibniz_two_of_ne (w22L 1) (w22L 0) (w22L (-1)) (Sum.inr 0)
/-- `paperW22Case1Leibniz2 ℚ 2 1 0 0 0 1 1` fails `IsHomLeibniz`. -/
theorem not_isHomLeibniz_paperW22Case1Leibniz2 :
    ¬ HomBracket.IsHomLeibniz (paperW22Case1Leibniz2 ℚ 2 1 0 0 0 1 1) (w22Twist ℚ 2) :=
  not_isHomLeibniz_two_of_ne (w22L 1) (w22L 0) (w22L (-1)) (Sum.inr 0)
/-- `paperW22Case1Leibniz3 ℚ 2 1 0 0 0 1` ($\nu_1 = 1, \beta = 1$) fails `IsHomLeibniz`. -/
theorem not_isHomLeibniz_paperW22Case1Leibniz3 :
    ¬ HomBracket.IsHomLeibniz (paperW22Case1Leibniz3 ℚ 2 1 0 0 0 1) (w22Twist ℚ 2) :=
  not_isHomLeibniz_two_of_ne (w22L 1) (w22L 0) (w22L (-1)) (Sum.inl 0)
/-- `paperW22Case1Leibniz4 ℚ 2 1 0 0 0 0 1` fails `IsHomLeibniz`. -/
theorem not_isHomLeibniz_paperW22Case1Leibniz4 :
    ¬ HomBracket.IsHomLeibniz (paperW22Case1Leibniz4 ℚ 2 1 0 0 0 0 1) (w22Twist ℚ 2) :=
  not_isHomLeibniz_two_of_ne (w22W 1) (w22L (-1)) (w22L 1) (Sum.inr 1)
/-- `paperW22Case1Leibniz5 ℚ 2 1 0 0 0 2 3 1` fails `IsHomLeibniz`. -/
theorem not_isHomLeibniz_paperW22Case1Leibniz5 :
    ¬ HomBracket.IsHomLeibniz (paperW22Case1Leibniz5 ℚ 2 1 0 0 0 2 3 1) (w22Twist ℚ 2) :=
  not_isHomLeibniz_two_of_ne (w22W 1) (w22W 0) (w22L (-1)) (Sum.inr 0)
private lemma quadAlg_i_neg_one_not_square : ¬ IsSquare (-1 : ℚ) := fun ⟨r, hr⟩ ↦ by nlinarith

private theorem quadAlg_i_charZero : CharZero (QuadraticAlgebra ℚ (-1) 0) :=
  ⟨fun m n h ↦ Nat.cast_injective (R := ℚ) (by simpa using congrArg QuadraticAlgebra.re h)⟩

private lemma quadAlg_i_omega_props :
    let _ : Fact (¬ IsSquare (-1 : ℚ)) := ⟨quadAlg_i_neg_one_not_square⟩
    let q : QuadraticAlgebra ℚ (-1) 0 := QuadraticAlgebra.omega
    q ^ 2 = -1 ∧ q ≠ 0 ∧ q ≠ 1 ∧ q ≠ -1 ∧ q ^ (4 : ℤ) = 1 ∧
      ∀ k : ℤ, q ^ (2 * k) = 1 ↔ Even k := by
  let _ : Fact (¬ IsSquare (-1 : ℚ)) := ⟨quadAlg_i_neg_one_not_square⟩
  let q : QuadraticAlgebra ℚ (-1) 0 := QuadraticAlgebra.omega
  have hq : q ^ 2 = -1 := by rw [sq, QuadraticAlgebra.omega_mul_omega_eq_mk]; ext <;> rfl
  refine ⟨hq, fun h ↦ one_ne_zero (congrArg QuadraticAlgebra.im h : (1 : ℚ) = 0),
    fun h ↦ one_ne_zero (congrArg QuadraticAlgebra.im h : (1 : ℚ) = 0),
    fun h ↦ one_ne_zero (congrArg QuadraticAlgebra.im h : (1 : ℚ) = 0),
    by rw [show (4 : ℤ) = (2 : ℕ) * (2 : ℕ) by omega, zpow_mul, zpow_natCast, zpow_natCast, hq]
       norm_num, fun k ↦ ?_⟩
  have hq2 : q ^ (2 : ℤ) = -1 := by simpa using hq
  rw [zpow_mul, hq2]
  rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [← two_mul, zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow]
    exact ⟨fun _ ↦ ⟨j, by omega⟩, fun _ ↦ rfl⟩
  · rw [zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_mul, zpow_two, neg_mul_neg, one_mul,
      one_zpow, one_mul, zpow_one]
    refine ⟨fun h ↦ False.elim (by
      have hr := congrArg QuadraticAlgebra.re h
      simp only [QuadraticAlgebra.re_neg, QuadraticAlgebra.re_one] at hr; norm_num at hr), ?_⟩
    rintro ⟨m, hm⟩; omega

/-- Degree-shift discrepancy witness over $\mathbb{Q}(i)$ at $q = i$, $d = 4$ ($q^4 = 1$):
`averagingBracket` of $P_4^3$ maps $(L_1, L_0) \mapsto L_5 \neq L_1$. -/
theorem exists_w22Case1_degree_shift_discrepancy :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (q : K),
      q ^ 2 = -1 ∧ q ≠ 0 ∧ q ≠ 1 ∧ q ≠ -1 ∧ q ^ (4 : ℤ) = 1 ∧
        let P := paperW22Case1Op3 K q 4 0 0 0 0 1
        P ≠ 0 ∧ HomBracket.IsHomogeneousOp (w22Piece K) P 4 ∧
          HomBracket.IsAveragingOp (w22Bracket K q) (w22Twist K q) P ∧
          HomBracket.averagingBracket (w22Bracket K q) P (w22L 1) (w22L 0) = w22L 5 ∧
          paperW22Case1Leibniz3 K q 0 0 0 0 1 (w22L 1) (w22L 0) = w22L 1 ∧
          HomBracket.averagingBracket (w22Bracket K q) P ≠
            paperW22Case1Leibniz3 K q 0 0 0 0 1 := by
  let _ : Fact (¬ IsSquare (-1 : ℚ)) := ⟨quadAlg_i_neg_one_not_square⟩
  let fK : Field (QuadraticAlgebra ℚ (-1) 0) := inferInstance
  let q : QuadraticAlgebra ℚ (-1) 0 := QuadraticAlgebra.omega
  obtain ⟨hq, hq0, hq1, hqm1, hq4, -⟩ := quadAlg_i_omega_props
  have hP0 : paperW22Case1Op3 _ q 4 0 0 0 0 1 ≠ 0 := fun h0 ↦
    w22L_ne_zero (K := QuadraticAlgebra ℚ (-1) 0) 4
      (by have h := LinearMap.congr_fun h0 (w22L 0); simp at h)
  have hev5 : HomBracket.averagingBracket (w22Bracket _ q) (paperW22Case1Op3 _ q 4 0 0 0 0 1)
      (w22L 1) (w22L 0) = w22L 5 := by
    rw [HomBracket.averagingBracket_apply, paperW22Case1Op3_L, ite_self, zero_add,
      one_smul, zero_smul, add_zero, w22Bracket_L_L,
      show (1 : ℤ) + 4 - 0 = 1 + 4 by omega, show (1 : ℤ) + 4 + 0 = 5 by omega,
      qBracket_add_of_zpow_eq_one hq0 hq1 hqm1 hq4, qBracket_one_index hq0, one_smul]
  have hev1 : paperW22Case1Leibniz3 _ q 0 0 0 0 1 (w22L 1) (w22L 0) = w22L 1 := by
    dsimp only [q]; simp [hq0]
  exact ⟨_, fK, quadAlg_i_charZero, q, hq, hq0, hq1, hqm1, hq4, hP0,
    isHomogeneousOp_w22ShiftedOp _ 4 _ _ _ _,
    (@isAveragingOp_paperW22Case1Op_zero_nu _ fK q hq0 hq1 hqm1 4 hq4 0 1).2.2.1, hev5, hev1,
    fun h ↦ by
      have := w22L_inj.mp (hev5.symm.trans
        ((LinearMap.congr_fun (LinearMap.congr_fun h (w22L 1)) (w22L 0)).trans hev1)); omega⟩

/-- Root-of-unity & $d \neq 0$ non-constant resonant counterexample on $\mathcal{W}^i$ over
$\mathbb{Q}(i)$ at $q = i$, $d = 4$: distinct resonant modes ($q^{2m} = 1$) need not agree,
refuting `prop1` constantness, `prop2`, `prop3`, and `classification 2` at $d \neq 0$. -/
theorem exists_w22Case1_rootOfUnity_d_ne_zero_nonconst_counterexample :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (q : K),
      q ^ 2 = -1 ∧ q ≠ 0 ∧ q ≠ 1 ∧ q ≠ -1 ∧ q ^ (4 : ℤ) = 1 ∧
        let f₁ : ℤ → K := fun m ↦ if Even m then (m : K) + 1 else 0
        let P := w22ShiftedOp K 4 f₁ 0 f₁ 0
        P ≠ 0 ∧ HomBracket.IsHomogeneousOp (w22Piece K) P 4 ∧
          HomBracket.IsAveragingOp (w22Bracket K q) (w22Twist K q) P ∧
          q ^ (2 * (0 : ℤ)) = 1 ∧ q ^ (2 * (2 : ℤ)) = 1 ∧ q ^ (2 * (1 : ℤ)) ≠ 1 ∧
          f₁ 0 = 1 ∧ f₁ 2 = 3 ∧ f₁ 0 ≠ f₁ 2 ∧
          ∀ ν₁ ν₂ ν₃ ν₄ γ θ β : K,
            P ≠ paperW22Case1Op1 K q 4 ν₁ ν₂ ν₃ ν₄ γ ∧
            P ≠ paperW22Case1Op2 K q 4 ν₁ ν₂ ν₃ ν₄ β γ ∧
            P ≠ paperW22Case1Op3 K q 4 ν₁ ν₂ ν₃ ν₄ β ∧
            P ≠ paperW22Case1Op4 K q 4 ν₁ ν₂ ν₃ ν₄ γ β ∧
            P ≠ paperW22Case1Op5 K q 4 ν₁ ν₂ ν₃ ν₄ γ θ β := by
  classical
  let _ : Fact (¬ IsSquare (-1 : ℚ)) := ⟨quadAlg_i_neg_one_not_square⟩
  let q : QuadraticAlgebra ℚ (-1) 0 := QuadraticAlgebra.omega
  obtain ⟨hq, hq0, hq1, hqm1, hq4, hpow⟩ := quadAlg_i_omega_props
  let f₁ : ℤ → QuadraticAlgebra ℚ (-1) 0 := fun m ↦ if Even m then (m : _) + 1 else 0
  let P := w22ShiftedOp (QuadraticAlgebra ℚ (-1) 0) 4 f₁ 0 f₁ 0
  have hP0 : P ≠ 0 := fun h0 ↦ by
    have h := congrArg (· (Sum.inl 4)) (LinearMap.congr_fun h0 (w22L 0))
    simp only [P, f₁, LinearMap.zero_apply, w22ShiftedOp_L, Pi.zero_apply, zero_add, zero_smul,
      add_zero, show Even (4 : ℤ) by decide, ↓reduceIte, Finsupp.zero_apply,
      Finsupp.smul_apply, w22L_apply_inl, mul_one, smul_eq_mul] at h
    have hr := congrArg QuadraticAlgebra.re h
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_intCast, QuadraticAlgebra.re_one,
      QuadraticAlgebra.re_zero] at hr
    norm_num at hr
  have havg : HomBracket.IsAveragingOp (w22Bracket _ q) (w22Twist _ q) P :=
    isAveragingOp_w22ShiftedOp_of_supp_zpow_two_eq_one hq0 hq1 hqm1 hq4 fun m hm ↦ by
      have hne : ¬ Even m := (hpow m).not.mp hm
      exact ⟨by simp [f₁, hne], rfl, by simp [f₁, hne], rfl⟩
  refine ⟨_, inferInstance, quadAlg_i_charZero, q, hq, hq0, hq1, hqm1, hq4, hP0,
    isHomogeneousOp_w22ShiftedOp _ 4 _ _ _ _, havg, (hpow 0).mpr (by decide),
    (hpow 2).mpr (by decide), fun h ↦ by
      have he : Even (1 : ℤ) := (hpow 1).mp h; cases he with | _ w => omega,
    by simp, by simp; norm_num, fun h ↦ by
      simp only [show Even (0 : ℤ) by decide, show Even (2 : ℤ) by decide, ↓reduceIte] at h
      have hr := congrArg QuadraticAlgebra.re h
      simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_intCast, QuadraticAlgebra.re_one]
        at hr
      norm_num at hr,
    fun ν₁ ν₂ ν₃ ν₄ γ θ β ↦ ?_⟩
  have hq22 : q ^ (2 * (2 : ℤ)) = 1 := (hpow 2).mpr (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    have h0 := congrArg (· (Sum.inl 4)) (LinearMap.congr_fun h (w22L 0)) <;>
    have h2 := congrArg (· (Sum.inl 6)) (LinearMap.congr_fun h (w22L 2)) <;>
    simp only [w22ShiftedOp_L, paperW22Case1Op1_L, paperW22Case1Op2_L, paperW22Case1Op3_L,
      paperW22Case1Op4_L, paperW22Case1Op5_L, zpow_zero, hq22, ↓reduceIte, zero_add, add_zero,
      show (2 : ℤ) + 4 = 6 from rfl, show Even (4 : ℤ) by decide, show Even (6 : ℤ) by decide,
      Finsupp.add_apply, Finsupp.smul_apply, w22L_apply_inl, w22W_apply_inl, smul_eq_mul,
      mul_one, mul_zero] at h0 h2 <;>
    exact False.elim (by
      have hr := congrArg QuadraticAlgebra.re (h0.trans h2.symm)
      simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_intCast, QuadraticAlgebra.re_one]
        at hr
      norm_num at hr)

/-- Root-of-unity & $d \neq 0$ non-subgroup averaging counterexample on $\mathcal{W}^i$ over
$\mathbb{Q}(i)$ at $q = i$, $d = 4$: $f_2 = \mathbf{1}_{\{0, 1\}}$ is averaging even though
$\{0, 1\}$ is neither a subgroup of $\mathbb{Z}$ nor contained in $\{m \mid q^{2m} = 1\}$. -/
theorem exists_w22Case1_rootOfUnity_nonSubgroup_counterexample :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (q : K),
      q ^ 2 = -1 ∧ q ≠ 0 ∧ q ≠ 1 ∧ q ≠ -1 ∧ q ^ (4 : ℤ) = 1 ∧
        let f₂ : ℤ → K := fun m ↦ if m = 0 ∨ m = 1 then 1 else 0
        let P := w22ShiftedOp K 4 0 0 f₂ 0
        P ≠ 0 ∧ HomBracket.IsHomogeneousOp (w22Piece K) P 4 ∧
          HomBracket.IsAveragingOp (w22Bracket K q) (w22Twist K q) P ∧
          q ^ (2 * (1 : ℤ)) ≠ 1 ∧ q ^ (2 * (-1 : ℤ)) ≠ 1 ∧
          q ^ (2 * (0 : ℤ)) = 1 ∧ q ^ (2 * (2 : ℤ)) = 1 ∧
          f₂ 0 = 1 ∧ f₂ 1 = 1 ∧ f₂ 2 = 0 ∧ f₂ (-1) = 0 ∧
          ∀ ν₁ ν₂ ν₃ ν₄ γ θ β : K,
            P ≠ paperW22Case1Op1 K q 4 ν₁ ν₂ ν₃ ν₄ γ ∧
            P ≠ paperW22Case1Op2 K q 4 ν₁ ν₂ ν₃ ν₄ β γ ∧
            P ≠ paperW22Case1Op3 K q 4 ν₁ ν₂ ν₃ ν₄ β ∧
            P ≠ paperW22Case1Op4 K q 4 ν₁ ν₂ ν₃ ν₄ γ β ∧
            P ≠ paperW22Case1Op5 K q 4 ν₁ ν₂ ν₃ ν₄ γ θ β := by
  classical
  let _ : Fact (¬ IsSquare (-1 : ℚ)) := ⟨quadAlg_i_neg_one_not_square⟩
  let q : QuadraticAlgebra ℚ (-1) 0 := QuadraticAlgebra.omega
  obtain ⟨hq, hq0, hq1, hqm1, hq4, hpow⟩ := quadAlg_i_omega_props
  let f₂ : ℤ → QuadraticAlgebra ℚ (-1) 0 := fun m ↦ if m = 0 ∨ m = 1 then 1 else 0
  let P := w22ShiftedOp (QuadraticAlgebra ℚ (-1) 0) 4 0 0 f₂ 0
  have hP0 : P ≠ 0 := fun h0 ↦ by
    have h := congrArg (· (Sum.inl 0)) (LinearMap.congr_fun h0 (w22W (-4)))
    simp [P, f₂] at h
  have hq11 : q ^ (2 * (1 : ℤ)) ≠ 1 := fun h ↦ by
    have he : Even (1 : ℤ) := (hpow 1).mp h; cases he with | _ w => omega
  have hqm11 : q ^ (2 * (-1 : ℤ)) ≠ 1 := fun h ↦ by
    have he : Even (-1 : ℤ) := (hpow (-1)).mp h; cases he with | _ w => omega
  have havg : HomBracket.IsAveragingOp (w22Bracket _ q) (w22Twist _ q) P := by
    rw [isAveragingOp_w22ShiftedOp_case1_iff hq0 hq1 hqm1 hq4]
    refine Or.inr (Or.inr (Or.inl ⟨1, 0, {0, 1}, 0, one_ne_zero, by simp, ⟨1, by simp, hq11⟩,
      ?_, fun _ _ ↦ rfl, fun _ _ _ _ _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp,
      fun m ↦ by simp [f₂], rfl⟩))
    rintro m (rfl | rfl) n hmn
    · simp
    · have hmne : ¬ Even (1 - n) := (hpow (1 - n)).not.mp hmn
      rcases Int.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
      · exact False.elim (hmne ⟨-j, by omega⟩)
  have hq33 : q ^ (2 * (-3 : ℤ)) ≠ 1 := fun h ↦ by
    have he : Even (-3 : ℤ) := (hpow (-3)).mp h; cases he with | _ w => omega
  have hq55 : q ^ (2 * (-5 : ℤ)) ≠ 1 := fun h ↦ by
    have he : Even (-5 : ℤ) := (hpow (-5)).mp h; cases he with | _ w => omega
  refine ⟨_, inferInstance, quadAlg_i_charZero, q, hq, hq0, hq1, hqm1, hq4, hP0,
    isHomogeneousOp_w22ShiftedOp _ 4 _ _ _ _, havg, hq11, hqm11, (hpow 0).mpr (by decide),
    (hpow 2).mpr (by decide), by simp, by simp, by simp, by simp, fun ν₁ ν₂ ν₃ ν₄ γ θ β ↦ ?_⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrArg (· (Sum.inl 1)) (LinearMap.congr_fun h (w22W (-3)))
    simp only [w22ShiftedOp_W, paperW22Case1Op1_W, hq33, ↓reduceIte, Pi.zero_apply,
      show (-3 : ℤ) + 4 = 1 from rfl, Finsupp.add_apply, Finsupp.smul_apply,
      w22L_apply_inl, w22W_apply_inl, smul_eq_mul, mul_one, mul_zero, add_zero] at h1
    exact one_ne_zero (congrArg QuadraticAlgebra.re h1)
  · have h1 := congrArg (· (Sum.inl 1)) (LinearMap.congr_fun h (w22W (-3)))
    simp only [w22ShiftedOp_W, paperW22Case1Op2_W, hq33, ↓reduceIte, Pi.zero_apply,
      show (-3 : ℤ) + 4 = 1 from rfl, Finsupp.add_apply, Finsupp.smul_apply,
      w22L_apply_inl, w22W_apply_inl, smul_eq_mul, mul_one, mul_zero, add_zero] at h1
    exact one_ne_zero (congrArg QuadraticAlgebra.re h1)
  · have h1 := congrArg (· (Sum.inl 1)) (LinearMap.congr_fun h (w22W (-3)))
    simp only [w22ShiftedOp_W, paperW22Case1Op3_W, hq33, ↓reduceIte, Pi.zero_apply,
      show (-3 : ℤ) + 4 = 1 from rfl, Finsupp.add_apply, Finsupp.smul_apply,
      w22L_apply_inl, w22W_apply_inl, smul_eq_mul, mul_one, mul_zero, add_zero] at h1
    exact one_ne_zero (congrArg QuadraticAlgebra.re h1)
  · have h1 := congrArg (· (Sum.inl 1)) (LinearMap.congr_fun h (w22W (-3)))
    simp only [w22ShiftedOp_W, paperW22Case1Op4_W, hq33, ↓reduceIte, Pi.zero_apply,
      show (-3 : ℤ) + 4 = 1 from rfl, Finsupp.add_apply, Finsupp.smul_apply,
      w22L_apply_inl, w22W_apply_inl, smul_eq_mul, mul_one, mul_zero, add_zero] at h1
    exact one_ne_zero (congrArg QuadraticAlgebra.re h1)
  · have h1 := congrArg (· (Sum.inl 1)) (LinearMap.congr_fun h (w22W (-3)))
    have h2 := congrArg (· (Sum.inl (-1))) (LinearMap.congr_fun h (w22W (-5)))
    simp only [w22ShiftedOp_W, paperW22Case1Op5_W, hq33, hq55, ↓reduceIte, Pi.zero_apply,
      show (-3 : ℤ) + 4 = 1 from rfl, show (-5 : ℤ) + 4 = -1 from rfl,
      show ¬ ((-1 : ℤ) = 0 ∨ (-1 : ℤ) = 1) by omega,
      Finsupp.add_apply, Finsupp.smul_apply, w22L_apply_inl, w22W_apply_inl, smul_eq_mul,
      mul_one, mul_zero, zero_add, add_zero] at h1 h2
    exact one_ne_zero (congrArg QuadraticAlgebra.re (h1.trans h2.symm))
end Case1Counterexamples
end QDeformedWitt
end Papers.arxiv_2304_00662
