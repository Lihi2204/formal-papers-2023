module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesse Stern, "On the Number of Distinct
   Tilings of Finite Subsets of $\mathbb{Z}^{d}$ With Tiles of Fixed Size", arXiv:2303.06717,
   https://arxiv.org/abs/2303.06717v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06717.InclusionExclusion
public import PaperLib.NumberTheory.ArithmeticFunction.WigertBound
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper and Lower Bounds on $|\mathcal{T}(\alpha, [n])|$

Formalization of Sections 4.2 and 4.3 of Jesse Stern, *On the Number of Distinct Tilings of Finite
Subsets of $\mathbb{Z}^{d}$ With Tiles of Fixed Size* (`arXiv:2303.06717`).

## Main declarations

- `lemma_divisorsToTilings`: divisor-counting upper bound
  $|\mathcal{T}(\alpha, [n])| \le (\sigma_0(\alpha)\sigma_0(\beta) - \sigma_0(\alpha) -
  \sigma_0(\beta) + 2)^{\log_2 n}$.
- `cor_upperBoundCalculation`: asymptotic upper bound
  $|\mathcal{T}(\alpha, [n])| < n^{(1 + \varepsilon)\log_2 n / \log_2 \log_2 n}$ for all
  sufficiently large $n$ (, repaired from "for all $n$").
- `card_tilings_prime_pow_choose`, `lemma_2kcase`: exact prime-power formula
  $|\mathcal{T}(p^a, [p^k])| = \binom{k}{a}$ and the exponential bound
  $|\mathcal{T}(2^{\lfloor k/2 \rfloor}, [2^k])| > 2^{0.58(k - 2)}$.
- `oddPrimeProd`, `oddPrimeSqProd`: products $\prod_{i=2}^m p_i$ and $\prod_{i=2}^m p_i^2$.
- `lemma_tightBound2PartialLowerBound`, `lemma_IE2k9`: three-branch injective lower bound and
  its $m = 2$ specialization.
- `pascal_double_sum_lowerBound`, `card_tilings_oddPrimeSqProd_ge_choose_mul_choose`: Pascal
  triangle unfolding and Vandermonde/hockey-stick lower bound
  $|\mathcal{T}(2^a \prod_{i=2}^m p_i, [2^k \prod_{i=2}^m p_i^2])| \ge \binom{k}{m-1}\binom{k}{a}$.
- `lemma_2k9case`: $|\mathcal{T}(2^{\lfloor k/2 \rfloor} \cdot 3, [2^k \cdot 3^2])| =
  \omega(2^{0.79 k})$ (, repaired with $[2^k \cdot 3^2]$).
- `lemma_lowerBoundCalculation`: for every $c \le 1$, there exists $m \ge 1$ with
  $|\mathcal{T}(2^{\lfloor k/2 \rfloor} \prod_{i=2}^m p_i, [2^k \prod_{i=2}^m p_i^2])| =
  \omega(2^{ck})$ (, repaired to $c \le 1$).

## Source correspondence

Compiled `main.tex` (`arXiv:2303.06717`):
-  (L394–396): `lemma_divisorsToTilings`.
-  (L413–416): `cor_upperBoundCalculation` (repaired).
-  (L426–428): `lemma_2kcase`.
-  (L451–454): `lemma_IE2k9`.
-  (L489–491): `lemma_2k9case` (repaired).
-  (L517–529): `lemma_tightBound2PartialLowerBound`.
-  (L553–556): `lemma_lowerBoundCalculation` (repaired).
-/

public section

open scoped Pointwise BigOperators

namespace Papers.arxiv_2303_06717

/-! ### 1. Section 4.2: Upper Bounds -/

private def divisorBranchCount (α β : ℕ) : ℕ :=
  (α.divisors.card - 1) * (β.divisors.card - 1) + 1

private lemma divisorBranchCount_mono {α' α β' β : ℕ} (hα : 0 < α) (hβ : 0 < β)
    (hdα : α' ∣ α) (hdβ : β' ∣ β) :
    divisorBranchCount α' β' ≤ divisorBranchCount α β := by
  have hcard : ∀ {x y : ℕ}, 0 < y → x ∣ y → x.divisors.card ≤ y.divisors.card := fun hy hxy ↦
    Finset.card_le_card fun d hd ↦
      Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hd).1 hxy, Nat.ne_of_gt hy⟩
  unfold divisorBranchCount
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.sub_le_sub_right (hcard hα hdα) 1)
    (Nat.sub_le_sub_right (hcard hβ hdβ) 1)) 1

private lemma divisorBranchCount_cast_real {α β : ℕ} (hα : 0 < α) (hβ : 0 < β) :
    (divisorBranchCount α β : ℝ) =
      (ArithmeticFunction.sigma 0 α : ℝ) * (ArithmeticFunction.sigma 0 β : ℝ) -
        (ArithmeticFunction.sigma 0 α : ℝ) - (ArithmeticFunction.sigma 0 β : ℝ) + 2 := by
  have h1α : 1 ≤ α.divisors.card :=
    Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd α, Nat.ne_of_gt hα⟩⟩
  have h1β : 1 ≤ β.divisors.card :=
    Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd β, Nat.ne_of_gt hβ⟩⟩
  unfold divisorBranchCount
  rw [ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply]
  push_cast [Nat.cast_sub h1α, Nat.cast_sub h1β]; ring

private lemma card_validRiftSizes_of_eq {α n : ℕ} (hα : 0 < α) (hn : 0 < n) (hdvd : α ∣ n) :
    (validRiftSizes α n α).card = 1 := by
  have hmem : α ∈ validSegSizes α := mem_validSegSizes.mpr ⟨dvd_refl α, Nat.ne_of_gt hα⟩
  have heq : validRiftSizes α n α = {0} := by
    ext kr
    rw [mem_validRiftSizes hα hn hdvd hmem, Finset.mem_singleton]
    constructor
    · rintro ⟨_, _, h⟩; exact h.mp rfl
    · rintro rfl; exact ⟨dvd_zero α, by simp, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  rw [heq, Finset.card_singleton]

private lemma card_validRiftSizes_of_ne {α n ks : ℕ} (hα : 0 < α) (hn : 0 < n) (hdvd : α ∣ n)
    (hks : ks ∈ validSegSizes α) (hne : ks ≠ α) :
    (validRiftSizes α n ks).card = (n / α).divisors.card - 1 := by
  have hks_pos : 0 < ks := Nat.pos_of_dvd_of_pos (mem_validSegSizes.mp hks).1 hα
  have hβ_pos : 0 < n / α := Nat.div_pos (Nat.le_of_dvd hn hdvd) hα
  have h1β : 1 ∈ (n / α).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, Nat.ne_of_gt hβ_pos⟩
  have himg : validRiftSizes α n ks = ((n / α).divisors.erase 1).image (fun d ↦ ks * (d - 1)) := by
    ext kr
    rw [mem_validRiftSizes hα hn hdvd hks, Finset.mem_image]
    constructor
    · rintro ⟨hks_kr, hsum_dvd, hiff⟩
      have hkr_pos : 0 < kr := Nat.pos_of_ne_zero (fun h0 ↦ hne (hiff.mpr h0))
      have hq_pos : 0 < kr / ks := Nat.div_pos (Nat.le_of_dvd hkr_pos hks_kr) hks_pos
      have hsum_eq : ks + kr = ks * (1 + kr / ks) := by
        rw [mul_add, mul_one, Nat.mul_div_cancel' hks_kr]
      have hd_dvd : 1 + kr / ks ∣ n / α :=
        Nat.dvd_of_mul_dvd_mul_left hks_pos (hsum_eq ▸ hsum_dvd)
      refine ⟨1 + kr / ks, Finset.mem_erase.mpr ⟨by omega,
        Nat.mem_divisors.mpr ⟨hd_dvd, Nat.ne_of_gt hβ_pos⟩⟩, ?_⟩
      rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel' hks_kr]
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨hd_ne1, hd_div⟩ := Finset.mem_erase.mp hd
      have hd_dvd : d ∣ n / α := (Nat.mem_divisors.mp hd_div).1
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hβ_pos
      have hsum : ks + ks * (d - 1) = ks * d := by
        calc ks + ks * (d - 1) = ks * (1 + (d - 1)) := by ring
          _ = ks * d := by rw [Nat.add_sub_of_le (by omega)]
      refine ⟨dvd_mul_right ks _, hsum.symm ▸ mul_dvd_mul_left ks hd_dvd, ?_⟩
      have hmul_ne0 : ks * (d - 1) ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt hks_pos) (by omega)
      exact ⟨fun h ↦ absurd h hne, fun h ↦ absurd h hmul_ne0⟩
  rw [himg, Finset.card_image_of_injOn, Finset.card_erase_of_mem h1β]
  intro d₁ hd₁ d₂ hd₂ heq
  have hd₁_pos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_erase.mp hd₁).2).1 hβ_pos
  have hd₂_pos := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_erase.mp hd₂).2).1 hβ_pos
  have hsub := Nat.eq_of_mul_eq_mul_left hks_pos heq
  omega

private lemma sum_card_validRiftSizes {α n : ℕ} (hα : 0 < α) (hn : 0 < n) (hdvd : α ∣ n) :
    ∑ ks ∈ validSegSizes α, (validRiftSizes α n ks).card = divisorBranchCount α (n / α) := by
  have hα_mem : α ∈ validSegSizes α := mem_validSegSizes.mpr ⟨dvd_refl α, Nat.ne_of_gt hα⟩
  rw [← Finset.add_sum_erase _ _ hα_mem, card_validRiftSizes_of_eq hα hn hdvd]
  have hcongr : ∑ ks ∈ (validSegSizes α).erase α, (validRiftSizes α n ks).card =
      ∑ _ks ∈ (validSegSizes α).erase α, ((n / α).divisors.card - 1) :=
    Finset.sum_congr rfl fun ks hks ↦
      card_validRiftSizes_of_ne hα hn hdvd (Finset.mem_erase.mp hks).2 (Finset.mem_erase.mp hks).1
  rw [hcongr, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hα_mem, validSegSizes_def]
  unfold divisorBranchCount; omega

private lemma card_tilings_one_one : (tilings 1 (interval 1)).card = 1 := by
  rw [lemma_tightBound (by norm_num) (by norm_num)]
  have hs : validSegSizes 1 = {1} := by rw [validSegSizes_def]; decide
  have hr : validRiftSizes 1 1 1 = {0} := by
    ext kr
    rw [mem_validRiftSizes (by norm_num) (by norm_num) (dvd_refl 1) (by rw [hs]; simp),
      Finset.mem_singleton]
    constructor
    · rintro ⟨_, _, h⟩; exact h.mp rfl
    · rintro rfl; exact ⟨dvd_zero 1, by simp, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  rw [hs, Finset.sum_singleton, hr, Finset.sum_singleton,
    psiCount_of_zero (by norm_num) (by norm_num) (dvd_refl 1)]

private lemma card_tilings_le_divisorBranchCount_rpow {α n : ℕ} (hα : 0 < α) (hn : 0 < n)
    (hdvd : α ∣ n) :
    ((tilings α (interval n)).card : ℝ) ≤
      (divisorBranchCount α (n / α) : ℝ) ^ Real.logb 2 (n : ℝ) := by
  induction n using Nat.strong_induction_on generalizing α with
  | ind n ih =>
    have hβ_pos : 0 < n / α := Nat.div_pos (Nat.le_of_dvd hn hdvd) hα
    have hB_ge1 : (1 : ℝ) ≤ (divisorBranchCount α (n / α) : ℝ) := by
      exact_mod_cast (by unfold divisorBranchCount; omega : 1 ≤ divisorBranchCount α (n / α))
    have hB_pos : (0 : ℝ) < (divisorBranchCount α (n / α) : ℝ) := by linarith
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1n | hn2
    · have hn1 : n = 1 := h1n.symm
      subst hn1; have hα1 : α = 1 := Nat.eq_one_of_dvd_one hdvd; subst hα1
      simp [card_tilings_one_one]
    · have hlog_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
        calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
          _ ≤ Real.logb 2 (n : ℝ) :=
              Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn2)
      rw [lemma_tightBound hα hn, Nat.cast_sum]
      have hterm_le : ∀ ks ∈ validSegSizes α,
          ((∑ kr ∈ validRiftSizes α n ks, psiCount α n ks kr : ℕ) : ℝ) ≤
            ((validRiftSizes α n ks).card : ℝ) *
              (divisorBranchCount α (n / α) : ℝ) ^ (Real.logb 2 (n : ℝ) - 1) := by
        intro ks hks
        rw [Nat.cast_sum]
        calc ∑ kr ∈ validRiftSizes α n ks, (psiCount α n ks kr : ℝ)
            ≤ ∑ _kr ∈ validRiftSizes α n ks,
                (divisorBranchCount α (n / α) : ℝ) ^ (Real.logb 2 (n : ℝ) - 1) := by
                refine Finset.sum_le_sum fun kr hkr ↦ ?_
                rcases Nat.eq_zero_or_pos kr with rfl | hkr_pos
                · rw [psiCount_of_zero hα hn hdvd, Nat.cast_one]
                  exact Real.one_le_rpow hB_ge1 (by linarith)
                · have hks_dvd_α : ks ∣ α := (mem_validSegSizes.mp hks).1
                  have hks_pos : 0 < ks := Nat.pos_of_dvd_of_pos hks_dvd_α hα
                  obtain ⟨hks_dvd_kr, hsum_dvd_ksβ, _⟩ :=
                    (mem_validRiftSizes hα hn hdvd hks).mp hkr
                  set d := (ks + kr) / ks
                  have hks_d : ks * d = ks + kr :=
                    Nat.mul_div_cancel' (dvd_add (dvd_refl ks) hks_dvd_kr)
                  have hd2 : 2 ≤ d := by
                    have hkr_ge : ks ≤ kr := Nat.le_of_dvd hkr_pos hks_dvd_kr
                    exact Nat.le_of_mul_le_mul_left (by omega : ks * 2 ≤ ks * d) hks_pos
                  have hd_dvd_β : d ∣ n / α :=
                    Nat.dvd_of_mul_dvd_mul_left hks_pos (hks_d.symm ▸ hsum_dvd_ksβ)
                  set α' := α / ks
                  set β' := (n / α) / d
                  have hα'_pos : 0 < α' := Nat.div_pos (Nat.le_of_dvd hα hks_dvd_α) hks_pos
                  have hβ'_pos : 0 < β' := Nat.div_pos (Nat.le_of_dvd hβ_pos hd_dvd_β) (by omega)
                  have hn_eq : (ks + kr) * (α' * β') = n := by
                    calc (ks + kr) * (α' * β') = (ks * α') * (d * β') := by rw [← hks_d]; ring
                      _ = α * (n / α) := by
                            rw [Nat.mul_div_cancel' hks_dvd_α, Nat.mul_div_cancel' hd_dvd_β]
                      _ = n := Nat.mul_div_cancel' hdvd
                  set n' := n / (ks + kr)
                  have hn'_eq : n' = α' * β' := by
                    have hdiv := congrArg (· / (ks + kr)) hn_eq
                    rw [Nat.mul_div_cancel_left _ (by omega)] at hdiv
                    exact hdiv.symm
                  have hn'_pos : 0 < n' := hn'_eq ▸ Nat.mul_pos hα'_pos hβ'_pos
                  have hα'_dvd_n' : α' ∣ n' := ⟨β', hn'_eq⟩
                  have hn'_div_α' : n' / α' = β' := by
                    rw [hn'_eq, Nat.mul_div_cancel_left _ hα'_pos]
                  have h2n'_le : 2 * n' ≤ n := by
                    calc 2 * n' ≤ (ks + kr) * n' := Nat.mul_le_mul_right n' (by nlinarith)
                      _ = n := by rw [hn'_eq, hn_eq]
                  have hB'_le : (divisorBranchCount α' (n' / α') : ℝ) ≤
                      (divisorBranchCount α (n / α) : ℝ) := by
                    have hβ'_dvd : n' / α' ∣ n / α := by
                      rw [hn'_div_α']; exact Nat.div_dvd_of_dvd hd_dvd_β
                    exact_mod_cast divisorBranchCount_mono hα hβ_pos
                      (Nat.div_dvd_of_dvd hks_dvd_α) hβ'_dvd
                  have hlog'_nonneg : 0 ≤ Real.logb 2 (n' : ℝ) :=
                    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn'_pos)
                  have hlog'_le : Real.logb 2 (n' : ℝ) ≤ Real.logb 2 (n : ℝ) - 1 := by
                    have hle_half : (n' : ℝ) ≤ (n : ℝ) / 2 := by
                      have : (2 : ℝ) * (n' : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2n'_le
                      linarith
                    calc Real.logb 2 (n' : ℝ) ≤ Real.logb 2 ((n : ℝ) / 2) :=
                          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hn'_pos) hle_half
                      _ = Real.logb 2 (n : ℝ) - 1 := by
                          rw [Real.logb_div (by positivity) (by norm_num),
                            Real.logb_self_eq_one (by norm_num)]
                  have hpsi_le : (psiCount α n ks kr : ℝ) ≤
                      ((tilings α' (interval n')).card : ℝ) := by
                    rw [psiCount_of_pos hα hn hdvd hkr_pos]
                    exact_mod_cast Nat.sub_le _ _
                  calc (psiCount α n ks kr : ℝ)
                      ≤ ((tilings α' (interval n')).card : ℝ) := hpsi_le
                    _ ≤ (divisorBranchCount α' (n' / α') : ℝ) ^ Real.logb 2 (n' : ℝ) :=
                          ih n' (by omega) hα'_pos hn'_pos hα'_dvd_n'
                    _ ≤ (divisorBranchCount α (n / α) : ℝ) ^ Real.logb 2 (n' : ℝ) :=
                          Real.rpow_le_rpow (Nat.cast_nonneg _) hB'_le hlog'_nonneg
                    _ ≤ (divisorBranchCount α (n / α) : ℝ) ^ (Real.logb 2 (n : ℝ) - 1) :=
                          Real.rpow_le_rpow_of_exponent_le hB_ge1 hlog'_le
          _ = ((validRiftSizes α n ks).card : ℝ) *
                (divisorBranchCount α (n / α) : ℝ) ^ (Real.logb 2 (n : ℝ) - 1) := by
                rw [Finset.sum_const, nsmul_eq_mul]
      calc ∑ ks ∈ validSegSizes α, ((∑ kr ∈ validRiftSizes α n ks, psiCount α n ks kr : ℕ) : ℝ)
          ≤ ∑ ks ∈ validSegSizes α, ((validRiftSizes α n ks).card : ℝ) *
              (divisorBranchCount α (n / α) : ℝ) ^ (Real.logb 2 (n : ℝ) - 1) :=
                Finset.sum_le_sum hterm_le
        _ = (divisorBranchCount α (n / α) : ℝ) *
              (divisorBranchCount α (n / α) : ℝ) ^ (Real.logb 2 (n : ℝ) - 1) := by
                rw [← Finset.sum_mul, ← Nat.cast_sum, sum_card_validRiftSizes hα hn hdvd]
        _ = (divisorBranchCount α (n / α) : ℝ) ^ (1 + (Real.logb 2 (n : ℝ) - 1)) := by
                rw [Real.rpow_add hB_pos, Real.rpow_one]
        _ = (divisorBranchCount α (n / α) : ℝ) ^ Real.logb 2 (n : ℝ) := by ring_nf

/-- Lemma: for $\alpha, n \in \mathbb{Z}^+$ with $\alpha \mid n$
and $\beta = n / \alpha$,
$|\mathcal{T}(\alpha, [n])| \le (\sigma_0(\alpha)\sigma_0(\beta) - \sigma_0(\alpha) -
\sigma_0(\beta) + 2)^{\log_2 n}$. -/
theorem lemma_divisorsToTilings {α n : ℕ} (hα : 0 < α) (hn : 0 < n) (hdvd : α ∣ n) :
    ((tilings α (interval n)).card : ℝ) ≤
      ((ArithmeticFunction.sigma 0 α : ℝ) * (ArithmeticFunction.sigma 0 (n / α) : ℝ) -
        (ArithmeticFunction.sigma 0 α : ℝ) - (ArithmeticFunction.sigma 0 (n / α) : ℝ) + 2) ^
        Real.logb 2 (n : ℝ) := by
  rw [← divisorBranchCount_cast_real hα (Nat.div_pos (Nat.le_of_dvd hn hdvd) hα)]
  exact card_tilings_le_divisorBranchCount_rpow hα hn hdvd

/-- Corollary (, repaired to hold for all sufficiently large $n$):
for every $\varepsilon > 0$, for all sufficiently large $n$ and every $\alpha \in \mathbb{Z}^+$,
$$|\mathcal{T}(\alpha, [n])| < n^{\frac{(1 + \varepsilon) \log_2 n}{\log_2 \log_2 n}}.$$ -/
theorem cor_upperBoundCalculation {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ α : ℕ, 0 < α →
      ((tilings α (interval n)).card : ℝ) <
        (n : ℝ) ^ ((1 + ε) * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
  filter_upwards [Filter.eventually_ge_atTop 4,
    ArithmeticFunction.eventually_sigma_zero_mul_lt_two_rpow_logb hε] with n hn4 hwig α hα
  have hn_pos : 0 < n := by omega
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  by_cases hdvd : α ∣ n
  · have hβ_pos : 0 < n / α := Nat.div_pos (Nat.le_of_dvd hn_pos hdvd) hα
    have hlog_pos : 0 < Real.logb 2 (n : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
    set B : ℝ := (divisorBranchCount α (n / α) : ℝ)
    set E : ℝ := (1 + ε) * Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))
    have h1α : (1 : ℝ) ≤ (ArithmeticFunction.sigma 0 α : ℝ) := by
      rw [ArithmeticFunction.sigma_zero_apply]
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd α, Nat.ne_of_gt hα⟩⟩
    have h1β : (1 : ℝ) ≤ (ArithmeticFunction.sigma 0 (n / α) : ℝ) := by
      rw [ArithmeticFunction.sigma_zero_apply]
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, Nat.ne_of_gt hβ_pos⟩⟩
    have hB_lt : B < (2 : ℝ) ^ E := by
      have hle : B ≤
          (ArithmeticFunction.sigma 0 α : ℝ) * (ArithmeticFunction.sigma 0 (n / α) : ℝ) := by
        dsimp only [B]; rw [divisorBranchCount_cast_real hα hβ_pos]; linarith
      exact lt_of_le_of_lt hle (hwig α (n / α) (Nat.mul_div_cancel' hdvd))
    have hrpow_eq : ((2 : ℝ) ^ E) ^ Real.logb 2 (n : ℝ) = (n : ℝ) ^ E := by
      rw [← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hnr_pos]
    calc ((tilings α (interval n)).card : ℝ) ≤ B ^ Real.logb 2 (n : ℝ) :=
          card_tilings_le_divisorBranchCount_rpow hα hn_pos hdvd
      _ < ((2 : ℝ) ^ E) ^ Real.logb 2 (n : ℝ) :=
          Real.rpow_lt_rpow (Nat.cast_nonneg _) hB_lt hlog_pos
      _ = (n : ℝ) ^ E := hrpow_eq
  · rw [tilings_eq_empty_of_not_dvd (by rwa [card_interval]), Finset.card_empty, Nat.cast_zero]
    exact Real.rpow_pos_of_pos hnr_pos _

/-! ### 2. Prime-Power Formula and Lemma  -/

/-- Exact tiling count for prime powers: $|\mathcal{T}(p^a, [p^k])| = \binom{k}{a}$ for any
prime $p$ and $a \le k$. -/
theorem card_tilings_prime_pow_choose {p k a : ℕ} (hp : p.Prime) (ha : a ≤ k) :
    (tilings (p ^ a) (interval (p ^ k))).card = k.choose a := by
  induction k generalizing a with
  | zero =>
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero ha
    simpa using card_tilings_one_one
  | succ k ih =>
    have hstep := card_tilings_prime_pow (k := k + 1) hp (Nat.succ_le_succ (Nat.zero_le k))
      (pow_pos hp.pos a)
    rw [Nat.add_sub_cancel] at hstep
    rw [hstep]
    cases a with
    | zero =>
      have hndvd : ¬ p ∣ 1 := fun hd ↦ hp.ne_one (Nat.eq_one_of_dvd_one hd)
      rw [ih (Nat.zero_le k)]
      simp [hndvd]
    | succ a' =>
      have hdvd : p ∣ p ^ (a' + 1) := dvd_pow_self p (Nat.succ_ne_zero a')
      have hdiv : p ^ (a' + 1) / p = p ^ a' := by rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hdvd), hdiv, ih (Nat.le_of_succ_le_succ ha)]
      rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ ha) with rfl | hlt
      · have hndvd : ¬ p ^ (a' + 1) ∣ p ^ a' := fun hd ↦ by
          have hle := Nat.le_of_dvd (pow_pos hp.pos a') hd
          have hlt' : p ^ a' < p ^ (a' + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self a')
          omega
        rw [tilings_eq_empty_of_not_dvd (by rwa [card_interval]), Finset.card_empty, zero_add,
          Nat.choose_self, Nat.choose_self]
      · rw [ih (Nat.succ_le_of_lt hlt), Nat.choose_succ_succ, add_comm]

private lemma card_tilings_prime_pow_choose_all {p : ℕ} (hp : p.Prime) (k a : ℕ) :
    (tilings (p ^ a) (interval (p ^ k))).card = k.choose a := by
  by_cases ha : a ≤ k
  · exact card_tilings_prime_pow_choose hp ha
  · have hlt : k < a := by omega
    have hndvd : ¬ p ^ a ∣ p ^ k := fun hd ↦ by
      have hle := Nat.le_of_dvd (pow_pos hp.pos k) hd
      have hlt' : p ^ k < p ^ a := Nat.pow_lt_pow_right hp.one_lt hlt
      omega
    rw [tilings_eq_empty_of_not_dvd (by rwa [card_interval]), Finset.card_empty,
      Nat.choose_eq_zero_of_lt hlt]

private lemma three_mul_choose_half_le {k : ℕ} (hk : 2 ≤ k) :
    3 * k.choose (k / 2) ≤ (k + 2).choose ((k + 2) / 2) := by
  have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
  rw [hdiv]
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hm : 1 ≤ m := by omega
    rw [show 2 * m / 2 = m by omega]
    have hstep1 : (2 * m + 2).choose (m + 1) =
        (2 * m).choose (m - 1) + 2 * (2 * m).choose m + (2 * m).choose (m + 1) := by
      have h1 : (2 * m + 2).choose (m + 1) = (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) :=
        Nat.choose_succ_succ (2 * m + 1) m
      have h2 : (2 * m + 1).choose (m + 1) = (2 * m).choose m + (2 * m).choose (m + 1) :=
        Nat.choose_succ_succ (2 * m) m
      have hmid : (2 * m + 1).choose m = (2 * m).choose (m - 1) + (2 * m).choose m := by
        obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
        simp [Nat.choose_succ_succ]
      omega
    have hsymm : (2 * m).choose (m + 1) = (2 * m).choose (m - 1) := by
      have := (Nat.choose_symm (by omega : m + 1 ≤ 2 * m)).symm
      simpa [show 2 * m - (m + 1) = m - 1 by omega] using this
    have hrel : (2 * m).choose m * m = (2 * m).choose (m - 1) * (m + 1) := by
      have h := Nat.choose_succ_right_eq (2 * m) (m - 1)
      rw [show m - 1 + 1 = m by omega, show 2 * m - (m - 1) = m + 1 by omega] at h
      exact h
    have h2ge : (2 * m).choose m ≤ 2 * (2 * m).choose (m - 1) := by
      have hmul : (m + 1) * (2 * m).choose m ≤ (m + 1) * (2 * (2 * m).choose (m - 1)) := by
        calc (m + 1) * (2 * m).choose m ≤ (2 * m) * (2 * m).choose m :=
              Nat.mul_le_mul_right _ (by omega)
          _ = 2 * ((2 * m).choose m * m) := by ring
          _ = (m + 1) * (2 * (2 * m).choose (m - 1)) := by rw [hrel]; ring
      exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos m)
    omega
  · rw [show (2 * m + 1) / 2 = m by omega]
    have hsymm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
      have := (Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)).symm
      simpa [show 2 * m + 1 - (m + 1) = m by omega] using this
    have h1 : (2 * m + 1).choose m ≤ (2 * m + 2).choose m :=
      Nat.choose_le_choose m (Nat.le_succ _)
    have h2 : (2 * m + 1 + 2).choose (m + 1) =
        (2 * m + 2).choose m + (2 * m + 2).choose (m + 1) :=
      Nat.choose_succ_succ (2 * m + 2) m
    have h3 : (2 * m + 2).choose (m + 1) = (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) :=
      Nat.choose_succ_succ (2 * m + 1) m
    omega

/-- Lemma: for all $k \in \mathbb{Z}^+$,
$|\mathcal{T}(2^{\lfloor k/2 \rfloor}, [2^k])| > 2^{0.58 (k - 2)}$. -/
theorem lemma_2kcase {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℝ) ^ ((0.58 : ℝ) * ((k : ℝ) - 2)) <
      ((tilings (2 ^ (k / 2)) (interval (2 ^ k))).card : ℝ) := by
  rw [card_tilings_prime_pow_choose Nat.prime_two (Nat.div_le_self k 2)]
  have htwo_lt3 : (2 : ℝ) ^ ((0.58 : ℝ) * 2) < 3 := by
    have h1 : (2 : ℝ) ^ ((0.58 : ℝ) * 2) < (2 : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) < 3 := by
      have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) < (3 : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
    exact lt_trans h1 h2
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_lt_of_le hk with rfl | hk2
    · norm_num; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk2) with rfl | hk3
      · norm_num
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk3) with rfl | hk4
        · have hlt : (2 : ℝ) ^ ((0.58 : ℝ) * ((3 : ℝ) - 2)) < (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
          have hch : ((3 : ℕ).choose (3 / 2) : ℝ) = 3 := by norm_num
          rw [hch]; linarith [Real.rpow_one (2 : ℝ)]
        · set j := k - 2
          have hk_eq : k = j + 2 := by omega
          have hih := ih j (by omega) (by omega)
          have hch_le : (3 : ℝ) * (j.choose (j / 2) : ℝ) ≤ (k.choose (k / 2) : ℝ) := by
            rw [hk_eq]; exact_mod_cast three_mul_choose_half_le (by omega : 2 ≤ j)
          have hexp : (0.58 : ℝ) * ((k : ℝ) - 2) =
              (0.58 : ℝ) * ((j : ℝ) - 2) + (0.58 : ℝ) * 2 := by
            rw [hk_eq]; push_cast; ring
          rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          have hstep := mul_lt_mul'' hih htwo_lt3
            (Real.rpow_pos_of_pos (by norm_num) _).le (Real.rpow_pos_of_pos (by norm_num) _).le
          linarith

/-! ### 3. Odd Prime Products and Lemma  -/

/-- The product $\prod_{i=2}^m p_i$ of the odd primes up to the $m$-th prime
($p_1 = 2, p_2 = 3, \dots$; empty product $1$ for $m \le 1$). -/
noncomputable def oddPrimeProd (m : ℕ) : ℕ :=
  ∏ i ∈ Finset.Icc 2 m, Nat.nth Nat.Prime (i - 1)

lemma oddPrimeProd_def (m : ℕ) :
    oddPrimeProd m = ∏ i ∈ Finset.Icc 2 m, Nat.nth Nat.Prime (i - 1) := by
  unfold oddPrimeProd; rfl

/-- The product $\prod_{i=2}^m p_i^2$ of squares of the odd primes up to the $m$-th prime
($p_1 = 2, p_2 = 3, \dots$; empty product $1$ for $m \le 1$). -/
noncomputable def oddPrimeSqProd (m : ℕ) : ℕ :=
  ∏ i ∈ Finset.Icc 2 m, (Nat.nth Nat.Prime (i - 1)) ^ 2

lemma oddPrimeSqProd_def (m : ℕ) :
    oddPrimeSqProd m = ∏ i ∈ Finset.Icc 2 m, (Nat.nth Nat.Prime (i - 1)) ^ 2 := by
  unfold oddPrimeSqProd; rfl

lemma oddPrimeProd_one : oddPrimeProd 1 = 1 := by rw [oddPrimeProd_def]; simp

lemma oddPrimeSqProd_one : oddPrimeSqProd 1 = 1 := by rw [oddPrimeSqProd_def]; simp

lemma oddPrimeProd_pos (m : ℕ) : 0 < oddPrimeProd m := by
  rw [oddPrimeProd_def]
  exact Finset.prod_pos fun i _ ↦ (Nat.prime_nth_prime (i - 1)).pos

lemma oddPrimeSqProd_pos (m : ℕ) : 0 < oddPrimeSqProd m := by
  rw [oddPrimeSqProd_def]
  exact Finset.prod_pos fun i _ ↦ pow_pos (Nat.prime_nth_prime (i - 1)).pos 2

lemma oddPrimeProd_step {m : ℕ} (hm : 2 ≤ m) :
    oddPrimeProd m = Nat.nth Nat.Prime (m - 1) * oddPrimeProd (m - 1) := by
  rw [oddPrimeProd_def, oddPrimeProd_def]
  have hIcc : Finset.Icc 2 m = insert m (Finset.Icc 2 (m - 1)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.prod_insert (by simp; omega)]

lemma oddPrimeSqProd_step {m : ℕ} (hm : 2 ≤ m) :
    oddPrimeSqProd m = (Nat.nth Nat.Prime (m - 1)) ^ 2 * oddPrimeSqProd (m - 1) := by
  rw [oddPrimeSqProd_def, oddPrimeSqProd_def]
  have hIcc : Finset.Icc 2 m = insert m (Finset.Icc 2 (m - 1)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.prod_insert (by simp; omega)]

lemma oddPrimeProd_two : oddPrimeProd 2 = 3 := by
  rw [oddPrimeProd_step (le_refl 2), oddPrimeProd_one, mul_one, Nat.nth_prime_one_eq_three]

lemma oddPrimeSqProd_two : oddPrimeSqProd 2 = 3 ^ 2 := by
  rw [oddPrimeSqProd_step (le_refl 2), oddPrimeSqProd_one, mul_one, Nat.nth_prime_one_eq_three]

private def blockShifts (p L : ℕ) : Finset ℤ :=
  (Finset.range p).image fun j : ℕ ↦ (j : ℤ) * (L : ℤ)

private lemma mem_blockShifts {p L : ℕ} {x : ℤ} :
    x ∈ blockShifts p L ↔ ∃ j : ℕ, j < p ∧ (j : ℤ) * (L : ℤ) = x := by
  simp only [blockShifts, Finset.mem_image, Finset.mem_range]

private lemma interval_add_blockShifts {p L : ℕ} (hL : 0 < L) :
    interval L + blockShifts p L = interval (p * L) := by
  have hLz : (0 : ℤ) < (L : ℤ) := Nat.cast_pos.mpr hL
  ext z
  rw [Finset.mem_add, mem_interval]
  constructor
  · rintro ⟨a, ha, s, hs, rfl⟩
    obtain ⟨ha1, haL⟩ := mem_interval.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_blockShifts.mp hs
    rw [Nat.cast_mul]
    have hjz : (j : ℤ) + 1 ≤ (p : ℤ) := by exact_mod_cast hj
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hz1, hzpL⟩
    rw [Nat.cast_mul] at hzpL
    set q : ℤ := (z - 1) / (L : ℤ)
    set r : ℤ := (z - 1) % (L : ℤ)
    have hdiv : q * (L : ℤ) + r = z - 1 := by
      have := Int.mul_ediv_add_emod (z - 1) (L : ℤ); linarith [mul_comm (L : ℤ) q]
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hLz)
    have hrL : r < (L : ℤ) := Int.emod_lt_of_pos _ hLz
    have hq0 : 0 ≤ q := Int.ediv_nonneg (by omega) (le_of_lt hLz)
    have hqp : q < (p : ℤ) := by nlinarith
    refine ⟨r + 1, mem_interval.mpr ⟨by omega, by omega⟩,
      ((q.toNat : ℕ) : ℤ) * (L : ℤ), mem_blockShifts.mpr ⟨q.toNat, by omega, rfl⟩, ?_⟩
    rw [Int.toNat_of_nonneg hq0]; linarith

private lemma card_add_blockShifts {p L : ℕ} (hL : 0 < L) {S : Finset ℤ} {c : ℤ}
    (hS : ∀ x ∈ S, c ≤ x ∧ x < c + (L : ℤ)) :
    (S + blockShifts p L).card = S.card * p := by
  have hLz : (0 : ℤ) < (L : ℤ) := Nat.cast_pos.mpr hL
  have himg : (S ×ˢ Finset.range p).image (fun u : ℤ × ℕ ↦ u.1 + (u.2 : ℤ) * (L : ℤ)) =
      S + blockShifts p L := by
    ext z
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists,
      Finset.mem_add, mem_blockShifts]
    exact ⟨fun ⟨x, j, ⟨hx, hj⟩, h⟩ ↦ ⟨x, hx, (j : ℤ) * (L : ℤ), ⟨j, hj, rfl⟩, h⟩,
      fun ⟨x, hx, _, ⟨j, hj, rfl⟩, h⟩ ↦ ⟨x, j, ⟨hx, hj⟩, h⟩⟩
  rw [← himg, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
  rintro ⟨x₁, j₁⟩ h₁ ⟨x₂, j₂⟩ h₂ heq
  rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
  obtain ⟨hx₁lo, hx₁hi⟩ := hS x₁ h₁.1
  obtain ⟨hx₂lo, hx₂hi⟩ := hS x₂ h₂.1
  have hj_eq : j₁ = j₂ := by
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have : (1 : ℤ) ≤ (j₂ : ℤ) - (j₁ : ℤ) := by omega
      nlinarith
    · rfl
    · have : (1 : ℤ) ≤ (j₁ : ℤ) - (j₂ : ℤ) := by omega
      nlinarith
  subst hj_eq
  exact Prod.ext (by linarith) rfl

private lemma filter_add_blockShifts {p L : ℕ} (hp : 0 < p) (hL : 0 < L) {S : Finset ℤ} {c : ℤ}
    (hS : ∀ x ∈ S, c ≤ x ∧ x < c + (L : ℤ)) :
    (S + blockShifts p L).filter (· < c + (L : ℤ)) = S := by
  have hLz : (0 : ℤ) < (L : ℤ) := Nat.cast_pos.mpr hL
  ext z
  rw [Finset.mem_filter, Finset.mem_add]
  constructor
  · rintro ⟨⟨x, hx, s, hs, rfl⟩, hlt⟩
    obtain ⟨j, _, rfl⟩ := mem_blockShifts.mp hs
    obtain ⟨hxlo, _⟩ := hS x hx
    have hj0 : j = 0 := by
      by_contra hne
      have : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hne
      nlinarith
    subst hj0; simpa using hx
  · intro hz
    exact ⟨⟨z, hz, 0, mem_blockShifts.mpr ⟨0, hp, by simp⟩, by simp⟩, (hS z hz).2⟩

private lemma partial_lowerBound_of_odd {α p M N : ℕ} (hα : 0 < α) (hp_odd : Odd p)
    (hp3 : 3 ≤ p) (hM : 0 < M) (hN : 0 < N) (heq : 2 * M = p * (p * N)) :
    (if p ∣ α then (tilings (α / p) (interval N)).card else 0) +
    (tilings α (interval M)).card +
    (if 2 ∣ α then (tilings (α / 2) (interval M)).card else 0) ≤
    (tilings α (interval (2 * M))).card := by
  have hp_pos : 0 < p := by omega
  have hp2 : 2 ≤ p := by omega
  set n := 2 * M
  set L := p * N
  have hL_pos : 0 < L := Nat.mul_pos hp_pos hN
  have hL3 : 3 ≤ L := by
    calc 3 ≤ p := hp3
      _ = p * 1 := (mul_one p).symm
      _ ≤ p * N := Nat.mul_le_mul_left p hN
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hα) with h1α | hα_gt1
  · have hα1 : α = 1 := h1α.symm; subst hα1
    have hnp : ¬ p ∣ 1 := fun h ↦ by have := Nat.le_of_dvd (by norm_num) h; omega
    have hn2 : ¬ 2 ∣ 1 := by decide
    simp only [hnp, hn2, ↓reduceIte, zero_add, add_zero]
    have himg : (tilings 1 (interval M)).image (scaleB 2) ⊆ tilings 1 (interval (2 * M)) := by
      intro q hq; obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hq
      exact scaleB_mem_tilings (by norm_num) (by norm_num) hM hq₀
    calc (tilings 1 (interval M)).card = ((tilings 1 (interval M)).image (scaleB 2)).card :=
          (Finset.card_image_of_injective _ (scaleB_injective (by norm_num))).symm
      _ ≤ (tilings 1 (interval (2 * M))).card := Finset.card_le_card himg
  · let fp : Finset ℤ × Finset ℤ → Finset ℤ × Finset ℤ := fun q₀ ↦
      if Even (firstSegSize q₀.1 N) then
        ((scaleB p q₀).1 + blockShifts p L, (scaleB p q₀).2)
      else
        ((scaleA p q₀).1, (scaleA p q₀).2 + blockShifts p L)
    set S₁ := (tilings α (interval M)).image (scaleB 2)
    set S₂ := if 2 ∣ α then (tilings (α / 2) (interval M)).image (scaleA 2) else ∅
    set S₃ := if p ∣ α then (tilings (α / p) (interval N)).image fp else ∅
    have hS₁_sub : S₁ ⊆ tilings α (interval n) := by
      intro q hq; obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hq
      exact scaleB_mem_tilings (by norm_num) hα hM hq₀
    have hS₁_sig : ∀ q ∈ S₁, firstSegSize q.1 n = 1 ∧ Odd (firstRiftSize q.1 n) := by
      intro q hq; obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hq
      refine ⟨firstSegSize_scaleB_of_two_le (by norm_num) hα hM hq₀, ?_⟩
      have hks₀_pos := (mem_tilings_interval_props hq₀).2.2.2.2.2.2
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hks₀_pos) with h1 | hgt1
      · rw [firstRiftSize_scaleB_of_seg_eq_one (by norm_num) hα_gt1 hM hq₀ h1.symm]
        exact ⟨firstRiftSize q₀.1 M, by omega⟩
      · rw [firstRiftSize_scaleB_of_one_lt_seg (by norm_num) hα hM hq₀ hgt1]
        exact ⟨0, by norm_num⟩
    have hS₂_sub : S₂ ⊆ tilings α (interval n) := by
      dsimp only [S₂]; split_ifs with h2
      · intro q hq; obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hq
        have hsc := scaleA_mem_tilings (by norm_num : 0 < 2)
          (Nat.div_pos (Nat.le_of_dvd hα h2) (by norm_num)) hq₀
        rwa [Nat.mul_div_cancel' h2] at hsc
      · exact Finset.empty_subset _
    have hS₂_sig : ∀ q ∈ S₂, Even (firstSegSize q.1 n) := by
      intro q hq; dsimp only [S₂] at hq; split_ifs at hq with h2
      · obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hq
        rw [firstSegSize_scaleA (by norm_num : 0 < 2)
          (Nat.div_pos (Nat.le_of_dvd hα h2) (by norm_num)) hq₀]
        exact even_two_mul _
      · exact absurd hq (Finset.notMem_empty q)
    have hfp_even : ∀ (hpα : p ∣ α) (q₀ : Finset ℤ × Finset ℤ),
        q₀ ∈ tilings (α / p) (interval N) → Even (firstSegSize q₀.1 N) →
        fp q₀ ∈ tilings α (interval n) ∧
        firstSegSize (fp q₀).1 n = 1 ∧ Even (firstRiftSize (fp q₀).1 n) := by
      intro hpα q₀ hq₀ hev
      have hα₀ : 0 < α / p := Nat.div_pos (Nat.le_of_dvd hα hpα) hp_pos
      have hfp_eq : fp q₀ = ((scaleB p q₀).1 + blockShifts p L, (scaleB p q₀).2) := by
        dsimp only [fp]; rw [ite_eq_left_of_eq_true _ _ (eq_true hev)]
      rw [hfp_eq]
      set q' := scaleB p q₀
      have hq' : q' ∈ tilings (α / p) (interval L) := scaleB_mem_tilings hp_pos hα₀ hN hq₀
      obtain ⟨_, hT', hcan', hcard', hsub', h1', _⟩ := mem_tilings_interval_props hq'
      have hA'_bounds : ∀ x ∈ q'.1, (1 : ℤ) ≤ x ∧ x < 1 + (L : ℤ) := fun x hx ↦ by
        have := mem_interval.mp (hsub' hx); omega
      have hmem_t : (q'.1 + blockShifts p L, q'.2) ∈ tilings α (interval n) := by
        rw [heq, mem_tilings hα]
        refine ⟨isValidTiling_iff.mpr ⟨?_, ?_⟩, hcan', ?_⟩
        · rw [add_right_comm, hT'.add_eq, interval_add_blockShifts hL_pos]
        · rw [card_add_blockShifts hL_pos hA'_bounds, card_interval,
            show q'.1.card * p * q'.2.card = p * (q'.1.card * q'.2.card) by ring,
            ← hT'.card_eq, card_interval]
        · rw [card_add_blockShifts hL_pos hA'_bounds, hcard', mul_comm, Nat.mul_div_cancel' hpα]
      have hfilt := filter_add_blockShifts hp_pos hL_pos hA'_bounds
      have hagree : ∀ z : ℤ, z ≤ (L : ℤ) → (z ∈ q'.1 + blockShifts p L ↔ z ∈ q'.1) := fun z hz ↦ by
        have := Finset.ext_iff.mp hfilt z; rw [Finset.mem_filter] at this
        exact ⟨fun h ↦ this.mp ⟨h, by omega⟩, fun h ↦ (this.mpr h).1⟩
      have hks₀_gt1 : 1 < firstSegSize q₀.1 N := by
        have := (mem_tilings_interval_props hq₀).2.2.2.2.2.2; obtain ⟨r, hr⟩ := hev; omega
      have hks'1 : firstSegSize q'.1 L = 1 := firstSegSize_scaleB_of_two_le hp2 hα₀ hN hq₀
      have hkr' : firstRiftSize q'.1 L = p - 1 :=
        firstRiftSize_scaleB_of_one_lt_seg hp2 hα₀ hN hq₀ hks₀_gt1
      have hsub'' := subset_of_mem_tilings hmem_t
      have h1'' := one_mem_fst_of_mem_tilings_interval hmem_t
      have hks''1 : firstSegSize (q'.1 + blockShifts p L) n = 1 := by
        have hpos'' := firstSegSize_pos (n := n) h1''
        have hnot2' : (2 : ℤ) ∉ q'.1 := by
          have h := firstSegSize_add_one_notMem hsub' h1' (by omega : firstSegSize q'.1 L < L)
          rw [hks'1] at h
          exact_mod_cast h
        have hnot2'' : (2 : ℤ) ∉ q'.1 + blockShifts p L := by
          rw [hagree 2 (by omega)]; exact hnot2'
        by_contra hne
        have h2m : (2 : ℤ) ∈ firstSegment (q'.1 + blockShifts p L) n := by
          rw [firstSegment_eq_interval hsub'' h1'', mem_interval]
          exact ⟨by norm_num, by exact_mod_cast (by omega : 2 ≤ firstSegSize _ n)⟩
        exact hnot2'' (firstSegment_subset _ _ h2m)
      have hkr'' : firstRiftSize (q'.1 + blockShifts p L) n = p - 1 := by
        have hp1_mem' : ((p : ℤ) + 1) ∈ q'.1 := by
          have hkr'_pos : 0 < firstRiftSize q'.1 L := by omega
          have h := firstSegSize_add_firstRiftSize_add_one_mem hsub' h1' hkr'_pos
          rw [hks'1, hkr'] at h
          have heq_p : ((1 : ℕ) : ℤ) + ((p - 1 : ℕ) : ℤ) + 1 = (p : ℤ) + 1 := by omega
          rwa [heq_p] at h
        have hp1_leL : (p : ℤ) + 1 ≤ (L : ℤ) := (mem_interval.mp (hsub' hp1_mem')).2
        have hkr''_pos : 0 < firstRiftSize (q'.1 + blockShifts p L) n := by
          by_contra h0
          have hc := (firstRiftSize_eq_zero_iff hsub'' h1'').mp (by omega)
          have hcard'' : (q'.1 + blockShifts p L).card = α := ((mem_tilings hα).mp hmem_t).2.2
          omega
        have hle : firstRiftSize (q'.1 + blockShifts p L) n ≤ p - 1 := by
          by_contra hgt; push Not at hgt
          have hmem_r : ((p : ℤ) + 1) ∈ firstRift (q'.1 + blockShifts p L) n := by
            rw [firstRift_eq_Icc hsub'' h1'', Finset.mem_Icc, hks''1]; omega
          exact (Finset.mem_sdiff.mp (firstRift_subset _ _ hmem_r)).2
            ((hagree _ hp1_leL).mpr hp1_mem')
        have hge : p - 1 ≤ firstRiftSize (q'.1 + blockShifts p L) n := by
          have hnext := firstSegSize_add_firstRiftSize_add_one_mem hsub'' h1'' hkr''_pos
          rw [hks''1] at hnext
          by_contra hlt; push Not at hlt
          set z := (1 : ℤ) + (firstRiftSize (q'.1 + blockShifts p L) n : ℤ) + 1
          have hz_r' : z ∈ firstRift q'.1 L := by
            rw [firstRift_eq_Icc hsub' h1', Finset.mem_Icc, hks'1, hkr']; omega
          exact (Finset.mem_sdiff.mp (firstRift_subset _ _ hz_r')).2
            ((hagree z (by omega)).mp hnext)
        omega
      obtain ⟨t, ht⟩ := hp_odd
      exact ⟨hmem_t, hks''1, hkr'' ▸ ⟨t, by omega⟩⟩
    have hfp_odd : ∀ (hpα : p ∣ α) (q₀ : Finset ℤ × Finset ℤ),
        q₀ ∈ tilings (α / p) (interval N) → ¬ Even (firstSegSize q₀.1 N) →
        fp q₀ ∈ tilings α (interval n) ∧
        Odd (firstSegSize (fp q₀).1 n) ∧ 1 < firstSegSize (fp q₀).1 n := by
      intro hpα q₀ hq₀ hodd
      have hα₀ : 0 < α / p := Nat.div_pos (Nat.le_of_dvd hα hpα) hp_pos
      have hfp_eq : fp q₀ = ((scaleA p q₀).1, (scaleA p q₀).2 + blockShifts p L) := by
        dsimp only [fp]; rw [ite_eq_right_of_eq_false _ _ (eq_false hodd)]
      rw [hfp_eq]
      set q' := scaleA p q₀
      have hq' : q' ∈ tilings α (interval L) := by
        have h := scaleA_mem_tilings hp_pos hα₀ hq₀; rwa [Nat.mul_div_cancel' hpα] at h
      obtain ⟨_, hT', hcan', hcard', hsub', h1', _⟩ := mem_tilings_interval_props hq'
      have hB'_bounds : ∀ y ∈ q'.2, (0 : ℤ) ≤ y ∧ y < 0 + (L : ℤ) := fun y hy ↦ by
        have := mem_Icc_of_mem_snd_tilings_interval hq' hy; omega
      have hmem_t : (q'.1, q'.2 + blockShifts p L) ∈ tilings α (interval n) := by
        rw [heq, mem_tilings hα]
        refine ⟨isValidTiling_iff.mpr ⟨?_, ?_⟩, ?_, hcard'⟩
        · rw [← add_assoc, hT'.add_eq, interval_add_blockShifts hL_pos]
        · rw [card_add_blockShifts hL_pos hB'_bounds, card_interval,
            show q'.1.card * (q'.2.card * p) = p * (q'.1.card * q'.2.card) by ring,
            ← hT'.card_eq, card_interval]
        · rw [isCanonical_iff]
          refine ⟨Finset.mem_add.mpr ⟨0, hcan'.zero_mem, 0,
            mem_blockShifts.mpr ⟨0, hp_pos, by simp⟩, by simp⟩, fun y hy ↦ ?_⟩
          obtain ⟨b, hb, s, hs, rfl⟩ := Finset.mem_add.mp hy
          obtain ⟨j, _, rfl⟩ := mem_blockShifts.mp hs
          have := hcan'.nonneg hb; positivity
      have hks' := firstSegSize_scaleA hp_pos hα₀ hq₀
      have hks_eq : firstSegSize q'.1 n = firstSegSize q'.1 L := by
        have hsub'' := subset_of_mem_tilings hmem_t
        set ks' := firstSegSize q'.1 L
        have hks'_le_L : ks' ≤ L := by
          have := Finset.card_le_card ((firstSegment_subset q'.1 L).trans hsub')
          rwa [← firstSegSize_def, card_interval] at this
        have hge : ks' ≤ firstSegSize q'.1 n := by
          have hsub_fs : interval ks' ⊆ firstSegment q'.1 n := fun x hx ↦ by
            rw [mem_firstSegment]
            have hx_fs' : x ∈ firstSegment q'.1 L := (firstSegment_eq_interval hsub' h1').symm ▸ hx
            refine ⟨firstSegment_subset q'.1 L hx_fs', fun y hy ↦ ?_⟩
            obtain ⟨hyI, hyA⟩ := Finset.mem_sdiff.mp hy
            by_cases hyL : y ≤ (L : ℤ)
            · exact (mem_firstSegment.mp hx_fs').2 y
                (Finset.mem_sdiff.mpr ⟨mem_interval.mpr ⟨(mem_interval.mp hyI).1, hyL⟩, hyA⟩)
            · have := (mem_interval.mp hx).2; omega
          have := Finset.card_le_card hsub_fs; rwa [card_interval, ← firstSegSize_def] at this
        have hnot_next : ((ks' : ℤ) + 1) ∉ q'.1 := by
          rcases lt_or_eq_of_le hks'_le_L with hlt | heqL
          · exact firstSegSize_add_one_notMem hsub' h1' hlt
          · intro hm; have := (mem_interval.mp (hsub' hm)).2; omega
        have hle : firstSegSize q'.1 n ≤ ks' := by
          by_contra hgt; push Not at hgt
          have hm : ((ks' : ℤ) + 1) ∈ firstSegment q'.1 n := by
            rw [firstSegment_eq_interval hsub'' h1', mem_interval]; omega
          exact hnot_next (firstSegment_subset _ _ hm)
        omega
      have hks₀_pos := (mem_tilings_interval_props hq₀).2.2.2.2.2.2
      exact ⟨hmem_t, by rw [hks_eq, hks']; exact hp_odd.mul (Nat.not_even_iff_odd.mp hodd),
        by rw [hks_eq, hks']; nlinarith⟩
    have hS₃_sub : S₃ ⊆ tilings α (interval n) := by
      dsimp only [S₃]; split_ifs with hpα
      · intro q hq; obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hq
        by_cases hev : Even (firstSegSize q₀.1 N)
        · exact (hfp_even hpα q₀ hq₀ hev).1
        · exact (hfp_odd hpα q₀ hq₀ hev).1
      · exact Finset.empty_subset _
    have hS₃_sig : ∀ q ∈ S₃,
        (firstSegSize q.1 n = 1 ∧ Even (firstRiftSize q.1 n)) ∨
        (Odd (firstSegSize q.1 n) ∧ 1 < firstSegSize q.1 n) := by
      intro q hq; dsimp only [S₃] at hq; split_ifs at hq with hpα
      · obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hq
        by_cases hev : Even (firstSegSize q₀.1 N)
        · exact Or.inl (hfp_even hpα q₀ hq₀ hev).2
        · exact Or.inr (hfp_odd hpα q₀ hq₀ hev).2
      · exact absurd hq (Finset.notMem_empty q)
    have hfp_inj : ∀ (hpα : p ∣ α),
        Set.InjOn fp (tilings (α / p) (interval N) : Set (Finset ℤ × Finset ℤ)) := by
      intro hpα q₁ hq₁ q₂ hq₂ hfeq
      have hα₀ : 0 < α / p := Nat.div_pos (Nat.le_of_dvd hα hpα) hp_pos
      have hq₁m : q₁ ∈ tilings (α / p) (interval N) := Finset.mem_coe.mp hq₁
      have hq₂m : q₂ ∈ tilings (α / p) (interval N) := Finset.mem_coe.mp hq₂
      by_cases hev₁ : Even (firstSegSize q₁.1 N) <;> by_cases hev₂ : Even (firstSegSize q₂.1 N)
      · have h1 : fp q₁ = ((scaleB p q₁).1 + blockShifts p L, (scaleB p q₁).2) := by
          dsimp only [fp]; rw [ite_eq_left_of_eq_true _ _ (eq_true hev₁)]
        have h2 : fp q₂ = ((scaleB p q₂).1 + blockShifts p L, (scaleB p q₂).2) := by
          dsimp only [fp]; rw [ite_eq_left_of_eq_true _ _ (eq_true hev₂)]
        rw [h1, h2] at hfeq
        obtain ⟨hfeq1, hfeq2⟩ := Prod.mk.inj hfeq
        have hsub₁ := subset_of_mem_tilings (scaleB_mem_tilings hp_pos hα₀ hN hq₁m)
        have hsub₂ := subset_of_mem_tilings (scaleB_mem_tilings hp_pos hα₀ hN hq₂m)
        have hfst : (scaleB p q₁).1 = (scaleB p q₂).1 := by
          have hf1 := filter_add_blockShifts hp_pos hL_pos (c := 1)
            (fun x hx ↦ by have := mem_interval.mp (hsub₁ hx); omega)
          have hf2 := filter_add_blockShifts hp_pos hL_pos (c := 1)
            (fun x hx ↦ by have := mem_interval.mp (hsub₂ hx); omega)
          rw [← hf1, hfeq1, hf2]
        exact scaleB_injective hp_pos (Prod.ext hfst hfeq2)
      · have h1 := (hfp_even hpα q₁ hq₁m hev₁).2.1
        have h2 := (hfp_odd hpα q₂ hq₂m hev₂).2.2
        rw [hfeq] at h1; omega
      · have h1 := (hfp_odd hpα q₁ hq₁m hev₁).2.2
        have h2 := (hfp_even hpα q₂ hq₂m hev₂).2.1
        rw [hfeq] at h1; omega
      · have h1 : fp q₁ = ((scaleA p q₁).1, (scaleA p q₁).2 + blockShifts p L) := by
          dsimp only [fp]; rw [ite_eq_right_of_eq_false _ _ (eq_false hev₁)]
        have h2 : fp q₂ = ((scaleA p q₂).1, (scaleA p q₂).2 + blockShifts p L) := by
          dsimp only [fp]; rw [ite_eq_right_of_eq_false _ _ (eq_false hev₂)]
        rw [h1, h2] at hfeq
        obtain ⟨hfeq1, hfeq2⟩ := Prod.mk.inj hfeq
        have hq₁' : scaleA p q₁ ∈ tilings α (interval L) := by
          have hs := scaleA_mem_tilings hp_pos hα₀ hq₁m; rwa [Nat.mul_div_cancel' hpα] at hs
        have hq₂' : scaleA p q₂ ∈ tilings α (interval L) := by
          have hs := scaleA_mem_tilings hp_pos hα₀ hq₂m; rwa [Nat.mul_div_cancel' hpα] at hs
        have hsnd : (scaleA p q₁).2 = (scaleA p q₂).2 := by
          have hf1 := filter_add_blockShifts hp_pos hL_pos (c := 0)
            (fun y hy ↦ by have := mem_Icc_of_mem_snd_tilings_interval hq₁' hy; omega)
          have hf2 := filter_add_blockShifts hp_pos hL_pos (c := 0)
            (fun y hy ↦ by have := mem_Icc_of_mem_snd_tilings_interval hq₂' hy; omega)
          rw [← hf1, hfeq2, hf2]
        exact scaleA_injective hp_pos (Prod.ext hfeq1 hsnd)
    have hdisj₁₂ : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
      have hev := hS₂_sig q h2; rw [(hS₁_sig q h1).1] at hev; exact (by decide : ¬ Even 1) hev
    have hdisj₃₁ : Disjoint S₃ S₁ := Finset.disjoint_left.mpr fun q h3 h1 ↦ by
      obtain ⟨hks1, hkr_odd⟩ := hS₁_sig q h1
      rcases hS₃_sig q h3 with ⟨_, hkr_ev⟩ | ⟨_, hks_gt1⟩
      · exact (Nat.not_even_iff_odd.mpr hkr_odd) hkr_ev
      · omega
    have hdisj₃₂ : Disjoint S₃ S₂ := Finset.disjoint_left.mpr fun q h3 h2 ↦ by
      have hev := hS₂_sig q h2
      rcases hS₃_sig q h3 with ⟨hks1, _⟩ | ⟨hodd, _⟩
      · rw [hks1] at hev; exact (by decide : ¬ Even 1) hev
      · exact (Nat.not_even_iff_odd.mpr hodd) hev
    have hc₁ : S₁.card = (tilings α (interval M)).card :=
      Finset.card_image_of_injective _ (scaleB_injective (by norm_num))
    have hc₂ : S₂.card = if 2 ∣ α then (tilings (α / 2) (interval M)).card else 0 := by
      dsimp only [S₂]; split_ifs
      · exact Finset.card_image_of_injective _ (scaleA_injective (by norm_num))
      · exact Finset.card_empty
    have hc₃ : S₃.card = if p ∣ α then (tilings (α / p) (interval N)).card else 0 := by
      dsimp only [S₃]; split_ifs with hpα
      · exact Finset.card_image_of_injOn (hfp_inj hpα)
      · exact Finset.card_empty
    have hcard_union : (S₃ ∪ S₁ ∪ S₂).card = S₃.card + S₁.card + S₂.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj₃₂, hdisj₁₂⟩),
        Finset.card_union_of_disjoint hdisj₃₁]
    rw [← hc₃, ← hc₁, ← hc₂, ← hcard_union]
    exact Finset.card_le_card (Finset.union_subset (Finset.union_subset hS₃_sub hS₁_sub) hS₂_sub)

/-- Lemma: for $k \ge 1$, $m \ge 2$, and $\alpha \ge 1$,
with $p_i$ the $i$-th prime ($p_1 = 2, p_2 = 3, \dots$),
$$|\mathcal{T}(\alpha, [2^k \prod_{i=2}^m p_i^2])| \ge
  |\mathcal{T}(\alpha / p_m, [2^k \prod_{i=2}^{m-1} p_i^2])| \cdot \mathbf{1}_{p_m \mid \alpha} +
  |\mathcal{T}(\alpha, [2^{k-1} \prod_{i=2}^m p_i^2])| +
  |\mathcal{T}(\alpha / 2, [2^{k-1} \prod_{i=2}^m p_i^2])| \cdot \mathbf{1}_{2 \mid \alpha}.$$ -/
theorem lemma_tightBound2PartialLowerBound {α k m : ℕ} (hα : 0 < α) (hk : 1 ≤ k) (hm : 2 ≤ m) :
    (if Nat.nth Nat.Prime (m - 1) ∣ α then
      (tilings (α / Nat.nth Nat.Prime (m - 1)) (interval (2 ^ k * oddPrimeSqProd (m - 1)))).card
     else 0) +
    (tilings α (interval (2 ^ (k - 1) * oddPrimeSqProd m))).card +
    (if 2 ∣ α then
      (tilings (α / 2) (interval (2 ^ (k - 1) * oddPrimeSqProd m))).card
     else 0) ≤
    (tilings α (interval (2 ^ k * oddPrimeSqProd m))).card := by
  set p := Nat.nth Nat.Prime (m - 1)
  have hp : p.Prime := Nat.prime_nth_prime (m - 1)
  have hp3 : 3 ≤ p := by
    rw [← Nat.nth_prime_one_eq_three]
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have h2k : 2 * 2 ^ (k - 1) = 2 ^ k := by
    cases k with | zero => omega | succ k' => simp [pow_succ, mul_comm]
  have hM_pos : 0 < 2 ^ (k - 1) * oddPrimeSqProd m :=
    Nat.mul_pos (pow_pos (by norm_num) _) (oddPrimeSqProd_pos m)
  have hN_pos : 0 < 2 ^ k * oddPrimeSqProd (m - 1) :=
    Nat.mul_pos (pow_pos (by norm_num) _) (oddPrimeSqProd_pos (m - 1))
  have heq : 2 * (2 ^ (k - 1) * oddPrimeSqProd m) =
      p * (p * (2 ^ k * oddPrimeSqProd (m - 1))) := by
    calc 2 * (2 ^ (k - 1) * oddPrimeSqProd m)
        = (2 * 2 ^ (k - 1)) * oddPrimeSqProd m := by ring
      _ = 2 ^ k * (p ^ 2 * oddPrimeSqProd (m - 1)) := by rw [h2k, oddPrimeSqProd_step hm]
      _ = p * (p * (2 ^ k * oddPrimeSqProd (m - 1))) := by ring
  have hbound := partial_lowerBound_of_odd hα hp_odd hp3 hM_pos hN_pos heq
  rwa [show 2 * (2 ^ (k - 1) * oddPrimeSqProd m) = 2 ^ k * oddPrimeSqProd m by
    rw [← mul_assoc, h2k]] at hbound

/-- Lemma: for $k \ge 1$ and $\alpha \ge 1$ with $3 \mid \alpha$,
$$|\mathcal{T}(\alpha, [2^k \cdot 3^2])| \ge |\mathcal{T}(\alpha, [2^{k-1} \cdot 3^2])| +
  \mathbf{1}_{2 \mid \alpha}\,|\mathcal{T}(\alpha / 2, [2^{k-1} \cdot 3^2])| +
  |\mathcal{T}(\alpha / 3, [2^k])|.$$ -/
theorem lemma_IE2k9 {α k : ℕ} (hα : 0 < α) (hk : 1 ≤ k) (h3 : 3 ∣ α) :
    (tilings α (interval (2 ^ (k - 1) * 3 ^ 2))).card +
    (if 2 ∣ α then (tilings (α / 2) (interval (2 ^ (k - 1) * 3 ^ 2))).card else 0) +
    (tilings (α / 3) (interval (2 ^ k))).card ≤
    (tilings α (interval (2 ^ k * 3 ^ 2))).card := by
  have h := lemma_tightBound2PartialLowerBound (m := 2) hα hk (le_refl 2)
  simp only [Nat.reduceSub, Nat.nth_prime_one_eq_three, oddPrimeSqProd_one, oddPrimeSqProd_two,
    mul_one, h3, ↓reduceIte] at h
  omega

/-! ### 4. Pascal Unfolding, Lemma , and Lemma  -/

/-- Pascal-triangle unfolding of `lemma_tightBound2PartialLowerBound`: for every $m \ge 2$ and
$k, a \in \mathbb{N}$,
$$|\mathcal{T}(2^a \prod_{i=2}^m p_i, [2^k \prod_{i=2}^m p_i^2])| \ge
  \sum_{j=0}^{k-1} \sum_{i=0}^{j} \mathbf{1}_{i \le a} \binom{j}{i}
    |\mathcal{T}(2^{a-i} \prod_{r=2}^{m-1} p_r, [2^{k-j} \prod_{r=2}^{m-1} p_r^2])|.$$ -/
theorem pascal_double_sum_lowerBound {m k a : ℕ} (hm : 2 ≤ m) :
    ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range (j + 1),
      (if i ≤ a then j.choose i *
        (tilings (2 ^ (a - i) * oddPrimeProd (m - 1))
          (interval (2 ^ (k - j) * oddPrimeSqProd (m - 1)))).card
      else 0) ≤
    (tilings (2 ^ a * oddPrimeProd m) (interval (2 ^ k * oddPrimeSqProd m))).card := by
  let F : ℕ → ℕ → ℕ := fun K b ↦
    (tilings (2 ^ b * oddPrimeProd m) (interval (2 ^ K * oddPrimeSqProd m))).card
  let G : ℕ → ℕ → ℕ := fun K b ↦
    (tilings (2 ^ b * oddPrimeProd (m - 1)) (interval (2 ^ K * oddPrimeSqProd (m - 1)))).card
  let row : ℕ → ℕ → ℕ → ℕ := fun K b j ↦
    ∑ i ∈ Finset.range (j + 1), if i ≤ b then j.choose i * G (K - j) (b - i) else 0
  have hstep : ∀ K b : ℕ,
      G (K + 1) b + F K b + (if 1 ≤ b then F K (b - 1) else 0) ≤ F (K + 1) b := by
    intro K b
    have hp_pos : 0 < Nat.nth Nat.Prime (m - 1) := (Nat.prime_nth_prime (m - 1)).pos
    have hα_pos : 0 < 2 ^ b * oddPrimeProd m :=
      Nat.mul_pos (pow_pos (by norm_num) b) (oddPrimeProd_pos m)
    have htb := lemma_tightBound2PartialLowerBound (α := 2 ^ b * oddPrimeProd m) (k := K + 1)
      hα_pos (Nat.succ_le_succ (Nat.zero_le K)) hm
    have hp_dvd : Nat.nth Nat.Prime (m - 1) ∣ 2 ^ b * oddPrimeProd m := by
      rw [oddPrimeProd_step hm]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have hdiv_p : 2 ^ b * oddPrimeProd m / Nat.nth Nat.Prime (m - 1) =
        2 ^ b * oddPrimeProd (m - 1) := by
      rw [oddPrimeProd_step hm, show 2 ^ b * (Nat.nth Nat.Prime (m - 1) * oddPrimeProd (m - 1)) =
        Nat.nth Nat.Prime (m - 1) * (2 ^ b * oddPrimeProd (m - 1)) by ring,
        Nat.mul_div_cancel_left _ hp_pos]
    have htwo_le : (if 1 ≤ b then F K (b - 1) else 0) ≤
        if 2 ∣ 2 ^ b * oddPrimeProd m then
          (tilings (2 ^ b * oddPrimeProd m / 2)
            (interval (2 ^ K * oddPrimeSqProd m))).card
        else 0 := by
      split_ifs with hb h2
      · cases b with
        | zero => omega
        | succ b' =>
          have hdiv2 : 2 ^ (b' + 1) * oddPrimeProd m / 2 = 2 ^ b' * oddPrimeProd m := by
            rw [pow_succ, show 2 ^ b' * 2 * oddPrimeProd m =
              2 * (2 ^ b' * oddPrimeProd m) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
          simp only [F, Nat.add_sub_cancel, hdiv2, le_refl]
      · exact absurd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _) h2
      · exact Nat.zero_le _
      · exact le_rfl
    rw [Nat.add_sub_cancel, ite_eq_left_of_eq_true _ _ (eq_true hp_dvd), hdiv_p] at htb
    exact le_trans (Nat.add_le_add_left htwo_le _) htb
  have hrow_step : ∀ K b j : ℕ,
      row (K + 1) b (j + 1) = row K b j + if 1 ≤ b then row K (b - 1) j else 0 := by
    intro K b j
    dsimp only [row]
    have hsubK : K + 1 - (j + 1) = K - j := Nat.succ_sub_succ_eq_sub K j
    rw [hsubK]
    cases b with
    | zero =>
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), add_zero]
      rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0]
      · simp
      · intro i _ hi; have : ¬ i ≤ 0 := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false this)]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
      · intro i _ hi; have : ¬ i ≤ 0 := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false this)]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
    | succ b' =>
      simp only [Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel]
      rw [Finset.sum_range_succ']
      have hsplit :
          ∑ i ∈ Finset.range (j + 1),
            (if i + 1 ≤ b' + 1 then (j + 1).choose (i + 1) * G (K - j) (b' + 1 - (i + 1)) else 0) =
          (∑ i ∈ Finset.range (j + 1),
            if i ≤ b' then j.choose i * G (K - j) (b' - i) else 0) +
          (∑ i ∈ Finset.range (j + 1),
            if i + 1 ≤ b' + 1 then j.choose (i + 1) * G (K - j) (b' + 1 - (i + 1)) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i ≤ b'
        · have hi' : i + 1 ≤ b' + 1 := by omega
          simp only [hi, hi', ↓reduceIte, Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, add_mul]
        · have hi' : ¬ i + 1 ≤ b' + 1 := by omega
          simp [hi, hi']
      rw [hsplit]
      have hdrop :
          (∑ i ∈ Finset.range (j + 1),
            if i + 1 ≤ b' + 1 then j.choose (i + 1) * G (K - j) (b' + 1 - (i + 1)) else 0) +
          (if 0 ≤ b' + 1 then (j + 1).choose 0 * G (K - j) (b' + 1 - 0) else 0) =
          ∑ i ∈ Finset.range (j + 1),
            if i ≤ b' + 1 then j.choose i * G (K - j) (b' + 1 - i) else 0 := by
        rw [Finset.sum_range_succ (n := j)]
        have hlast : (if j + 1 ≤ b' + 1 then
            j.choose (j + 1) * G (K - j) (b' + 1 - (j + 1)) else 0) = 0 := by
          split_ifs <;> simp
        rw [hlast, add_zero, Finset.sum_range_succ' (n := j)]; simp
      omega
  have hmain : ∀ K b : ℕ, ∑ j ∈ Finset.range K, row K b j ≤ F K b := by
    intro K
    induction K with
    | zero => intro _; simp
    | succ K ih =>
      intro b
      rw [Finset.sum_range_succ', show row (K + 1) b 0 = G (K + 1) b by simp [row]]
      have hcongr : ∑ j ∈ Finset.range K, row (K + 1) b (j + 1) =
          (∑ j ∈ Finset.range K, row K b j) +
          if 1 ≤ b then ∑ j ∈ Finset.range K, row K (b - 1) j else 0 := by
        simp_rw [hrow_step K b]; rw [Finset.sum_add_distrib]; congr 1; split_ifs <;> simp
      rw [hcongr]
      have hih1 := ih b
      have hih2 : (if 1 ≤ b then ∑ j ∈ Finset.range K, row K (b - 1) j else 0) ≤
          if 1 ≤ b then F K (b - 1) else 0 := by split_ifs; exacts [ih (b - 1), le_rfl]
      have hrec := hstep K b
      omega
  exact hmain k a

private lemma vandermonde_range_ite (j r a : ℕ) :
    ∑ i ∈ Finset.range (j + 1), (if i ≤ a then j.choose i * r.choose (a - i) else 0) =
      (j + r).choose a := by
  rw [Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ j.choose x * r.choose y)]
  set M := max j a
  have h1 : ∑ i ∈ Finset.range (j + 1), (if i ≤ a then j.choose i * r.choose (a - i) else 0) =
      ∑ i ∈ Finset.range (M + 1), (if i ≤ a then j.choose i * r.choose (a - i) else 0) := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ ?_
    have hjlt : j < i := by simp only [Finset.mem_range] at hi; omega
    split_ifs
    · rw [Nat.choose_eq_zero_of_lt hjlt, zero_mul]
    · rfl
  have h2 : ∑ i ∈ Finset.range (a + 1), j.choose i * r.choose (a - i) =
      ∑ i ∈ Finset.range (M + 1), (if i ≤ a then j.choose i * r.choose (a - i) else 0) := by
    have heq : ∑ i ∈ Finset.range (a + 1), j.choose i * r.choose (a - i) =
        ∑ i ∈ Finset.range (a + 1), (if i ≤ a then j.choose i * r.choose (a - i) else 0) :=
      Finset.sum_congr rfl fun i hi ↦
        (ite_eq_left_of_eq_true _ _ (eq_true (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))).symm
    rw [heq]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ ?_
    have hnot : ¬ i ≤ a := by simp only [Finset.mem_range] at hi; omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  rw [h1, h2]

private lemma choose_succ_le_sum_range_choose (k d : ℕ) :
    k.choose (d + 1) ≤ ∑ j ∈ Finset.range k, (k - j).choose d := by
  have hrefl : ∑ j ∈ Finset.range k, (k - j).choose d =
      ∑ t ∈ Finset.range k, (t + 1).choose d := by
    rw [← Finset.sum_range_reflect (fun t ↦ (t + 1).choose d) k]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have := Finset.mem_range.mp hj; congr 1; omega
  rw [hrefl]
  clear hrefl
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.choose_succ_succ, add_comm]
    exact Nat.add_le_add ih (Nat.choose_le_choose d (Nat.le_succ k))

/-- Multi-prime binomial lower bound: for all $m \ge 1$ and $k, a \in \mathbb{N}$,
$$\binom{k}{m - 1} \binom{k}{a} \le
  \left|\mathcal{T}\!\left(2^a \prod_{i=2}^m p_i,\, \left[2^k \prod_{i=2}^m p_i^2\right]\right)
  \right|.$$ -/
theorem card_tilings_oddPrimeSqProd_ge_choose_mul_choose {m k a : ℕ} (hm : 1 ≤ m) :
    k.choose (m - 1) * k.choose a ≤
      (tilings (2 ^ a * oddPrimeProd m) (interval (2 ^ k * oddPrimeSqProd m))).card := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  have hmain : ∀ d k a : ℕ, d.succ ≥ 1 →
      k.choose d * k.choose a ≤
        (tilings (2 ^ a * oddPrimeProd (d + 1))
          (interval (2 ^ k * oddPrimeSqProd (d + 1)))).card := by
    intro d
    induction d with
    | zero =>
      intro k a _
      simp only [Nat.zero_add, Nat.choose_zero_right, one_mul, oddPrimeProd_one,
        oddPrimeSqProd_one, mul_one]
      exact (card_tilings_prime_pow_choose_all Nat.prime_two k a).ge
    | succ d ih =>
      intro k a _
      have hpas := pascal_double_sum_lowerBound (m := d + 2) (k := k) (a := a) (by omega)
      have hinner : ∀ j ∈ Finset.range k,
          (k - j).choose d * k.choose a ≤
            ∑ i ∈ Finset.range (j + 1),
              (if i ≤ a then j.choose i *
                (tilings (2 ^ (a - i) * oddPrimeProd (d + 1))
                  (interval (2 ^ (k - j) * oddPrimeSqProd (d + 1)))).card
              else 0) := by
        intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        have hv : ∑ i ∈ Finset.range (j + 1),
            (if i ≤ a then j.choose i * (k - j).choose (a - i) else 0) = k.choose a := by
          rw [vandermonde_range_ite, Nat.add_sub_of_le (le_of_lt hjk)]
        rw [← hv, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs with hia
        · calc (k - j).choose d * (j.choose i * (k - j).choose (a - i))
              = j.choose i * ((k - j).choose d * (k - j).choose (a - i)) := by ring
            _ ≤ j.choose i *
                  (tilings (2 ^ (a - i) * oddPrimeProd (d + 1))
                    (interval (2 ^ (k - j) * oddPrimeSqProd (d + 1)))).card :=
                Nat.mul_le_mul_left _ (ih (k - j) (a - i) (Nat.succ_pos d))
        · simp
      calc k.choose (d + 1) * k.choose a
          ≤ (∑ j ∈ Finset.range k, (k - j).choose d) * k.choose a :=
              Nat.mul_le_mul_right _ (choose_succ_le_sum_range_choose k d)
        _ = ∑ j ∈ Finset.range k, (k - j).choose d * k.choose a := Finset.sum_mul _ _ _
        _ ≤ ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range (j + 1),
              (if i ≤ a then j.choose i *
                (tilings (2 ^ (a - i) * oddPrimeProd (d + 1))
                  (interval (2 ^ (k - j) * oddPrimeSqProd (d + 1)))).card
              else 0) := Finset.sum_le_sum hinner
        _ ≤ (tilings (2 ^ a * oddPrimeProd (d + 2))
              (interval (2 ^ k * oddPrimeSqProd (d + 2)))).card := hpas
  simpa only [Nat.add_sub_cancel] using hmain d k a (Nat.succ_pos d)

private lemma two_pow_le_succ_mul_choose_half (k : ℕ) :
    2 ^ k ≤ (k + 1) * k.choose (k / 2) := by
  calc 2 ^ k = ∑ i ∈ Finset.range (k + 1), k.choose i := (Nat.sum_range_choose k).symm
    _ ≤ ∑ _i ∈ Finset.range (k + 1), k.choose (k / 2) :=
          Finset.sum_le_sum fun i _ ↦ Nat.choose_le_middle i k
    _ = (k + 1) * k.choose (k / 2) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Lemma (, repaired with $[2^k \cdot 3^2]$ in place of the misprinted $[2^k]$):
$|\mathcal{T}(2^{\lfloor k/2 \rfloor} \cdot 3, [2^k \cdot 3^2])| = \omega(2^{0.79 k})$. -/
theorem lemma_2k9case :
    Asymptotics.IsLittleO Filter.atTop
      (fun k : ℕ ↦ (2 : ℝ) ^ ((0.79 : ℝ) * (k : ℝ)))
      (fun k : ℕ ↦ ((tilings (2 ^ (k / 2) * 3) (interval (2 ^ k * 3 ^ 2))).card : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  set r : ℝ := (2 : ℝ) ^ (-0.21 : ℝ)
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_pos_of_pos (by norm_num) _).le
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num) : r < 1)
  filter_upwards [Filter.eventually_ge_atTop 1,
    htend.eventually (gt_mem_nhds (by positivity : 0 < ε / 2))] with k hk hrk
  have hge := card_tilings_oddPrimeSqProd_ge_choose_mul_choose (m := 2) (k := k) (a := k / 2)
    (by norm_num)
  simp only [Nat.reduceSub, Nat.choose_one_right, oddPrimeProd_two, oddPrimeSqProd_two] at hge
  have h2pow : 2 ^ k ≤ 2 * (tilings (2 ^ (k / 2) * 3) (interval (2 ^ k * 3 ^ 2))).card := by
    calc 2 ^ k ≤ (k + 1) * k.choose (k / 2) := two_pow_le_succ_mul_choose_half k
      _ ≤ (2 * k) * k.choose (k / 2) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (k * k.choose (k / 2)) := by ring
      _ ≤ 2 * (tilings (2 ^ (k / 2) * 3) (interval (2 ^ k * 3 ^ 2))).card :=
            Nat.mul_le_mul_left 2 hge
  have h2pow_r : (2 : ℝ) ^ k ≤
      2 * ((tilings (2 ^ (k / 2) * 3) (interval (2 ^ k * 3 ^ 2))).card : ℝ) := by
    exact_mod_cast h2pow
  have hlhs_eq : (2 : ℝ) ^ ((0.79 : ℝ) * (k : ℝ)) = r ^ k * (2 : ℝ) ^ k := by
    calc (2 : ℝ) ^ ((0.79 : ℝ) * (k : ℝ)) = (2 : ℝ) ^ ((-0.21 : ℝ) * (k : ℝ) + (k : ℝ)) := by
          congr 1; ring
      _ = (2 : ℝ) ^ ((-0.21 : ℝ) * (k : ℝ)) * (2 : ℝ) ^ (k : ℝ) :=
          Real.rpow_add (by norm_num) _ _
      _ = r ^ k * (2 : ℝ) ^ k := by
          rw [Real.rpow_mul (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by norm_num) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _), hlhs_eq]
  calc r ^ k * (2 : ℝ) ^ k ≤ (ε / 2) * (2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right hrk.le (by positivity)
    _ ≤ (ε / 2) * (2 * ((tilings (2 ^ (k / 2) * 3) (interval (2 ^ k * 3 ^ 2))).card : ℝ)) :=
        mul_le_mul_of_nonneg_left h2pow_r (by positivity)
    _ = ε * ((tilings (2 ^ (k / 2) * 3) (interval (2 ^ k * 3 ^ 2))).card : ℝ) := by ring

/-- Lemma (, repaired to $c \le 1$; the case $c > 1$ is refuted in
`Errata.lean`): for every $c \le 1$, there exists $m \in \mathbb{Z}^+$ (indeed $m = 3$ suffices)
such that
$$\left|\mathcal{T}\!\left(2^{\lfloor k/2 \rfloor} \prod_{i=2}^m p_i,\,
  \left[2^k \prod_{i=2}^m p_i^2\right]\right)\right| = \omega(2^{c k}).$$ -/
theorem lemma_lowerBoundCalculation :
    ∀ c : ℝ, c ≤ 1 →
      ∃ m : ℕ, 0 < m ∧
        Asymptotics.IsLittleO Filter.atTop
          (fun k : ℕ ↦ (2 : ℝ) ^ (c * (k : ℝ)))
          (fun k : ℕ ↦
            ((tilings (2 ^ (k / 2) * oddPrimeProd m)
              (interval (2 ^ k * oddPrimeSqProd m))).card : ℝ)) := by
  intro c hc
  refine ⟨3, by norm_num, ?_⟩
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / ε + 2)
  rw [Filter.eventually_atTop]
  refine ⟨max 3 N, fun k hk ↦ ?_⟩
  have hk3 : 3 ≤ k := le_trans (le_max_left 3 N) hk
  have hkN : N ≤ k := le_trans (le_max_right 3 N) hk
  have hge := card_tilings_oddPrimeSqProd_ge_choose_mul_choose (m := 3) (k := k) (a := k / 2)
    (by norm_num)
  simp only [Nat.reduceSub] at hge
  have h2ch : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
  have hquad : (k - 2) * (k + 1) ≤ 2 * k.choose 2 := by
    rw [h2ch]
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
    simp only [Nat.add_sub_cancel, show t + 2 - 1 = t + 1 by omega]
    nlinarith
  have hbound_nat : (k - 2) * 2 ^ k ≤
      2 * (tilings (2 ^ (k / 2) * oddPrimeProd 3)
        (interval (2 ^ k * oddPrimeSqProd 3))).card := by
    calc (k - 2) * 2 ^ k ≤ (k - 2) * ((k + 1) * k.choose (k / 2)) :=
          Nat.mul_le_mul_left _ (two_pow_le_succ_mul_choose_half k)
      _ = ((k - 2) * (k + 1)) * k.choose (k / 2) := by ring
      _ ≤ (2 * k.choose 2) * k.choose (k / 2) := Nat.mul_le_mul_right _ hquad
      _ = 2 * (k.choose 2 * k.choose (k / 2)) := by ring
      _ ≤ 2 * (tilings (2 ^ (k / 2) * oddPrimeProd 3)
            (interval (2 ^ k * oddPrimeSqProd 3))).card := Nat.mul_le_mul_left 2 hge
  have hbound_r : ((k : ℝ) - 2) * (2 : ℝ) ^ k ≤
      2 * ((tilings (2 ^ (k / 2) * oddPrimeProd 3)
        (interval (2 ^ k * oddPrimeSqProd 3))).card : ℝ) := by
    have hcast : (((k - 2) * 2 ^ k : ℕ) : ℝ) ≤
        ((2 * (tilings (2 ^ (k / 2) * oddPrimeProd 3)
          (interval (2 ^ k * oddPrimeSqProd 3))).card : ℕ) : ℝ) := by exact_mod_cast hbound_nat
    push_cast [Nat.cast_sub (by omega : 2 ≤ k)] at hcast
    exact hcast
  have h1le : 1 ≤ ε * (((k : ℝ) - 2) / 2) := by
    have hkN_r : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkN
    have hdiv : 2 / ε ≤ (k : ℝ) - 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ ε / 2)
    have hsimp : ε / 2 * (2 / ε) = 1 := by field_simp
    linarith
  have h2ck_le : (2 : ℝ) ^ (c * (k : ℝ)) ≤ (2 : ℝ) ^ k := by
    calc (2 : ℝ) ^ (c * (k : ℝ)) ≤ (2 : ℝ) ^ ((1 : ℝ) * (k : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
      _ = (2 : ℝ) ^ k := by rw [one_mul, Real.rpow_natCast]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (by norm_num) _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc (2 : ℝ) ^ (c * (k : ℝ)) ≤ 1 * (2 : ℝ) ^ k := by rw [one_mul]; exact h2ck_le
    _ ≤ (ε * (((k : ℝ) - 2) / 2)) * (2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right h1le (by positivity)
    _ = (ε / 2) * (((k : ℝ) - 2) * (2 : ℝ) ^ k) := by ring
    _ ≤ (ε / 2) * (2 * ((tilings (2 ^ (k / 2) * oddPrimeProd 3)
          (interval (2 ^ k * oddPrimeSqProd 3))).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hbound_r (by positivity)
    _ = ε * ((tilings (2 ^ (k / 2) * oddPrimeProd 3)
          (interval (2 ^ k * oddPrimeSqProd 3))).card : ℝ) := by ring

end Papers.arxiv_2303_06717
