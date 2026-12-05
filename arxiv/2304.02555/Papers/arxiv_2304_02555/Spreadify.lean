module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Artur Riazanov, Anastasia
   Sofronova, Dmitry Sokolov, "Top-Down Lower Bounds for Depth-Four Circuits", arXiv:2304.02555,
   https://arxiv.org/abs/2304.02555. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.Parity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2304_02555.Defs
import CslibFrontier.Foundations.Combinatorics.Hypergeometric.Superset
import CslibFrontier.Foundations.Data.BitString.Support.Equiv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2304_02555.Spread

/-!
# Local Density on Hamming Spheres and Spreadification

Formalizes Claim `clm:sphere` (`depth-4.tex:295-305`), Lemma `lem:spreadify`
(`depth-4.tex:308-310`), and its Section 3.1 proof (`sec:spreadify`, Claims 1 & 2,
`depth-4.tex:365-438`) of *Top-Down Lower Bounds for Depth-Four Circuits* (`arXiv:2304.02555`,
`depth-4.tex`).

## Main results

* `Papers.arxiv_2304_02555.exists_locally_dense_set`: Claim `clm:sphere` (`depth-4.tex:295-305`),
  averaging over radius-`m` Hamming spheres.
* `Papers.arxiv_2304_02555.spreadify_dist_le`: Claim 1 of `sec:spreadify` (`depth-4.tex:381-402`),
  bounding `dist(x, x')` for the maximal heavy kernel `I`.
* `Papers.arxiv_2304_02555.spreadify_satisfying_count`: Claim 2 of `sec:spreadify`
  (`depth-4.tex:404-438`), proving `(1/p)^(1 - 2.1 ε₁)`-spreadness and satisfiability via Rao's
  Spread Lemma.
* `Papers.arxiv_2304_02555.spreadify_quantitative`: finite-`n` quantitative form of
  `lem:spreadify`.
* `Papers.arxiv_2304_02555.spreadify`: asymptotic form of Lemma `lem:spreadify`
  (`depth-4.tex:308-310`).
-/

public section

namespace Papers.arxiv_2304_02555

open Finset Cslib Cslib.BitString

section LocalSphereDensity

variable {n : ℕ}

/-- **Claim (`clm:sphere`, `depth-4.tex:295-305`)**: for any `m ≤ n` and `Y ⊆ {0, 1}^n`, there
exists `Z ⊆ {0, 1}^n` with `|Z| ≥ |Y| / 2` such that every `x ∈ Z` satisfies
`|S_m(x) ∩ Y| / (n choose m) ≥ (|Y| / 2^n) / 2`. -/
theorem exists_locally_dense_set {m : ℕ} (hm : m ≤ n) (Y : Finset (BitString n)) :
    ∃ Z : Finset (BitString n),
      (#Y : ℝ) / 2 ≤ (#Z : ℝ) ∧
      ∀ x ∈ Z, ((#Y : ℝ) / (2 : ℝ) ^ n) / 2 ≤
        (#(hammingSphere x m ∩ Y) : ℝ) / (n.choose m : ℝ) := by
  classical
  have hc_pos : (0 : ℝ) < (n.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  set α : ℝ := (#Y : ℝ) / (2 : ℝ) ^ n
  let δ (x : BitString n) : ℝ := (#(hammingSphere x m ∩ Y) : ℝ) / (n.choose m : ℝ)
  -- Double counting: ∑ x, |S_m(x) ∩ Y| = |Y| * (n choose m).
  have hdouble : ∑ x : BitString n, #(hammingSphere x m ∩ Y) = #Y * n.choose m := by
    have h1 : ∀ x : BitString n, #(hammingSphere x m ∩ Y) =
        ∑ y ∈ Y, if y ∈ hammingSphere x m then 1 else 0 := fun x => by
      rw [← Finset.card_filter]
      congr 1
      ext y
      simp only [mem_inter, mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
    rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm]
    have h2 : ∀ y ∈ Y, (∑ x : BitString n, if y ∈ hammingSphere x m then 1 else 0) =
        n.choose m := fun y _ => by
      rw [← Finset.card_filter]
      have heq : (univ.filter fun x : BitString n => y ∈ hammingSphere x m) =
          hammingSphere y m := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_hammingSphere, hammingDist_comm]
      rw [heq, card_hammingSphere]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
  have hsum_δ : ∑ x : BitString n, δ x = (#Y : ℝ) := by
    have hdouble_r : ∑ x : BitString n, (#(hammingSphere x m ∩ Y) : ℝ) =
        (#Y : ℝ) * (n.choose m : ℝ) := by exact_mod_cast hdouble
    simp only [δ, div_eq_mul_inv, ← Finset.sum_mul, hdouble_r, mul_inv_cancel_right₀ hc_pos.ne']
  let Z : Finset (BitString n) := univ.filter fun x : BitString n => α / 2 ≤ δ x
  refine ⟨Z, ?_, fun x hx => (mem_filter.mp hx).2⟩
  have hδ_le_one : ∀ x : BitString n, δ x ≤ 1 := fun x => by
    simp only [δ]
    rw [div_le_one hc_pos]
    have h1 : #(hammingSphere x m ∩ Y) ≤ #(hammingSphere x m) := card_le_card inter_subset_left
    rw [card_hammingSphere] at h1
    exact_mod_cast h1
  have hsplit : ∑ x : BitString n, δ x = (∑ x ∈ Z, δ x) + ∑ x ∈ Zᶜ, δ x := by
    rw [← Finset.sum_union disjoint_compl_right, union_compl]
  have hZ_sum : ∑ x ∈ Z, δ x ≤ (#Z : ℝ) := by
    calc ∑ x ∈ Z, δ x ≤ ∑ _x ∈ Z, (1 : ℝ) := Finset.sum_le_sum fun x _ => hδ_le_one x
      _ = (#Z : ℝ) := by simp
  have hZc_sum : ∑ x ∈ Zᶜ, δ x ≤ (#Y : ℝ) / 2 := by
    have hZc_card : (#Zᶜ : ℝ) ≤ (2 : ℝ) ^ n := by
      have h1 : #Zᶜ ≤ Fintype.card (BitString n) := card_le_univ _
      have h2 : Fintype.card (BitString n) = 2 ^ n := by
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact_mod_cast h2 ▸ h1
    have hα_nn : 0 ≤ α / 2 :=
      div_nonneg (div_nonneg (Nat.cast_nonneg _) h2n_pos.le) (by norm_num)
    calc ∑ x ∈ Zᶜ, δ x
        ≤ ∑ _x ∈ Zᶜ, (α / 2) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hnot : ¬(α / 2 ≤ δ x) := by
            intro h
            exact (mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ x, h⟩)
          linarith
      _ = (#Zᶜ : ℝ) * (α / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ n * (α / 2) := mul_le_mul_of_nonneg_right hZc_card hα_nn
      _ = (#Y : ℝ) / 2 := by
          rw [show α = (#Y : ℝ) / (2 : ℝ) ^ n from rfl, ← mul_div_assoc,
            mul_div_cancel₀ _ h2n_pos.ne']
  linarith

end LocalSphereDensity

section SpreadifyProof

variable {n : ℕ}

private theorem bitString_add_self' (x : BitString n) : x + x = 0 := by
  funext i
  change xor (x i) (x i) = false
  cases x i <;> rfl

private theorem supportEquiv_symm_eq_true_iff (S : Finset (Fin n)) (j : Fin n) :
    supportEquiv.symm S j = true ↔ j ∈ S := by
  rw [← mem_supportEquiv, Equiv.apply_symm_apply]

private theorem parity_add_supportEquiv_insert (x : BitString n) (I : Finset (Fin n)) {i₀ : Fin n}
    (hi₀ : i₀ ∉ I) :
    parity n (x + supportEquiv.symm (insert i₀ I)) = !parity n (x + supportEquiv.symm I) := by
  have heq : x + supportEquiv.symm (insert i₀ I) =
      Function.update (x + supportEquiv.symm I) i₀ (!((x + supportEquiv.symm I) i₀)) := by
    funext j
    by_cases hji : j = i₀
    · subst hji
      rw [Function.update_self]
      have h1 : supportEquiv.symm (insert j I) j = true :=
        (supportEquiv_symm_eq_true_iff _ _).mpr (mem_insert_self j I)
      have h2 : supportEquiv.symm I j = false := by
        cases h : supportEquiv.symm I j
        · rfl
        · exact (hi₀ ((supportEquiv_symm_eq_true_iff I j).mp h)).elim
      change xor (x j) (supportEquiv.symm (insert j I) j) =
        !(xor (x j) (supportEquiv.symm I j))
      rw [h1, h2]
      cases x j <;> rfl
    · rw [Function.update_of_ne hji]
      have hsame : supportEquiv.symm (insert i₀ I) j = supportEquiv.symm I j := by
        have hiff : supportEquiv.symm (insert i₀ I) j = true ↔ supportEquiv.symm I j = true := by
          rw [supportEquiv_symm_eq_true_iff, supportEquiv_symm_eq_true_iff, mem_insert]
          simp [hji]
        cases h1 : supportEquiv.symm (insert i₀ I) j <;> cases h2 : supportEquiv.symm I j <;>
          simp_all
      change xor (x j) (supportEquiv.symm (insert i₀ I) j) =
        xor (x j) (supportEquiv.symm I j)
      rw [hsame]
  rw [heq, parity_update_not]

private theorem hammingDist_add_supportEquiv (x : BitString n) (I : Finset (Fin n)) :
    hammingDist x (x + supportEquiv.symm I) = #I := by
  rw [hammingDist_comm, hammingDist_eq_weight_add]
  have hcancel : (x + supportEquiv.symm I) + x = supportEquiv.symm I := by
    rw [add_comm x _, add_assoc, bitString_add_self', add_zero]
  rw [hcancel, ← card_supportEquiv, Equiv.apply_symm_apply]

private theorem supportEquiv_add_shift_eq_sdiff {x y : BitString n} {I' : Finset (Fin n)}
    (hsub : I' ⊆ supportEquiv (y + x)) :
    supportEquiv (y + (x + supportEquiv.symm I')) = supportEquiv (y + x) \ I' := by
  ext j
  simp only [mem_supportEquiv, mem_sdiff]
  change xor (y j) (xor (x j) (supportEquiv.symm I' j)) = true ↔
    xor (y j) (x j) = true ∧ j ∉ I'
  by_cases hj : j ∈ I'
  · have h1 : supportEquiv.symm I' j = true := (supportEquiv_symm_eq_true_iff I' j).mpr hj
    have h2 : xor (y j) (x j) = true := by
      have := hsub hj
      rwa [mem_supportEquiv] at this
    rw [h1]
    cases hy : y j <;> cases hx : x j <;> simp_all
  · have h1 : supportEquiv.symm I' j = false := by
      cases h : supportEquiv.symm I' j
      · rfl
      · exact (hj ((supportEquiv_symm_eq_true_iff I' j).mp h)).elim
    rw [h1]
    cases y j <;> cases x j <;> simp [hj]

/-- **Claim 1 of `sec:spreadify` (`depth-4.tex:381-402`)**: if `A ⊆ ([n] choose m)` has density
`|A| / (n choose m) ≥ 2^(-D)` and `I ⊆ [n]` satisfies `Pr_{e ~ A}[I ⊆ e] ≥ (m/n)^((1 - ε₁) |I|)`,
then `|I| ≤ D / (ε₁ * log₂(n / m))`. -/
theorem spreadify_dist_le {m : ℕ} (hm1 : 1 ≤ m) (hmn : 2 * m ≤ n)
    {A : Finset (Finset (Fin n))} (hAm : ∀ e ∈ A, #e = m)
    {D ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hden : (2 : ℝ) ^ (-D) ≤ (#A : ℝ) / (n.choose m : ℝ))
    {I : Finset (Fin n)}
    (hI : ((m : ℝ) / (n : ℝ)) ^ ((1 - ε₁) * (#I : ℝ)) ≤
      (#(A.filter (I ⊆ ·)) : ℝ) / (#A : ℝ)) :
    (#I : ℝ) ≤ D / (ε₁ * Real.logb 2 ((n : ℝ) / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hnm_ge2 : (2 : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    exact_mod_cast hmn
  have hlog_pos : 0 < Real.logb 2 ((n : ℝ) / (m : ℝ)) := by
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hnm_ge2
    rw [Real.logb_self_eq_one (by norm_num)] at h1
    linarith
  have hc_pos : (0 : ℝ) < (n.choose m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by
    have h1 : (2 : ℝ) ^ (-D) * (n.choose m : ℝ) ≤ (#A : ℝ) := (le_div_iff₀ hc_pos).mp hden
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (-D) * (n.choose m : ℝ) := by positivity
    linarith
  set p : ℝ := (m : ℝ) / (n : ℝ)
  have hp_pos : 0 < p := by positivity
  -- Hypergeometric upper bound: #{e ∈ A | I ⊆ e} ≤ #{J ∈ ([n] choose m) | I ⊆ J} ≤ C(n, m) p^|I|.
  have hsub_pow : A.filter (I ⊆ ·) ⊆ ((univ : Finset (Fin n)).powersetCard m).filter (I ⊆ ·) := by
    intro e he
    simp only [mem_filter, mem_powersetCard] at he ⊢
    exact ⟨⟨subset_univ _, hAm e he.1⟩, he.2⟩
  have hhyp : (#(A.filter (I ⊆ ·)) : ℝ) ≤ (n.choose m : ℝ) * p ^ #I := by
    have h1 : (#(A.filter (I ⊆ ·)) : ℝ) ≤
        (#(((univ : Finset (Fin n)).powersetCard m).filter (I ⊆ ·)) : ℝ) := by
      exact_mod_cast card_le_card hsub_pow
    exact h1.trans (Cslib.card_filter_subset_powersetCard_le (by omega) I)
  -- Combine with hden and hI: 2^(-D) * p^((1 - ε₁) * |I|) ≤ p^|I|.
  have hmul : (2 : ℝ) ^ (-D) * p ^ ((1 - ε₁) * (#I : ℝ)) ≤ p ^ (#I : ℝ) := by
    have h1 : (#(A.filter (I ⊆ ·)) : ℝ) / (n.choose m : ℝ) ≤ p ^ (#I : ℝ) := by
      rw [div_le_iff₀ hc_pos, Real.rpow_natCast]
      linarith
    have h2 : (2 : ℝ) ^ (-D) * p ^ ((1 - ε₁) * (#I : ℝ)) ≤
        ((#A : ℝ) / (n.choose m : ℝ)) * ((#(A.filter (I ⊆ ·)) : ℝ) / (#A : ℝ)) :=
      mul_le_mul hden hI (by positivity) (by positivity)
    have h3 : ((#A : ℝ) / (n.choose m : ℝ)) * ((#(A.filter (I ⊆ ·)) : ℝ) / (#A : ℝ)) =
        (#(A.filter (I ⊆ ·)) : ℝ) / (n.choose m : ℝ) := by
      field_simp [hA_pos.ne', hc_pos.ne']
    linarith
  -- Cancel p^((1 - ε₁) * |I|) > 0 to get 2^(-D) ≤ p^(ε₁ * |I|), i.e. (n/m)^(ε₁ * |I|) ≤ 2^D.
  have hpow_le : ((n : ℝ) / (m : ℝ)) ^ (ε₁ * (#I : ℝ)) ≤ (2 : ℝ) ^ D := by
    have hsplit : p ^ (#I : ℝ) = p ^ ((1 - ε₁) * (#I : ℝ)) * p ^ (ε₁ * (#I : ℝ)) := by
      rw [← Real.rpow_add hp_pos]
      congr 1; ring
    rw [hsplit, mul_comm ((2 : ℝ) ^ (-D))] at hmul
    have hle1 : (2 : ℝ) ^ (-D) ≤ p ^ (ε₁ * (#I : ℝ)) :=
      le_of_mul_le_mul_left hmul (Real.rpow_pos_of_pos hp_pos _)
    have hinv_p : p⁻¹ = (n : ℝ) / (m : ℝ) := inv_div _ _
    have hinv_le := (inv_le_inv₀ (Real.rpow_pos_of_pos hp_pos _) (by positivity)).mpr hle1
    rw [← Real.inv_rpow hp_pos.le, hinv_p, Real.rpow_neg (by norm_num), inv_inv] at hinv_le
    exact hinv_le
  -- Take logb 2 of both sides.
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow_le
  rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
    Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  rw [le_div_iff₀ (mul_pos hε₁ hlog_pos)]
  linarith

/-- **Claim 2 of `sec:spreadify` (`depth-4.tex:404-438`)**: given a maximal heavy kernel `I` for
`A = translateFamily (hammingSphere x m ∩ Y) x` and the parity-adjusted kernel `I'` (`I` or
`insert i₀ I` maximizing frequency of `i₀ ∈ Iᶜ`), the residual family
`B = {e \ I' : e ∈ A, I' ⊆ e}` is `(n/m)^(1 - 2.1 ε₁)`-spread and hence `(s, η)`-satisfying via
Rao's Spread Lemma, lifting by monotonicity to `translateFamily Y x'`. -/
theorem spreadify_satisfying_count {m s : ℕ} (hm1 : 1 ≤ m) (hmn : 2 * m ≤ n)
    (hs1 : 1 ≤ s) (hsn : s ≤ n)
    {x : BitString n} {Y : Finset (BitString n)}
    {ε₁ η : ℝ} (hε₁0 : 0 < ε₁) (hη0 : 0 < η) (hη1 : η < 1)
    {I I' : Finset (Fin n)}
    (hI_half : 2 * #I ≤ m)
    (hI_heavy : ((m : ℝ) / (n : ℝ)) ^ ((1 - ε₁) * (#I : ℝ)) ≤
      (#((translateFamily (hammingSphere x m ∩ Y) x).filter (I ⊆ ·)) : ℝ) /
        (#(translateFamily (hammingSphere x m ∩ Y) x) : ℝ))
    (hI_max : ∀ K : Finset (Fin n), #I < #K →
      (#((translateFamily (hammingSphere x m ∩ Y) x).filter (K ⊆ ·)) : ℝ) /
        (#(translateFamily (hammingSphere x m ∩ Y) x) : ℝ) <
        ((m : ℝ) / (n : ℝ)) ^ ((1 - ε₁) * (#K : ℝ)))
    (hI'_case : I' = I ∨ ∃ i₀ ∉ I, I' = insert i₀ I ∧
      ((m - #I : ℕ) : ℝ) / ((n - #I : ℕ) : ℝ) *
        (#((translateFamily (hammingSphere x m ∩ Y) x).filter (I ⊆ ·)) : ℝ) ≤
        (#((translateFamily (hammingSphere x m ∩ Y) x).filter (insert i₀ I ⊆ ·)) : ℝ))
    (h2_le : (2 : ℝ) ≤ ((n : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / 10 * ε₁))
    (hrao : 3000 * Real.log ((m : ℝ) / η) ≤ ((n : ℝ) / (m : ℝ)) ^ ((9 : ℝ) / 10 * ε₁))
    (hs_ge : ((m : ℝ) / (n : ℝ)) ^ (1 - 3 * ε₁) ≤ (s : ℝ) / (n : ℝ)) :
    IsSatisfyingCount s η (translateFamily Y (x + supportEquiv.symm I')) := by
  classical
  set A := translateFamily (hammingSphere x m ∩ Y) x
  have hAm : ∀ e ∈ A, #e = m := fun e he => by
    obtain ⟨y, hy, rfl⟩ := mem_translateFamily.mp he
    exact (mem_hammingSphere_iff_card_supportEquiv).mp (mem_inter.mp hy).1
  set p : ℝ := (m : ℝ) / (n : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hp_pos : 0 < p := by positivity
  have hp_le_one : p ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast (show m ≤ n by omega))
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by
    by_contra h0
    have hA0 : #A = 0 := by
      have : (#A : ℝ) ≤ 0 := not_lt.mp h0
      have : (#A : ℝ) = 0 := le_antisymm this (Nat.cast_nonneg _)
      exact_mod_cast this
    rw [hA0, Nat.cast_zero, div_zero] at hI_heavy
    have : 0 < p ^ ((1 - ε₁) * (#I : ℝ)) := Real.rpow_pos_of_pos hp_pos _
    linarith
  have hAI_pos : (0 : ℝ) < (#(A.filter (I ⊆ ·)) : ℝ) := by
    have h1 := (le_div_iff₀ hA_pos).mp hI_heavy
    have h2 : 0 < p ^ ((1 - ε₁) * (#I : ℝ)) * (#A : ℝ) :=
      mul_pos (Real.rpow_pos_of_pos hp_pos _) hA_pos
    linarith
  -- Define residual family B = {e \ I' : e ∈ A, I' ⊆ e} and prove B ⊆ translateFamily Y x'.
  set A' := A.filter (I' ⊆ ·)
  set B := A'.image (· \ I')
  have hB_card : #B = #A' := by
    refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => ?_
    have h1 : I' ⊆ e₁ := (mem_filter.mp he₁).2
    have h2 : I' ⊆ e₂ := (mem_filter.mp he₂).2
    rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2, heq]
  have hI'_le_m : #I' ≤ m := by
    rcases hI'_case with rfl | ⟨i₀, hi₀, rfl, _⟩
    · omega
    · rw [card_insert_of_notMem hi₀]; omega
  have hA'_ne : A'.Nonempty := by
    rcases hI'_case with rfl | ⟨i₀, _, rfl, hfreq⟩
    · exact card_pos.mp (by exact_mod_cast hAI_pos)
    · have hmI_pos : (0 : ℝ) < ((m - #I : ℕ) : ℝ) := by
        have : 0 < m - #I := by omega
        exact_mod_cast this
      have hnI_pos : (0 : ℝ) < ((n - #I : ℕ) : ℝ) := by
        have : 0 < n - #I := by omega
        exact_mod_cast this
      have hpos : (0 : ℝ) < (#A' : ℝ) :=
        lt_of_lt_of_le (mul_pos (div_pos hmI_pos hnI_pos) hAI_pos) hfreq
      exact card_pos.mp (by exact_mod_cast hpos)
  have hB_ne : B.Nonempty := hA'_ne.image _
  have hB_unif : ∀ e' ∈ B, #e' = m - #I' := fun e' he' => by
    obtain ⟨e, he, rfl⟩ := mem_image.mp he'
    rw [card_sdiff_of_subset (mem_filter.mp he).2, hAm e (mem_filter.mp he).1]
  have hB_sub : B ⊆ translateFamily Y (x + supportEquiv.symm I') := by
    intro e' he'
    obtain ⟨e, he, rfl⟩ := mem_image.mp he'
    have heA : e ∈ A := (mem_filter.mp he).1
    have hI'e : I' ⊆ e := (mem_filter.mp he).2
    obtain ⟨y, hy, rfl⟩ := mem_translateFamily.mp heA
    refine mem_translateFamily.mpr ⟨y, (mem_inter.mp hy).2, ?_⟩
    exact supportEquiv_add_shift_eq_sdiff hI'e
  -- Prove B is κ-spread for κ = (n / m)^(1 - 2.1 * ε₁).
  set κ : ℝ := ((n : ℝ) / (m : ℝ)) ^ (1 - (21 : ℝ) / 10 * ε₁)
  have hκ_inv : κ⁻¹ = p ^ (1 - (21 : ℝ) / 10 * ε₁) := by
    simp only [κ, p]
    rw [← Real.inv_rpow (by positivity), inv_div]
  have hB_spread : IsSpread κ B := by
    rw [isSpread_iff]
    intro J
    by_contra hnot
    push Not at hnot
    have hB_pos : (0 : ℝ) < (#B : ℝ) := by exact_mod_cast card_pos.mpr hB_ne
    -- J must be nonempty (else LHS = 1 = RHS).
    have hJ_ne : J.Nonempty := by
      by_contra hemp
      have hJ0 : J = ∅ := not_nonempty_iff_eq_empty.mp hemp
      subst hJ0
      simp only [empty_subset, filter_true, card_empty, pow_zero, inv_one,
        div_self hB_pos.ne', lt_self_iff_false] at hnot
    -- J must be disjoint from I' (else no e' ∈ B contains J, giving 0 > (κ^#J)⁻¹ > 0).
    have hJ_disj : Disjoint J I' := by
      rw [Finset.disjoint_left]
      intro a haJ haI'
      have hfilt0 : B.filter (J ⊆ ·) = ∅ := by
        refine filter_eq_empty_iff.mpr fun e' he' hJe' => ?_
        obtain ⟨e, _, rfl⟩ := mem_image.mp he'
        exact (mem_sdiff.mp (hJe' haJ)).2 haI'
      rw [hfilt0, card_empty, Nat.cast_zero, zero_div] at hnot
      have : (0 : ℝ) < (κ ^ #J)⁻¹ := by positivity
      linarith
    -- Bijection between B.filter (J ⊆ ·) and A.filter (I' ∪ J ⊆ ·).
    have hcard_BJ : #(B.filter (J ⊆ ·)) = #(A.filter (I' ∪ J ⊆ ·)) := by
      refine Finset.card_bij (fun e' _ => e' ∪ I') ?_ ?_ ?_
      · intro e' he'
        have he'B : e' ∈ B := (mem_filter.mp he').1
        have hJe' : J ⊆ e' := (mem_filter.mp he').2
        obtain ⟨e, heA', rfl⟩ := mem_image.mp he'B
        have hI'e : I' ⊆ e := (mem_filter.mp heA').2
        rw [sdiff_union_of_subset hI'e]
        exact mem_filter.mpr ⟨(mem_filter.mp heA').1,
          union_subset hI'e (hJe'.trans sdiff_subset)⟩
      · intro e₁' he₁' e₂' he₂' heq
        obtain ⟨e₁, _, rfl⟩ := mem_image.mp (mem_filter.mp he₁').1
        obtain ⟨e₂, _, rfl⟩ := mem_image.mp (mem_filter.mp he₂').1
        have hd1 : Disjoint (e₁ \ I') I' := disjoint_sdiff_self_left
        have hd2 : Disjoint (e₂ \ I') I' := disjoint_sdiff_self_left
        rw [← union_sdiff_cancel_right hd1, ← union_sdiff_cancel_right hd2, heq]
      · intro e he
        have heA : e ∈ A := (mem_filter.mp he).1
        have hsub : I' ∪ J ⊆ e := (mem_filter.mp he).2
        have hI'e : I' ⊆ e := subset_union_left.trans hsub
        have hJe : J ⊆ e := subset_union_right.trans hsub
        refine ⟨e \ I', ?_, sdiff_union_of_subset hI'e⟩
        refine mem_filter.mpr ⟨mem_image.mpr ⟨e, mem_filter.mpr ⟨heA, hI'e⟩, rfl⟩, ?_⟩
        intro a haJ
        exact mem_sdiff.mpr ⟨hJe haJ, Finset.disjoint_left.mp hJ_disj haJ⟩
    have hJ_pos : (1 : ℝ) ≤ (#J : ℝ) := by exact_mod_cast card_pos.mpr hJ_ne
    have hp_J : p ^ ((1 - (21 : ℝ) / 10 * ε₁) * (#J : ℝ)) <
        (#(A.filter (I' ∪ J ⊆ ·)) : ℝ) / (#A' : ℝ) := by
      have hpow_eq : (κ ^ #J)⁻¹ = p ^ ((1 - (21 : ℝ) / 10 * ε₁) * (#J : ℝ)) := by
        rw [← inv_pow, hκ_inv, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
      rw [hpow_eq, hcard_BJ, hB_card] at hnot
      exact hnot
    have hA'_pos : (0 : ℝ) < (#A' : ℝ) := by exact_mod_cast card_pos.mpr hA'_ne
    -- Contradict maximality of I at K = I' ∪ J.
    have hcard_union : #(I' ∪ J) = #I' + #J := card_union_of_disjoint hJ_disj.symm
    rcases hI'_case with hI'eq | ⟨i₀, hi₀, rfl, hfreq⟩
    · -- Case I' = I.
      subst I'
      have hgt : #I < #(I ∪ J) := by
        rw [hcard_union]; have := card_pos.mpr hJ_ne; omega
      have hmax := hI_max (I ∪ J) hgt
      have hmul_strict : p ^ ((1 - ε₁) * (#I : ℝ)) *
          p ^ ((1 - (21 : ℝ) / 10 * ε₁) * (#J : ℝ)) <
          (#(A.filter (I ∪ J ⊆ ·)) : ℝ) / (#A : ℝ) := by
        have h1 := mul_lt_mul_of_pos_left hp_J (show 0 < (#A' : ℝ) / (#A : ℝ) by positivity)
        have hcancel : (#A' : ℝ) / (#A : ℝ) * ((#(A.filter (I ∪ J ⊆ ·)) : ℝ) / (#A' : ℝ)) =
            (#(A.filter (I ∪ J ⊆ ·)) : ℝ) / (#A : ℝ) := by
          field_simp [hA'_pos.ne', hA_pos.ne']
        have h2 := mul_le_mul_of_nonneg_right hI_heavy
          (Real.rpow_pos_of_pos hp_pos ((1 - (21 : ℝ) / 10 * ε₁) * (#J : ℝ))).le
        linarith
      have hexp_le : p ^ ((1 - ε₁) * (#(I ∪ J) : ℝ)) ≤
          p ^ ((1 - ε₁) * (#I : ℝ)) * p ^ ((1 - (21 : ℝ) / 10 * ε₁) * (#J : ℝ)) := by
        rw [← Real.rpow_add hp_pos, hcard_union, Nat.cast_add]
        refine Real.rpow_le_rpow_of_exponent_ge hp_pos hp_le_one ?_
        have hJ_nn : 0 ≤ ε₁ * (#J : ℝ) := mul_nonneg hε₁0.le (Nat.cast_nonneg _)
        linarith
      linarith
    · -- Case I' = insert i₀ I.
      have hI'_card : #(insert i₀ I) = #I + 1 := card_insert_of_notMem hi₀
      have hgt : #I < #(insert i₀ I ∪ J) := by
        rw [hcard_union, hI'_card]; have := card_pos.mpr hJ_ne; omega
      have hmax := hI_max (insert i₀ I ∪ J) hgt
      -- Lower bound (m - #I) / (n - #I) ≥ p / 2 ≥ p^(1 + 0.1 ε₁).
      have hp_half : p ^ (1 + (1 : ℝ) / 10 * ε₁) ≤
          ((m - #I : ℕ) : ℝ) / ((n - #I : ℕ) : ℝ) := by
        have hp_eps : p ^ ((1 : ℝ) / 10 * ε₁) ≤ (1 : ℝ) / 2 := by
          have h1 := (inv_le_inv₀ (by positivity : (0 : ℝ) <
            ((n : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / 10 * ε₁)) (by norm_num)).mpr h2_le
          rw [← Real.inv_rpow (by positivity), inv_div] at h1
          simpa [p, one_div] using h1
        have hfrac_ge : p / 2 ≤ ((m - #I : ℕ) : ℝ) / ((n - #I : ℕ) : ℝ) := by
          have hnI_pos : (0 : ℝ) < ((n - #I : ℕ) : ℝ) := by
            have : 0 < n - #I := by omega
            exact_mod_cast this
          have h1 : (m : ℝ) / 2 ≤ ((m - #I : ℕ) : ℝ) := by
            have : m ≤ 2 * (m - #I) := by omega
            have : (m : ℝ) ≤ 2 * ((m - #I : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          have h2 : ((n - #I : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n #I
          calc p / 2 = ((m : ℝ) / 2) / (n : ℝ) := by simp only [p]; ring
            _ ≤ ((m - #I : ℕ) : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right h1 hn_pos.le
            _ ≤ ((m - #I : ℕ) : ℝ) / ((n - #I : ℕ) : ℝ) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) hnI_pos h2
        calc p ^ (1 + (1 : ℝ) / 10 * ε₁)
            = p * p ^ ((1 : ℝ) / 10 * ε₁) := by
              rw [Real.rpow_add hp_pos, Real.rpow_one]
          _ ≤ p * ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hp_eps hp_pos.le
          _ = p / 2 := by ring
          _ ≤ ((m - #I : ℕ) : ℝ) / ((n - #I : ℕ) : ℝ) := hfrac_ge
      have hA'_div : p ^ (1 + (1 : ℝ) / 10 * ε₁) * p ^ ((1 - ε₁) * (#I : ℝ)) ≤
          (#A' : ℝ) / (#A : ℝ) := by
        have h1 : ((m - #I : ℕ) : ℝ) / ((n - #I : ℕ) : ℝ) *
            ((#(A.filter (I ⊆ ·)) : ℝ) / (#A : ℝ)) ≤ (#A' : ℝ) / (#A : ℝ) := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right hfreq hA_pos.le
        have h2 : p ^ (1 + (1 : ℝ) / 10 * ε₁) * p ^ ((1 - ε₁) * (#I : ℝ)) ≤
            ((m - #I : ℕ) : ℝ) / ((n - #I : ℕ) : ℝ) *
              ((#(A.filter (I ⊆ ·)) : ℝ) / (#A : ℝ)) :=
          mul_le_mul hp_half hI_heavy (by positivity) (by positivity)
        linarith
      have hmul_strict :
          (p ^ (1 + (1 : ℝ) / 10 * ε₁) * p ^ ((1 - ε₁) * (#I : ℝ))) *
            p ^ ((1 - (21 : ℝ) / 10 * ε₁) * (#J : ℝ)) <
          (#(A.filter (insert i₀ I ∪ J ⊆ ·)) : ℝ) / (#A : ℝ) := by
        have h1 := mul_lt_mul_of_pos_left hp_J (show 0 < (#A' : ℝ) / (#A : ℝ) by positivity)
        have hcancel : (#A' : ℝ) / (#A : ℝ) *
            ((#(A.filter (insert i₀ I ∪ J ⊆ ·)) : ℝ) / (#A' : ℝ)) =
            (#(A.filter (insert i₀ I ∪ J ⊆ ·)) : ℝ) / (#A : ℝ) := by
          field_simp [hA'_pos.ne', hA_pos.ne']
        have h2 := mul_le_mul_of_nonneg_right hA'_div
          (Real.rpow_pos_of_pos hp_pos ((1 - (21 : ℝ) / 10 * ε₁) * (#J : ℝ))).le
        linarith
      have hexp_le : p ^ ((1 - ε₁) * (#(insert i₀ I ∪ J) : ℝ)) ≤
          (p ^ (1 + (1 : ℝ) / 10 * ε₁) * p ^ ((1 - ε₁) * (#I : ℝ))) *
            p ^ ((1 - (21 : ℝ) / 10 * ε₁) * (#J : ℝ)) := by
        rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos, hcard_union, hI'_card]
        push_cast
        refine Real.rpow_le_rpow_of_exponent_ge hp_pos hp_le_one ?_
        have hεJ : ε₁ ≤ ε₁ * (#J : ℝ) := le_mul_of_one_le_right hε₁0.le hJ_pos
        linarith
      linarith
  -- Apply Rao's Spread Lemma to B (uniform of size m - #I' ≤ m) and lift to translateFamily Y x'.
  have hκ_rao : (3000 / ((s : ℝ) / (n : ℝ))) * Real.log (((m - #I' : ℕ) : ℝ) / η) ≤ κ := by
    have hs_div_pos : 0 < (s : ℝ) / (n : ℝ) := div_pos (by exact_mod_cast hs1) hn_pos
    have hlog_le : Real.log (((m - #I' : ℕ) : ℝ) / η) ≤ Real.log ((m : ℝ) / η) := by
      rcases Nat.eq_zero_or_pos (m - #I') with h0 | hpos
      · rw [h0, Nat.cast_zero, zero_div, Real.log_zero]
        have hge1 : 1 ≤ (m : ℝ) / η := (one_le_div hη0).mpr (by
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          linarith)
        exact Real.log_nonneg hge1
      · refine Real.log_le_log (div_pos (by exact_mod_cast hpos) hη0) ?_
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le m #I') hη0.le
    have hinv_s : 1 / ((s : ℝ) / (n : ℝ)) ≤ ((n : ℝ) / (m : ℝ)) ^ (1 - 3 * ε₁) := by
      have h1 := (inv_le_inv₀ hs_div_pos (Real.rpow_pos_of_pos hp_pos _)).mpr hs_ge
      rw [← Real.inv_rpow hp_pos.le, show p⁻¹ = (n : ℝ) / (m : ℝ) from inv_div _ _] at h1
      simpa [one_div] using h1
    have hκ_split : κ = ((n : ℝ) / (m : ℝ)) ^ ((9 : ℝ) / 10 * ε₁) *
        ((n : ℝ) / (m : ℝ)) ^ (1 - 3 * ε₁) := by
      simp only [κ]
      rw [← Real.rpow_add (div_pos hn_pos hm_pos)]
      congr 1; ring
    have hlog_m_nn : 0 ≤ Real.log ((m : ℝ) / η) := by
      refine Real.log_nonneg ((one_le_div hη0).mpr ?_)
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      linarith
    calc (3000 / ((s : ℝ) / (n : ℝ))) * Real.log (((m - #I' : ℕ) : ℝ) / η)
        ≤ (3000 / ((s : ℝ) / (n : ℝ))) * Real.log ((m : ℝ) / η) :=
          mul_le_mul_of_nonneg_left hlog_le (div_nonneg (by norm_num) hs_div_pos.le)
      _ = (3000 * Real.log ((m : ℝ) / η)) * (1 / ((s : ℝ) / (n : ℝ))) := by ring
      _ ≤ ((n : ℝ) / (m : ℝ)) ^ ((9 : ℝ) / 10 * ε₁) * ((n : ℝ) / (m : ℝ)) ^ (1 - 3 * ε₁) :=
          mul_le_mul hrao hinv_s (div_nonneg zero_le_one hs_div_pos.le)
            (Real.rpow_pos_of_pos (div_pos hn_pos hm_pos) _).le
      _ = κ := hκ_split.symm
  have hB_sat : IsSatisfyingCount s η B :=
    rao_spread_lemma_count hs1 hsn hB_ne hB_unif hη0 hη1 hκ_rao hB_spread
  exact hB_sat.mono_family hB_sub

/-- Quantitative finite-`n` form of **Lemma (`lem:spreadify`, `depth-4.tex:308-310`)**. -/
theorem spreadify_quantitative {m s : ℕ} (hm1 : 1 ≤ m) (hmn : 2 * m ≤ n)
    (hs1 : 1 ≤ s) (hsn : s ≤ n)
    (x : BitString n) (Y : Finset (BitString n))
    {D ε₁ η : ℝ} (hε₁0 : 0 < ε₁) (hη0 : 0 < η) (hη1 : η < 1)
    (hden : (2 : ℝ) ^ (-D) ≤ (#(hammingSphere x m ∩ Y) : ℝ) / (n.choose m : ℝ))
    (hI_half : D / (ε₁ * Real.logb 2 ((n : ℝ) / (m : ℝ))) ≤ (m : ℝ) / 2)
    (h2_le : (2 : ℝ) ≤ ((n : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / 10 * ε₁))
    (hrao : 3000 * Real.log ((m : ℝ) / η) ≤ ((n : ℝ) / (m : ℝ)) ^ ((9 : ℝ) / 10 * ε₁))
    (hs_ge : ((m : ℝ) / (n : ℝ)) ^ (1 - 3 * ε₁) ≤ (s : ℝ) / (n : ℝ)) :
    ∃ x' : BitString n,
      parity n x' = true ∧
      (hammingDist x x' : ℝ) ≤ D / (ε₁ * Real.logb 2 ((n : ℝ) / (m : ℝ))) + 1 ∧
      IsSatisfyingCount s η (translateFamily Y x') := by
  classical
  set A := translateFamily (hammingSphere x m ∩ Y) x
  have hAcard : #A = #(hammingSphere x m ∩ Y) := card_translateFamily _ x
  have hAm : ∀ e ∈ A, #e = m := fun e he => by
    obtain ⟨y, hy, rfl⟩ := mem_translateFamily.mp he
    exact (mem_hammingSphere_iff_card_supportEquiv).mp (mem_inter.mp hy).1
  have hdenA : (2 : ℝ) ^ (-D) ≤ (#A : ℝ) / (n.choose m : ℝ) := by rwa [hAcard]
  have hc_pos : (0 : ℝ) < (n.choose m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by
    have h1 := (le_div_iff₀ hc_pos).mp hdenA
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (-D) * (n.choose m : ℝ) := by positivity
    linarith
  set p : ℝ := (m : ℝ) / (n : ℝ)
  -- Pick maximum-cardinality I with Pr_{e ~ A}[I ⊆ e] ≥ p^((1 - ε₁) |I|).
  let cand : Finset (Finset (Fin n)) :=
    (univ : Finset (Fin n)).powerset.filter fun I =>
      p ^ ((1 - ε₁) * (#I : ℝ)) ≤ (#(A.filter (I ⊆ ·)) : ℝ) / (#A : ℝ)
  have hcand_ne : cand.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    simp only [card_empty, Nat.cast_zero, mul_zero, Real.rpow_zero, empty_subset, filter_true,
      div_self hA_pos.ne', le_rfl]
  obtain ⟨I, hI_cand, hI_ge⟩ := Finset.exists_max_image cand Finset.card hcand_ne
  have hI_heavy : p ^ ((1 - ε₁) * (#I : ℝ)) ≤ (#(A.filter (I ⊆ ·)) : ℝ) / (#A : ℝ) :=
    (mem_filter.mp hI_cand).2
  have hI_max : ∀ K : Finset (Fin n), #I < #K →
      (#(A.filter (K ⊆ ·)) : ℝ) / (#A : ℝ) < p ^ ((1 - ε₁) * (#K : ℝ)) := by
    intro K hK
    by_contra hnot
    push Not at hnot
    have hK_cand : K ∈ cand := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ K), hnot⟩
    have := hI_ge K hK_cand
    omega
  have hI_bound : (#I : ℝ) ≤ D / (ε₁ * Real.logb 2 ((n : ℝ) / (m : ℝ))) :=
    spreadify_dist_le hm1 hmn hAm hε₁0 hdenA hI_heavy
  have hI_half_nat : 2 * #I ≤ m := by
    have : 2 * (#I : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  -- Adjust parity by flipping at most one coordinate i₀ ∈ Iᶜ maximizing frequency.
  set x'' : BitString n := x + supportEquiv.symm I
  by_cases hpar : parity n x'' = true
  · refine ⟨x'', hpar, ?_, ?_⟩
    · rw [hammingDist_add_supportEquiv]
      linarith
    · exact spreadify_satisfying_count hm1 hmn hs1 hsn hε₁0 hη0 hη1 hI_half_nat
        hI_heavy hI_max (Or.inl rfl) h2_le hrao hs_ge
  · have hIc_ne : Iᶜ.Nonempty := by
      have : 0 < #Iᶜ := by rw [card_compl, Fintype.card_fin]; omega
      exact card_pos.mp this
    set A_I := A.filter (I ⊆ ·)
    obtain ⟨i₀, hi₀_mem, hi₀_max⟩ :=
      Finset.exists_max_image Iᶜ (fun i => #(A_I.filter (i ∈ ·))) hIc_ne
    have hi₀_not : i₀ ∉ I := mem_compl.mp hi₀_mem
    -- Double-counting average over i ∈ Iᶜ gives #(A_I.filter (i₀ ∈ ·)) ≥ (m - #I)/(n - #I) * #A_I.
    have hsum_deg : ∑ i ∈ Iᶜ, #(A_I.filter (i ∈ ·)) = #A_I * (m - #I) := by
      have h1 : ∀ i ∈ Iᶜ, #(A_I.filter (i ∈ ·)) = ∑ e ∈ A_I, if i ∈ e then 1 else 0 :=
        fun i _ => Finset.card_filter _ _
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have h2 : ∀ e ∈ A_I, (∑ i ∈ Iᶜ, if i ∈ e then 1 else 0) = m - #I := fun e he => by
        rw [← Finset.card_filter]
        have heq : Iᶜ.filter (· ∈ e) = e \ I := by
          ext j; simp [mem_filter, mem_compl, mem_sdiff, and_comm]
        rw [heq, card_sdiff_of_subset (mem_filter.mp he).2, hAm e (mem_filter.mp he).1]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
    have hfreq_nat : #A_I * (m - #I) ≤ (n - #I) * #(A_I.filter (i₀ ∈ ·)) := by
      have hcard_Ic : #Iᶜ = n - #I := by rw [card_compl, Fintype.card_fin]
      calc #A_I * (m - #I)
          = ∑ i ∈ Iᶜ, #(A_I.filter (i ∈ ·)) := hsum_deg.symm
        _ ≤ ∑ _i ∈ Iᶜ, #(A_I.filter (i₀ ∈ ·)) := Finset.sum_le_sum hi₀_max
        _ = (n - #I) * #(A_I.filter (i₀ ∈ ·)) := by
            rw [Finset.sum_const, hcard_Ic, smul_eq_mul]
    have hfilt_ins : A_I.filter (i₀ ∈ ·) = A.filter (insert i₀ I ⊆ ·) := by
      ext e
      simp only [A_I, mem_filter, insert_subset_iff]
      tauto
    have hfreq : ((m - #I : ℕ) : ℝ) / ((n - #I : ℕ) : ℝ) * (#(A.filter (I ⊆ ·)) : ℝ) ≤
        (#(A.filter (insert i₀ I ⊆ ·)) : ℝ) := by
      have hnI_pos : (0 : ℝ) < ((n - #I : ℕ) : ℝ) := by
        have : 0 < n - #I := by omega
        exact_mod_cast this
      rw [← hfilt_ins, div_mul_eq_mul_div, div_le_iff₀ hnI_pos]
      have hnat_r : (#A_I : ℝ) * ((m - #I : ℕ) : ℝ) ≤
          ((n - #I : ℕ) : ℝ) * (#(A_I.filter (i₀ ∈ ·)) : ℝ) := by exact_mod_cast hfreq_nat
      linarith
    set x' : BitString n := x + supportEquiv.symm (insert i₀ I)
    have hpar' : parity n x' = true := by
      have hflip := parity_add_supportEquiv_insert x I hi₀_not
      cases hx'' : parity n x'' <;> simp_all [x', x'']
    refine ⟨x', hpar', ?_, ?_⟩
    · rw [hammingDist_add_supportEquiv, card_insert_of_notMem hi₀_not, Nat.cast_add, Nat.cast_one]
      linarith
    · exact spreadify_satisfying_count hm1 hmn hs1 hsn hε₁0 hη0 hη1 hI_half_nat
        hI_heavy hI_max (Or.inr ⟨i₀, hi₀_not, rfl, hfreq⟩) h2_le hrao hs_ge

/-- Elementary polynomial-beats-log bound: for any `c > 0`, `log x ≤ (1 / c) * x ^ c` for `x > 0`.
-/
private theorem log_le_rpow_div {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Real.log x ≤ x ^ c / c := by
  have h1 : Real.log (x ^ c) ≤ x ^ c - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx c)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hc]
  linarith

/-- Helper: if `n ≥ 512` and `(2 * B ^ (1 / α)) ^ 3 ≤ n` with `B ≥ 1`, `α > 0`, then
`B ≤ (⌊n^(1/3)⌋₊ : ℝ) ^ α`. -/
private theorem rpow_ge_of_floor_cbrt {n : ℕ} (hn : 512 ≤ n) {B α : ℝ} (hB : 1 ≤ B) (hα : 0 < α)
    (hnB : (2 * B ^ (1 / α)) ^ (3 : ℕ) ≤ (n : ℝ)) :
    B ≤ ((⌊(n : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℕ) : ℝ) ^ α := by
  have hbase_nn : 0 ≤ 2 * B ^ (1 / α) := by positivity
  have hcbrt : 2 * B ^ (1 / α) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 := Real.rpow_le_rpow (by positivity) hnB (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn] at h1
    norm_num at h1
    simpa [one_div] using h1
  have hn8 : (8 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : (8 : ℝ) ^ (3 : ℕ) ≤ (n : ℝ) := by exact_mod_cast (show 512 ≤ n from hn)
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2
    exact h2
  have hm8 : 8 ≤ ⌊(n : ℝ) ^ ((1 : ℝ) / 3)⌋₊ := Nat.le_floor hn8
  have hm_half : (n : ℝ) ^ ((1 : ℝ) / 3) / 2 ≤ ((⌊(n : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℕ) : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ ((1 : ℝ) / 3))
    have hm8_r : (8 : ℝ) ≤ ((⌊(n : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℕ) : ℝ) := by exact_mod_cast hm8
    linarith
  have hm_ge : B ^ (1 / α) ≤ ((⌊(n : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℕ) : ℝ) := by linarith
  have hpow := Real.rpow_le_rpow (by positivity) hm_ge hα.le
  rw [← Real.rpow_mul (by linarith : 0 ≤ B), one_div_mul_cancel hα.ne', Real.rpow_one] at hpow
  exact hpow

/-- **Lemma (`lem:spreadify`, `depth-4.tex:308-310`)**: for any constants `0 < γ < 1`, `0 < δ < 2`,
and `0 < η < 1`, there exists `N` such that for all `n ≥ N` (with `m = ⌊n^(1/3)⌋₊`), whenever
`|S_m(x) ∩ Y| / (n choose m) ≥ 2^(-m^(1 - γ))`, there exists `x' ∈ parity⁻¹(true)` with
`dist(x, x') ≤ m^(1 - γ)` such that `Y - x'` is `(m^(1 + δ) / n, η)`-satisfying. -/
theorem spreadify {γ δ η : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ2 : δ < 2)
    (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ N : ℕ, ∀ n ≥ N,
      let m : ℕ := ⌊(n : ℝ) ^ ((1 : ℝ) / 3)⌋₊
      ∀ (x : BitString n) (Y : Finset (BitString n)),
        (2 : ℝ) ^ (-((m : ℝ) ^ (1 - γ))) ≤
          (#(hammingSphere x m ∩ Y) : ℝ) / (n.choose m : ℝ) →
        ∃ x' : BitString n,
          parity n x' = true ∧
          (hammingDist x x' : ℝ) ≤ (m : ℝ) ^ (1 - γ) ∧
          IsSatisfying ((m : ℝ) ^ (1 + δ) / (n : ℝ)) η (translateFamily Y x') := by
  -- Choose a small positive constant ε₁ = min (1 / 10) (δ / 10).
  set ε₁ : ℝ := min ((1 : ℝ) / 10) (δ / 10)
  have hε₁0 : 0 < ε₁ := lt_min (by norm_num) (by positivity)
  have hε₁_le1 : ε₁ ≤ (1 : ℝ) / 10 := min_le_left _ _
  have hε₁_leδ : ε₁ ≤ δ / 10 := min_le_right _ _
  have hδ_gap : 0 < δ - 9 * ε₁ := by linarith
  -- Choose an explicit threshold N large enough for all finite inequalities.
  let c₀ : ℝ := (1 : ℝ) / 20 * ε₁
  have hc₀ : 0 < c₀ := by positivity
  let M₁ : ℕ := ⌈((2 : ℝ) ^ (1 / c₀))⌉₊
  let M₂ : ℕ := ⌈((6000 / c₀ + 6000 * Real.log (1 / η) + 4) ^ (1 / c₀))⌉₊
  let M₃ : ℕ := ⌈((2 : ℝ) ^ (6 / ε₁))⌉₊
  let M₄ : ℕ := ⌈((2 * (2 : ℝ) ^ (1 / γ)) ^ (3 : ℕ))⌉₊
  let M₅ : ℕ := ⌈((2 * (4 : ℝ) ^ (1 / (1 - γ))) ^ (3 : ℕ))⌉₊
  let M₆ : ℕ := ⌈((2 * (2 : ℝ) ^ (1 / (δ - 9 * ε₁))) ^ (3 : ℕ))⌉₊
  let N : ℕ := max (max (max M₁ M₂) (max M₃ M₄)) (max M₅ M₆) + 512
  refine ⟨N, fun n hn x Y hden => ?_⟩
  set m : ℕ := ⌊(n : ℝ) ^ ((1 : ℝ) / 3)⌋₊
  have hn512 : 512 ≤ n := by omega
  have hn64 : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 64 ≤ n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  -- Basic bounds on m = ⌊n^(1/3)⌋₊: n^(1/3) / 2 ≤ m ≤ n^(1/3) and 8 ≤ m, 2*m ≤ n.
  have hn13_ge8 : (8 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : (8 : ℝ) ^ (3 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn512
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h2
    norm_num at h2
    exact h2
  have hm_ge8 : 8 ≤ m := Nat.le_floor hn13_ge8
  have hm1 : 1 ≤ m := by omega
  have hm_le : (m : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
  have hm_ge_half : (n : ℝ) ^ ((1 : ℝ) / 3) / 2 ≤ (m : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ ((1 : ℝ) / 3))
    have hm8_r : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge8
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hnm_ge_n23 : (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    calc (n : ℝ) ^ ((2 : ℝ) / 3) * (m : ℝ)
        ≤ (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left hm_le (by positivity)
      _ = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
  have h2m_le_n : 2 * m ≤ n := by
    have h1 : (2 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
      have hsq : (8 : ℝ) ^ (2 : ℕ) ≤ ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hn13_ge8 2
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 3)), ← Real.rpow_mul hn_pos.le] at hsq
      norm_num at hsq
      linarith
    have h2 : 2 * (m : ℝ) ≤ (n : ℝ) := by
      have := (le_div_iff₀ hm_pos).mp (h1.trans hnm_ge_n23)
      linarith
    exact_mod_cast h2
  -- Key lower bound on log₂(n / m): ≥ (2/3) log₂ n ≥ 4 / ε₁.
  have hlog_nm_ge : 4 / ε₁ ≤ Real.logb 2 ((n : ℝ) / (m : ℝ)) := by
    have hnM3 : (2 : ℝ) ^ (6 / ε₁) ≤ (n : ℝ) := by
      have h1 : M₃ ≤ n := by omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hlogn : 6 / ε₁ ≤ Real.logb 2 (n : ℝ) := by
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hnM3
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h1
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hnm_ge_n23
    rw [Real.logb_rpow_eq_mul_logb_of_pos hn_pos] at h1
    have h46 : (4 : ℝ) / ε₁ = (2 : ℝ) / 3 * (6 / ε₁) := by ring
    linarith
  have hεlog_ge4 : 4 ≤ ε₁ * Real.logb 2 ((n : ℝ) / (m : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hlog_nm_ge hε₁0.le
    rwa [mul_div_cancel₀ _ hε₁0.ne'] at this
  have hmγ_ge2 : (2 : ℝ) ≤ (m : ℝ) ^ γ :=
    rpow_ge_of_floor_cbrt hn512 (by norm_num) hγ0
      ((Nat.le_ceil _).trans (by exact_mod_cast (show M₄ ≤ n by omega)))
  have hm1γ_ge4 : (4 : ℝ) ≤ (m : ℝ) ^ (1 - γ) :=
    rpow_ge_of_floor_cbrt hn512 (by norm_num) (by linarith)
      ((Nat.le_ceil _).trans (by exact_mod_cast (show M₅ ≤ n by omega)))
  have hm_gap_ge2 : (2 : ℝ) ≤ (m : ℝ) ^ (δ - 9 * ε₁) :=
    rpow_ge_of_floor_cbrt hn512 (by norm_num) hδ_gap
      ((Nat.le_ceil _).trans (by exact_mod_cast (show M₆ ≤ n by omega)))
  have hm_pow_half : (m : ℝ) ^ (1 - γ) ≤ (m : ℝ) / 2 := by
    have hsplit : (m : ℝ) ^ (1 - γ) * (m : ℝ) ^ γ = (m : ℝ) := by
      rw [← Real.rpow_add hm_pos]; ring_nf; exact Real.rpow_one _
    have h2 : (m : ℝ) ^ (1 - γ) * 2 ≤ (m : ℝ) := by
      calc (m : ℝ) ^ (1 - γ) * 2
          ≤ (m : ℝ) ^ (1 - γ) * (m : ℝ) ^ γ :=
            mul_le_mul_of_nonneg_left hmγ_ge2 (by positivity)
        _ = (m : ℝ) := hsplit
    linarith
  -- Target p_sat = m^(1 + δ) / n and s = ⌊p_sat * n⌋₊ = ⌊m^(1 + δ)⌋₊.
  set p_sat : ℝ := (m : ℝ) ^ (1 + δ) / (n : ℝ)
  set s : ℕ := ⌊p_sat * (n : ℝ)⌋₊
  have hs_eq : s = ⌊(m : ℝ) ^ (1 + δ)⌋₊ := by
    simp only [s, p_sat, div_mul_cancel₀ _ hn_pos.ne']
  have hm1δ_ge2 : (2 : ℝ) ≤ (m : ℝ) ^ (1 + δ) := by
    calc (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
      _ = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (m : ℝ) ^ (1 + δ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by linarith)
  have hs1 : 1 ≤ s := by
    rw [hs_eq]
    exact Nat.le_floor (by norm_num; linarith)
  have hsn : s ≤ n := by
    rw [hs_eq]
    have hle : (m : ℝ) ^ (1 + δ) ≤ (n : ℝ) := by
      calc (m : ℝ) ^ (1 + δ)
          ≤ ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ (1 + δ) :=
            Real.rpow_le_rpow hm_pos.le hm_le (by linarith)
        _ = (n : ℝ) ^ ((1 + δ) / 3) := by rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
        _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = (n : ℝ) := Real.rpow_one _
    have hfl : (⌊(m : ℝ) ^ (1 + δ)⌋₊ : ℝ) ≤ (n : ℝ) := (Nat.floor_le (by positivity)).trans hle
    exact_mod_cast hfl
  have hI_half : (m : ℝ) ^ (1 - γ) / (ε₁ * Real.logb 2 ((n : ℝ) / (m : ℝ))) ≤ (m : ℝ) / 2 := by
    have h1 : (m : ℝ) ^ (1 - γ) / (ε₁ * Real.logb 2 ((n : ℝ) / (m : ℝ))) ≤
        (m : ℝ) ^ (1 - γ) / 4 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hεlog_ge4
    linarith
  have hn_c₀_ge2 : (2 : ℝ) ≤ (n : ℝ) ^ c₀ := by
    have hnM1 : (2 : ℝ) ^ (1 / c₀) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show M₁ ≤ n by omega))
    have h1 := Real.rpow_le_rpow (by positivity) hnM1 hc₀.le
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hc₀.ne', Real.rpow_one] at h1
    exact h1
  have h2_le : (2 : ℝ) ≤ ((n : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / 10 * ε₁) := by
    have h1 : (n : ℝ) ^ c₀ ≤ ((n : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / 10 * ε₁) := by
      calc (n : ℝ) ^ c₀
          ≤ (n : ℝ) ^ ((2 : ℝ) / 3 * ((1 : ℝ) / 10 * ε₁)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp only [c₀]; linarith)
        _ = ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ ((1 : ℝ) / 10 * ε₁) :=
            Real.rpow_mul hn_pos.le _ _
        _ ≤ ((n : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / 10 * ε₁) :=
            Real.rpow_le_rpow (by positivity) hnm_ge_n23 (by positivity)
    linarith
  have hrao : 3000 * Real.log ((m : ℝ) / η) ≤ ((n : ℝ) / (m : ℝ)) ^ ((9 : ℝ) / 10 * ε₁) := by
    have hlog_m : Real.log ((m : ℝ) / η) ≤ (n : ℝ) ^ c₀ / c₀ + Real.log (1 / η) := by
      have hsplit : Real.log ((m : ℝ) / η) = Real.log (m : ℝ) + Real.log (1 / η) := by
        rw [show (m : ℝ) / η = (m : ℝ) * (1 / η) by ring,
          Real.log_mul hm_pos.ne' (by positivity)]
      have hm_le_n : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m ≤ n by omega)
      have h1 : Real.log (m : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hm_pos hm_le_n
      have h2 := log_le_rpow_div hn_pos hc₀
      linarith
    have hn_c₀_big : 6000 / c₀ + 6000 * Real.log (1 / η) + 4 ≤ (n : ℝ) ^ c₀ := by
      have hbase_nn : 0 ≤ 6000 / c₀ + 6000 * Real.log (1 / η) + 4 := by
        have : 0 ≤ Real.log (1 / η) := Real.log_nonneg ((one_le_div hη0).mpr hη1.le)
        positivity
      have hnM2 : (6000 / c₀ + 6000 * Real.log (1 / η) + 4) ^ (1 / c₀) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (show M₂ ≤ n by omega))
      have h1 := Real.rpow_le_rpow (by positivity) hnM2 hc₀.le
      rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hc₀.ne', Real.rpow_one] at h1
      exact h1
    have hsq_le : ((n : ℝ) ^ c₀) * ((n : ℝ) ^ c₀) ≤
        ((n : ℝ) / (m : ℝ)) ^ ((9 : ℝ) / 10 * ε₁) := by
      rw [← Real.rpow_add hn_pos]
      calc (n : ℝ) ^ (c₀ + c₀)
          ≤ (n : ℝ) ^ ((2 : ℝ) / 3 * ((9 : ℝ) / 10 * ε₁)) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp only [c₀]; linarith)
        _ = ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ ((9 : ℝ) / 10 * ε₁) :=
            Real.rpow_mul hn_pos.le _ _
        _ ≤ ((n : ℝ) / (m : ℝ)) ^ ((9 : ℝ) / 10 * ε₁) :=
            Real.rpow_le_rpow (by positivity) hnm_ge_n23 (by positivity)
    have hlogη_nn : 0 ≤ Real.log (1 / η) := Real.log_nonneg ((one_le_div hη0).mpr hη1.le)
    have hstep1 : 3000 * Real.log ((m : ℝ) / η) ≤
        (6000 / c₀ + 6000 * Real.log (1 / η) + 4) * (n : ℝ) ^ c₀ := by
      have h1 : 3000 * ((n : ℝ) ^ c₀ / c₀ + Real.log (1 / η)) ≤
          (6000 / c₀ + 6000 * Real.log (1 / η) + 4) * (n : ℝ) ^ c₀ := by
        have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ c₀ := by linarith
        have ha : 3000 * ((n : ℝ) ^ c₀ / c₀) ≤ (6000 / c₀) * (n : ℝ) ^ c₀ := by
          have h36 : (3000 : ℝ) / c₀ ≤ 6000 / c₀ :=
            div_le_div_of_nonneg_right (by norm_num) hc₀.le
          have heq : 3000 * ((n : ℝ) ^ c₀ / c₀) = (3000 / c₀) * (n : ℝ) ^ c₀ := by ring
          rw [heq]
          exact mul_le_mul_of_nonneg_right h36 (by positivity)
        have hb : 3000 * Real.log (1 / η) ≤ (6000 * Real.log (1 / η)) * (n : ℝ) ^ c₀ :=
          calc 3000 * Real.log (1 / η)
              ≤ 6000 * Real.log (1 / η) := by linarith
            _ = (6000 * Real.log (1 / η)) * 1 := (mul_one _).symm
            _ ≤ (6000 * Real.log (1 / η)) * (n : ℝ) ^ c₀ :=
                mul_le_mul_of_nonneg_left hge1 (by positivity)
        have hc : (0 : ℝ) ≤ 4 * (n : ℝ) ^ c₀ := by positivity
        have hexp : (6000 / c₀ + 6000 * Real.log (1 / η) + 4) * (n : ℝ) ^ c₀ =
            (6000 / c₀) * (n : ℝ) ^ c₀ + (6000 * Real.log (1 / η)) * (n : ℝ) ^ c₀ +
              4 * (n : ℝ) ^ c₀ := by ring
        linarith
      linarith
    have hstep2 : (6000 / c₀ + 6000 * Real.log (1 / η) + 4) * (n : ℝ) ^ c₀ ≤
        ((n : ℝ) ^ c₀) * ((n : ℝ) ^ c₀) :=
      mul_le_mul_of_nonneg_right hn_c₀_big (by positivity)
    linarith
  have hs_ge : ((m : ℝ) / (n : ℝ)) ^ (1 - 3 * ε₁) ≤ (s : ℝ) / (n : ℝ) := by
    have hnm_le_m3 : (n : ℝ) / (m : ℝ) ≤ (m : ℝ) ^ (3 : ℕ) := by
      have h1 : (n : ℝ) ≤ (2 * (m : ℝ)) ^ (3 : ℕ) := by
        have hc := pow_le_pow_left₀ (by positivity) (show (n : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 * (m : ℝ) by
          linarith) 3
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le] at hc
        norm_num at hc
        exact hc
      have h8m : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge8
      have h2 : (n : ℝ) ≤ (m : ℝ) ^ (4 : ℕ) := by
        calc (n : ℝ) ≤ (2 * (m : ℝ)) ^ (3 : ℕ) := h1
          _ = 8 * (m : ℝ) ^ (3 : ℕ) := by ring
          _ ≤ (m : ℝ) * (m : ℝ) ^ (3 : ℕ) := mul_le_mul_of_nonneg_right h8m (by positivity)
          _ = (m : ℝ) ^ (4 : ℕ) := by ring
      rw [div_le_iff₀ hm_pos]
      linarith
    have hpow_le : ((m : ℝ) / (n : ℝ)) ^ (1 - 3 * ε₁) ≤ (m : ℝ) ^ (1 + 9 * ε₁) / (n : ℝ) := by
      have hrew : ((m : ℝ) / (n : ℝ)) ^ (1 - 3 * ε₁) =
          ((m : ℝ) / (n : ℝ)) * ((n : ℝ) / (m : ℝ)) ^ (3 * ε₁) := by
        rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_one,
          Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
      rw [hrew, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      calc (m : ℝ) * ((n : ℝ) / (m : ℝ)) ^ (3 * ε₁)
          ≤ (m : ℝ) * ((m : ℝ) ^ (3 : ℕ)) ^ (3 * ε₁) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hnm_le_m3 (by positivity)) hm_pos.le
        _ = (m : ℝ) * (m : ℝ) ^ (9 * ε₁) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; congr 2; ring
        _ = (m : ℝ) ^ (1 + 9 * ε₁) := by
            rw [Real.rpow_add hm_pos, Real.rpow_one]
    have hm_le_s : (m : ℝ) ^ (1 + 9 * ε₁) ≤ (s : ℝ) := by
      have hhalf_s : (m : ℝ) ^ (1 + δ) / 2 ≤ (s : ℝ) := by
        rw [hs_eq]
        have hlt := Nat.lt_floor_add_one ((m : ℝ) ^ (1 + δ))
        linarith
      have hmul : (m : ℝ) ^ (1 + 9 * ε₁) * 2 ≤ (m : ℝ) ^ (1 + δ) := by
        calc (m : ℝ) ^ (1 + 9 * ε₁) * 2
            ≤ (m : ℝ) ^ (1 + 9 * ε₁) * (m : ℝ) ^ (δ - 9 * ε₁) :=
              mul_le_mul_of_nonneg_left hm_gap_ge2 (by positivity)
          _ = (m : ℝ) ^ (1 + δ) := by rw [← Real.rpow_add hm_pos]; congr 1; ring
      linarith
    exact hpow_le.trans (div_le_div_of_nonneg_right hm_le_s hn_pos.le)
  obtain ⟨x', hpar', hdist', hsat'⟩ :=
    spreadify_quantitative hm1 h2m_le_n hs1 hsn x Y hε₁0 hη0 hη1 hden hI_half h2_le hrao hs_ge
  refine ⟨x', hpar', ?_, isSatisfying_iff.mpr hsat'⟩
  have hdiv4 : (m : ℝ) ^ (1 - γ) / (ε₁ * Real.logb 2 ((n : ℝ) / (m : ℝ))) ≤
      (m : ℝ) ^ (1 - γ) / 4 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hεlog_ge4
  linarith

end SpreadifyProof

end Papers.arxiv_2304_02555
