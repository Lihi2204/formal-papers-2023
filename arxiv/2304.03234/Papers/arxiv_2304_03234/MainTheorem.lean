module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jop Briët, Davi Castro-Silva, "On the
   Threshold for Szemerédi's Theorem with Random Differences", arXiv:2304.03234 (v2),
   https://arxiv.org/abs/2304.03234v2, DOI: https://doi.org/10.37236/12415. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03234.MainEven
public import Papers.arxiv_2304_03234.MainOddBound

import PaperLib.Combinatorics.Additive.CoprimeProgressionRemoval
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Threshold Theorem for Finite Abelian Groups

Formalizes Theorem `thm:main` of Briët–Castro-Silva (`arXiv:2304.03234v2`, Section 1) under
standard Lean axioms, combining the symmetrization and sign-average reductions from `Reduction`
with the even-length (`MainEven`) and odd-length (`MainOddBound`) bounds:

1. **Unified parity dispatch** (`bound_of_symm_large`): combines `even_card_bound_of_xorFormNonzero`
   (when `t + 1 = 2 * r`, `r ≥ 2`) and `odd_card_bound_of_xorForm` (when `t + 1 = 2 * r + 1`,
   `r ≥ 1`), upgrading `(log |G|) ^ (2 * r + 1)` to `(log |G|) ^ (2 * t + 3)` when `t + 1` is
   even and `3 ≤ |G|`.
2. **Main group threshold bound** (`critical_size_bound`): proves
   `m^*_{t, ε}(G) ≤ C(t, ε) * (log |G|) ^ (2 * t + 3) * |G| ^ (1 - 2 / (t + 1))`
   for every `t ≥ 2`, `ε > 0`, and finite additive abelian group `G` of order `|G| ≥ 2` coprime
   to `t!`.
3. **Nontrivial-difference version** (`criticalSizeNontrivial_spec_of_large`,
   `critical_size_nontrivial_bound`): establishes `1 / 2` probability attainment and the same
   asymptotic threshold bound for `IsNontrivialIntersective` (`d ≠ 0`) for all sufficiently large
   groups (`|G| ≥ N₀(t, ε)`).

## Main declarations

* `bound_of_symm_large`: parity-uniform threshold bound from a symmetrized discrepancy lower bound.
* `criticalSizeNontrivial_spec_of_large`: `criticalSizeNontrivial G t ε ≤ |G|` and probability
  `≥ 1 / 2` for sufficiently large finite abelian groups.
* `critical_size_bound`: main threshold upper bound (`thm:main`) for `|G| ≥ 2` coprime to `t!`.
* `critical_size_nontrivial_bound`: nontrivial-difference threshold attainment and upper bound for
  large groups.

## Source correspondence

* Jop Briët and Davi Castro-Silva, *On the Threshold for Szemerédi's Theorem with Random
  Differences*, `arXiv:2304.03234v2` (`random_szemeredi.tex`): Section 1 (`thm:main`, pp. 3,
  lines 271–277) and Section 3 (pp. 8–16).

## Formalization Notes

* For `|G| = 1`, `gcd(1, t!) = 1` and `m^* = 1` while `log 1 = 0`, so `2 ≤ |G|` is required in
  `critical_size_bound` (witnessed by `thm_main_card_one_counterexample`).
* Under `IsNontrivialIntersective` (`d ≠ 0`), small groups such as `ZMod 3` at `t = 2, ε = 2/3`
  admit no nontrivial intersective subsets (witnessed by
  `thm_main_nontrivial_zmod_three_counterexample`), so `critical_size_nontrivial_bound` includes a
  threshold `N₀(t, ε) ≤ |G|`.
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2304_03234

/-! ### Arithmetic and Log Helpers -/

private lemma one_le_log_of_three_le {N : ℕ} (hN3 : 3 ≤ N) : 1 ≤ Real.log (N : ℝ) := by
  have h1 : Real.exp 1 ≤ (N : ℝ) := by
    have hexp : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hN_real : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
    linarith
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) h1

private lemma three_le_of_two_le_coprime_factorial {N t : ℕ} (ht : 2 ≤ t) (hN2 : 2 ≤ N)
    (hcop : Nat.Coprime N t.factorial) : 3 ≤ N := by
  have h2dvd : 2 ∣ t.factorial := Nat.dvd_factorial (by norm_num) ht
  have hcop2 : Nat.Coprime N 2 := hcop.coprime_dvd_right h2dvd
  have hne2 : N ≠ 2 := by
    intro hEq
    subst hEq
    norm_num at hcop2
  omega

private lemma one_le_rpow_one_sub {N t : ℕ} (ht : 2 ≤ t) (hN1 : 1 ≤ N) :
    1 ≤ (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) := by
  have hN1_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have ht3 : (3 : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ t + 1)
  have hdiv : 2 / ((t : ℝ) + 1) ≤ 2 / 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht3
  exact Real.one_le_rpow hN1_real (by linarith)

private lemma prod_fin_eq_of_eq {k₁ k₂ : ℕ} (hk : k₁ = k₂) (f : ℕ → ℝ) :
    (∏ ℓ : Fin k₁, f (ℓ : ℕ)) = ∏ ℓ : Fin k₂, f (ℓ : ℕ) := by
  subst hk
  rfl

/-! ### Parity-Uniform Bound from Symmetrization -/

/-- **Parity-uniform bound from symmetrized discrepancy**: for `t ≥ 2` and `c_symm > 0`, there
exist `C > 0` and `N₀ ≥ 8` such that in any finite abelian group `G` of order `N ≥ N₀` coprime
to `t!`, any `1 ≤ m ≤ N` satisfying the symmetrized `|·|` average lower bound `c_symm` obeys
`m ≤ C * (log N) ^ (2 * t + 3) * N ^ (1 - 2 / (t + 1))`. -/
theorem bound_of_symm_large.{u} {t : ℕ} (ht : 2 ≤ t) (c_symm : ℝ) (hc_symm : 0 < c_symm) :
    ∃ C > 0, ∃ N₀ : ℕ, 8 ≤ N₀ ∧
      ∀ {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G],
        N₀ ≤ Fintype.card G →
        Nat.Coprime (Fintype.card G) t.factorial →
        ∀ {m : ℕ}, 1 ≤ m → m ≤ Fintype.card G →
        c_symm ≤ ((Fintype.card G : ℝ) ^ m * (2 : ℝ) ^ m)⁻¹ *
          ∑ D : Fin m → G, ∑ σ : Fin m → Bool,
            (Finset.univ : Finset (Finset G)).sup' ⟨∅, Finset.mem_univ _⟩
              (fun A ↦ |((m : ℝ) * (Fintype.card G : ℝ))⁻¹ *
                ∑ i : Fin m, ∑ x : G, (if σ i then (1 : ℝ) else -1) *
                  ∏ ℓ : Fin (t + 1), if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0|) →
        (m : ℝ) ≤ C * (Real.log (Fintype.card G : ℝ)) ^ (2 * t + 3) *
          (Fintype.card G : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) := by
  rcases Nat.even_or_odd (t + 1) with ⟨r, hr_sum⟩ | ⟨r, hr_sum⟩
  · have h2r : t + 1 = 2 * r := by omega
    have hr2 : 2 ≤ r := by omega
    have ht_eq : 2 * r - 1 = t := by omega
    obtain ⟨C, hC, N₀, hN₀8, hbound⟩ :=
      even_card_bound_of_xorFormNonzero.{u} r hr2 (c_symm / 2) (half_pos hc_symm)
    let N₁ : ℕ := max N₀ (Nat.ceil (2 / c_symm))
    refine ⟨C, hC, N₁, hN₀8.trans (le_max_left _ _), ?_⟩
    intro G _ _ _ hN₁ hcop m hm1 _hmN hsymm
    have hN₀ : N₀ ≤ Fintype.card G := (le_max_left _ _).trans hN₁
    have hN_ceil : Nat.ceil (2 / c_symm) ≤ Fintype.card G := (le_max_right _ _).trans hN₁
    have hG_bound : 4 / (2 * c_symm) ≤ (Fintype.card G : ℝ) := by
      have h1 : 2 / c_symm ≤ (Fintype.card G : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hN_ceil)
      linarith [show 4 / (2 * c_symm) = 2 / c_symm by ring]
    have hsymm' :
        (2 * c_symm) / 2 ≤ ((Fintype.card G : ℝ) ^ m * (2 : ℝ) ^ m)⁻¹ *
          ∑ D : Fin m → G, ∑ σ : Fin m → Bool,
            (Finset.univ : Finset (Finset G)).sup' ⟨∅, Finset.mem_univ _⟩
              (fun A ↦ |((m : ℝ) * (Fintype.card G : ℝ))⁻¹ *
                ∑ i : Fin m, ∑ x : G, (if σ i then (1 : ℝ) else -1) *
                  ∏ ℓ : Fin (2 * r), if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0|) := by
      have hrew : ∀ (D : Fin m → G) (σ : Fin m → Bool) (A : Finset G),
          (∑ i : Fin m, ∑ x : G, (if σ i then (1 : ℝ) else -1) *
            ∏ ℓ : Fin (t + 1), if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0) =
          (∑ i : Fin m, ∑ x : G, (if σ i then (1 : ℝ) else -1) *
            ∏ ℓ : Fin (2 * r), if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0) :=
        fun D σ A ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦
          congrArg _ (prod_fin_eq_of_eq h2r (fun ℓ ↦ if x + ℓ • D i ∈ A then (1 : ℝ) else 0))
      rw [show (2 * c_symm) / 2 = c_symm by ring]
      simpa only [hrew] using hsymm
    have hxor := xorFormNonzero_ge_of_symm (by omega : 3 ≤ 2 * r) hm1
      (by simpa only [show 2 * r - 1 = t by omega] using hcop) (by positivity : 0 < 2 * c_symm)
      hG_bound hsymm'
    have hxor' :
        c_symm / 2 ≤ ((Fintype.card G : ℝ) ^ m * (2 : ℝ) ^ m)⁻¹ *
          ∑ D : Fin m → G, ∑ σ : Fin m → Bool,
            (Finset.univ : Finset (G → Bool)).sup' ⟨fun _ ↦ true, Finset.mem_univ _⟩
              (fun Z ↦ |xorFormNonzero (2 * r) D σ Z|) := by
      simpa only [show (2 * c_symm) / 4 = c_symm / 2 by ring] using hxor
    have hm_le := hbound hN₀ (ht_eq ▸ hcop) hm1 hxor'
    have hN8 : 8 ≤ Fintype.card G := hN₀8.trans hN₀
    have hlog_ge1 : 1 ≤ Real.log (Fintype.card G : ℝ) := one_le_log_of_three_le (by omega)
    have hlog_pow :
        (Real.log (Fintype.card G : ℝ)) ^ (2 * r + 1) ≤
          (Real.log (Fintype.card G : ℝ)) ^ (2 * t + 3) :=
      pow_le_pow_right₀ hlog_ge1 (by omega : 2 * r + 1 ≤ 2 * t + 3)
    have hcast_t : ((2 * r : ℕ) : ℝ) = (t : ℝ) + 1 := by exact_mod_cast h2r.symm
    have hrpow_nn : 0 ≤ (Fintype.card G : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc
      (m : ℝ)
        ≤ C * (Real.log (Fintype.card G : ℝ)) ^ (2 * r + 1) *
            (Fintype.card G : ℝ) ^ (1 - 2 / ((2 * r : ℕ) : ℝ)) := hm_le
      _ = C * (Real.log (Fintype.card G : ℝ)) ^ (2 * r + 1) *
            (Fintype.card G : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) := by rw [hcast_t]
      _ ≤ C * (Real.log (Fintype.card G : ℝ)) ^ (2 * t + 3) *
            (Fintype.card G : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog_pow hC.le) hrpow_nn
  · have h2r1 : t + 1 = 2 * r + 1 := by omega
    have hr1 : 1 ≤ r := by omega
    have ht_eq : 2 * r = t := by omega
    obtain ⟨C, hC, N₀, hN₀8, hbound⟩ :=
      odd_card_bound_of_xorForm.{u} r hr1 (c_symm / 4) (by positivity)
    let N₁ : ℕ := max N₀ (Nat.ceil (4 / c_symm))
    refine ⟨C, hC, N₁, hN₀8.trans (le_max_left _ _), ?_⟩
    intro G _ _ _ hN₁ hcop m hm1 hmN hsymm
    have hN₀ : N₀ ≤ Fintype.card G := (le_max_left _ _).trans hN₁
    have hN_ceil : Nat.ceil (4 / c_symm) ≤ Fintype.card G := (le_max_right _ _).trans hN₁
    have hG_bound : 8 / (2 * c_symm) ≤ (Fintype.card G : ℝ) := by
      have h1 : 4 / c_symm ≤ (Fintype.card G : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hN_ceil)
      linarith [show 8 / (2 * c_symm) = 4 / c_symm by ring]
    have hsymm' :
        (2 * c_symm) / 2 ≤ ((Fintype.card G : ℝ) ^ m * (2 : ℝ) ^ m)⁻¹ *
          ∑ D : Fin m → G, ∑ σ : Fin m → Bool,
            (Finset.univ : Finset (Finset G)).sup' ⟨∅, Finset.mem_univ _⟩
              (fun A ↦ |((m : ℝ) * (Fintype.card G : ℝ))⁻¹ *
                ∑ i : Fin m, ∑ x : G, (if σ i then (1 : ℝ) else -1) *
                  ∏ ℓ : Fin (2 * r + 1), if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0|) := by
      have hrew : ∀ (D : Fin m → G) (σ : Fin m → Bool) (A : Finset G),
          (∑ i : Fin m, ∑ x : G, (if σ i then (1 : ℝ) else -1) *
            ∏ ℓ : Fin (t + 1), if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0) =
          (∑ i : Fin m, ∑ x : G, (if σ i then (1 : ℝ) else -1) *
            ∏ ℓ : Fin (2 * r + 1), if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0) :=
        fun D σ A ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦
          congrArg _ (prod_fin_eq_of_eq h2r1 (fun ℓ ↦ if x + ℓ • D i ∈ A then (1 : ℝ) else 0))
      rw [show (2 * c_symm) / 2 = c_symm by ring]
      simpa only [hrew] using hsymm
    have hxor := xorForm_ge_of_symm (by omega : 3 ≤ 2 * r + 1) hm1
      (by simpa only [show 2 * r + 1 - 1 = t by omega] using hcop) (by positivity : 0 < 2 * c_symm)
      hG_bound hsymm'
    have hxor' :
        c_symm / 4 ≤ ((Fintype.card G : ℝ) ^ m * (2 : ℝ) ^ m)⁻¹ *
          ∑ D : Fin m → G, ∑ σ : Fin m → Bool,
            (Finset.univ : Finset (G → Bool)).sup' ⟨fun _ ↦ true, Finset.mem_univ _⟩
              (fun Z ↦ |xorForm (2 * r + 1) D σ Z|) := by
      simpa only [show (2 * c_symm) / 8 = c_symm / 4 by ring] using hxor
    have hm_le := hbound hN₀ (ht_eq ▸ hcop) hm1 hmN hxor'
    have hcast_t : ((2 * r + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by exact_mod_cast h2r1.symm
    have hexp_log : 2 * (2 * r + 1) + 1 = 2 * t + 3 := by omega
    simpa only [hcast_t, hexp_log] using hm_le

/-! ### Main Theorem for Finite Abelian Groups (`thm:main`) -/

/-- **Non-vacuity of `criticalSizeNontrivial` on large groups**: for `t ≥ 2` and `ε > 0`, there
exists `N₀ ≥ 2` such that every finite additive abelian group `G` of size `|G| ≥ N₀` satisfies
`criticalSizeNontrivial G t ε ≤ |G|` and `subsetProb (IsNontrivialIntersective G t ε) ... ≥ 1/2`.
-/
theorem criticalSizeNontrivial_spec_of_large.{u} {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {G : Type u} [AddCommGroup G] [Fintype G],
        N₀ ≤ Fintype.card G →
        criticalSizeNontrivial G t ε ≤ Fintype.card G ∧
          (1 / 2 : ℝ) ≤
            subsetProb (IsNontrivialIntersective G t ε) (criticalSizeNontrivial G t ε) := by
  classical
  obtain ⟨c, hc, N₀, hN₀1, hcount⟩ :=
    AddCommGroup.exists_card_nontrivial_arithProg_ge.{u} (by omega : 3 ≤ t + 1) hε
  refine ⟨max 2 N₀, le_max_left _ _, fun {G} _ _ hN ↦ ?_⟩
  have hN₀ : N₀ ≤ Fintype.card G := (le_max_right _ _).trans hN
  have huniv : IsNontrivialIntersective G t ε Finset.univ := by
    intro A hA
    have hpos : (0 : ℝ) < (#{p : G × G | p.2 ≠ 0 ∧
        ∀ ℓ : Fin (t + 1), p.1 + (ℓ : ℕ) • p.2 ∈ A} : ℝ) := by
      have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
        exact_mod_cast (by have := hN₀1.trans hN₀; omega : 0 < Fintype.card G)
      exact lt_of_lt_of_le (mul_pos hc (pow_pos hGpos 2)) (hcount hN₀ A hA)
    have hne : (Finset.univ.filter fun p : G × G ↦
        p.2 ≠ 0 ∧ ∀ ℓ : Fin (t + 1), p.1 + (ℓ : ℕ) • p.2 ∈ A).Nonempty :=
      Finset.card_pos.mp (by exact_mod_cast hpos)
    rcases hne with ⟨⟨x, d⟩, hp⟩
    rcases (Finset.mem_filter.mp hp).2 with ⟨hd0, hAP⟩
    exact ⟨d, Finset.mem_univ d, hd0, x, hAP⟩
  have hmem : Fintype.card G ∈
      {m : ℕ | (1 / 2 : ℝ) ≤ subsetProb (IsNontrivialIntersective G t ε) m} := by
    rw [Set.mem_ofPred_eq, subsetProb_eq_one_of_univ huniv]
    norm_num
  exact ⟨criticalSizeNontrivial_le_of_subsetProb_ge hmem,
    Nat.sInf_mem ⟨Fintype.card G, hmem⟩⟩

/-- **Main group threshold theorem (`thm:main`)**: for every `t ≥ 2` and `ε > 0`, there exists
`C > 0` such that every finite additive abelian group `G` of order `|G| ≥ 2` coprime to `t!`
satisfies `m^*_{t, ε}(G) ≤ C * (log |G|) ^ (2 * t + 3) * |G| ^ (1 - 2 / (t + 1))`. -/
theorem critical_size_bound.{u} {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0,
      ∀ {G : Type u} [AddCommGroup G] [Fintype G],
        2 ≤ Fintype.card G →
        Nat.Coprime (Fintype.card G) t.factorial →
        (criticalSize G t ε : ℝ) ≤ C * (Real.log (Fintype.card G : ℝ)) ^ (2 * t + 3) *
          (Fintype.card G : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) := by
  classical
  obtain ⟨c, hc, hSz⟩ := szemeredi_lower_bound.{u} (by omega : 3 ≤ t + 1) hε
  obtain ⟨C₁, hC₁, N₀, _hN₀8, hsymm_bound⟩ :=
    bound_of_symm_large.{u} ht (c / 4) (by positivity)
  let C : ℝ := max (max 1 (2 * C₁)) (N₀ : ℝ)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C, hC_pos, fun {G} _ _ hN2 hcop ↦ ?_⟩
  let N : ℕ := Fintype.card G
  have hN3 : 3 ≤ N := three_le_of_two_le_coprime_factorial ht hN2 hcop
  have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := one_le_log_of_three_le hN3
  have hlog_pow_ge1 : 1 ≤ (Real.log (N : ℝ)) ^ (2 * t + 3) := one_le_pow₀ hlog_ge1
  have hrpow_ge1 : 1 ≤ (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) := one_le_rpow_one_sub ht (by omega)
  have hcrit_le : criticalSize G t ε ≤ N := criticalSize_le_card G t hε
  by_cases hN₀ : N₀ ≤ N
  · by_cases hm2 : 2 ≤ criticalSize G t ε
    · let m' : ℕ := criticalSize G t ε - 1
      have hm'1 : 1 ≤ m' := by omega
      have hm'N : m' ≤ N := by omega
      have hprob : subsetProb (IsIntersective G t ε) m' < 1 / 2 :=
        subsetProb_lt_half_of_lt_criticalSize (by omega : m' < criticalSize G t ε)
      have houtlaw := outlaw_of_subsetProb_lt_half hm'1 hm'N (by omega : 1 ≤ t + 1) hc hSz hprob
      have hsymm := symmetrization_ineq hm'1 (half_pos hc) houtlaw
      have hsymm' :
          c / 4 ≤ ((Fintype.card G : ℝ) ^ m' * (2 : ℝ) ^ m')⁻¹ *
            ∑ D : Fin m' → G, ∑ σ : Fin m' → Bool,
              (Finset.univ : Finset (Finset G)).sup' ⟨∅, Finset.mem_univ _⟩
                (fun A ↦ |((m' : ℝ) * (Fintype.card G : ℝ))⁻¹ *
                  ∑ i : Fin m', ∑ x : G, (if σ i then (1 : ℝ) else -1) *
                    ∏ ℓ : Fin (t + 1), if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0|) := by
        simpa only [show c / 2 / 2 = c / 4 by ring] using hsymm
      have hm'_bound := hsymm_bound hN₀ hcop hm'1 hm'N hsymm'
      have hm_le_two : (criticalSize G t ε : ℝ) ≤ 2 * (m' : ℝ) := by
        have hnat : criticalSize G t ε ≤ 2 * m' := by omega
        exact_mod_cast hnat
      have h2C₁_le : 2 * C₁ ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
      have hlog_pow_nn : 0 ≤ (Real.log (N : ℝ)) ^ (2 * t + 3) := by positivity
      have hrpow_nn : 0 ≤ (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) := by positivity
      calc
        (criticalSize G t ε : ℝ) ≤ 2 * (m' : ℝ) := hm_le_two
        _ ≤ 2 * (C₁ * (Real.log (N : ℝ)) ^ (2 * t + 3) *
              (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1))) := by gcongr
        _ = (2 * C₁) * (Real.log (N : ℝ)) ^ (2 * t + 3) *
              (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) := by ring
        _ ≤ C * (Real.log (N : ℝ)) ^ (2 * t + 3) *
              (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2C₁_le hlog_pow_nn) hrpow_nn
    · have hm1 : (criticalSize G t ε : ℝ) ≤ 1 := by
        exact_mod_cast (by omega : criticalSize G t ε ≤ 1)
      have h1C : (1 : ℝ) ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
      calc
        (criticalSize G t ε : ℝ) ≤ 1 := hm1
        _ = 1 * 1 * 1 := by ring
        _ ≤ C * (Real.log (N : ℝ)) ^ (2 * t + 3) *
              (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) := by
            exact mul_le_mul (mul_le_mul h1C hlog_pow_ge1 zero_le_one hC_pos.le)
              hrpow_ge1 zero_le_one (by positivity)
  · have hN_lt : N < N₀ := lt_of_not_ge hN₀
    have hm_le_N₀ : (criticalSize G t ε : ℝ) ≤ (N₀ : ℝ) := by
      exact_mod_cast hcrit_le.trans hN_lt.le
    have hN₀_le_C : (N₀ : ℝ) ≤ C := le_max_right _ _
    calc
      (criticalSize G t ε : ℝ) ≤ (N₀ : ℝ) := hm_le_N₀
      _ = (N₀ : ℝ) * 1 * 1 := by ring
      _ ≤ C * (Real.log (N : ℝ)) ^ (2 * t + 3) *
            (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) := by
          exact mul_le_mul (mul_le_mul hN₀_le_C hlog_pow_ge1 zero_le_one hC_pos.le)
            hrpow_ge1 zero_le_one (by positivity)

/-- **Nontrivial-difference group threshold theorem**: for every `t ≥ 2` and `ε > 0`, there exist
`C > 0` and `N₀ ≥ 2` such that every finite additive abelian group `G` of order `|G| ≥ N₀` coprime
to `t!` achieves probability `≥ 1 / 2` at `criticalSizeNontrivial G t ε` and satisfies the
`(log |G|) ^ (2 * t + 3) * |G| ^ (1 - 2 / (t + 1))` upper bound. -/
theorem critical_size_nontrivial_bound.{u} {t : ℕ} (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {G : Type u} [AddCommGroup G] [Fintype G],
        N₀ ≤ Fintype.card G →
        Nat.Coprime (Fintype.card G) t.factorial →
        (1 / 2 : ℝ) ≤
            subsetProb (IsNontrivialIntersective G t ε) (criticalSizeNontrivial G t ε) ∧
          (criticalSizeNontrivial G t ε : ℝ) ≤ C * (Real.log (Fintype.card G : ℝ)) ^ (2 * t + 3) *
            (Fintype.card G : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) := by
  classical
  obtain ⟨c, hc, hSz⟩ := szemeredi_lower_bound.{u} (by omega : 3 ≤ t + 1) hε
  obtain ⟨N_spec, hN_spec2, hspec⟩ := criticalSizeNontrivial_spec_of_large.{u} ht hε
  obtain ⟨C₁, hC₁, N₁, hN₁8, hsymm_bound⟩ :=
    bound_of_symm_large.{u} ht (c / 8) (by positivity)
  let N₀ : ℕ := max N_spec (max N₁ (Nat.ceil (4 / c)))
  let C : ℝ := max 1 (2 * C₁)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, N₀, hN_spec2.trans (le_max_left _ _), fun {G} _ _ hN₀ hcop ↦ ?_⟩
  let N : ℕ := Fintype.card G
  have hN_spec : N_spec ≤ N := (le_max_left _ _).trans hN₀
  have hN₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN₀
  have hN_ceil : Nat.ceil (4 / c) ≤ N :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hN₀
  have hG4 : 4 / c ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN_ceil)
  obtain ⟨hcrit_le, hcrit_prob⟩ := hspec hN_spec
  refine ⟨hcrit_prob, ?_⟩
  have hN8 : 8 ≤ N := hN₁8.trans hN₁
  have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := one_le_log_of_three_le (by omega)
  have hlog_pow_ge1 : 1 ≤ (Real.log (N : ℝ)) ^ (2 * t + 3) := one_le_pow₀ hlog_ge1
  have hrpow_ge1 : 1 ≤ (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) := one_le_rpow_one_sub ht (by omega)
  by_cases hm2 : 2 ≤ criticalSizeNontrivial G t ε
  · let m' : ℕ := criticalSizeNontrivial G t ε - 1
    have hm'1 : 1 ≤ m' := by omega
    have hm'N : m' ≤ N := by omega
    have hprob : subsetProb (IsNontrivialIntersective G t ε) m' < 1 / 2 :=
      subsetProb_lt_half_of_lt_criticalSizeNontrivial
        (by omega : m' < criticalSizeNontrivial G t ε)
    have hprob' : subsetProb (IsNontrivialIntersective G ((t + 1) - 1) ε) m' < 1 / 2 := by
      simpa only [Nat.add_sub_cancel] using hprob
    have houtlaw := outlaw_of_nontrivial_subsetProb_lt_half hm'1 hm'N (by omega : 1 ≤ t + 1) hc
      hG4 hSz hprob'
    have hsymm := symmetrization_ineq hm'1 (by positivity : 0 < c / 4) houtlaw
    have hsymm' :
        c / 8 ≤ ((N : ℝ) ^ m' * (2 : ℝ) ^ m')⁻¹ *
          ∑ D : Fin m' → G, ∑ σ : Fin m' → Bool,
            (Finset.univ : Finset (Finset G)).sup' ⟨∅, Finset.mem_univ _⟩
              (fun A ↦ |((m' : ℝ) * (N : ℝ))⁻¹ *
                ∑ i : Fin m', ∑ x : G, (if σ i then (1 : ℝ) else -1) *
                  ∏ ℓ : Fin (t + 1), if x + (ℓ : ℕ) • D i ∈ A then (1 : ℝ) else 0|) := by
      simpa only [show (c / 4) / 2 = c / 8 by ring] using hsymm
    have hm'_bound := hsymm_bound hN₁ hcop hm'1 hm'N hsymm'
    have hm_le_two : (criticalSizeNontrivial G t ε : ℝ) ≤ 2 * (m' : ℝ) := by
      have hnat : criticalSizeNontrivial G t ε ≤ 2 * m' := by omega
      exact_mod_cast hnat
    have h2C₁_le : 2 * C₁ ≤ C := le_max_right _ _
    have hlog_pow_nn : 0 ≤ (Real.log (N : ℝ)) ^ (2 * t + 3) := by positivity
    have hrpow_nn : 0 ≤ (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) := by positivity
    calc
      (criticalSizeNontrivial G t ε : ℝ) ≤ 2 * (m' : ℝ) := hm_le_two
      _ ≤ 2 * (C₁ * (Real.log (N : ℝ)) ^ (2 * t + 3) *
            (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1))) := by gcongr
      _ = (2 * C₁) * (Real.log (N : ℝ)) ^ (2 * t + 3) *
            (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) := by ring
      _ ≤ C * (Real.log (N : ℝ)) ^ (2 * t + 3) *
            (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2C₁_le hlog_pow_nn) hrpow_nn
  · have hm1 : (criticalSizeNontrivial G t ε : ℝ) ≤ 1 := by
      exact_mod_cast (by omega : criticalSizeNontrivial G t ε ≤ 1)
    have h1C : (1 : ℝ) ≤ C := le_max_left _ _
    calc
      (criticalSizeNontrivial G t ε : ℝ) ≤ 1 := hm1
      _ = 1 * 1 * 1 := by ring
      _ ≤ C * (Real.log (N : ℝ)) ^ (2 * t + 3) *
            (N : ℝ) ^ (1 - 2 / ((t : ℝ) + 1)) := by
          exact mul_le_mul (mul_le_mul h1C hlog_pow_ge1 zero_le_one hC_pos.le)
            hrpow_ge1 zero_le_one (by positivity)

end Papers.arxiv_2304_03234
