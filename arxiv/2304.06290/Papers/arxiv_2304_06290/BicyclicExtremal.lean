module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwon Choi, Jooyeon Park, "The minimal
   spectral radius with given independence number", arXiv:2304.06290,
   https://arxiv.org/abs/2304.06290. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06290.BicyclicStep

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Extremal Bicyclic Graphs: Balancing, Majorization, and Balanced-vs-Diagonal Comparison

This module formalizes the bicyclic balancing and extremal comparison theorems of Section 3
and the balanced-versus-diagonal dumbbell comparison of Section 4 of Jinwon Choi and Jooyeon
Park, *The minimal spectral radius with given independence number* (`arXiv:2304.06290`):

1. **Theta balancing, majorization corollaries, and erratum witness (`\label{p&c}` part 1)**:
   `adjSpectralRadius_thetaBicyclic_balance_lt`, `adjSpectralRadius_thetaBicyclic_ge_balanced`,
   `adjSpectralRadius_thetaBicyclic_ge_mod0`, `adjSpectralRadius_thetaBicyclic_ge_mod4`, and
   `lem33_spread_order_counterexample`.
2. **Coalesced-cycle balancing and diagonal comparison (`\label{p&c}` part 2)**:
   `adjSpectralRadius_coalescedCycles_balance_lt`,
   `adjSpectralRadius_coalescedCycles_le_of_spread_le`, and
   `adjSpectralRadius_thetaBicyclic_lt_coalescedCycles_diag`.
3. **Dumbbell balancing**:
   `adjSpectralRadius_dumbbellBicyclic_balance_lt` and
   `adjSpectralRadius_dumbbellBicyclic_le_of_spread_le`.
4. **Balanced-versus-diagonal dumbbell comparison**:
   `adjSpectralRadius_dumbbellBicyclic_balanced_lt_diagonal`.

## Source correspondence

Corresponds to `arXiv:2304.06290` (`main.tex`, Section 3 and
Section 4).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2304_06290

open SimpleGraph

/-! ### 1. Theta Balancing, Majorization Corollaries, and Spread Counterexample -/

section ThetaBalancing

/-- Balancing step for theta bicyclic graphs: if `m + 2 ≤ p`, then
`ρ(P(m + 1, p - 1, q)) < ρ(P(m, p, q))`. -/
theorem adjSpectralRadius_thetaBicyclic_balance_lt {m p q : ℕ} (h : IsValidThetaParams m p q)
    (hmp : m + 2 ≤ p) :
    (thetaBicyclic (m + 1) (p - 1) q).adjSpectralRadius <
      (thetaBicyclic m p q).adjSpectralRadius := by
  have h' : IsValidThetaParams (m + 1) (p - 1) q := by
    rw [isValidThetaParams_iff] at h ⊢; omega
  obtain ⟨t, ht, ht_eq⟩ :=
    exists_pos_two_mul_cosh_eq (two_lt_adjSpectralRadius_thetaBicyclic h)
  have hbr := thetaBicyclic_branch_eq h ht ht_eq
  have hcv := pathDiffSol_one_one_strictConvex ht h.1 hmp
  rw [← ht_eq]
  exact thetaBicyclic_adjSpectralRadius_lt_of_sum_lt h' ht (by linarith)

private lemma exists_sorted_thetaBicyclic_iso (m p q : ℕ) :
    ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ a + b + c = m + p + q ∧
      (IsValidThetaParams m p q → IsValidThetaParams a b c) ∧
      Nonempty (thetaBicyclic m p q ≃g thetaBicyclic a b c) := by
  have hstep1 : ∃ a₁ b₁ : ℕ, a₁ ≤ b₁ ∧ a₁ + b₁ = m + p ∧
      (IsValidThetaParams m p q → IsValidThetaParams a₁ b₁ q) ∧
      Nonempty (thetaBicyclic m p q ≃g thetaBicyclic a₁ b₁ q) := by
    by_cases hmp : m ≤ p
    · exact ⟨m, p, hmp, rfl, id, ⟨Iso.refl⟩⟩
    · exact ⟨p, m, by omega, by omega, IsValidThetaParams.swap12,
        ⟨thetaBicyclicSwap12Iso m p q⟩⟩
  obtain ⟨a₁, b₁, hab₁, hsum₁, hv₁, ⟨e₁⟩⟩ := hstep1
  have hstep2 : ∃ b₂ c₂ : ℕ, b₂ ≤ c₂ ∧ a₁ ≤ c₂ ∧ b₂ + c₂ = b₁ + q ∧
      (IsValidThetaParams a₁ b₁ q → IsValidThetaParams a₁ b₂ c₂) ∧
      Nonempty (thetaBicyclic a₁ b₁ q ≃g thetaBicyclic a₁ b₂ c₂) := by
    by_cases hbq : b₁ ≤ q
    · exact ⟨b₁, q, hbq, by omega, rfl, id, ⟨Iso.refl⟩⟩
    · exact ⟨q, b₁, by omega, by omega, by omega, IsValidThetaParams.swap23,
        ⟨thetaBicyclicSwap23Iso a₁ b₁ q⟩⟩
  obtain ⟨b₂, c₂, hbc₂, hac₂, hsum₂, hv₂, ⟨e₂⟩⟩ := hstep2
  by_cases hab₂ : a₁ ≤ b₂
  · exact ⟨a₁, b₂, c₂, hab₂, hbc₂, by omega, fun h ↦ hv₂ (hv₁ h), ⟨e₁.trans e₂⟩⟩
  · exact ⟨b₂, a₁, c₂, by omega, hac₂, by omega,
      fun h ↦ (hv₂ (hv₁ h)).swap12, ⟨(e₁.trans e₂).trans (thetaBicyclicSwap12Iso a₁ b₂ c₂)⟩⟩

/-- Majorization monotonicity for sorted valid theta-graph parameters: if
`a₁ ≤ b₁ ≤ c₁`, `a₂ ≤ b₂ ≤ c₂`, `a₁ + b₁ + c₁ = a₂ + b₂ + c₂`, `a₁ ≤ a₂`, and `c₂ ≤ c₁`, then
`ρ(P(a₂, b₂, c₂)) ≤ ρ(P(a₁, b₁, c₁))`, with equality if and only if `(a₁, b₁, c₁) = (a₂, b₂, c₂)`.
-/
theorem adjSpectralRadius_thetaBicyclic_majorize {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (h₁ : IsValidThetaParams a₁ b₁ c₁)
    (ho₁ : a₁ ≤ b₁ ∧ b₁ ≤ c₁) (ho₂ : a₂ ≤ b₂ ∧ b₂ ≤ c₂)
    (hsum : a₁ + b₁ + c₁ = a₂ + b₂ + c₂) (ha : a₁ ≤ a₂) (hc : c₂ ≤ c₁) :
    (thetaBicyclic a₂ b₂ c₂).adjSpectralRadius ≤ (thetaBicyclic a₁ b₁ c₁).adjSpectralRadius ∧
      ((thetaBicyclic a₂ b₂ c₂).adjSpectralRadius = (thetaBicyclic a₁ b₁ c₁).adjSpectralRadius ↔
        a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂) := by
  suffices hgen : ∀ d a₁ b₁ c₁ : ℕ,
      (a₂ - a₁) + (c₁ - c₂) = d → IsValidThetaParams a₁ b₁ c₁ →
      a₁ ≤ b₁ ∧ b₁ ≤ c₁ → a₁ + b₁ + c₁ = a₂ + b₂ + c₂ → a₁ ≤ a₂ → c₂ ≤ c₁ →
      (thetaBicyclic a₂ b₂ c₂).adjSpectralRadius ≤ (thetaBicyclic a₁ b₁ c₁).adjSpectralRadius ∧
        ((thetaBicyclic a₂ b₂ c₂).adjSpectralRadius =
            (thetaBicyclic a₁ b₁ c₁).adjSpectralRadius ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂) from
    hgen ((a₂ - a₁) + (c₁ - c₂)) a₁ b₁ c₁ rfl h₁ ho₁ hsum ha hc
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro a₁ b₁ c₁ hd h₁ ho₁ hsum ha hc
    rcases eq_or_ne d 0 with rfl | hd0
    · have ha_eq : a₁ = a₂ := by omega
      have hc_eq : c₁ = c₂ := by omega
      have hb_eq : b₁ = b₂ := by omega
      subst ha_eq; subst hb_eq; subst hc_eq
      exact ⟨le_rfl, by simp⟩
    · have hne_t : ¬ (a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂) := by omega
      have hstrict : (thetaBicyclic a₂ b₂ c₂).adjSpectralRadius <
          (thetaBicyclic a₁ b₁ c₁).adjSpectralRadius := by
        by_cases ha_lt : a₁ < a₂
        · by_cases hc_lt : c₂ < c₁
          · have hlt13 : (thetaBicyclic (a₁ + 1) b₁ (c₁ - 1)).adjSpectralRadius <
                (thetaBicyclic a₁ b₁ c₁).adjSpectralRadius := by
              rw [adjSpectralRadius_thetaBicyclic_swap23 (a₁ + 1) b₁ (c₁ - 1),
                adjSpectralRadius_thetaBicyclic_swap23 a₁ b₁ c₁]
              exact adjSpectralRadius_thetaBicyclic_balance_lt h₁.swap23 (by omega)
            have hv' : IsValidThetaParams (a₁ + 1) b₁ (c₁ - 1) := by
              rw [isValidThetaParams_iff] at h₁ ⊢; omega
            by_cases hb1 : b₁ ≤ a₁ + 1
            · have hrec := ih ((a₂ - b₁) + ((c₁ - 1) - c₂)) (by omega) b₁ (a₁ + 1) (c₁ - 1) rfl
                hv'.swap12 ⟨hb1, by omega⟩ (by omega) (by omega) (by omega)
              rw [adjSpectralRadius_thetaBicyclic_swap12 b₁ (a₁ + 1) (c₁ - 1)] at hrec
              exact lt_of_le_of_lt hrec.1 hlt13
            · by_cases hb2 : c₁ - 1 ≤ b₁
              · have hrec := ih ((a₂ - (a₁ + 1)) + (b₁ - c₂)) (by omega) (a₁ + 1) (c₁ - 1) b₁ rfl
                  hv'.swap23 ⟨by omega, hb2⟩ (by omega) (by omega) (by omega)
                rw [adjSpectralRadius_thetaBicyclic_swap23 (a₁ + 1) (c₁ - 1) b₁] at hrec
                exact lt_of_le_of_lt hrec.1 hlt13
              · have hrec := ih ((a₂ - (a₁ + 1)) + ((c₁ - 1) - c₂)) (by omega) (a₁ + 1) b₁ (c₁ - 1)
                  rfl hv' ⟨by omega, by omega⟩ (by omega) (by omega) (by omega)
                exact lt_of_le_of_lt hrec.1 hlt13
          · have hlt12 : (thetaBicyclic (a₁ + 1) (b₁ - 1) c₁).adjSpectralRadius <
                (thetaBicyclic a₁ b₁ c₁).adjSpectralRadius :=
              adjSpectralRadius_thetaBicyclic_balance_lt h₁ (by omega)
            have hv' : IsValidThetaParams (a₁ + 1) (b₁ - 1) c₁ := by
              rw [isValidThetaParams_iff] at h₁ ⊢; omega
            have hrec := ih ((a₂ - (a₁ + 1)) + (c₁ - c₂)) (by omega) (a₁ + 1) (b₁ - 1) c₁ rfl
              hv' ⟨by omega, by omega⟩ (by omega) (by omega) (by omega)
            exact lt_of_le_of_lt hrec.1 hlt12
        · have hlt23 : (thetaBicyclic a₁ (b₁ + 1) (c₁ - 1)).adjSpectralRadius <
              (thetaBicyclic a₁ b₁ c₁).adjSpectralRadius := by
            rw [adjSpectralRadius_thetaBicyclic_swap13 a₁ (b₁ + 1) (c₁ - 1),
              adjSpectralRadius_thetaBicyclic_swap12 (c₁ - 1) (b₁ + 1) a₁,
              adjSpectralRadius_thetaBicyclic_swap13 a₁ b₁ c₁,
              adjSpectralRadius_thetaBicyclic_swap12 c₁ b₁ a₁]
            exact adjSpectralRadius_thetaBicyclic_balance_lt h₁.swap13.swap12 (by omega)
          have hv' : IsValidThetaParams a₁ (b₁ + 1) (c₁ - 1) := by
            rw [isValidThetaParams_iff] at h₁ ⊢; omega
          have hrec := ih ((a₂ - a₁) + ((c₁ - 1) - c₂)) (by omega) a₁ (b₁ + 1) (c₁ - 1) rfl
            hv' ⟨by omega, by omega⟩ (by omega) (by omega) (by omega)
          exact lt_of_le_of_lt hrec.1 hlt23
      exact ⟨hstrict.le, ⟨fun heq ↦ absurd heq hstrict.ne, fun h0 ↦ absurd h0 hne_t⟩⟩

private lemma thetaBicyclic_ge_of_majorize_iso {m p q m' p' q' a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (e₁ : thetaBicyclic m p q ≃g thetaBicyclic a₁ b₁ c₁)
    (e₂ : thetaBicyclic m' p' q' ≃g thetaBicyclic a₂ b₂ c₂)
    (hmaj : (thetaBicyclic a₂ b₂ c₂).adjSpectralRadius ≤
        (thetaBicyclic a₁ b₁ c₁).adjSpectralRadius ∧
      ((thetaBicyclic a₂ b₂ c₂).adjSpectralRadius =
          (thetaBicyclic a₁ b₁ c₁).adjSpectralRadius ↔ a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂)) :
    (thetaBicyclic m' p' q').adjSpectralRadius ≤ (thetaBicyclic m p q).adjSpectralRadius ∧
      ((thetaBicyclic m' p' q').adjSpectralRadius = (thetaBicyclic m p q).adjSpectralRadius ↔
        Nonempty (thetaBicyclic m p q ≃g thetaBicyclic m' p' q')) := by
  rw [← e₁.adjSpectralRadius_eq, ← e₂.adjSpectralRadius_eq] at hmaj
  refine ⟨hmaj.1, ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ e.adjSpectralRadius_eq.symm⟩⟩
  obtain ⟨ha, hb, hc⟩ := hmaj.2.mp heq
  rw [ha, hb, hc] at e₁
  exact ⟨e₁.trans e₂.symm⟩

/-- Minimality of the balanced theta graph `P(k, n + 1 - 2k, k)` (`k = ⌈n / 3⌉`) among all valid
theta graphs of order `n = m + p + q - 1 ≥ 7`. -/
theorem adjSpectralRadius_thetaBicyclic_ge_balanced {m p q : ℕ} (h : IsValidThetaParams m p q)
    (hn : 7 ≤ m + p + q - 1) :
    let n := m + p + q - 1
    let k := ⌈(n : ℚ) / 3⌉₊
    (thetaBicyclic k (n + 1 - 2 * k) k).adjSpectralRadius ≤
        (thetaBicyclic m p q).adjSpectralRadius ∧
      ((thetaBicyclic k (n + 1 - 2 * k) k).adjSpectralRadius =
          (thetaBicyclic m p q).adjSpectralRadius ↔
        Nonempty (thetaBicyclic m p q ≃g thetaBicyclic k (n + 1 - 2 * k) k)) := by
  intro n k
  have hk_eq : k = (n + 2) / 3 := ceil_third_nat_eq n
  have hn1 : m + p + q = n + 1 := by have := h.1; omega
  obtain ⟨a₁, b₁, c₁, hab₁, hbc₁, hsum₁, hv₁, ⟨e₁⟩⟩ := exists_sorted_thetaBicyclic_iso m p q
  let r := n + 1 - 2 * k
  by_cases hrk : r ≤ k
  · exact thetaBicyclic_ge_of_majorize_iso e₁ (thetaBicyclicSwap12Iso k r k)
      (adjSpectralRadius_thetaBicyclic_majorize (hv₁ h) ⟨hab₁, hbc₁⟩
        (a₂ := r) (b₂ := k) (c₂ := k) ⟨hrk, le_rfl⟩ (by omega) (by omega) (by omega))
  · exact thetaBicyclic_ge_of_majorize_iso e₁ (thetaBicyclicSwap23Iso k r k)
      (adjSpectralRadius_thetaBicyclic_majorize (hv₁ h) ⟨hab₁, hbc₁⟩
        (a₂ := k) (b₂ := k) (c₂ := r) ⟨le_rfl, by omega⟩ (by omega) (by omega) (by omega))

/-- Second-smallest theta graph when `m + p + q = 3 * k + 1` (`4 ≤ k`): any valid theta graph not
isomorphic to `P(k, k + 1, k)` has spectral radius at least `ρ(P(k + 1, k - 1, k + 1))`. -/
theorem adjSpectralRadius_thetaBicyclic_ge_mod0 {m p q k : ℕ} (h : IsValidThetaParams m p q)
    (hk : 4 ≤ k) (hsum : m + p + q = 3 * k + 1)
    (hne : ¬ Nonempty (thetaBicyclic m p q ≃g thetaBicyclic k (k + 1) k)) :
    (thetaBicyclic (k + 1) (k - 1) (k + 1)).adjSpectralRadius ≤
        (thetaBicyclic m p q).adjSpectralRadius ∧
      ((thetaBicyclic (k + 1) (k - 1) (k + 1)).adjSpectralRadius =
          (thetaBicyclic m p q).adjSpectralRadius ↔
        Nonempty (thetaBicyclic m p q ≃g thetaBicyclic (k + 1) (k - 1) (k + 1))) := by
  obtain ⟨a₁, b₁, c₁, hab₁, hbc₁, hsum₁, hv₁, ⟨e₁⟩⟩ := exists_sorted_thetaBicyclic_iso m p q
  have hne_opt : ¬ (a₁ = k ∧ b₁ = k ∧ c₁ = k + 1) := by
    rintro ⟨ha, hb, hc⟩
    rw [ha, hb, hc] at e₁
    exact hne ⟨e₁.trans (thetaBicyclicSwap23Iso k k (k + 1))⟩
  exact thetaBicyclic_ge_of_majorize_iso e₁ (thetaBicyclicSwap12Iso (k + 1) (k - 1) (k + 1))
    (adjSpectralRadius_thetaBicyclic_majorize (hv₁ h) ⟨hab₁, hbc₁⟩
      (a₂ := k - 1) (b₂ := k + 1) (c₂ := k + 1) ⟨by omega, le_rfl⟩ (by omega) (by omega) (by omega))

/-- Second-smallest theta graph when `m + p + q = 3 * k - 1` (`4 ≤ k`): any valid theta graph not
isomorphic to `P(k, k - 1, k)` has spectral radius at least `ρ(P(k - 1, k + 1, k - 1))`. -/
theorem adjSpectralRadius_thetaBicyclic_ge_mod4 {m p q k : ℕ} (h : IsValidThetaParams m p q)
    (hk : 4 ≤ k) (hsum : m + p + q = 3 * k - 1)
    (hne : ¬ Nonempty (thetaBicyclic m p q ≃g thetaBicyclic k (k - 1) k)) :
    (thetaBicyclic (k - 1) (k + 1) (k - 1)).adjSpectralRadius ≤
        (thetaBicyclic m p q).adjSpectralRadius ∧
      ((thetaBicyclic (k - 1) (k + 1) (k - 1)).adjSpectralRadius =
          (thetaBicyclic m p q).adjSpectralRadius ↔
        Nonempty (thetaBicyclic m p q ≃g thetaBicyclic (k - 1) (k + 1) (k - 1))) := by
  obtain ⟨a₁, b₁, c₁, hab₁, hbc₁, hsum₁, hv₁, ⟨e₁⟩⟩ := exists_sorted_thetaBicyclic_iso m p q
  have hne_opt : ¬ (a₁ = k - 1 ∧ b₁ = k ∧ c₁ = k) := by
    rintro ⟨ha, hb, hc⟩
    rw [ha, hb, hc] at e₁
    exact hne ⟨e₁.trans (thetaBicyclicSwap12Iso (k - 1) k k)⟩
  exact thetaBicyclic_ge_of_majorize_iso e₁ (thetaBicyclicSwap23Iso (k - 1) (k + 1) (k - 1))
    (adjSpectralRadius_thetaBicyclic_majorize (hv₁ h) ⟨hab₁, hbc₁⟩
      (a₂ := k - 1) (b₂ := k - 1) (c₂ := k + 1) ⟨le_rfl, by omega⟩ (by omega) (by omega) (by omega))

private lemma fin_sum_five {α : Type*} [AddCommMonoid α] (f : Fin 5 → α) :
    ∑ i : Fin 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_four]; simp [add_assoc]

private lemma fin_sum_seven {α : Type*} [AddCommMonoid α] (f : Fin 7 → α) :
    ∑ i : Fin 7, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, fin_sum_five]; simp [add_assoc]

private lemma sum_theta_238 (f : (Fin 2 ⊕ Σ e : Fin 3, Fin (![2, 3, 8] e - 1)) → ℝ) :
    ∑ z, f z = f (Sum.inl 0) + f (Sum.inl 1) +
      (f (Sum.inr ⟨0, ⟨0, by decide⟩⟩) +
       (f (Sum.inr ⟨1, ⟨0, by decide⟩⟩) + f (Sum.inr ⟨1, ⟨1, by decide⟩⟩)) +
       (f (Sum.inr ⟨2, ⟨0, by decide⟩⟩) + f (Sum.inr ⟨2, ⟨1, by decide⟩⟩) +
        f (Sum.inr ⟨2, ⟨2, by decide⟩⟩) + f (Sum.inr ⟨2, ⟨3, by decide⟩⟩) +
        f (Sum.inr ⟨2, ⟨4, by decide⟩⟩) + f (Sum.inr ⟨2, ⟨5, by decide⟩⟩) +
        f (Sum.inr ⟨2, ⟨6, by decide⟩⟩))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_three]
  have h0 : ∑ j : Fin (![2, 3, 8] 0 - 1), f (Sum.inr ⟨0, j⟩) =
      f (Sum.inr ⟨0, ⟨0, by decide⟩⟩) :=
    Fin.sum_univ_one (fun j : Fin 1 ↦ f (Sum.inr ⟨0, j⟩))
  have h1 : ∑ j : Fin (![2, 3, 8] 1 - 1), f (Sum.inr ⟨1, j⟩) =
      f (Sum.inr ⟨1, ⟨0, by decide⟩⟩) + f (Sum.inr ⟨1, ⟨1, by decide⟩⟩) :=
    Fin.sum_univ_two (fun j : Fin 2 ↦ f (Sum.inr ⟨1, j⟩))
  have h2 : ∑ j : Fin (![2, 3, 8] 2 - 1), f (Sum.inr ⟨2, j⟩) =
      f (Sum.inr ⟨2, ⟨0, by decide⟩⟩) + f (Sum.inr ⟨2, ⟨1, by decide⟩⟩) +
      f (Sum.inr ⟨2, ⟨2, by decide⟩⟩) + f (Sum.inr ⟨2, ⟨3, by decide⟩⟩) +
      f (Sum.inr ⟨2, ⟨4, by decide⟩⟩) + f (Sum.inr ⟨2, ⟨5, by decide⟩⟩) +
      f (Sum.inr ⟨2, ⟨6, by decide⟩⟩) :=
    fin_sum_seven (fun j : Fin 7 ↦ f (Sum.inr ⟨2, j⟩))
  rw [h0, h1, h2]

private lemma sum_theta_166 (f : (Fin 2 ⊕ Σ e : Fin 3, Fin (![1, 6, 6] e - 1)) → ℝ) :
    ∑ z, f z = f (Sum.inl 0) + f (Sum.inl 1) +
      ((f (Sum.inr ⟨1, ⟨0, by decide⟩⟩) + f (Sum.inr ⟨1, ⟨1, by decide⟩⟩) +
        f (Sum.inr ⟨1, ⟨2, by decide⟩⟩) + f (Sum.inr ⟨1, ⟨3, by decide⟩⟩) +
        f (Sum.inr ⟨1, ⟨4, by decide⟩⟩)) +
       (f (Sum.inr ⟨2, ⟨0, by decide⟩⟩) + f (Sum.inr ⟨2, ⟨1, by decide⟩⟩) +
        f (Sum.inr ⟨2, ⟨2, by decide⟩⟩) + f (Sum.inr ⟨2, ⟨3, by decide⟩⟩) +
        f (Sum.inr ⟨2, ⟨4, by decide⟩⟩))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_three]
  have h0 : ∑ j : Fin (![1, 6, 6] 0 - 1), f (Sum.inr ⟨0, j⟩) = 0 :=
    Fin.sum_univ_zero (fun j : Fin 0 ↦ f (Sum.inr ⟨0, j⟩))
  have h1 : ∑ j : Fin (![1, 6, 6] 1 - 1), f (Sum.inr ⟨1, j⟩) =
      f (Sum.inr ⟨1, ⟨0, by decide⟩⟩) + f (Sum.inr ⟨1, ⟨1, by decide⟩⟩) +
      f (Sum.inr ⟨1, ⟨2, by decide⟩⟩) + f (Sum.inr ⟨1, ⟨3, by decide⟩⟩) +
      f (Sum.inr ⟨1, ⟨4, by decide⟩⟩) :=
    fin_sum_five (fun j : Fin 5 ↦ f (Sum.inr ⟨1, j⟩))
  have h2 : ∑ j : Fin (![1, 6, 6] 2 - 1), f (Sum.inr ⟨2, j⟩) =
      f (Sum.inr ⟨2, ⟨0, by decide⟩⟩) + f (Sum.inr ⟨2, ⟨1, by decide⟩⟩) +
      f (Sum.inr ⟨2, ⟨2, by decide⟩⟩) + f (Sum.inr ⟨2, ⟨3, by decide⟩⟩) +
      f (Sum.inr ⟨2, ⟨4, by decide⟩⟩) :=
    fin_sum_five (fun j : Fin 5 ↦ f (Sum.inr ⟨2, j⟩))
  rw [h0, h1, h2, zero_add]

/-- Counterexample showing that total-order `max(m, p, q) - min(m, p, q)` spread monotonicity
fails for theta graphs at fixed sum: `P(1, 6, 6)` and `P(2, 3, 8)` are both valid theta graphs
with parameter sum `13`, and `P(1, 6, 6)` has strictly smaller spread (`5 < 6`), yet
`ρ(P(2, 3, 8)) < ρ(P(1, 6, 6))`. -/
theorem lem33_spread_order_counterexample :
    IsValidThetaParams 1 6 6 ∧
    IsValidThetaParams 2 3 8 ∧
    1 + 6 + 6 = 2 + 3 + 8 ∧
    max 1 (max 6 6) - min 1 (min 6 6) < max 2 (max 3 8) - min 2 (min 3 8) ∧
    (thetaBicyclic 2 3 8).adjSpectralRadius < (thetaBicyclic 1 6 6).adjSpectralRadius := by
  have hvalid1 : IsValidThetaParams 1 6 6 := by rw [isValidThetaParams_iff]; omega
  -- Upper bound: `ρ(P(2, 3, 8)) < 2277 / 1000` via explicit positive sub-eigenvector `y₂`.
  have hvalid2 : IsValidThetaParams 2 3 8 := by rw [isValidThetaParams_iff]; omega
  refine ⟨hvalid1, hvalid2, rfl, by decide, ?_⟩
  let hConn2 := connected_thetaBicyclic hvalid2
  let y₂ : (Fin 2 ⊕ Σ e : Fin 3, Fin (![2, 3, 8] e - 1)) → ℝ := fun
    | Sum.inl _ => 4046
    | Sum.inr ⟨0, _⟩ => 3556
    | Sum.inr ⟨1, _⟩ => 3173
    | Sum.inr ⟨2, i⟩ => match i.1 with
      | 0 => 2476 | 1 => 1588 | 2 => 1138 | 3 => 1000 | 4 => 1138 | 5 => 1588 | _ => 2476
  have hy2_pos : ∀ z, 0 < y₂ z := by
    rintro (u | ⟨e, i⟩)
    · norm_num [y₂]
    · fin_cases e
      · norm_num [y₂]
      · norm_num [y₂]
      · fin_cases i <;> norm_num [y₂]
  have hy2_ne : y₂ ≠ 0 := fun h0 ↦ (hy2_pos (Sum.inl 0)).ne' (congrFun h0 (Sum.inl 0))
  have hno1 : ¬ ∃ e : Fin 3, ![2, 3, 8] e = 1 := by
    rintro ⟨e, he⟩; fin_cases e <;> simp at he
  have hy2_sub :
      ∀ z, ((thetaBicyclic 2 3 8).adjMatrix ℝ *ᵥ y₂) z < (2277 / 1000 : ℝ) * y₂ z := by
    rintro (u | ⟨e, i⟩)
    · fin_cases u <;>
        · rw [Matrix.mulVec, dotProduct, sum_theta_238]
          simp only [adjMatrix_apply, thetaBicyclic_adj_inl_inl, thetaBicyclic_adj_inl_inr, y₂]
          norm_num [hno1]
    · fin_cases e <;> fin_cases i <;>
        · rw [Matrix.mulVec, dotProduct, sum_theta_238]
          simp only [adjMatrix_apply, thetaBicyclic_adj_inr_inl, thetaBicyclic_adj_inr_inr, y₂]
          norm_num
  have h238_lt : (thetaBicyclic 2 3 8).adjSpectralRadius < 2277 / 1000 :=
    (perronFrobenius_subeig_lt hConn2 (fun z ↦ (hy2_pos z).le) hy2_ne
      (fun z ↦ (hy2_sub z).le) ⟨Sum.inl 0, hy2_sub (Sum.inl 0)⟩).2
  -- Lower bound: `2277 / 1000 < ρ(P(1, 6, 6))` via Rayleigh quotient on `x₁`.
  let x₁ : (Fin 2 ⊕ Σ e : Fin 3, Fin (![1, 6, 6] e - 1)) → ℝ := fun
    | Sum.inl _ => 250
    | Sum.inr ⟨0, i⟩ => Fin.elim0 i
    | Sum.inr ⟨1, i⟩ => match i.1 with | 0 => 160 | 1 => 114 | 2 => 100 | 3 => 114 | _ => 160
    | Sum.inr ⟨2, i⟩ => match i.1 with | 0 => 160 | 1 => 114 | 2 => 100 | 3 => 114 | _ => 160
  have hx1_ne : x₁ ≠ 0 := fun h0 ↦ by have := congrFun h0 (Sum.inl 0); norm_num [x₁] at this
  have hhas1 : ∃ e : Fin 3, ![1, 6, 6] e = 1 := ⟨0, rfl⟩
  have hx1_mv : ∀ z, ((thetaBicyclic 1 6 6).adjMatrix ℝ *ᵥ x₁) z =
      match z with
      | Sum.inl _ => 570
      | Sum.inr ⟨0, i⟩ => Fin.elim0 i
      | Sum.inr ⟨1, i⟩ => match i.1 with | 0 => 364 | 1 => 260 | 2 => 228 | 3 => 260 | _ => 364
      | Sum.inr ⟨2, i⟩ => match i.1 with | 0 => 364 | 1 => 260 | 2 => 228 | 3 => 260 | _ => 364
      := by
    rintro (u | ⟨e, i⟩)
    · fin_cases u <;>
        · rw [Matrix.mulVec, dotProduct, sum_theta_166]
          simp only [adjMatrix_apply, thetaBicyclic_adj_inl_inl, thetaBicyclic_adj_inl_inr, x₁]
          norm_num [hhas1]
    · fin_cases e
      · exact Fin.elim0 i
      · fin_cases i <;>
          · rw [Matrix.mulVec, dotProduct, sum_theta_166]
            simp only [adjMatrix_apply, thetaBicyclic_adj_inr_inl, thetaBicyclic_adj_inr_inr, x₁]
            norm_num
      · fin_cases i <;>
          · rw [Matrix.mulVec, dotProduct, sum_theta_166]
            simp only [adjMatrix_apply, thetaBicyclic_adj_inr_inl, thetaBicyclic_adj_inr_inr, x₁]
            norm_num
  have hx1_ray :
      (2277 / 1000 : ℝ) * (x₁ ⬝ᵥ x₁) < x₁ ⬝ᵥ ((thetaBicyclic 1 6 6).adjMatrix ℝ *ᵥ x₁) := by
    rw [dotProduct, dotProduct, sum_theta_166, sum_theta_166]
    simp only [hx1_mv, x₁]
    norm_num
  have h166_gt : (2277 / 1000 : ℝ) < (thetaBicyclic 1 6 6).adjSpectralRadius := by
    have hle := (thetaBicyclic 1 6 6).le_adjSpectralRadius_of_dotProduct_mulVec hx1_ne
      (r := 2277 / 1000) hx1_ray.le
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hray := (thetaBicyclic 1 6 6).adjSpectralRadius_dotProduct_mulVec_le x₁
    rw [← heq] at hray
    linarith
  linarith

end ThetaBalancing

/-! ### 2. Coalesced-Cycle Balancing and Diagonal Comparison (`\label{p&c}` part 2) -/

section CoalescedBalancing

/-- Balancing step for coalesced cycles: if `3 ≤ m` and `m + 2 ≤ q`, then
`ρ(C(m + 1, q - 1)) < ρ(C(m, q))`. -/
theorem adjSpectralRadius_coalescedCycles_balance_lt {m q : ℕ} (hm : 3 ≤ m) (hmq : m + 2 ≤ q) :
    (coalescedCycles (m + 1) (q - 1)).adjSpectralRadius <
      (coalescedCycles m q).adjSpectralRadius := by
  obtain ⟨t, ht, ht_eq⟩ :=
    exists_pos_two_mul_cosh_eq (two_lt_adjSpectralRadius_coalescedCycles hm (q := q) (by omega))
  have hbr := coalescedCycles_branch_eq hm (q := q) (by omega) ht ht_eq
  have hcv := pathDiffSol_one_one_strictConvex ht (by omega : 1 ≤ m) hmq
  rw [← ht_eq]
  exact coalescedCycles_adjSpectralRadius_lt_of_sum_lt (by omega) (by omega) ht (by linarith)

/-- Spread monotonicity for coalesced cycles: for fixed `m + q`, `ρ(C(m, q))` decreases strictly
as `max m q - min m q` decreases. -/
theorem adjSpectralRadius_coalescedCycles_le_of_spread_le {m₁ q₁ m₂ q₂ : ℕ} (hm₁ : 3 ≤ m₁)
    (hq₁ : 3 ≤ q₁) (hm₂ : 3 ≤ m₂) (hq₂ : 3 ≤ q₂) (hsum : m₁ + q₁ = m₂ + q₂)
    (hsp : max m₂ q₂ - min m₂ q₂ ≤ max m₁ q₁ - min m₁ q₁) :
    (coalescedCycles m₂ q₂).adjSpectralRadius ≤ (coalescedCycles m₁ q₁).adjSpectralRadius ∧
      ((coalescedCycles m₂ q₂).adjSpectralRadius = (coalescedCycles m₁ q₁).adjSpectralRadius ↔
        max m₂ q₂ - min m₂ q₂ = max m₁ q₁ - min m₁ q₁) := by
  suffices hord : ∀ a₁ b₁ a₂ b₂ : ℕ, 3 ≤ a₁ → a₁ ≤ b₁ → 3 ≤ a₂ → a₂ ≤ b₂ →
      a₁ + b₁ = a₂ + b₂ → b₂ - a₂ ≤ b₁ - a₁ →
      (coalescedCycles a₂ b₂).adjSpectralRadius ≤ (coalescedCycles a₁ b₁).adjSpectralRadius ∧
        ((coalescedCycles a₂ b₂).adjSpectralRadius =
            (coalescedCycles a₁ b₁).adjSpectralRadius ↔ b₂ - a₂ = b₁ - a₁) by
    have hs1 : (coalescedCycles m₁ q₁).adjSpectralRadius =
        (coalescedCycles (min m₁ q₁) (max m₁ q₁)).adjSpectralRadius := by
      rcases le_total m₁ q₁ with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h]
        exact adjSpectralRadius_coalescedCycles_swap m₁ q₁
    have hs2 : (coalescedCycles m₂ q₂).adjSpectralRadius =
        (coalescedCycles (min m₂ q₂) (max m₂ q₂)).adjSpectralRadius := by
      rcases le_total m₂ q₂ with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h]
        exact adjSpectralRadius_coalescedCycles_swap m₂ q₂
    rw [hs1, hs2]
    exact hord (min m₁ q₁) (max m₁ q₁) (min m₂ q₂) (max m₂ q₂) (by omega) (by omega)
      (by omega) (by omega) (by omega) hsp
  intro a₁ b₁ a₂ b₂ ha₁ hab₁ ha₂ hab₂ hsum' hsp'
  suffices hind : ∀ d a₁ b₁ : ℕ, a₂ - a₁ = d → 3 ≤ a₁ → a₁ ≤ b₁ →
      a₁ + b₁ = a₂ + b₂ → a₁ ≤ a₂ →
      (coalescedCycles a₂ b₂).adjSpectralRadius ≤ (coalescedCycles a₁ b₁).adjSpectralRadius ∧
        ((coalescedCycles a₂ b₂).adjSpectralRadius =
            (coalescedCycles a₁ b₁).adjSpectralRadius ↔ b₂ - a₂ = b₁ - a₁) from
    hind (a₂ - a₁) a₁ b₁ rfl ha₁ hab₁ hsum' (by omega)
  intro d
  induction d with
  | zero =>
    intro a₁ b₁ hd _ _ hsum'' _
    have h1 : a₁ = a₂ := by omega
    have h2 : b₁ = b₂ := by omega
    subst h1; subst h2; exact ⟨le_rfl, by simp⟩
  | succ d ih =>
    intro a₁ b₁ hd ha₁' hab₁' hsum'' ha_le
    have hlt := adjSpectralRadius_coalescedCycles_balance_lt ha₁' (by omega : a₁ + 2 ≤ b₁)
    have hrec := ih (a₁ + 1) (b₁ - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hstr : (coalescedCycles a₂ b₂).adjSpectralRadius <
        (coalescedCycles a₁ b₁).adjSpectralRadius := lt_of_le_of_lt hrec.1 hlt
    exact ⟨hstr.le, ⟨fun heq ↦ absurd heq hstr.ne, fun h0 ↦ by omega⟩⟩

private lemma tanh_mul_sub_one_ge {h : ℝ} (hh : 0 < h) {r : ℕ} (hr : 1 ≤ r) :
    ((r - 1 : ℕ) : ℝ) * (Real.sinh ((r : ℝ) * h) / Real.cosh ((r : ℝ) * h)) ≤
      (r : ℝ) *
        (Real.sinh (((r - 1 : ℕ) : ℝ) * h) / Real.cosh (((r - 1 : ℕ) : ℝ) * h)) := by
  have hcosh_lt : ∀ {a b : ℝ}, 0 ≤ a → a < b → Real.cosh a < Real.cosh b := by
    intro a b ha hab
    have h1 : Real.cosh b = Real.cosh ((b + a) / 2 + (b - a) / 2) := by congr 1; ring
    have h2 : Real.cosh a = Real.cosh ((b + a) / 2 - (b - a) / 2) := by congr 1; ring
    rw [h1, h2, Real.cosh_add, Real.cosh_sub]
    have hp1 : 0 < Real.sinh ((b + a) / 2) := Real.sinh_pos_iff.mpr (by linarith)
    have hp2 : 0 < Real.sinh ((b - a) / 2) := Real.sinh_pos_iff.mpr (by linarith)
    linarith [mul_pos hp1 hp2]
  have htanh_step : ∀ x : ℝ,
      Real.sinh (x + h) / Real.cosh (x + h) - Real.sinh x / Real.cosh x =
        Real.sinh h / (Real.cosh (x + h) * Real.cosh x) := by
    intro x
    have hc1 : Real.cosh (x + h) ≠ 0 := (Real.cosh_pos _).ne'
    have hc2 : Real.cosh x ≠ 0 := (Real.cosh_pos _).ne'
    rw [div_sub_div _ _ hc1 hc2, Real.sinh_add, Real.cosh_add]
    congr 1
    linear_combination Real.sinh h * Real.cosh_sq_sub_sinh_sq x
  suffices hmain : ∀ k : ℕ,
      (k : ℝ) * (Real.sinh (((k + 1 : ℕ) : ℝ) * h) / Real.cosh (((k + 1 : ℕ) : ℝ) * h)) ≤
        ((k + 1 : ℕ) : ℝ) * (Real.sinh ((k : ℝ) * h) / Real.cosh ((k : ℝ) * h)) by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    simpa using hmain k
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hsh_h : 0 < Real.sinh h := Real.sinh_pos_iff.mpr hh
    have hc1 : Real.cosh ((k : ℝ) * h) < Real.cosh (((k + 1 : ℕ) : ℝ) * h) :=
      hcosh_lt (mul_nonneg (Nat.cast_nonneg k) hh.le)
        (by push_cast; linarith)
    have hc2 : Real.cosh (((k + 1 : ℕ) : ℝ) * h) < Real.cosh (((k + 2 : ℕ) : ℝ) * h) :=
      hcosh_lt (mul_nonneg (Nat.cast_nonneg (k + 1)) hh.le)
        (by push_cast; linarith)
    have hprod :
        Real.cosh (((k + 1 : ℕ) : ℝ) * h) * Real.cosh ((k : ℝ) * h) <
          Real.cosh (((k + 2 : ℕ) : ℝ) * h) * Real.cosh (((k + 1 : ℕ) : ℝ) * h) :=
      mul_lt_mul'' hc2 hc1 (Real.cosh_pos _).le (Real.cosh_pos _).le
    have hdiv :
        Real.sinh h / (Real.cosh (((k + 2 : ℕ) : ℝ) * h) * Real.cosh (((k + 1 : ℕ) : ℝ) * h)) <
          Real.sinh h / (Real.cosh (((k + 1 : ℕ) : ℝ) * h) * Real.cosh ((k : ℝ) * h)) :=
      div_lt_div_of_pos_left hsh_h (mul_pos (Real.cosh_pos _) (Real.cosh_pos _)) hprod
    have hs1 : ((k + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h := by push_cast; ring
    have hs2 : ((k + 2 : ℕ) : ℝ) * h = ((k + 1 : ℕ) : ℝ) * h + h := by push_cast; ring
    have hd1 := htanh_step ((k : ℝ) * h)
    have hd2 := htanh_step (((k + 1 : ℕ) : ℝ) * h)
    rw [← hs1] at hd1
    rw [← hs2] at hd2
    have hconc :
        Real.sinh (((k + 2 : ℕ) : ℝ) * h) / Real.cosh (((k + 2 : ℕ) : ℝ) * h) -
          Real.sinh (((k + 1 : ℕ) : ℝ) * h) / Real.cosh (((k + 1 : ℕ) : ℝ) * h) ≤
        Real.sinh (((k + 1 : ℕ) : ℝ) * h) / Real.cosh (((k + 1 : ℕ) : ℝ) * h) -
          Real.sinh ((k : ℝ) * h) / Real.cosh ((k : ℝ) * h) := by linarith
    have hk1_nn : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hconc hk1_nn
    push_cast at ih hmul ⊢
    have h12 : ((k : ℝ) + 1 + 1) = (k : ℝ) + 2 := by ring
    rw [h12]
    linarith

/-- Strict comparison between balanced theta and diagonal coalesced cycles for odd order
`2r - 1` (`4 ≤ r`): `ρ(P(r - 1, 2, r - 1)) < ρ(C(r, r))`. -/
theorem adjSpectralRadius_thetaBicyclic_lt_coalescedCycles_diag {r : ℕ} (hr : 4 ≤ r) :
    (thetaBicyclic (r - 1) 2 (r - 1)).adjSpectralRadius <
      (coalescedCycles r r).adjSpectralRadius := by
  have hvalid : IsValidThetaParams (r - 1) 2 (r - 1) := by
    rw [isValidThetaParams_iff]; omega
  obtain ⟨t, ht, ht_eq⟩ :=
    exists_pos_two_mul_cosh_eq
      (two_lt_adjSpectralRadius_coalescedCycles (m := r) (q := r) (by omega) (by omega))
  have hbr := coalescedCycles_branch_eq (m := r) (q := r) (by omega) (by omega) ht ht_eq
  rw [pathDiffSol_one_one_eq_cosh_sub_sinh_mul_tanh ht (by omega : 1 ≤ r)] at hbr
  let h : ℝ := t / 2
  have hh : 0 < h := half_pos ht
  let th_r : ℝ := Real.sinh ((r : ℝ) * h) / Real.cosh ((r : ℝ) * h)
  let th_rm1 : ℝ := Real.sinh (((r - 1 : ℕ) : ℝ) * h) / Real.cosh (((r - 1 : ℕ) : ℝ) * h)
  have hrel : 2 * Real.sinh t * th_r = Real.cosh t := by
    change 2 * Real.cosh t =
      2 * (Real.cosh t - Real.sinh t * th_r) + 2 * (Real.cosh t - Real.sinh t * th_r) at hbr
    linarith
  have hth_lt1 : th_r < 1 :=
    (div_lt_one (Real.cosh_pos _)).mpr (Real.sinh_lt_cosh _)
  have hsh_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht
  have hch_pos : 0 < Real.cosh t := Real.cosh_pos t
  have hch_lt : Real.cosh t < 2 * Real.sinh t := by nlinarith
  have hch_sq : (4 / 3 : ℝ) < Real.cosh t ^ 2 := by
    have hsq : Real.cosh t ^ 2 < (2 * Real.sinh t) ^ 2 := by nlinarith
    have hsc := Real.cosh_sq_sub_sinh_sq t
    nlinarith
  have hconc : ((r - 1 : ℕ) : ℝ) * th_r ≤ (r : ℝ) * th_rm1 :=
    tanh_mul_sub_one_ge hh (by omega : 1 ≤ r)
  have hr_ratio : (3 : ℝ) * (r : ℝ) ≤ 4 * ((r - 1 : ℕ) : ℝ) := by
    have hnat : 3 * r ≤ 4 * (r - 1) := by omega
    exact_mod_cast hnat
  have hth_r_pos : 0 < th_r :=
    div_pos (Real.sinh_pos_iff.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) hh)) (Real.cosh_pos _)
  have hth_bound : (3 / 4 : ℝ) * th_r ≤ th_rm1 := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  have hf2 : pathDiffSol t 2 1 1 1 = 1 / Real.cosh t := by
    rw [pathDiffSol_def]
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat]
    have h1 : ((2 : ℝ) - 1) * t = t := by ring
    rw [h1, Real.sinh_two_mul]
    field_simp [hsh_pos.ne', hch_pos.ne']
    ring
  have hprod_gt1 : 1 < 2 * Real.sinh t * th_rm1 * Real.cosh t := by
    have hsc_pos : 0 < 2 * Real.sinh t * Real.cosh t := by positivity
    have h1 : (3 / 4 : ℝ) * (2 * Real.sinh t * th_r) * Real.cosh t ≤
        2 * Real.sinh t * th_rm1 * Real.cosh t := by nlinarith
    rw [hrel] at h1
    nlinarith
  have hinv_lt : 1 / Real.cosh t < 2 * Real.sinh t * th_rm1 := by
    rw [div_lt_iff₀ hch_pos]; linarith
  have hsum_lt :
      pathDiffSol t (r - 1) 1 1 1 + pathDiffSol t 2 1 1 1 + pathDiffSol t (r - 1) 1 1 1 <
        2 * Real.cosh t := by
    rw [pathDiffSol_one_one_eq_cosh_sub_sinh_mul_tanh ht (by omega : 1 ≤ r - 1), hf2]
    change (Real.cosh t - Real.sinh t * th_rm1) + 1 / Real.cosh t +
        (Real.cosh t - Real.sinh t * th_rm1) < 2 * Real.cosh t
    linarith
  rw [← ht_eq]
  exact thetaBicyclic_adjSpectralRadius_lt_of_sum_lt hvalid ht hsum_lt

end CoalescedBalancing

/-! ### 3. Dumbbell Balancing -/

section DumbbellBalancing

private lemma pathDiffSol_pos_ab {t : ℝ} (ht : 0 < t) {k i : ℕ} (hi0 : 0 < i) (hik : i < k)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < pathDiffSol t k i a b := by
  rw [pathDiffSol_def]
  have h1 : 0 < Real.sinh ((i : ℝ) * t) :=
    Real.sinh_pos_iff.mpr (mul_pos (Nat.cast_pos.mpr hi0) ht)
  have h2 : 0 < Real.sinh (((k : ℝ) - (i : ℝ)) * t) :=
    Real.sinh_pos_iff.mpr (mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hik)) ht)
  have h3 : 0 < Real.sinh ((k : ℝ) * t) :=
    Real.sinh_pos_iff.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) ht)
  exact div_pos (by nlinarith) h3

private lemma sum_neighborFinset_dumbbell_inr {m p q : ℕ} (hm : 3 ≤ m) (hp : 1 ≤ p) (hq : 3 ≤ q)
    (e : Fin 3) {r : ℕ} (hr : r + 1 < ![m, p, q] e)
    (f : (Fin 2 ⊕ Σ e' : Fin 3, Fin (![m, p, q] e' - 1)) → ℝ) :
    let hValid := isSimpleSubdivision_dumbbell_iff.mpr ⟨hm, hp, hq⟩
    let w := chainWalk hValid e
    ∑ u ∈ (dumbbellBicyclic m p q).neighborFinset (Sum.inr ⟨e, ⟨r, by omega⟩⟩), f u =
      f (w.getVert r) + f (w.getVert (r + 2)) := by
  intro hValid w
  have hlen : w.length = ![m, p, q] e := chainWalk_length hValid e
  have hget : w.getVert (r + 1) = Sum.inr ⟨e, ⟨r, by omega⟩⟩ := by
    simpa using chainWalk_getVert_of_pos_of_lt hValid e (by omega) hr
  have hdeg2 : (dumbbellBicyclic m p q).degree (Sum.inr ⟨e, ⟨r, by omega⟩⟩) = 2 :=
    degree_dumbbellBicyclic_inr hm hp hq e ⟨r, by omega⟩
  have hadj_prev : (dumbbellBicyclic m p q).Adj (w.getVert r) (w.getVert (r + 1)) :=
    w.adj_getVert_succ (by omega)
  have hadj_next : (dumbbellBicyclic m p q).Adj (w.getVert (r + 1)) (w.getVert (r + 2)) :=
    w.adj_getVert_succ (by omega)
  have hne_pn : w.getVert r ≠ w.getVert (r + 2) := by
    intro heq
    rcases eq_or_ne r 0 with rfl | hr_pos
    · have h0 : w.getVert 0 = Sum.inl ((![0, 0, 1] : Fin 3 → Fin 2) e) := Walk.getVert_zero w
      by_cases h2lt : 2 < ![m, p, q] e
      · have h2 : w.getVert 2 = Sum.inr ⟨e, ⟨1, by omega⟩⟩ := by
          simpa using chainWalk_getVert_of_pos_of_lt hValid e (by omega) h2lt
        rw [h0, h2] at heq; cases heq
      · have h2v : w.getVert (0 + 2) = Sum.inl ((![0, 1, 1] : Fin 3 → Fin 2) e) := by
          have h2eq : w.getVert (0 + 2) = w.getVert w.length := congrArg w.getVert (by omega)
          rw [h2eq, Walk.getVert_length]
        rw [h0, h2v] at heq
        fin_cases e
        · simp at hr h2lt; omega
        · simp at heq
        · simp at hr h2lt; omega
    · by_cases hr2k : r + 2 < ![m, p, q] e
      · have h_r : w.getVert r = Sum.inr ⟨e, ⟨r - 1, by omega⟩⟩ := by
          simpa using chainWalk_getVert_of_pos_of_lt hValid e (by omega) (by omega)
        have h_r2 : w.getVert (r + 2) = Sum.inr ⟨e, ⟨r + 1, by omega⟩⟩ := by
          simpa using chainWalk_getVert_of_pos_of_lt hValid e (by omega) hr2k
        rw [h_r, h_r2] at heq
        have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj heq)).2)
        dsimp only at this; omega
      · have hr2_eq : r + 2 = w.length := by omega
        have h_r : w.getVert r = Sum.inr ⟨e, ⟨r - 1, by omega⟩⟩ := by
          simpa using chainWalk_getVert_of_pos_of_lt hValid e (by omega) (by omega)
        rw [h_r, hr2_eq, Walk.getVert_length] at heq; cases heq
  have hnbr : (dumbbellBicyclic m p q).neighborFinset (Sum.inr ⟨e, ⟨r, by omega⟩⟩) =
      {w.getVert r, w.getVert (r + 2)} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]
      rcases hz with rfl | rfl
      · rw [← hget]; exact hadj_prev.symm
      · rw [← hget]; exact hadj_next
    · rw [card_neighborFinset_eq_degree, hdeg2, Finset.card_pair hne_pn]
  rw [hnbr, Finset.sum_pair hne_pn]

private lemma sum_neighborFinset_dumbbell_inl_zero {m p q : ℕ} (hm : 3 ≤ m) (hp : 1 ≤ p)
    (hq : 3 ≤ q) (f : (Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1)) → ℝ) :
    ∑ u ∈ (dumbbellBicyclic m p q).neighborFinset (Sum.inl 0), f u =
      f (Sum.inr ⟨0, (⟨0, by omega⟩ : Fin (m - 1))⟩) +
      f (Sum.inr ⟨0, (⟨m - 2, by omega⟩ : Fin (m - 1))⟩) +
      f (if hp1 : p = 1 then Sum.inl 1 else Sum.inr ⟨1, (⟨0, by omega⟩ : Fin (p - 1))⟩) := by
  let v₁ : Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1) :=
    Sum.inr ⟨0, (⟨0, by omega⟩ : Fin (m - 1))⟩
  let v₂ : Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1) :=
    Sum.inr ⟨0, (⟨m - 2, by omega⟩ : Fin (m - 1))⟩
  let v₃ : Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1) :=
    if hp1 : p = 1 then Sum.inl 1 else Sum.inr ⟨1, (⟨0, by omega⟩ : Fin (p - 1))⟩
  have h12 : v₁ ≠ v₂ := by
    intro h; have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
    dsimp only at this; omega
  have h13 : v₁ ≠ v₃ := by
    dsimp only [v₁, v₃]; split_ifs
    · intro h; cases h
    · intro h; have hfst : (0 : Fin 3) = 1 := congrArg Sigma.fst (Sum.inr.inj h)
      exact absurd hfst (by decide)
  have h23 : v₂ ≠ v₃ := by
    dsimp only [v₂, v₃]; split_ifs
    · intro h; cases h
    · intro h; have hfst : (0 : Fin 3) = 1 := congrArg Sigma.fst (Sum.inr.inj h)
      exact absurd hfst (by decide)
  have hnm1 : v₁ ∉ ({v₂, v₃} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13⟩
  have hnm2 : v₂ ∉ ({v₃} : Finset _) := by simp only [Finset.mem_singleton]; exact h23
  have hnbr : (dumbbellBicyclic m p q).neighborFinset (Sum.inl 0) = {v₁, v₂, v₃} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]
      rcases hz with rfl | rfl | rfl
      · simp [v₁]
      · rw [dumbbellBicyclic_adj_inl_inr]; exact Or.inr ⟨rfl, by dsimp only [v₂]; simp; omega⟩
      · dsimp only [v₃]; split_ifs with hp1
        · simp only [dumbbellBicyclic_adj_inl_inl]
          exact ⟨by decide, 1, by simp [hp1], by decide⟩
        · simp
    · rw [card_neighborFinset_eq_degree, degree_dumbbellBicyclic_inl_zero hm hp hq,
        Finset.card_insert_of_notMem hnm1, Finset.card_insert_of_notMem hnm2,
        Finset.card_singleton]
  rw [hnbr, Finset.sum_insert hnm1, Finset.sum_insert hnm2, Finset.sum_singleton]; ring

private lemma sum_neighborFinset_dumbbell_inl_one {m p q : ℕ} (hm : 3 ≤ m) (hp : 1 ≤ p)
    (hq : 3 ≤ q) (f : (Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1)) → ℝ) :
    ∑ u ∈ (dumbbellBicyclic m p q).neighborFinset (Sum.inl 1), f u =
      f (Sum.inr ⟨2, (⟨0, by omega⟩ : Fin (q - 1))⟩) +
      f (Sum.inr ⟨2, (⟨q - 2, by omega⟩ : Fin (q - 1))⟩) +
      f (if hp1 : p = 1 then Sum.inl 0 else Sum.inr ⟨1, (⟨p - 2, by omega⟩ : Fin (p - 1))⟩) := by
  let v₁ : Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1) :=
    Sum.inr ⟨2, (⟨0, by omega⟩ : Fin (q - 1))⟩
  let v₂ : Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1) :=
    Sum.inr ⟨2, (⟨q - 2, by omega⟩ : Fin (q - 1))⟩
  let v₃ : Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1) :=
    if hp1 : p = 1 then Sum.inl 0 else Sum.inr ⟨1, (⟨p - 2, by omega⟩ : Fin (p - 1))⟩
  have h12 : v₁ ≠ v₂ := by
    intro h; have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2)
    dsimp only at this; omega
  have h13 : v₁ ≠ v₃ := by
    dsimp only [v₁, v₃]; split_ifs
    · intro h; cases h
    · intro h; have hfst : (2 : Fin 3) = 1 := congrArg Sigma.fst (Sum.inr.inj h)
      exact absurd hfst (by decide)
  have h23 : v₂ ≠ v₃ := by
    dsimp only [v₂, v₃]; split_ifs
    · intro h; cases h
    · intro h; have hfst : (2 : Fin 3) = 1 := congrArg Sigma.fst (Sum.inr.inj h)
      exact absurd hfst (by decide)
  have hnm1 : v₁ ∉ ({v₂, v₃} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13⟩
  have hnm2 : v₂ ∉ ({v₃} : Finset _) := by simp only [Finset.mem_singleton]; exact h23
  have hnbr : (dumbbellBicyclic m p q).neighborFinset (Sum.inl 1) = {v₁, v₂, v₃} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [mem_neighborFinset]
      rcases hz with rfl | rfl | rfl
      · simp [v₁]
      · rw [dumbbellBicyclic_adj_inl_inr]; exact Or.inr ⟨rfl, by dsimp only [v₂]; simp; omega⟩
      · dsimp only [v₃]; split_ifs with hp1
        · simp only [dumbbellBicyclic_adj_inl_inl]
          exact ⟨by decide, 1, by simp [hp1], by decide⟩
        · rw [dumbbellBicyclic_adj_inl_inr]; exact Or.inr ⟨rfl, by simp; omega⟩
    · rw [card_neighborFinset_eq_degree, degree_dumbbellBicyclic_inl_one hm hp hq,
        Finset.card_insert_of_notMem hnm1, Finset.card_insert_of_notMem hnm2,
        Finset.card_singleton]
  rw [hnbr, Finset.sum_insert hnm1, Finset.sum_insert hnm2, Finset.sum_singleton]; ring

/-- Balancing step for dumbbell bicyclic graphs: if `3 ≤ m`, `1 ≤ p`, and `m + 2 ≤ q`, then
`ρ(B(m + 1, p, q - 1)) < ρ(B(m, p, q))`. -/
theorem adjSpectralRadius_dumbbellBicyclic_balance_lt {m p q : ℕ} (hm : 3 ≤ m) (hp : 1 ≤ p)
    (hmq : m + 2 ≤ q) :
    (dumbbellBicyclic (m + 1) p (q - 1)).adjSpectralRadius <
      (dumbbellBicyclic m p q).adjSpectralRadius := by
  have hq : 3 ≤ q := by omega
  obtain ⟨t, ht, ht_eq⟩ :=
    exists_pos_two_mul_cosh_eq (two_lt_adjSpectralRadius_dumbbellBicyclic hm hp hq)
  obtain ⟨hrow0, hrow1, _⟩ := dumbbellBicyclic_branch_eqs hm hp hq ht ht_eq
  let hConn := connected_dumbbellBicyclic hm hp hq
  let a := perronVec hConn (Sum.inl 0)
  let b := perronVec hConn (Sum.inl 1)
  have ha_pos : 0 < a := perronVec_pos hConn (Sum.inl 0)
  have hb_pos : 0 < b := perronVec_pos hConn (Sum.inl 1)
  let c : ℝ := Real.sinh t / Real.sinh ((p : ℝ) * t)
  let d : ℝ := Real.sinh (((p : ℝ) - 1) * t) / Real.sinh ((p : ℝ) * t)
  have hc_pos : 0 < c :=
    div_pos (Real.sinh_pos_iff.mpr ht)
      (Real.sinh_pos_iff.mpr (mul_pos (Nat.cast_pos.mpr hp) ht))
  have hscale : ∀ (k i : ℕ) (x : ℝ), pathDiffSol t k i x x = x * pathDiffSol t k i 1 1 := by
    intro k i x; rw [pathDiffSol_def, pathDiffSol_def]; ring
  have hsymm : ∀ (k i : ℕ), i ≤ k →
      pathDiffSol t k i 1 1 = pathDiffSol t k (k - i) 1 1 := by
    intro k i hik; rw [pathDiffSol_def, pathDiffSol_def, Nat.cast_sub hik]
    have hsub : (k : ℝ) - ((k : ℝ) - (i : ℝ)) = (i : ℝ) := by ring
    rw [hsub]; congr 1; ring
  have hp1_eq : ∀ u v : ℝ, pathDiffSol t p 1 u v = v * c + u * d := by
    intro u v; rw [pathDiffSol_def]; simp only [Nat.cast_one, one_mul, c, d]; ring
  have hpm1_eq : ∀ u v : ℝ, pathDiffSol t p (p - 1) u v = v * d + u * c := by
    intro u v; rw [pathDiffSol_def, Nat.cast_sub hp, Nat.cast_one]
    have h1 : (p : ℝ) - ((p : ℝ) - 1) = 1 := by ring
    rw [h1]; simp only [one_mul, c, d]; ring
  let g : ℕ → ℝ := fun n ↦ 2 * Real.cosh t - 2 * pathDiffSol t n 1 1 1 - d
  have hgm_eq : g m * a = c * b := by
    rw [hscale m 1 a, hp1_eq a b] at hrow0; dsimp only [g]; linarith
  have hgq_eq : g q * b = c * a := by
    rw [hscale q 1 b, hpm1_eq a b] at hrow1; dsimp only [g]; linarith
  have hgm_pos : 0 < g m := by nlinarith
  have hgq_pos : 0 < g q := by nlinarith
  have hprod_eq : g m * g q = c ^ 2 := by
    have hmul : (g m * g q) * (a * b) = c ^ 2 * (a * b) := by
      calc (g m * g q) * (a * b) = (g m * a) * (g q * b) := by ring
        _ = (c * b) * (c * a) := by rw [hgm_eq, hgq_eq]
        _ = c ^ 2 * (a * b) := by ring
    exact mul_right_cancel₀ (mul_pos ha_pos hb_pos).ne' hmul
  have hg_lt1 : g m < g (m + 1) := by
    dsimp only [g]
    linarith [pathDiffSol_one_one_strictAnti ht (by omega : 1 ≤ m) (by omega : m < m + 1)]
  have hg_le : g (m + 1) ≤ g (q - 1) := by
    dsimp only [g]
    rcases eq_or_lt_of_le (by omega : m + 1 ≤ q - 1) with heq | hlt
    · rw [heq]
    · linarith [pathDiffSol_one_one_strictAnti ht (by omega : 1 ≤ m + 1) hlt]
  have hg_lt2 : g (q - 1) < g q := by
    dsimp only [g]
    linarith [pathDiffSol_one_one_strictAnti ht (by omega : 1 ≤ q - 1) (by omega : q - 1 < q)]
  have hg_sum : g m + g q < g (m + 1) + g (q - 1) := by
    dsimp only [g]
    linarith [pathDiffSol_one_one_strictConvex ht (by omega : 1 ≤ m) hmq]
  have hprod_gt : c ^ 2 < g (m + 1) * g (q - 1) := by
    have hid :
        g (m + 1) * g (q - 1) - g m * g q =
          (g (m + 1) - g m) * (g q - g (m + 1)) +
            g (m + 1) * (g (m + 1) + g (q - 1) - g m - g q) := by ring
    nlinarith
  -- Construct strictly positive sub-eigenvector `y` on `B(m + 1, p, q - 1)`.
  let a' : ℝ := c
  let b' : ℝ := g (m + 1)
  have ha'_pos : 0 < a' := hc_pos
  have hb'_pos : 0 < b' := hgm_pos.trans hg_lt1
  let hm' : 3 ≤ m + 1 := by omega
  let hq' : 3 ≤ q - 1 := by omega
  let hValid' := isSimpleSubdivision_dumbbell_iff.mpr ⟨hm', hp, hq'⟩
  let y : (Fin 2 ⊕ Σ e : Fin 3, Fin (![m + 1, p, q - 1] e - 1)) → ℝ := fun
    | Sum.inl 0 => a'
    | Sum.inl 1 => b'
    | Sum.inr ⟨0, i⟩ => pathDiffSol t (m + 1) (i.1 + 1) a' a'
    | Sum.inr ⟨1, j⟩ => pathDiffSol t p (j.1 + 1) a' b'
    | Sum.inr ⟨2, i⟩ => pathDiffSol t (q - 1) (i.1 + 1) b' b'
  have hy_pos : ∀ z, 0 < y z := by
    rintro (u | ⟨e, i⟩)
    · fin_cases u
      · exact ha'_pos
      · exact hb'_pos
    · have hi := i.2
      fin_cases e
      · simp at hi; exact pathDiffSol_pos_ab ht (by omega) (by omega) ha'_pos ha'_pos
      · simp at hi; exact pathDiffSol_pos_ab ht (by omega) (by omega) ha'_pos hb'_pos
      · simp at hi; exact pathDiffSol_pos_ab ht (by omega) (by omega) hb'_pos hb'_pos
  have hy_ne : y ≠ 0 := fun h0 ↦ (hy_pos (Sum.inl 0)).ne' (congrFun h0 (Sum.inl 0))
  have hrow0' :
      ((dumbbellBicyclic (m + 1) p (q - 1)).adjMatrix ℝ *ᵥ y) (Sum.inl 0) =
        (2 * Real.cosh t) * a' := by
    rw [adjMatrix_mulVec_apply, sum_neighborFinset_dumbbell_inl_zero hm' hp hq']
    have hv1 : y (Sum.inr ⟨0, (⟨0, by omega⟩ : Fin (m + 1 - 1))⟩) =
        a' * pathDiffSol t (m + 1) 1 1 1 := by
      change pathDiffSol t (m + 1) 1 a' a' = _; exact hscale (m + 1) 1 a'
    have hv2 : y (Sum.inr ⟨0, (⟨m + 1 - 2, by omega⟩ : Fin (m + 1 - 1))⟩) =
        a' * pathDiffSol t (m + 1) 1 1 1 := by
      change pathDiffSol t (m + 1) (m + 1 - 2 + 1) a' a' = _
      rw [hscale, hsymm (m + 1) (m + 1 - 2 + 1) (by omega)]; congr 2; omega
    have hv3 : y (if hp1 : p = 1 then Sum.inl 1 else Sum.inr ⟨1, (⟨0, by omega⟩ : Fin (p - 1))⟩) =
        b' * c + a' * d := by
      split_ifs with hp1
      · subst hp1
        have hc1 : c = 1 := by simp [c, (Real.sinh_pos_iff.mpr ht).ne']
        have hd0 : d = 0 := by simp [d]
        dsimp only [y]; rw [hc1, hd0]; ring
      · change pathDiffSol t p 1 a' b' = _; exact hp1_eq a' b'
    rw [hv1, hv2, hv3]
    dsimp only [a', b', g] at *
    linarith
  have hrow1' :
      ((dumbbellBicyclic (m + 1) p (q - 1)).adjMatrix ℝ *ᵥ y) (Sum.inl 1) <
        (2 * Real.cosh t) * b' := by
    rw [adjMatrix_mulVec_apply, sum_neighborFinset_dumbbell_inl_one hm' hp hq']
    have hv1 : y (Sum.inr ⟨2, (⟨0, by omega⟩ : Fin (q - 1 - 1))⟩) =
        b' * pathDiffSol t (q - 1) 1 1 1 := by
      change pathDiffSol t (q - 1) 1 b' b' = _; exact hscale (q - 1) 1 b'
    have hv2 : y (Sum.inr ⟨2, (⟨q - 1 - 2, by omega⟩ : Fin (q - 1 - 1))⟩) =
        b' * pathDiffSol t (q - 1) 1 1 1 := by
      change pathDiffSol t (q - 1) (q - 1 - 2 + 1) b' b' = _
      rw [hscale, hsymm (q - 1) (q - 1 - 2 + 1) (by omega)]; congr 2; omega
    have hv3 :
        y (if hp1 : p = 1 then Sum.inl 0 else Sum.inr ⟨1, (⟨p - 2, by omega⟩ : Fin (p - 1))⟩) =
        b' * d + a' * c := by
      split_ifs with hp1
      · subst hp1
        have hc1 : c = 1 := by simp [c, (Real.sinh_pos_iff.mpr ht).ne']
        have hd0 : d = 0 := by simp [d]
        dsimp only [y]; rw [hc1, hd0]; ring
      · change pathDiffSol t p (p - 2 + 1) a' b' = _
        have h2 : p - 2 + 1 = p - 1 := by omega
        rw [h2]; exact hpm1_eq a' b'
    rw [hv1, hv2, hv3]
    dsimp only [a', b', g] at *
    nlinarith
  have hle_all :
      ∀ z, ((dumbbellBicyclic (m + 1) p (q - 1)).adjMatrix ℝ *ᵥ y) z ≤
        (2 * Real.cosh t) * y z := by
    rintro (u | ⟨e, i⟩)
    · fin_cases u
      · change ((dumbbellBicyclic (m + 1) p (q - 1)).adjMatrix ℝ *ᵥ y) (Sum.inl 0) ≤
          (2 * Real.cosh t) * a'
        exact hrow0'.le
      · change ((dumbbellBicyclic (m + 1) p (q - 1)).adjMatrix ℝ *ᵥ y) (Sum.inl 1) ≤
          (2 * Real.cosh t) * b'
        exact hrow1'.le
    · let w := chainWalk hValid' e
      have hlen : w.length = ![m + 1, p, q - 1] e := chainWalk_length hValid' e
      have hlen_pos : 1 ≤ ![m + 1, p, q - 1] e := (isSimpleSubdivision_iff.mp hValid').1 e
      have hi_lt : i.1 + 1 < ![m + 1, p, q - 1] e := by have := i.2; omega
      let α : ℝ := match e with | 0 => a' | 1 => a' | 2 => b'
      let β : ℝ := match e with | 0 => a' | 1 => b' | 2 => b'
      have hy_get : ∀ r : ℕ, r ≤ ![m + 1, p, q - 1] e →
          y (w.getVert r) = pathDiffSol t (![m + 1, p, q - 1] e) r α β := by
        intro r hr
        rcases eq_or_ne r 0 with rfl | hr0
        · rw [Walk.getVert_zero, pathDiffSol_zero ht hlen_pos]
          fin_cases e <;> rfl
        · by_cases hrk : r = ![m + 1, p, q - 1] e
          · subst hrk
            have hrw : w.getVert (![m + 1, p, q - 1] e) =
                Sum.inl ((![0, 1, 1] : Fin 3 → Fin 2) e) := by rw [← hlen, Walk.getVert_length]
            rw [hrw, pathDiffSol_self ht hlen_pos]
            fin_cases e <;> rfl
          · have h1 := chainWalk_getVert_of_pos_of_lt hValid' e (k := r) (by omega) (by omega)
            have h1' : w.getVert r = Sum.inr ⟨e, ⟨r - 1, by omega⟩⟩ := by simpa using h1
            rw [h1']
            have hsub : r - 1 + 1 = r := by omega
            fin_cases e <;> (dsimp only [y, α, β]; rw [hsub]; rfl)
      have hy_i : y (Sum.inr ⟨e, i⟩) = pathDiffSol t (![m + 1, p, q - 1] e) (i.1 + 1) α β := by
        fin_cases e <;> rfl
      have hi_eq : (Sum.inr ⟨e, i⟩ : Fin 2 ⊕ Σ e' : Fin 3, Fin (![m + 1, p, q - 1] e' - 1)) =
          Sum.inr ⟨e, ⟨i.1, by omega⟩⟩ := rfl
      rw [adjMatrix_mulVec_apply, hi_eq, sum_neighborFinset_dumbbell_inr hm' hp hq' e hi_lt,
        hy_get i.1 (by omega), hy_get (i.1 + 2) (by omega), ← hi_eq, hy_i]
      linarith [pathDiffSol_recurrence t (![m + 1, p, q - 1] e) i.1 α β]
  rw [← ht_eq]
  exact (perronFrobenius_subeig_lt (connected_dumbbellBicyclic hm' hp hq')
    (fun z ↦ (hy_pos z).le) hy_ne hle_all ⟨Sum.inl 1, hrow1'⟩).2

/-- Spread monotonicity for dumbbell bicyclic graphs: for fixed `p` and `m + q`, `ρ(B(m, p, q))`
decreases strictly as `max m q - min m q` decreases. -/
theorem adjSpectralRadius_dumbbellBicyclic_le_of_spread_le {m₁ q₁ m₂ q₂ p : ℕ} (hm₁ : 3 ≤ m₁)
    (hq₁ : 3 ≤ q₁) (hm₂ : 3 ≤ m₂) (hq₂ : 3 ≤ q₂) (hp : 1 ≤ p) (hsum : m₁ + q₁ = m₂ + q₂)
    (hsp : max m₂ q₂ - min m₂ q₂ ≤ max m₁ q₁ - min m₁ q₁) :
    (dumbbellBicyclic m₂ p q₂).adjSpectralRadius ≤
        (dumbbellBicyclic m₁ p q₁).adjSpectralRadius ∧
      ((dumbbellBicyclic m₂ p q₂).adjSpectralRadius =
          (dumbbellBicyclic m₁ p q₁).adjSpectralRadius ↔
        max m₂ q₂ - min m₂ q₂ = max m₁ q₁ - min m₁ q₁) := by
  suffices hord : ∀ a₁ b₁ a₂ b₂ : ℕ, 3 ≤ a₁ → a₁ ≤ b₁ → 3 ≤ a₂ → a₂ ≤ b₂ →
      a₁ + b₁ = a₂ + b₂ → b₂ - a₂ ≤ b₁ - a₁ →
      (dumbbellBicyclic a₂ p b₂).adjSpectralRadius ≤
          (dumbbellBicyclic a₁ p b₁).adjSpectralRadius ∧
        ((dumbbellBicyclic a₂ p b₂).adjSpectralRadius =
            (dumbbellBicyclic a₁ p b₁).adjSpectralRadius ↔ b₂ - a₂ = b₁ - a₁) by
    have hs1 : (dumbbellBicyclic m₁ p q₁).adjSpectralRadius =
        (dumbbellBicyclic (min m₁ q₁) p (max m₁ q₁)).adjSpectralRadius := by
      rcases le_total m₁ q₁ with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h]
        exact adjSpectralRadius_dumbbellBicyclic_symm m₁ p q₁
    have hs2 : (dumbbellBicyclic m₂ p q₂).adjSpectralRadius =
        (dumbbellBicyclic (min m₂ q₂) p (max m₂ q₂)).adjSpectralRadius := by
      rcases le_total m₂ q₂ with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h]
        exact adjSpectralRadius_dumbbellBicyclic_symm m₂ p q₂
    rw [hs1, hs2]
    exact hord (min m₁ q₁) (max m₁ q₁) (min m₂ q₂) (max m₂ q₂) (by omega) (by omega)
      (by omega) (by omega) (by omega) hsp
  intro a₁ b₁ a₂ b₂ ha₁ hab₁ ha₂ hab₂ hsum' hsp'
  suffices hind : ∀ d a₁ b₁ : ℕ, a₂ - a₁ = d → 3 ≤ a₁ → a₁ ≤ b₁ →
      a₁ + b₁ = a₂ + b₂ → a₁ ≤ a₂ →
      (dumbbellBicyclic a₂ p b₂).adjSpectralRadius ≤
          (dumbbellBicyclic a₁ p b₁).adjSpectralRadius ∧
        ((dumbbellBicyclic a₂ p b₂).adjSpectralRadius =
            (dumbbellBicyclic a₁ p b₁).adjSpectralRadius ↔ b₂ - a₂ = b₁ - a₁) from
    hind (a₂ - a₁) a₁ b₁ rfl ha₁ hab₁ hsum' (by omega)
  intro d
  induction d with
  | zero =>
    intro a₁ b₁ hd _ _ hsum'' _
    have h1 : a₁ = a₂ := by omega
    have h2 : b₁ = b₂ := by omega
    subst h1; subst h2; exact ⟨le_rfl, by simp⟩
  | succ d ih =>
    intro a₁ b₁ hd ha₁' hab₁' hsum'' ha_le
    have hlt := adjSpectralRadius_dumbbellBicyclic_balance_lt ha₁' hp (by omega : a₁ + 2 ≤ b₁)
    have hrec := ih (a₁ + 1) (b₁ - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hstr : (dumbbellBicyclic a₂ p b₂).adjSpectralRadius <
        (dumbbellBicyclic a₁ p b₁).adjSpectralRadius := lt_of_le_of_lt hrec.1 hlt
    exact ⟨hstr.le, ⟨fun heq ↦ absurd heq hstr.ne, fun h0 ↦ by omega⟩⟩

end DumbbellBalancing

/-! ### 4. Balanced-versus-Diagonal Dumbbell Comparison -/

section BalancedVsDiagonal

/-- For every integer `k ≥ 3`, `ρ(B(k + 1, k - 1, k + 1)) < ρ(B(k, k, k))`. -/
theorem adjSpectralRadius_dumbbellBicyclic_balanced_lt_diagonal {k : ℕ} (hk : 3 ≤ k) :
    (dumbbellBicyclic (k + 1) (k - 1) (k + 1)).adjSpectralRadius <
      (dumbbellBicyclic k k k).adjSpectralRadius := by
  have h1 : (dumbbellBicyclic k (k - 1) (k + 2)).adjSpectralRadius =
      (dumbbellBicyclic k k k).adjSpectralRadius :=
    (adjSpectralRadius_dumbbellBicyclic_step_le hk le_rfl le_rfl).2.mpr ⟨rfl, rfl⟩
  have h2 : (dumbbellBicyclic (k + 1) (k - 1) (k + 2 - 1)).adjSpectralRadius <
      (dumbbellBicyclic k (k - 1) (k + 2)).adjSpectralRadius :=
    adjSpectralRadius_dumbbellBicyclic_balance_lt hk (by omega) (by omega)
  have hsub : k + 2 - 1 = k + 1 := by omega
  rw [hsub] at h2
  exact h2.trans_eq h1

end BalancedVsDiagonal

end Papers.arxiv_2304_06290
