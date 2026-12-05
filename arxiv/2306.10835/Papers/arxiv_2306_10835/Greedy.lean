module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Lesage-Landry, Julien Pallage,
   "Online Dynamic Submodular Optimization", arXiv:2306.10835 (v3),
   https://arxiv.org/abs/2306.10835.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10835.Preliminaries

import Mathlib.Data.Finset.SymmDiff

/-!
# Greedy Algorithms for Online Dynamic Submodular Optimization

This module formalizes Section 3 of *Online Dynamic Submodular Optimization*
(`arXiv:2306.10835v3` by Antoine Lesage-Landry and Julien Pallage):

* **Surrogate approximations and regularity (`IsBetaApprox`, `IsBoundedOn`,
  `IsSymmDiffLipschitz`)**: multiplicative $\beta$-approximation functions ($\beta \ge 1$,
  Definition 3.1), uniform boundedness on the feasible collection `Sset` (Assumption 3.2),
  symmetric-difference Lipschitz continuity `|f S₁ - f S₂| ≤ L · card (S₁ ∆ S₂)`
  (Assumption 3.3), and `isSymmDiffLipschitz_of_bounded`.
* **Online Submodular Greedy Algorithm (`IsRoundMinimizer`, `IsOSGASequence`)**: greedy update
  `S_{t+1} ∈ argmin_{S ∈ Sset} ftilde_t(S)` (Eq. (3)) using the previous round's surrogate
  objective.
* **Dynamic $\alpha$-regret and Hannan consistency for `OSGA` (repaired Theorem 3.4 and
  Corollary 3.5)**: `osga_dynamicAlphaRegret_le_cardPathVariation`, `osga_dynamicAlphaRegret_le`,
  `osga_sublinear`, and the unconstrained specializations
  `osga_unconstrained_dynamicRegret_le_cardPathVariation`, `osga_unconstrained_dynamicRegret_le`,
  and `osga_unconstrained_sublinear` (Eq. (6), holding for arbitrary signed objectives).
* **Generic approximation and `OSGGA` (Definition 3.6 and repaired Corollary 3.7)**: square-root
  linear surrogate `genericApprox`, `IsGenericApprox`, `isSymmDiffLipschitz_sq_genericApprox`,
  `osgga_dynamicAlphaRegret_le_cardPathVariation`, `osgga_dynamicAlphaRegret_le`, and
  `osgga_sublinear`.

## Main declarations

* `IsBetaApprox`, `isBetaApprox_def`, `isBetaApprox_self`.
* `IsBoundedOn`, `isBoundedOn_def`, `isBoundedOn_univ_iff`.
* `IsSymmDiffLipschitz`, `isSymmDiffLipschitz_def`, `isSymmDiffLipschitz_of_bounded`.
* `IsRoundMinimizer`, `isRoundMinimizer_def`, `IsRoundMinimizer.mem`, `IsRoundMinimizer.le`.
* `IsOSGASequence`, `isOSGASequence_def`, `IsOSGASequence.mem`, `IsOSGASequence.succ_eq`.
* `osga_dynamicAlphaRegret_le_cardPathVariation`, `osga_dynamicAlphaRegret_le`, `osga_sublinear`.
* `osga_unconstrained_dynamicRegret_le_cardPathVariation`,
  `osga_unconstrained_dynamicRegret_le`, `osga_unconstrained_sublinear`.
* `genericApprox`, `genericApprox_def`, `genericApprox_sq`, `IsGenericApprox`,
  `isGenericApprox_def`, `isSymmDiffLipschitz_sq_genericApprox`.
* `osgga_dynamicAlphaRegret_le_cardPathVariation`, `osgga_dynamicAlphaRegret_le`,
  `osgga_sublinear`.

## Source correspondence

* Section 3, Definition 3.1 (`β`-approximation function): `IsBetaApprox`.
* Section 3, Eq. (3) and Assumptions 3.2–3.3: `IsOSGASequence`, `IsBoundedOn`,
  `IsSymmDiffLipschitz`, `isSymmDiffLipschitz_of_bounded`.
* Section 3, Theorem 3.4 (Eqs. (4)–(5)): `osga_dynamicAlphaRegret_le_cardPathVariation`,
  `osga_dynamicAlphaRegret_le`, `osga_sublinear`.
* Section 3, Corollary 3.5 (Eq. (6)): `osga_unconstrained_dynamicRegret_le_cardPathVariation`,
  `osga_unconstrained_dynamicRegret_le`, `osga_unconstrained_sublinear`.
* Section 3, Definition 3.6 and Corollary 3.7 (Eqs. (7)–(8), `OSGGA`): `genericApprox`,
  `IsGenericApprox`, `isSymmDiffLipschitz_sq_genericApprox`,
  `osgga_dynamicAlphaRegret_le_cardPathVariation`, `osgga_dynamicAlphaRegret_le`,
  `osgga_sublinear`.

## Formalization notes

* In Theorem 3.4, Corollary 3.5, and Corollary 3.7, the initial round $t = 1$ has no preceding
  round $t = 0$, so the round-1 regret contribution `f_0(S_0) - α f_0(S_0^⋆)` appears explicitly in
  the regret upper bounds; Theorem 3.4 also requires nonnegativity of `f_t` on `Sset` when `α > β`
  so that `(1 - α / β) ftilde_t(StildeStar_{t-1}) ≤ 0` (not needed for Corollary 3.5 where
  `α = β = 1`).
* Theorem 3.4, Corollary 3.5, and Corollary 3.7 conflate symmetric-difference cardinality variation
  `∑ card (S_t^⋆ ∆ S_{t-1}^⋆)` with Euclidean path variation `∑ √(card (S_t^⋆ ∆ S_{t-1}^⋆))`,
  omitting the `√(card V)` factor when passing to `pathVariation`.
* In Corollary 3.7 (`OSGGA`), the proof requires `0 < ν ≤ f_t(S)` and `γ ≤ α`, and yields
  coefficient `γ^2 Ltilde / ((1 + α) ν)` on `cardPathVariation` (and
  `γ^2 Ltilde √(card V) / ((1 + α) ν)` on `pathVariation`), rather than
  `4 α^2 Ltilde L / ((1 + α) ν)` or `γ^2 Ltilde L / ν` written in the source.
* For `α > 1`, `dynamicAlphaRegret` can be negative when online decisions outperform `α` times
  the round optimum, so Hannan consistency for `α`-regret is stated for the positive part
  `max (dynamicAlphaRegret T α (f T) (S T) (Sstar T)) 0`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2306_10835

/-! ### Approximation, boundedness, and symmetric-difference Lipschitz regularity -/

section Regularity

variable {V : Type*}

/-- A set function `ftilde` is a `β`-approximation of `f` (`1 ≤ β`) if
`f S ≤ ftilde S ≤ β * f S` for every `S : Finset V`. -/
def IsBetaApprox (β : ℝ) (f ftilde : Finset V → ℝ) : Prop :=
  1 ≤ β ∧ ∀ S : Finset V, f S ≤ ftilde S ∧ ftilde S ≤ β * f S

/-- Definitional characterization of `IsBetaApprox`. -/
theorem isBetaApprox_def (β : ℝ) (f ftilde : Finset V → ℝ) :
    IsBetaApprox β f ftilde ↔ 1 ≤ β ∧ ∀ S : Finset V, f S ≤ ftilde S ∧ ftilde S ≤ β * f S :=
  Iff.rfl

/-- Every set function is a `1`-approximation of itself. -/
@[simp]
theorem isBetaApprox_self (f : Finset V → ℝ) : IsBetaApprox 1 f f :=
  ⟨le_rfl, fun _ ↦ ⟨le_rfl, by rw [one_mul]⟩⟩

/-- A set function `f` is bounded by `M` on `Sset` if `|f S| ≤ M` for all `S ∈ Sset`. -/
def IsBoundedOn (Sset : Set (Finset V)) (f : Finset V → ℝ) (M : ℝ) : Prop :=
  ∀ S ∈ Sset, |f S| ≤ M

/-- Definitional characterization of `IsBoundedOn`. -/
theorem isBoundedOn_def (Sset : Set (Finset V)) (f : Finset V → ℝ) (M : ℝ) :
    IsBoundedOn Sset f M ↔ ∀ S ∈ Sset, |f S| ≤ M :=
  Iff.rfl

/-- Boundedness on `Set.univ` reduces to global boundedness. -/
@[simp]
theorem isBoundedOn_univ_iff (f : Finset V → ℝ) (M : ℝ) :
    IsBoundedOn Set.univ f M ↔ ∀ S : Finset V, |f S| ≤ M := by
  simp [isBoundedOn_def]

/-- A set function `f` is `L`-Lipschitz with respect to symmetric-difference cardinality if
`|f S₁ - f S₂| ≤ L * card (S₁ ∆ S₂)` for all `S₁, S₂ : Finset V`. -/
def IsSymmDiffLipschitz [DecidableEq V] (f : Finset V → ℝ) (L : ℝ) : Prop :=
  ∀ S₁ S₂ : Finset V, |f S₁ - f S₂| ≤ L * (symmDiffCard S₁ S₂ : ℝ)

/-- Definitional characterization of `IsSymmDiffLipschitz`. -/
theorem isSymmDiffLipschitz_def [DecidableEq V] (f : Finset V → ℝ) (L : ℝ) :
    IsSymmDiffLipschitz f L ↔
      ∀ S₁ S₂ : Finset V, |f S₁ - f S₂| ≤ L * (symmDiffCard S₁ S₂ : ℝ) :=
  Iff.rfl

/-- Any globally bounded set function (`|f S| ≤ M` with `0 ≤ M`) is `(2 * M)`-Lipschitz with
respect to symmetric-difference cardinality. -/
theorem isSymmDiffLipschitz_of_bounded [DecidableEq V] {f : Finset V → ℝ} {M : ℝ}
    (hM : ∀ S : Finset V, |f S| ≤ M) (hM0 : 0 ≤ M) :
    IsSymmDiffLipschitz f (2 * M) := by
  intro S₁ S₂
  by_cases hEq : S₁ = S₂
  · subst hEq
    simp
  · have hne : (symmDiff S₁ S₂).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hEmpty
      exact hEq (symmDiff_eq_bot.mp hEmpty)
    have hcard : (1 : ℝ) ≤ (symmDiffCard S₁ S₂ : ℝ) := by
      rw [symmDiffCard_def]
      exact_mod_cast hne.card_pos
    calc
      |f S₁ - f S₂| ≤ |f S₁| + |f S₂| := abs_sub _ _
      _ ≤ M + M := add_le_add (hM S₁) (hM S₂)
      _ = (2 * M) * 1 := by ring
      _ ≤ (2 * M) * (symmDiffCard S₁ S₂ : ℝ) :=
        mul_le_mul_of_nonneg_left hcard (by positivity)

end Regularity

/-! ### Round minimizers and the `OSGA` update sequence -/

section Sequence

variable {V : Type*}

/-- `Sstar` is a round minimizer of `g` over `Sset` if `Sstar ∈ Sset` and
`g Sstar ≤ g S` for every `S ∈ Sset`. -/
def IsRoundMinimizer (Sset : Set (Finset V)) (g : Finset V → ℝ) (Sstar : Finset V) : Prop :=
  Sstar ∈ Sset ∧ ∀ S ∈ Sset, g Sstar ≤ g S

/-- Definitional characterization of `IsRoundMinimizer`. -/
theorem isRoundMinimizer_def (Sset : Set (Finset V)) (g : Finset V → ℝ) (Sstar : Finset V) :
    IsRoundMinimizer Sset g Sstar ↔ Sstar ∈ Sset ∧ ∀ S ∈ Sset, g Sstar ≤ g S :=
  Iff.rfl

/-- A round minimizer lies in the feasible set `Sset`. -/
theorem IsRoundMinimizer.mem {Sset : Set (Finset V)} {g : Finset V → ℝ} {Sstar : Finset V}
    (h : IsRoundMinimizer Sset g Sstar) :
    Sstar ∈ Sset :=
  h.1

/-- A round minimizer achieves objective value at most that of any feasible set `S ∈ Sset`. -/
theorem IsRoundMinimizer.le {Sset : Set (Finset V)} {g : Finset V → ℝ} {Sstar : Finset V}
    (h : IsRoundMinimizer Sset g Sstar) {S : Finset V} (hS : S ∈ Sset) :
    g Sstar ≤ g S :=
  h.2 S hS

/-- A pair `(S, StildeStar)` forms an `OSGA` sequence over horizon `T` for surrogate objectives
`ftilde` on `Sset` if the initial decision lies in `Sset`, `StildeStar t` minimizes `ftilde t`
over `Sset` at every round `t`, and `S (t + 1) = StildeStar t` for `t + 1 < T`. -/
def IsOSGASequence (T : ℕ) (Sset : Set (Finset V)) (ftilde : Fin T → Finset V → ℝ)
    (S StildeStar : Fin T → Finset V) : Prop :=
  (∀ hT : 0 < T, S ⟨0, hT⟩ ∈ Sset) ∧
    (∀ t : Fin T, IsRoundMinimizer Sset (ftilde t) (StildeStar t)) ∧
    (∀ t : Fin (T - 1), S ⟨t.1 + 1, by omega⟩ = StildeStar ⟨t.1, by omega⟩)

/-- Definitional characterization of `IsOSGASequence`. -/
theorem isOSGASequence_def (T : ℕ) (Sset : Set (Finset V)) (ftilde : Fin T → Finset V → ℝ)
    (S StildeStar : Fin T → Finset V) :
    IsOSGASequence T Sset ftilde S StildeStar ↔
      (∀ hT : 0 < T, S ⟨0, hT⟩ ∈ Sset) ∧
        (∀ t : Fin T, IsRoundMinimizer Sset (ftilde t) (StildeStar t)) ∧
        (∀ t : Fin (T - 1), S ⟨t.1 + 1, by omega⟩ = StildeStar ⟨t.1, by omega⟩) :=
  Iff.rfl

/-- Every decision `S t` in an `OSGA` sequence belongs to `Sset`. -/
theorem IsOSGASequence.mem {T : ℕ} {Sset : Set (Finset V)} {ftilde : Fin T → Finset V → ℝ}
    {S StildeStar : Fin T → Finset V} (h : IsOSGASequence T Sset ftilde S StildeStar)
    (t : Fin T) :
    S t ∈ Sset := by
  rcases t with ⟨k, hk⟩
  cases k with
  | zero => exact h.1 hk
  | succ m =>
    have hm : m < T - 1 := by omega
    have heq : S ⟨m + 1, hk⟩ = StildeStar ⟨m, by omega⟩ := h.2.2 ⟨m, hm⟩
    rw [heq]
    exact (h.2.1 ⟨m, by omega⟩).mem

/-- On a successor horizon `T + 1`, `S t.succ = StildeStar t.castSucc`. -/
theorem IsOSGASequence.succ_eq {T : ℕ} {Sset : Set (Finset V)}
    {ftilde : Fin (T + 1) → Finset V → ℝ} {S StildeStar : Fin (T + 1) → Finset V}
    (h : IsOSGASequence (T + 1) Sset ftilde S StildeStar) (t : Fin T) :
    S t.succ = StildeStar t.castSucc :=
  h.2.2 ⟨t.1, by omega⟩

end Sequence

/-! ### Shared horizon-summation and sublinearity helpers -/

section Helpers

private lemma cardPathVariation_zero_eq {V : Type*} [DecidableEq V]
    (Sstar : Fin 0 → Finset V) :
    cardPathVariation 0 Sstar = 0 := by
  rw [cardPathVariation_def]
  simp

private lemma dynamicAlphaRegret_le_of_step {V : Type*} [DecidableEq V]
    {T : ℕ} {α c : ℝ} {f : Fin T → Finset V → ℝ} {S Sstar Z : Fin T → Finset V}
    (hstep : ∀ (T' : ℕ) (hT : T = T' + 1) (t : Fin T'),
      f ⟨t.1 + 1, by omega⟩ (S ⟨t.1 + 1, by omega⟩) -
        α * f ⟨t.1 + 1, by omega⟩ (Sstar ⟨t.1 + 1, by omega⟩) ≤
        c * (symmDiffCard (Z ⟨t.1 + 1, by omega⟩) (Z ⟨t.1, by omega⟩) : ℝ)) :
    dynamicAlphaRegret T α f S Sstar ≤
      (if hT : 0 < T then f ⟨0, hT⟩ (S ⟨0, hT⟩) - α * f ⟨0, hT⟩ (Sstar ⟨0, hT⟩) else 0) +
        c * cardPathVariation T Z := by
  cases T with
  | zero =>
    rw [dynamicAlphaRegret_zero, cardPathVariation_zero_eq]
    simp
  | succ T' =>
    split_ifs with h
    · rw [dynamicAlphaRegret_succ, cardPathVariation_succ, Finset.mul_sum]
      exact add_le_add le_rfl (Finset.sum_le_sum fun t _ ↦ hstep T' rfl t)
    · omega

private lemma regret_le_pathVariation_of_cardPathVariation
    {V : Type*} [Fintype V] [DecidableEq V]
    {T : ℕ} {α c c' : ℝ} {f : Fin T → Finset V → ℝ} {S Sstar Z : Fin T → Finset V}
    (hcard : dynamicAlphaRegret T α f S Sstar ≤
      (if hT : 0 < T then f ⟨0, hT⟩ (S ⟨0, hT⟩) - α * f ⟨0, hT⟩ (Sstar ⟨0, hT⟩) else 0) +
        c * cardPathVariation T Z)
    (hc : ∀ T' : ℕ, T = T' + 1 → 0 < Fintype.card V → 0 ≤ c)
    (hce : c * Real.sqrt (Fintype.card V : ℝ) = c') :
    dynamicAlphaRegret T α f S Sstar ≤
      (if hT : 0 < T then f ⟨0, hT⟩ (S ⟨0, hT⟩) - α * f ⟨0, hT⟩ (Sstar ⟨0, hT⟩) else 0) +
        c' * pathVariation T Z := by
  cases T with
  | zero =>
    simp
  | succ T' =>
    rcases Nat.eq_zero_or_pos (Fintype.card V) with hV0 | hVpos
    · have hcard0 : cardPathVariation (T' + 1) Z = 0 := by
        apply le_antisymm _ (cardPathVariation_nonneg _ _)
        simpa [hV0] using cardPathVariation_le_sqrt_card_mul_pathVariation (T' + 1) Z
      have hc0' : c' = 0 := by
        rw [← hce, hV0, Nat.cast_zero, Real.sqrt_zero, mul_zero]
      rw [hcard0, mul_zero] at hcard
      rw [hc0', zero_mul]
      exact hcard
    · have hlift : c * cardPathVariation (T' + 1) Z ≤ c' * pathVariation (T' + 1) Z := by
        rw [← hce, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (cardPathVariation_le_sqrt_card_mul_pathVariation (T' + 1) Z) (hc T' rfl hVpos)
      linarith

private lemma isSublinear_max_zero_of_regret_bound {V : Type*} [DecidableEq V]
    {Sset : Set (Finset V)} {α c M : ℝ}
    {f : ∀ T : ℕ, Fin T → Finset V → ℝ}
    {S Sstar Z : ∀ T : ℕ, Fin T → Finset V}
    (hα : 0 ≤ α)
    (hS_mem : ∀ (T : ℕ) (t : Fin T), S T t ∈ Sset)
    (hStar_mem : ∀ (T : ℕ) (t : Fin T), Sstar T t ∈ Sset)
    (hM : ∀ (T : ℕ) (hT : 0 < T), IsBoundedOn Sset (f T ⟨0, hT⟩) M)
    (hreg : ∀ T : ℕ, dynamicAlphaRegret T α (f T) (S T) (Sstar T) ≤
      (if hT : 0 < T then f T ⟨0, hT⟩ (S T ⟨0, hT⟩) - α * f T ⟨0, hT⟩ (Sstar T ⟨0, hT⟩) else 0) +
        c * pathVariation T (Z T))
    (hc_nonneg : ∀ T : ℕ, 1 ≤ T → 0 ≤ c * pathVariation T (Z T))
    (hv : IsSublinear (fun T : ℕ ↦ pathVariation T (Z T))) :
    IsSublinear (fun T : ℕ ↦ max (dynamicAlphaRegret T α (f T) (S T) (Sstar T)) 0) := by
  refine isSublinear_of_le_const_add_mul ((1 + α) * M) c (fun _ _ ↦ le_max_right _ 0)
    (fun T hT1 ↦ ?_) hv
  have hT : 0 < T := hT1
  have hM1 : |f T ⟨0, hT⟩ (S T ⟨0, hT⟩)| ≤ M := hM T hT (S T ⟨0, hT⟩) (hS_mem T ⟨0, hT⟩)
  have hM2 : |f T ⟨0, hT⟩ (Sstar T ⟨0, hT⟩)| ≤ M :=
    hM T hT (Sstar T ⟨0, hT⟩) (hStar_mem T ⟨0, hT⟩)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hM1
  have hr0 : f T ⟨0, hT⟩ (S T ⟨0, hT⟩) - α * f T ⟨0, hT⟩ (Sstar T ⟨0, hT⟩) ≤ (1 + α) * M := by
    have ha : f T ⟨0, hT⟩ (S T ⟨0, hT⟩) ≤ M := (le_abs_self _).trans hM1
    have hb : -f T ⟨0, hT⟩ (Sstar T ⟨0, hT⟩) ≤ M := (neg_le_abs _).trans hM2
    nlinarith
  have hbound :
      dynamicAlphaRegret T α (f T) (S T) (Sstar T) ≤
        (1 + α) * M + c * pathVariation T (Z T) := by
    have h := hreg T
    split_ifs at h
    linarith
  have hrhs0 : 0 ≤ (1 + α) * M + c * pathVariation T (Z T) :=
    add_nonneg (mul_nonneg (by linarith) hM0) (hc_nonneg T hT1)
  exact max_le hbound hrhs0

end Helpers

/-! ### Dynamic $\alpha$-regret bounds for `OSGA` and unconstrained specialization -/

section OSGA

private lemma osga_round_step {V : Type*} [DecidableEq V] {T : ℕ}
    {Sset : Set (Finset V)} {α β L : ℝ}
    {f ftilde : Fin (T + 1) → Finset V → ℝ}
    {S StildeStar Sstar : Fin (T + 1) → Finset V}
    (hβ : ∀ s : Fin (T + 1), IsBetaApprox β (f s) (ftilde s))
    (hnonneg : ∀ s : Fin (T + 1), ∀ S' ∈ Sset, 0 ≤ f s S')
    (hL : ∀ s : Fin (T + 1), IsSymmDiffLipschitz (ftilde s) L)
    (hSstar : ∀ s : Fin (T + 1), IsRoundMinimizer Sset (f s) (Sstar s))
    (hosga : IsOSGASequence (T + 1) Sset ftilde S StildeStar)
    (hαβ : β ≤ α) (t : Fin T) :
    f t.succ (S t.succ) - α * f t.succ (Sstar t.succ) ≤
      (α * L / β) * (symmDiffCard (StildeStar t.succ) (StildeStar t.castSucc) : ℝ) := by
  have hβ1 : 1 ≤ β := (hβ t.succ).1
  have hβ_pos : 0 < β := by linarith
  have hα_nonneg : 0 ≤ α := by linarith
  have h1 : f t.succ (S t.succ) ≤ ftilde t.succ (StildeStar t.castSucc) := by
    rw [hosga.succ_eq t]
    exact ((hβ t.succ).2 (StildeStar t.castSucc)).1
  have h2 : (α / β) * ftilde t.succ (StildeStar t.succ) ≤ α * f t.succ (Sstar t.succ) := by
    have hmin : ftilde t.succ (StildeStar t.succ) ≤ ftilde t.succ (Sstar t.succ) :=
      (hosga.2.1 t.succ).le (hSstar t.succ).mem
    have hcomb : ftilde t.succ (StildeStar t.succ) ≤ β * f t.succ (Sstar t.succ) :=
      hmin.trans ((hβ t.succ).2 (Sstar t.succ)).2
    rw [div_mul_eq_mul_div, div_le_iff₀ hβ_pos]
    calc
      α * ftilde t.succ (StildeStar t.succ)
          ≤ α * (β * f t.succ (Sstar t.succ)) := mul_le_mul_of_nonneg_left hcomb hα_nonneg
      _ = α * f t.succ (Sstar t.succ) * β := by ring
  have hprev_nonneg : 0 ≤ ftilde t.succ (StildeStar t.castSucc) :=
    (hnonneg t.succ (StildeStar t.castSucc) (hosga.2.1 t.castSucc).mem).trans
      ((hβ t.succ).2 (StildeStar t.castSucc)).1
  have hscale :
      ftilde t.succ (StildeStar t.castSucc) ≤
        (α / β) * ftilde t.succ (StildeStar t.castSucc) := by
    have h1_le : 1 ≤ α / β := (one_le_div hβ_pos).mpr hαβ
    calc
      ftilde t.succ (StildeStar t.castSucc)
          = 1 * ftilde t.succ (StildeStar t.castSucc) := (one_mul _).symm
      _ ≤ (α / β) * ftilde t.succ (StildeStar t.castSucc) :=
          mul_le_mul_of_nonneg_right h1_le hprev_nonneg
  have hlip :
      ftilde t.succ (StildeStar t.castSucc) - ftilde t.succ (StildeStar t.succ) ≤
        L * (symmDiffCard (StildeStar t.succ) (StildeStar t.castSucc) : ℝ) := by
    rw [symmDiffCard_comm]
    exact (le_abs_self _).trans (hL t.succ (StildeStar t.castSucc) (StildeStar t.succ))
  calc
    f t.succ (S t.succ) - α * f t.succ (Sstar t.succ)
        ≤ ftilde t.succ (StildeStar t.castSucc) - (α / β) * ftilde t.succ (StildeStar t.succ) :=
          sub_le_sub h1 h2
    _ ≤ (α / β) * ftilde t.succ (StildeStar t.castSucc) -
          (α / β) * ftilde t.succ (StildeStar t.succ) :=
          sub_le_sub_right hscale _
    _ = (α / β) *
          (ftilde t.succ (StildeStar t.castSucc) - ftilde t.succ (StildeStar t.succ)) := by
          ring
    _ ≤ (α / β) * (L * (symmDiffCard (StildeStar t.succ) (StildeStar t.castSucc) : ℝ)) :=
          mul_le_mul_of_nonneg_left hlip (div_nonneg hα_nonneg hβ_pos.le)
    _ = (α * L / β) * (symmDiffCard (StildeStar t.succ) (StildeStar t.castSucc) : ℝ) := by
          ring

/-- Dynamic `α`-regret bound for `OSGA` in terms of `cardPathVariation`:
`R_α^d(T) ≤ (f_0(S_0) - α f_0(S_0^⋆)) + (α L / β) · cardPathVariation T StildeStar`. -/
theorem osga_dynamicAlphaRegret_le_cardPathVariation
    {V : Type*} [DecidableEq V] (T : ℕ) (Sset : Set (Finset V)) (α β L : ℝ)
    (f ftilde : Fin T → Finset V → ℝ) (S StildeStar Sstar : Fin T → Finset V)
    (hβ : ∀ t : Fin T, IsBetaApprox β (f t) (ftilde t))
    (hnonneg : ∀ t : Fin T, ∀ S' ∈ Sset, 0 ≤ f t S')
    (hL : ∀ t : Fin T, IsSymmDiffLipschitz (ftilde t) L)
    (hSstar : ∀ t : Fin T, IsRoundMinimizer Sset (f t) (Sstar t))
    (hosga : IsOSGASequence T Sset ftilde S StildeStar)
    (hαβ : β ≤ α) :
    dynamicAlphaRegret T α f S Sstar ≤
      (if hT : 0 < T then f ⟨0, hT⟩ (S ⟨0, hT⟩) - α * f ⟨0, hT⟩ (Sstar ⟨0, hT⟩) else 0) +
        (α * L / β) * cardPathVariation T StildeStar := by
  refine dynamicAlphaRegret_le_of_step fun T' hT t ↦ ?_
  subst hT
  exact osga_round_step hβ hnonneg hL hSstar hosga hαβ t

/-- Dynamic `α`-regret bound for `OSGA` on a finite ground set `V` in terms of `pathVariation`
when `0 ≤ L`:
`R_α^d(T) ≤ (f_0(S_0) - α f_0(S_0^⋆)) + (α L √(card V) / β) · pathVariation T StildeStar`. -/
theorem osga_dynamicAlphaRegret_le
    {V : Type*} [Fintype V] [DecidableEq V] (T : ℕ) (Sset : Set (Finset V)) (α β L : ℝ)
    (hL0 : 0 ≤ L)
    (f ftilde : Fin T → Finset V → ℝ) (S StildeStar Sstar : Fin T → Finset V)
    (hβ : ∀ t : Fin T, IsBetaApprox β (f t) (ftilde t))
    (hnonneg : ∀ t : Fin T, ∀ S' ∈ Sset, 0 ≤ f t S')
    (hL : ∀ t : Fin T, IsSymmDiffLipschitz (ftilde t) L)
    (hSstar : ∀ t : Fin T, IsRoundMinimizer Sset (f t) (Sstar t))
    (hosga : IsOSGASequence T Sset ftilde S StildeStar)
    (hαβ : β ≤ α) :
    dynamicAlphaRegret T α f S Sstar ≤
      (if hT : 0 < T then f ⟨0, hT⟩ (S ⟨0, hT⟩) - α * f ⟨0, hT⟩ (Sstar ⟨0, hT⟩) else 0) +
        (α * L * Real.sqrt (Fintype.card V : ℝ) / β) * pathVariation T StildeStar := by
  have hcard :=
    osga_dynamicAlphaRegret_le_cardPathVariation T Sset α β L f ftilde S StildeStar Sstar
      hβ hnonneg hL hSstar hosga hαβ
  refine regret_le_pathVariation_of_cardPathVariation hcard (fun T' hT _ ↦ ?_) (by ring)
  subst hT
  have hβ1 : 1 ≤ β := (hβ ⟨0, Nat.succ_pos T'⟩).1
  have hα0 : 0 ≤ α := by linarith
  exact div_nonneg (mul_nonneg hα0 hL0) (by linarith)

/-- Hannan consistency of `OSGA`: if `pathVariation` of the surrogate optima is sublinear and
round-1 losses are uniformly bounded on `Sset`, then the positive part of dynamic `α`-regret is
sublinear. -/
theorem osga_sublinear
    {V : Type*} [Finite V] [DecidableEq V] (Sset : Set (Finset V)) (α β L M : ℝ)
    (hL0 : 0 ≤ L)
    (f ftilde : ∀ T : ℕ, Fin T → Finset V → ℝ)
    (S StildeStar Sstar : ∀ T : ℕ, Fin T → Finset V)
    (hβ : ∀ (T : ℕ) (t : Fin T), IsBetaApprox β (f T t) (ftilde T t))
    (hnonneg : ∀ (T : ℕ) (t : Fin T), ∀ S' ∈ Sset, 0 ≤ f T t S')
    (hL : ∀ (T : ℕ) (t : Fin T), IsSymmDiffLipschitz (ftilde T t) L)
    (hSstar : ∀ (T : ℕ) (t : Fin T), IsRoundMinimizer Sset (f T t) (Sstar T t))
    (hosga : ∀ T : ℕ, IsOSGASequence T Sset (ftilde T) (S T) (StildeStar T))
    (hαβ : β ≤ α)
    (hM : ∀ (T : ℕ) (hT : 0 < T), IsBoundedOn Sset (f T ⟨0, hT⟩) M)
    (hv : IsSublinear (fun T : ℕ ↦ pathVariation T (StildeStar T))) :
    IsSublinear (fun T : ℕ ↦ max (dynamicAlphaRegret T α (f T) (S T) (Sstar T)) 0) := by
  have : Fintype V := Fintype.ofFinite V
  have hβ1 : 1 ≤ β := (hβ 1 ⟨0, Nat.one_pos⟩).1
  have hα0 : 0 ≤ α := by linarith
  have hc0 : 0 ≤ α * L * Real.sqrt (Fintype.card V : ℝ) / β := by positivity
  refine isSublinear_max_zero_of_regret_bound hα0
    (fun T t ↦ (hosga T).mem t)
    (fun T t ↦ (hSstar T t).mem)
    hM
    (fun T ↦ osga_dynamicAlphaRegret_le T Sset α β L hL0 (f T) (ftilde T) (S T) (StildeStar T)
      (Sstar T) (hβ T) (hnonneg T) (hL T) (hSstar T) (hosga T) hαβ)
    (fun T _ ↦ mul_nonneg hc0 (pathVariation_nonneg T (StildeStar T)))
    hv

private lemma osga_unconstrained_round_step {V : Type*} [DecidableEq V] {T : ℕ} {L : ℝ}
    {f : Fin (T + 1) → Finset V → ℝ} {S Sstar : Fin (T + 1) → Finset V}
    (hL : ∀ s : Fin (T + 1), IsSymmDiffLipschitz (f s) L)
    (hosga : IsOSGASequence (T + 1) Set.univ f S Sstar) (t : Fin T) :
    f t.succ (S t.succ) - f t.succ (Sstar t.succ) ≤
      L * (symmDiffCard (Sstar t.succ) (Sstar t.castSucc) : ℝ) := by
  rw [hosga.succ_eq t, symmDiffCard_comm]
  exact (le_abs_self _).trans (hL t.succ (Sstar t.castSucc) (Sstar t.succ))

/-- Dynamic regret bound for unconstrained `OSGA` (`Sset = Set.univ`, `α = β = 1`, `ftilde = f`)
in terms of `cardPathVariation`, valid for arbitrary signed objectives. -/
theorem osga_unconstrained_dynamicRegret_le_cardPathVariation
    {V : Type*} [DecidableEq V] (T : ℕ) (L : ℝ)
    (f : Fin T → Finset V → ℝ) (S Sstar : Fin T → Finset V)
    (hL : ∀ t : Fin T, IsSymmDiffLipschitz (f t) L)
    (hosga : IsOSGASequence T Set.univ f S Sstar) :
    dynamicRegret T f S Sstar ≤
      (if hT : 0 < T then f ⟨0, hT⟩ (S ⟨0, hT⟩) - f ⟨0, hT⟩ (Sstar ⟨0, hT⟩) else 0) +
        L * cardPathVariation T Sstar := by
  rw [dynamicRegret_def]
  have h :=
    dynamicAlphaRegret_le_of_step (f := f) (S := S) (Sstar := Sstar) (Z := Sstar) (α := 1)
      (c := L) fun T' hT t ↦ by
      subst hT
      have hstep := osga_unconstrained_round_step hL hosga t
      change f t.succ (S t.succ) - 1 * f t.succ (Sstar t.succ) ≤
        L * (symmDiffCard (Sstar t.succ) (Sstar t.castSucc) : ℝ)
      rwa [one_mul]
  simpa only [one_mul] using h

/-- Dynamic regret bound for unconstrained `OSGA` on a finite ground set `V` in terms of
`pathVariation` when `0 ≤ L`, valid for arbitrary signed objectives. -/
theorem osga_unconstrained_dynamicRegret_le
    {V : Type*} [Fintype V] [DecidableEq V] (T : ℕ) (L : ℝ) (hL0 : 0 ≤ L)
    (f : Fin T → Finset V → ℝ) (S Sstar : Fin T → Finset V)
    (hL : ∀ t : Fin T, IsSymmDiffLipschitz (f t) L)
    (hosga : IsOSGASequence T Set.univ f S Sstar) :
    dynamicRegret T f S Sstar ≤
      (if hT : 0 < T then f ⟨0, hT⟩ (S ⟨0, hT⟩) - f ⟨0, hT⟩ (Sstar ⟨0, hT⟩) else 0) +
        (L * Real.sqrt (Fintype.card V : ℝ)) * pathVariation T Sstar := by
  rw [dynamicRegret_def]
  have hcard :=
    osga_unconstrained_dynamicRegret_le_cardPathVariation T L f S Sstar hL hosga
  rw [dynamicRegret_def] at hcard
  have hcard' :
      dynamicAlphaRegret T 1 f S Sstar ≤
        (if hT : 0 < T then f ⟨0, hT⟩ (S ⟨0, hT⟩) - 1 * f ⟨0, hT⟩ (Sstar ⟨0, hT⟩) else 0) +
          L * cardPathVariation T Sstar := by
    simpa only [one_mul] using hcard
  simpa only [one_mul] using
    regret_le_pathVariation_of_cardPathVariation hcard' (fun _ _ _ ↦ hL0) rfl

/-- Hannan consistency of unconstrained `OSGA`: if `pathVariation` of the round optima is
sublinear and round-1 losses are uniformly bounded, then `dynamicRegret` is sublinear for
arbitrary signed objectives. -/
theorem osga_unconstrained_sublinear
    {V : Type*} [Finite V] [DecidableEq V] (L M : ℝ) (hL0 : 0 ≤ L)
    (f : ∀ T : ℕ, Fin T → Finset V → ℝ) (S Sstar : ∀ T : ℕ, Fin T → Finset V)
    (hL : ∀ (T : ℕ) (t : Fin T), IsSymmDiffLipschitz (f T t) L)
    (hosga : ∀ T : ℕ, IsOSGASequence T Set.univ (f T) (S T) (Sstar T))
    (hM : ∀ (T : ℕ) (hT : 0 < T), IsBoundedOn Set.univ (f T ⟨0, hT⟩) M)
    (hv : IsSublinear (fun T : ℕ ↦ pathVariation T (Sstar T))) :
    IsSublinear (fun T : ℕ ↦ dynamicRegret T (f T) (S T) (Sstar T)) := by
  have : Fintype V := Fintype.ofFinite V
  have hc0 : 0 ≤ L * Real.sqrt (Fintype.card V : ℝ) := by positivity
  have hsub := isSublinear_max_zero_of_regret_bound (Sset := Set.univ) (α := 1)
    (c := L * Real.sqrt (Fintype.card V : ℝ)) (M := M) zero_le_one
    (fun T t ↦ (hosga T).mem t) (fun T t ↦ ((hosga T).2.1 t).mem) hM
    (fun T ↦ by
      simpa only [dynamicRegret_def, one_mul] using
        osga_unconstrained_dynamicRegret_le T L hL0 (f T) (S T) (Sstar T) (hL T) (hosga T))
    (fun T _ ↦ mul_nonneg hc0 (pathVariation_nonneg T (Sstar T))) hv
  have heq :
      (fun T : ℕ ↦ max (dynamicAlphaRegret T 1 (f T) (S T) (Sstar T)) 0) =
        (fun T : ℕ ↦ dynamicRegret T (f T) (S T) (Sstar T)) := by
    ext T
    rw [dynamicAlphaRegret_one, max_eq_left]
    rw [dynamicRegret_eq_sum]
    exact Finset.sum_nonneg fun t _ ↦ sub_nonneg.mpr (((hosga T).2.1 t).le (Set.mem_univ _))
  rwa [heq] at hsub

end OSGA

/-! ### Generic approximation and `OSGGA` -/

section OSGGA

/-- Generic square-root linear approximation `f^g(S) = √(∑_{i ∈ S} c_i)` associated with weight
function `c : V → ℝ`. -/
noncomputable def genericApprox {V : Type*} (c : V → ℝ) (S : Finset V) : ℝ :=
  Real.sqrt (∑ i ∈ S, c i)

/-- Definitional formula for `genericApprox`. -/
theorem genericApprox_def {V : Type*} (c : V → ℝ) (S : Finset V) :
    genericApprox c S = Real.sqrt (∑ i ∈ S, c i) :=
  rfl

/-- Squaring `genericApprox c S` recovers `∑ i ∈ S, c i` whenever `0 ≤ c i` on `S`. -/
@[simp]
theorem genericApprox_sq {V : Type*} (c : V → ℝ) (S : Finset V) (hc : ∀ i ∈ S, 0 ≤ c i) :
    (genericApprox c S) ^ 2 = ∑ i ∈ S, c i :=
  Real.sq_sqrt (Finset.sum_nonneg hc)

/-- A set function `fg` is a `γ`-generic approximation of `f` (`0 < γ`) if
`(fg S)^2 ≤ (f S)^2 ≤ γ^2 (fg S)^2` for all `S : Finset V`. -/
def IsGenericApprox {V : Type*} (γ : ℝ) (f fg : Finset V → ℝ) : Prop :=
  0 < γ ∧ ∀ S : Finset V, (fg S) ^ 2 ≤ (f S) ^ 2 ∧ (f S) ^ 2 ≤ γ ^ 2 * (fg S) ^ 2

/-- Definitional characterization of `IsGenericApprox`. -/
theorem isGenericApprox_def {V : Type*} (γ : ℝ) (f fg : Finset V → ℝ) :
    IsGenericApprox γ f fg ↔
      0 < γ ∧ ∀ S : Finset V, (fg S) ^ 2 ≤ (f S) ^ 2 ∧ (f S) ^ 2 ≤ γ ^ 2 * (fg S) ^ 2 :=
  Iff.rfl

private lemma sum_inter_add_sum_sdiff {V : Type*} [DecidableEq V]
    (A B : Finset V) (c : V → ℝ) :
    (∑ i ∈ A ∩ B, c i) + ∑ i ∈ A \ B, c i = ∑ i ∈ A, c i := by
  have hdisj : Disjoint (A ∩ B) (A \ B) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hset : A ∩ B ∪ A \ B = A := by
    ext x
    simp
  rw [← Finset.sum_union hdisj, hset]

/-- If `0 ≤ c i ≤ M^2` for all `i : V`, then `S ↦ (genericApprox c S)^2` is `M^2`-Lipschitz
with respect to symmetric-difference cardinality. -/
theorem isSymmDiffLipschitz_sq_genericApprox {V : Type*} [DecidableEq V]
    (c : V → ℝ) (M : ℝ) (hc : ∀ i : V, 0 ≤ c i ∧ c i ≤ M ^ 2) :
    IsSymmDiffLipschitz (fun S ↦ (genericApprox c S) ^ 2) (M ^ 2) := by
  intro S₁ S₂
  dsimp only
  rw [genericApprox_sq c S₁ (fun i _ ↦ (hc i).1),
    genericApprox_sq c S₂ (fun i _ ↦ (hc i).1)]
  have h1 : (∑ i ∈ S₁ ∩ S₂, c i) + ∑ i ∈ S₁ \ S₂, c i = ∑ i ∈ S₁, c i :=
    sum_inter_add_sum_sdiff S₁ S₂ c
  have h2 : (∑ i ∈ S₁ ∩ S₂, c i) + ∑ i ∈ S₂ \ S₁, c i = ∑ i ∈ S₂, c i := by
    rw [Finset.inter_comm]
    exact sum_inter_add_sum_sdiff S₂ S₁ c
  have hdiff :
      (∑ i ∈ S₁, c i) - ∑ i ∈ S₂, c i = (∑ i ∈ S₁ \ S₂, c i) - ∑ i ∈ S₂ \ S₁, c i := by
    rw [← h1, ← h2]
    ring
  have hdisj : Disjoint (S₁ \ S₂) (S₂ \ S₁) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
  have hsum : (∑ i ∈ S₁ \ S₂, c i) + ∑ i ∈ S₂ \ S₁, c i = ∑ i ∈ symmDiff S₁ S₂, c i := by
    rw [Finset.symmDiff_def, Finset.sum_union hdisj]
  rw [hdiff]
  calc
    |(∑ i ∈ S₁ \ S₂, c i) - ∑ i ∈ S₂ \ S₁, c i|
        ≤ |∑ i ∈ S₁ \ S₂, c i| + |∑ i ∈ S₂ \ S₁, c i| := abs_sub _ _
    _ = (∑ i ∈ S₁ \ S₂, c i) + ∑ i ∈ S₂ \ S₁, c i := by
        rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ (hc i).1),
          abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ (hc i).1)]
    _ = ∑ i ∈ symmDiff S₁ S₂, c i := hsum
    _ ≤ ∑ _i ∈ symmDiff S₁ S₂, M ^ 2 := Finset.sum_le_sum fun i _ ↦ (hc i).2
    _ = M ^ 2 * (symmDiffCard S₁ S₂ : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, symmDiffCard_def, mul_comm]

/-- If `0 ≤ c i` for all `i : V` and `(genericApprox c S)^2 ≤ Ltilde` for all `S : Finset V`,
then `S ↦ (genericApprox c S)^2` is `Ltilde`-Lipschitz with respect to symmetric-difference
cardinality. -/
theorem isSymmDiffLipschitz_sq_genericApprox_of_bounded {V : Type*} [DecidableEq V]
    (c : V → ℝ) (Ltilde : ℝ) (hc : ∀ i : V, 0 ≤ c i)
    (hbound : ∀ S : Finset V, (genericApprox c S) ^ 2 ≤ Ltilde) :
    IsSymmDiffLipschitz (fun S ↦ (genericApprox c S) ^ 2) Ltilde := by
  have hL0 : 0 ≤ Ltilde := by
    have h0 := hbound ∅
    rw [genericApprox_sq c ∅ (fun i _ ↦ hc i), Finset.sum_empty] at h0
    exact h0
  intro S₁ S₂
  dsimp only
  by_cases hEq : S₁ = S₂
  · subst hEq
    simp
  · rw [genericApprox_sq c S₁ (fun i _ ↦ hc i), genericApprox_sq c S₂ (fun i _ ↦ hc i)]
    have h1 : (∑ i ∈ S₁ ∩ S₂, c i) + ∑ i ∈ S₁ \ S₂, c i = ∑ i ∈ S₁, c i :=
      sum_inter_add_sum_sdiff S₁ S₂ c
    have h2 : (∑ i ∈ S₁ ∩ S₂, c i) + ∑ i ∈ S₂ \ S₁, c i = ∑ i ∈ S₂, c i := by
      rw [Finset.inter_comm]
      exact sum_inter_add_sum_sdiff S₂ S₁ c
    have hdiff :
        (∑ i ∈ S₁, c i) - ∑ i ∈ S₂, c i = (∑ i ∈ S₁ \ S₂, c i) - ∑ i ∈ S₂ \ S₁, c i := by
      rw [← h1, ← h2]
      ring
    have hdisj : Disjoint (S₁ \ S₂) (S₂ \ S₁) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 ↦
        (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
    have hsum : (∑ i ∈ S₁ \ S₂, c i) + ∑ i ∈ S₂ \ S₁, c i = ∑ i ∈ symmDiff S₁ S₂, c i := by
      rw [Finset.symmDiff_def, Finset.sum_union hdisj]
    have hne : (symmDiff S₁ S₂).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      exact fun hEmpty ↦ hEq (symmDiff_eq_bot.mp hEmpty)
    have hcard : (1 : ℝ) ≤ (symmDiffCard S₁ S₂ : ℝ) := by
      rw [symmDiffCard_def]
      exact_mod_cast hne.card_pos
    rw [hdiff]
    calc
      |(∑ i ∈ S₁ \ S₂, c i) - ∑ i ∈ S₂ \ S₁, c i|
          ≤ |∑ i ∈ S₁ \ S₂, c i| + |∑ i ∈ S₂ \ S₁, c i| := abs_sub _ _
      _ = (∑ i ∈ S₁ \ S₂, c i) + ∑ i ∈ S₂ \ S₁, c i := by
          rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hc i),
            abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hc i)]
      _ = ∑ i ∈ symmDiff S₁ S₂, c i := hsum
      _ = (genericApprox c (symmDiff S₁ S₂)) ^ 2 :=
          (genericApprox_sq c (symmDiff S₁ S₂) (fun i _ ↦ hc i)).symm
      _ ≤ Ltilde := hbound (symmDiff S₁ S₂)
      _ ≤ Ltilde * (symmDiffCard S₁ S₂ : ℝ) := le_mul_of_one_le_right hL0 hcard

private lemma osgga_round_step {V : Type*} [DecidableEq V] {T : ℕ}
    {Sset : Set (Finset V)} {α γ ν Ltilde : ℝ}
    {f fg : Fin (T + 1) → Finset V → ℝ}
    {S SgStar Sstar : Fin (T + 1) → Finset V}
    (hfg : ∀ s : Fin (T + 1), IsGenericApprox γ (f s) (fg s))
    (hγα : γ ≤ α) (hν_pos : 0 < ν)
    (hν_le : ∀ s : Fin (T + 1), ∀ S' ∈ Sset, ν ≤ f s S')
    (hLg : ∀ s : Fin (T + 1), IsSymmDiffLipschitz (fun S' ↦ (fg s S') ^ 2) Ltilde)
    (hSstar : ∀ s : Fin (T + 1), IsRoundMinimizer Sset (f s) (Sstar s))
    (hosgga : IsOSGASequence (T + 1) Sset (fun s S' ↦ (fg s S') ^ 2) S SgStar)
    (t : Fin T) :
    f t.succ (S t.succ) - α * f t.succ (Sstar t.succ) ≤
      (γ ^ 2 * Ltilde / ((1 + α) * ν)) *
        (symmDiffCard (SgStar t.succ) (SgStar t.castSucc) : ℝ) := by
  have hγ_pos : 0 < γ := (hfg t.succ).1
  have hα_pos : 0 < α := lt_of_lt_of_le hγ_pos hγα
  have hden_pos : 0 < (1 + α) * ν := mul_pos (by linarith) hν_pos
  have hsq_diff :
      (fg t.succ (SgStar t.castSucc)) ^ 2 - (fg t.succ (SgStar t.succ)) ^ 2 ≤
        Ltilde * (symmDiffCard (SgStar t.succ) (SgStar t.castSucc) : ℝ) := by
    rw [symmDiffCard_comm]
    exact (le_abs_self _).trans (hLg t.succ (SgStar t.castSucc) (SgStar t.succ))
  have hfg_min : (fg t.succ (SgStar t.succ)) ^ 2 ≤ (fg t.succ (Sstar t.succ)) ^ 2 :=
    (hosgga.2.1 t.succ).le (hSstar t.succ).mem
  by_cases hsign : f t.succ (S t.succ) - α * f t.succ (Sstar t.succ) ≤ 0
  · have hdiff_nonneg :
        0 ≤ (fg t.succ (SgStar t.castSucc)) ^ 2 - (fg t.succ (SgStar t.succ)) ^ 2 := by
      have hminS : (fg t.succ (SgStar t.succ)) ^ 2 ≤ (fg t.succ (S t.succ)) ^ 2 :=
        (hosgga.2.1 t.succ).le (hosgga.mem t.succ)
      rw [hosgga.succ_eq t] at hminS
      linarith
    have hmul :
        0 ≤ (γ ^ 2 / ((1 + α) * ν)) *
          (Ltilde * (symmDiffCard (SgStar t.succ) (SgStar t.castSucc) : ℝ)) :=
      mul_nonneg (div_nonneg (sq_nonneg γ) hden_pos.le) (hdiff_nonneg.trans hsq_diff)
    have heq :
        (γ ^ 2 / ((1 + α) * ν)) *
          (Ltilde * (symmDiffCard (SgStar t.succ) (SgStar t.castSucc) : ℝ)) =
          (γ ^ 2 * Ltilde / ((1 + α) * ν)) *
            (symmDiffCard (SgStar t.succ) (SgStar t.castSucc) : ℝ) := by
      ring
    exact hsign.trans (hmul.trans_eq heq)
  · have ha2 : (f t.succ (S t.succ)) ^ 2 ≤ γ ^ 2 * (fg t.succ (SgStar t.castSucc)) ^ 2 := by
      rw [hosgga.succ_eq t]
      exact ((hfg t.succ).2 (SgStar t.castSucc)).2
    have hb2 : (fg t.succ (Sstar t.succ)) ^ 2 ≤ (f t.succ (Sstar t.succ)) ^ 2 :=
      ((hfg t.succ).2 (Sstar t.succ)).1
    have hγα2 : γ ^ 2 ≤ α ^ 2 := sq_le_sq' (by linarith) hγα
    have hlow :
        γ ^ 2 * (fg t.succ (SgStar t.succ)) ^ 2 ≤ α ^ 2 * (f t.succ (Sstar t.succ)) ^ 2 := by
      calc
        γ ^ 2 * (fg t.succ (SgStar t.succ)) ^ 2
            ≤ α ^ 2 * (fg t.succ (SgStar t.succ)) ^ 2 :=
              mul_le_mul_of_nonneg_right hγα2 (sq_nonneg _)
        _ ≤ α ^ 2 * (fg t.succ (Sstar t.succ)) ^ 2 :=
              mul_le_mul_of_nonneg_left hfg_min (sq_nonneg α)
        _ ≤ α ^ 2 * (f t.succ (Sstar t.succ)) ^ 2 :=
              mul_le_mul_of_nonneg_left hb2 (sq_nonneg α)
    have hS_ge : ν ≤ f t.succ (S t.succ) := hν_le t.succ (S t.succ) (hosgga.mem t.succ)
    have hStar_ge : ν ≤ f t.succ (Sstar t.succ) :=
      hν_le t.succ (Sstar t.succ) (hSstar t.succ).mem
    have hsum_ge : (1 + α) * ν ≤ f t.succ (S t.succ) + α * f t.succ (Sstar t.succ) := by
      nlinarith
    have hprod :
        (1 + α) * ν * (f t.succ (S t.succ) - α * f t.succ (Sstar t.succ)) ≤
          (f t.succ (S t.succ)) ^ 2 - α ^ 2 * (f t.succ (Sstar t.succ)) ^ 2 := by
      have hpos : 0 < f t.succ (S t.succ) - α * f t.succ (Sstar t.succ) := lt_of_not_ge hsign
      nlinarith
    have hbound :
        (1 + α) * ν * (f t.succ (S t.succ) - α * f t.succ (Sstar t.succ)) ≤
          γ ^ 2 * Ltilde * (symmDiffCard (SgStar t.succ) (SgStar t.castSucc) : ℝ) := by
      calc
        (1 + α) * ν * (f t.succ (S t.succ) - α * f t.succ (Sstar t.succ))
            ≤ (f t.succ (S t.succ)) ^ 2 - α ^ 2 * (f t.succ (Sstar t.succ)) ^ 2 := hprod
        _ ≤ γ ^ 2 * ((fg t.succ (SgStar t.castSucc)) ^ 2 - (fg t.succ (SgStar t.succ)) ^ 2) := by
              linarith
        _ ≤ γ ^ 2 * (Ltilde * (symmDiffCard (SgStar t.succ) (SgStar t.castSucc) : ℝ)) :=
              mul_le_mul_of_nonneg_left hsq_diff (sq_nonneg γ)
        _ = γ ^ 2 * Ltilde * (symmDiffCard (SgStar t.succ) (SgStar t.castSucc) : ℝ) := by ring
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    linarith

/-- Dynamic `α`-regret bound for `OSGGA` in terms of `cardPathVariation`:
`R_α^d(T) ≤ (f_0(S_0) - α f_0(S_0^⋆)) + (γ^2 Ltilde / ((1 + α) ν)) · cardPathVariation T SgStar`.
-/
theorem osgga_dynamicAlphaRegret_le_cardPathVariation
    {V : Type*} [DecidableEq V] (T : ℕ) (Sset : Set (Finset V)) (α γ ν Ltilde : ℝ)
    (f fg : Fin T → Finset V → ℝ) (S SgStar Sstar : Fin T → Finset V)
    (hfg : ∀ t : Fin T, IsGenericApprox γ (f t) (fg t))
    (hγα : γ ≤ α)
    (hν_pos : 0 < ν)
    (hν_le : ∀ t : Fin T, ∀ S' ∈ Sset, ν ≤ f t S')
    (hLg : ∀ t : Fin T, IsSymmDiffLipschitz (fun S' ↦ (fg t S') ^ 2) Ltilde)
    (hSstar : ∀ t : Fin T, IsRoundMinimizer Sset (f t) (Sstar t))
    (hosgga : IsOSGASequence T Sset (fun t S' ↦ (fg t S') ^ 2) S SgStar) :
    dynamicAlphaRegret T α f S Sstar ≤
      (if hT : 0 < T then f ⟨0, hT⟩ (S ⟨0, hT⟩) - α * f ⟨0, hT⟩ (Sstar ⟨0, hT⟩) else 0) +
        (γ ^ 2 * Ltilde / ((1 + α) * ν)) * cardPathVariation T SgStar := by
  refine dynamicAlphaRegret_le_of_step fun T' hT t ↦ ?_
  subst hT
  exact osgga_round_step hfg hγα hν_pos hν_le hLg hSstar hosgga t

private lemma osgga_Ltilde_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {T : ℕ} (hT : 0 < T) (hV : 0 < Fintype.card V)
    {fg : Fin T → Finset V → ℝ} {Ltilde : ℝ}
    (hLg : ∀ t : Fin T, IsSymmDiffLipschitz (fun S' ↦ (fg t S') ^ 2) Ltilde) :
    0 ≤ Ltilde := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hV
  have h := hLg ⟨0, hT⟩ ∅ {v}
  have hcard : symmDiffCard (∅ : Finset V) {v} = 1 := by
    rw [symmDiffCard_def, Finset.symmDiff_def, Finset.empty_sdiff, Finset.sdiff_empty,
      Finset.empty_union, Finset.card_singleton]
  rw [hcard] at h
  simp only [Nat.cast_one, mul_one] at h
  exact (abs_nonneg _).trans h

/-- Dynamic `α`-regret bound for `OSGGA` on a finite ground set `V` in terms of `pathVariation`:
`R_α^d(T) ≤ (f_0(S_0) - α f_0(S_0^⋆)) + (γ^2 Ltilde √(card V) / ((1 + α) ν)) · V_T^g`. -/
theorem osgga_dynamicAlphaRegret_le
    {V : Type*} [Fintype V] [DecidableEq V] (T : ℕ) (Sset : Set (Finset V)) (α γ ν Ltilde : ℝ)
    (f fg : Fin T → Finset V → ℝ) (S SgStar Sstar : Fin T → Finset V)
    (hfg : ∀ t : Fin T, IsGenericApprox γ (f t) (fg t))
    (hγα : γ ≤ α)
    (hν_pos : 0 < ν)
    (hν_le : ∀ t : Fin T, ∀ S' ∈ Sset, ν ≤ f t S')
    (hLg : ∀ t : Fin T, IsSymmDiffLipschitz (fun S' ↦ (fg t S') ^ 2) Ltilde)
    (hSstar : ∀ t : Fin T, IsRoundMinimizer Sset (f t) (Sstar t))
    (hosgga : IsOSGASequence T Sset (fun t S' ↦ (fg t S') ^ 2) S SgStar) :
    dynamicAlphaRegret T α f S Sstar ≤
      (if hT : 0 < T then f ⟨0, hT⟩ (S ⟨0, hT⟩) - α * f ⟨0, hT⟩ (Sstar ⟨0, hT⟩) else 0) +
        (γ ^ 2 * Ltilde * Real.sqrt (Fintype.card V : ℝ) / ((1 + α) * ν)) *
          pathVariation T SgStar := by
  have hcard :=
    osgga_dynamicAlphaRegret_le_cardPathVariation T Sset α γ ν Ltilde f fg S SgStar Sstar
      hfg hγα hν_pos hν_le hLg hSstar hosgga
  refine regret_le_pathVariation_of_cardPathVariation hcard (fun T' hT hVpos ↦ ?_) (by ring)
  subst hT
  have hγ_pos : 0 < γ := (hfg ⟨0, Nat.succ_pos T'⟩).1
  have hα_pos : 0 < α := lt_of_lt_of_le hγ_pos hγα
  have hL_nonneg : 0 ≤ Ltilde := osgga_Ltilde_nonneg (Nat.succ_pos T') hVpos hLg
  positivity

/-- Hannan consistency of `OSGGA`: if `pathVariation` of the generic-approximation optima is
sublinear and round-1 losses are uniformly bounded on `Sset`, then the positive part of dynamic
`α`-regret is sublinear. -/
theorem osgga_sublinear
    {V : Type*} [Finite V] [DecidableEq V] (Sset : Set (Finset V)) (α γ ν Ltilde M : ℝ)
    (f fg : ∀ T : ℕ, Fin T → Finset V → ℝ)
    (S SgStar Sstar : ∀ T : ℕ, Fin T → Finset V)
    (hfg : ∀ (T : ℕ) (t : Fin T), IsGenericApprox γ (f T t) (fg T t))
    (hγα : γ ≤ α)
    (hν_pos : 0 < ν)
    (hν_le : ∀ (T : ℕ) (t : Fin T), ∀ S' ∈ Sset, ν ≤ f T t S')
    (hLg : ∀ (T : ℕ) (t : Fin T), IsSymmDiffLipschitz (fun S' ↦ (fg T t S') ^ 2) Ltilde)
    (hSstar : ∀ (T : ℕ) (t : Fin T), IsRoundMinimizer Sset (f T t) (Sstar T t))
    (hosgga : ∀ T : ℕ, IsOSGASequence T Sset (fun t S' ↦ (fg T t S') ^ 2) (S T) (SgStar T))
    (hM : ∀ (T : ℕ) (hT : 0 < T), IsBoundedOn Sset (f T ⟨0, hT⟩) M)
    (hv : IsSublinear (fun T : ℕ ↦ pathVariation T (SgStar T))) :
    IsSublinear (fun T : ℕ ↦ max (dynamicAlphaRegret T α (f T) (S T) (Sstar T)) 0) := by
  have : Fintype V := Fintype.ofFinite V
  have hγ_pos : 0 < γ := (hfg 1 ⟨0, Nat.one_pos⟩).1
  have hα_pos : 0 < α := lt_of_lt_of_le hγ_pos hγα
  refine isSublinear_max_zero_of_regret_bound hα_pos.le
    (fun T t ↦ (hosgga T).mem t)
    (fun T t ↦ (hSstar T t).mem)
    hM
    (fun T ↦ osgga_dynamicAlphaRegret_le T Sset α γ ν Ltilde (f T) (fg T) (S T) (SgStar T)
      (Sstar T) (hfg T) hγα hν_pos (hν_le T) (hLg T) (hSstar T) (hosgga T))
    (fun T hT1 ↦ ?_)
    hv
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hV0 | hVpos
  · simp [hV0]
  · have hL_nonneg : 0 ≤ Ltilde := osgga_Ltilde_nonneg hT1 hVpos (hLg T)
    have hc0 : 0 ≤ γ ^ 2 * Ltilde * Real.sqrt (Fintype.card V : ℝ) / ((1 + α) * ν) := by
      positivity
    exact mul_nonneg hc0 (pathVariation_nonneg T (SgStar T))

end OSGGA

end Papers.arxiv_2306_10835

end
