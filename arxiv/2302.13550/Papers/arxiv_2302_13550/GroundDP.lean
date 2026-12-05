module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Terpin, Nicolas Lanzetti, Florian
   Dörfler, "Dynamic Programming in Probability Spaces via Optimal Transport", arXiv:2302.13550
   (v1), https://arxiv.org/abs/2302.13550, DOI: https://doi.org/10.1137/23M1560902. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.LowerSemiAnalytic
public import Papers.arxiv_2302_13550.Defs

/-!
# Ground-Space Dynamic Programming Equivalence and Lower Semianalyticity

Equivalence of the finite-horizon ground-space optimal control problem with the backward dynamic
programming recursion, specialization to reference-independent two-marginal stage costs, and lower
semianalyticity and universal almost-everywhere measurability of the ground-space cost-to-go and
Bellman stage integrands on Polish Borel spaces (`arXiv:2302.13550v1`).

## Main declarations

- `Papers.arxiv_2302_13550.groundOptimalCost_eq_groundCostToGo_zero`: equivalence of
  `groundOptimalCost` and `groundCostToGo` at stage `0` without input-nonemptiness assumptions.
- `Papers.arxiv_2302_13550.twoMarginalGroundCostToGo_eq_groundCostToGo`: equivalence between
  reference-independent `twoMarginalGroundCostToGo` and `groundCostToGo`.
- `Papers.arxiv_2302_13550.lowerSemiAnalytic_groundCostToGo`,
  `Papers.arxiv_2302_13550.lowerSemiAnalytic_groundCostToGo_of_measurable`,
  `Papers.arxiv_2302_13550.aemeasurable_groundCostToGo`,
  `Papers.arxiv_2302_13550.aemeasurable_groundCostToGo_of_measurable`: lower semianalyticity and
  universal a.e.-measurability of `groundCostToGo`.
- `Papers.arxiv_2302_13550.lowerSemiAnalytic_stageCost_add_groundCostToGo`,
  `Papers.arxiv_2302_13550.lowerSemiAnalytic_stageCost_add_groundCostToGo_of_measurable`,
  `Papers.arxiv_2302_13550.aemeasurable_stageCost_add_groundCostToGo`,
  `Papers.arxiv_2302_13550.lowerSemiAnalytic_stageCost_add_groundCostToGo_prod`,
  `Papers.arxiv_2302_13550.lowerSemiAnalytic_stageCost_add_groundCostToGo_prod_of_measurable`,
  `Papers.arxiv_2302_13550.aemeasurable_stageCost_add_groundCostToGo_prod`,
  `Papers.arxiv_2302_13550.aemeasurable_stageCost_add_groundCostToGo_prod_of_measurable`: lower
  semianalyticity and universal a.e.-measurability of the one-step Bellman integrand.
- `Papers.arxiv_2302_13550.lowerSemiAnalytic_twoMarginalGroundCostToGo`,
  `Papers.arxiv_2302_13550.lowerSemiAnalytic_twoMarginalGroundCostToGo_of_measurable`,
  `Papers.arxiv_2302_13550.aemeasurable_twoMarginalGroundCostToGo`,
  `Papers.arxiv_2302_13550.aemeasurable_twoMarginalGroundCostToGo_of_measurable`: two-marginal
  regularity counterparts.
- `Papers.arxiv_2302_13550.groundOptimalCost_finOne_real`,
  `Papers.arxiv_2302_13550.twoMarginalGroundCostToGo_finOne_real`,
  `Papers.arxiv_2302_13550.lowerSemiAnalytic_groundCostToGo_finOne_real`,
  `Papers.arxiv_2302_13550.aemeasurable_groundCostToGo_finOne_real`,
  `Papers.arxiv_2302_13550.lowerSemiAnalytic_twoMarginalGroundCostToGo_finOne_real`:
  non-vacuity witnesses on `ℝ`.

## Source correspondence

- `sections/3A_Problem.tex`:
  - Ground-space optimal control problem and dynamic programming recursion
    (`\eqref{equation:dp:originalspace:extended}`):
    `Papers.arxiv_2302_13550.groundOptimalCost_eq_groundCostToGo_zero`.
- `sections/3B_MainResult.tex`:
  - Reference-independent ground dynamic programming (`\eqref{equation:dp:originalspace}`):
    `Papers.arxiv_2302_13550.twoMarginalGroundCostToGo_eq_groundCostToGo`.
  - Lower semianalyticity and universal measurability (`\label{subsection:lifting:rigorous}`,
    "Measurability issues"): `Papers.arxiv_2302_13550.lowerSemiAnalytic_groundCostToGo`,
    `Papers.arxiv_2302_13550.aemeasurable_groundCostToGo`,
    `Papers.arxiv_2302_13550.lowerSemiAnalytic_stageCost_add_groundCostToGo`,
    `Papers.arxiv_2302_13550.lowerSemiAnalytic_stageCost_add_groundCostToGo_prod`,
    `Papers.arxiv_2302_13550.aemeasurable_stageCost_add_groundCostToGo_prod`,
    `Papers.arxiv_2302_13550.lowerSemiAnalytic_twoMarginalGroundCostToGo`,
    `Papers.arxiv_2302_13550.aemeasurable_twoMarginalGroundCostToGo`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_13550

open MeasureTheory
open scoped ENNReal

/-! ### Ground-space optimal control and dynamic programming equivalence -/

section GroundEquivalence

private def tailGroundStateNat {N : ℕ} {X : Fin (N + 1) → Type*} {U : Fin N → Type*}
    (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ) (k : Fin (N + 1)) (x : X k)
    (uTail : ∀ m : {m : Fin N // k.1 ≤ m.1}, U m.1) :
    ∀ m : ℕ, k.1 ≤ m → ∀ hm : m < N + 1, X ⟨m, hm⟩
  | 0, hk, hm => (Fin.ext (Nat.eq_zero_of_le_zero hk) : k = ⟨0, hm⟩) ▸ x
  | m + 1, hk, hm =>
    if h : k.1 = m + 1 then
      (Fin.ext h : k = ⟨m + 1, hm⟩) ▸ x
    else
      have hkm : k.1 ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne hk h)
      let j : Fin N := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      f j (tailGroundStateNat f k x uTail m hkm (Nat.lt_succ_of_lt j.2), uTail ⟨j, hkm⟩)

private def tailGroundState {N : ℕ} {X : Fin (N + 1) → Type*} {U : Fin N → Type*}
    (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ) (k : Fin (N + 1)) (x : X k)
    (uTail : ∀ m : {m : Fin N // k.1 ≤ m.1}, U m.1) (t : TailIdx N k) : X t.1 :=
  tailGroundStateNat f k x uTail t.1.1 t.2 t.1.2

private lemma tailIdx_heq_apply {N : ℕ} {k : Fin (N + 1)} {α : Fin (N + 1) → Type*}
    (φ : ∀ t : TailIdx N k, α t.1) {a b : TailIdx N k} (h : a = b) :
    HEq (φ a) (φ b) := by
  subst h
  exact HEq.rfl

private lemma tailGroundState_head {N : ℕ} {X : Fin (N + 1) → Type*} {U : Fin N → Type*}
    (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ) (k : Fin (N + 1)) (x : X k)
    (uTail : ∀ m : {m : Fin N // k.1 ≤ m.1}, U m.1) :
    tailGroundState f k x uTail (tailHead k) = x := by
  rcases k with ⟨kval, hklt⟩
  cases kval with
  | zero => rfl
  | succ m =>
    dsimp only [tailGroundState, tailGroundStateNat]
    exact dite_eq_left rfl

private lemma tailGroundState_succ {N : ℕ} {X : Fin (N + 1) → Type*} {U : Fin N → Type*}
    (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ) {k : Fin (N + 1)} (x : X k)
    (uTail : ∀ m : {m : Fin N // k.1 ≤ m.1}, U m.1) (j : Fin N) (hkj : k.1 ≤ j.1) :
    tailGroundState f k x uTail ⟨j.succ, Nat.le_succ_of_le hkj⟩ =
      f j (tailGroundState f k x uTail ⟨j.castSucc, hkj⟩, uTail ⟨j, hkj⟩) := by
  have hne : k.1 ≠ j.1 + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hkj)
  dsimp only [tailGroundState, tailGroundStateNat]
  exact dite_eq_right (fun h ↦ absurd h hne)

private lemma tailGroundState_castSucc_shift {N : ℕ} {X : Fin (N + 1) → Type*}
    {U : Fin N → Type*} (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ) {k₀ : Fin N}
    (x : X k₀.castSucc) (uTail : ∀ m : {m : Fin N // k₀.castSucc.1 ≤ m.1}, U m.1) :
    ∀ (m : ℕ) (hm₁ : k₀.succ.1 ≤ m) (hm₂ : m < N + 1),
      tailGroundState f k₀.castSucc x uTail
          (tailCastSucc ⟨⟨m, hm₂⟩, hm₁⟩) =
        tailGroundState f k₀.succ (f k₀ (x, uTail ⟨k₀, le_rfl⟩))
          (fun m ↦ uTail ⟨m.1, (Nat.le_succ k₀.1).trans m.2⟩) ⟨⟨m, hm₂⟩, hm₁⟩ := by
  intro m hm₁ hm₂
  refine Nat.le_induction ?_ ?_ m hm₁ hm₂
  · intro hm₂'
    have hcast :
        tailCastSucc (⟨⟨k₀.succ.1, hm₂'⟩, le_rfl⟩ : TailIdx N k₀.succ) =
          ⟨k₀.succ, Nat.le_succ_of_le le_rfl⟩ :=
      Subtype.ext (Fin.ext (by simp only [tailCastSucc_coe, Fin.val_succ]))
    have hL :
        tailGroundState f k₀.castSucc x uTail
            (tailCastSucc ⟨⟨k₀.succ.1, hm₂'⟩, le_rfl⟩) =
          f k₀ (x, uTail ⟨k₀, le_rfl⟩) := by
      have hL1 := eq_of_heq (tailIdx_heq_apply (tailGroundState f k₀.castSucc x uTail) hcast)
      have hL2 := tailGroundState_succ f x uTail k₀ le_rfl
      have hL3 : tailGroundState f k₀.castSucc x uTail ⟨k₀.castSucc, le_rfl⟩ = x :=
        tailGroundState_head f k₀.castSucc x uTail
      rw [hL3] at hL2
      exact hL1.trans hL2
    have hR :
        tailGroundState f k₀.succ (f k₀ (x, uTail ⟨k₀, le_rfl⟩))
            (fun m ↦ uTail ⟨m.1, (Nat.le_succ k₀.1).trans m.2⟩)
            ⟨⟨k₀.succ.1, hm₂'⟩, le_rfl⟩ =
          f k₀ (x, uTail ⟨k₀, le_rfl⟩) :=
      tailGroundState_head f k₀.succ (f k₀ (x, uTail ⟨k₀, le_rfl⟩)) _
    exact hL.trans hR.symm
  · intro m hm ih hm₂'
    let j : Fin N := ⟨m, Nat.lt_of_succ_lt_succ hm₂'⟩
    have hj_succ : (⟨m + 1, hm₂'⟩ : Fin (N + 1)) = j.succ := Fin.ext rfl
    have hj_cast : (⟨m, Nat.lt_succ_of_lt j.2⟩ : Fin (N + 1)) = j.castSucc := Fin.ext rfl
    have hkj₀ : k₀.castSucc.1 ≤ j.1 := (Nat.le_succ k₀.1).trans hm
    have hkj₁ : k₀.succ.1 ≤ j.1 := hm
    have hcast_succ :
        tailCastSucc (⟨⟨m + 1, hm₂'⟩, Nat.le_succ_of_le hm⟩ : TailIdx N k₀.succ) =
          ⟨j.succ, Nat.le_succ_of_le hkj₀⟩ :=
      Subtype.ext ((tailCastSucc_coe _).trans hj_succ)
    have hsucc_eq :
        (⟨⟨m + 1, hm₂'⟩, Nat.le_succ_of_le hm⟩ : TailIdx N k₀.succ) =
          ⟨j.succ, Nat.le_succ_of_le hkj₁⟩ :=
      Subtype.ext hj_succ
    have hL :
        tailGroundState f k₀.castSucc x uTail
            (tailCastSucc ⟨⟨m + 1, hm₂'⟩, Nat.le_succ_of_le hm⟩) =
          f j (tailGroundState f k₀.castSucc x uTail ⟨j.castSucc, hkj₀⟩, uTail ⟨j, hkj₀⟩) := by
      refine (eq_of_heq
        (tailIdx_heq_apply (tailGroundState f k₀.castSucc x uTail) hcast_succ)).trans ?_
      exact tailGroundState_succ f x uTail j hkj₀
    have hR :
        tailGroundState f k₀.succ (f k₀ (x, uTail ⟨k₀, le_rfl⟩))
            (fun m ↦ uTail ⟨m.1, (Nat.le_succ k₀.1).trans m.2⟩)
            ⟨⟨m + 1, hm₂'⟩, Nat.le_succ_of_le hm⟩ =
          f j (tailGroundState f k₀.succ (f k₀ (x, uTail ⟨k₀, le_rfl⟩))
              (fun m ↦ uTail ⟨m.1, (Nat.le_succ k₀.1).trans m.2⟩) ⟨j.castSucc, hkj₁⟩,
            uTail ⟨j, hkj₀⟩) := by
      refine (eq_of_heq (tailIdx_heq_apply _ hsucc_eq)).trans ?_
      exact tailGroundState_succ f (f k₀ (x, uTail ⟨k₀, le_rfl⟩)) _ j hkj₁
    have hcast_j :
        tailCastSucc (⟨⟨m, Nat.lt_succ_of_lt j.2⟩, hm⟩ : TailIdx N k₀.succ) =
          ⟨j.castSucc, hkj₀⟩ :=
      Subtype.ext ((tailCastSucc_coe _).trans hj_cast)
    have hj_eq :
        (⟨⟨m, Nat.lt_succ_of_lt j.2⟩, hm⟩ : TailIdx N k₀.succ) = ⟨j.castSucc, hkj₁⟩ :=
      Subtype.ext hj_cast
    have ih' := ih (Nat.lt_succ_of_lt j.2)
    have hprevL :
        tailGroundState f k₀.castSucc x uTail
            (tailCastSucc ⟨⟨m, Nat.lt_succ_of_lt j.2⟩, hm⟩) =
          tailGroundState f k₀.castSucc x uTail ⟨j.castSucc, hkj₀⟩ :=
      eq_of_heq (tailIdx_heq_apply (tailGroundState f k₀.castSucc x uTail) hcast_j)
    have hprevR :
        tailGroundState f k₀.succ (f k₀ (x, uTail ⟨k₀, le_rfl⟩))
            (fun m ↦ uTail ⟨m.1, (Nat.le_succ k₀.1).trans m.2⟩)
            ⟨⟨m, Nat.lt_succ_of_lt j.2⟩, hm⟩ =
          tailGroundState f k₀.succ (f k₀ (x, uTail ⟨k₀, le_rfl⟩))
            (fun m ↦ uTail ⟨m.1, (Nat.le_succ k₀.1).trans m.2⟩) ⟨j.castSucc, hkj₁⟩ :=
      eq_of_heq (tailIdx_heq_apply _ hj_eq)
    rw [hL, hR, ← hprevL, ih', hprevR]

private lemma tailGroundState_tailCastSucc {N : ℕ} {X : Fin (N + 1) → Type*}
    {U : Fin N → Type*} (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ) {k₀ : Fin N}
    (x : X k₀.castSucc) (uTail : ∀ m : {m : Fin N // k₀.castSucc.1 ≤ m.1}, U m.1)
    (t : TailIdx N k₀.succ) :
    tailGroundState f k₀.castSucc x uTail (tailCastSucc t) =
      tailGroundState f k₀.succ (f k₀ (x, uTail ⟨k₀, le_rfl⟩))
        (fun m ↦ uTail ⟨m.1, (Nat.le_succ k₀.1).trans m.2⟩) t :=
  tailGroundState_castSucc_shift f x uTail t.1.1 t.2 t.1.2

private lemma tailGroundState_zero_eq {N : ℕ} {X : Fin (N + 1) → Type*} {U : Fin N → Type*}
    (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ) (x₀ : X 0)
    (u : ∀ k : Fin N, U k) (j : Fin (N + 1)) :
    tailGroundState f 0 x₀ (fun m ↦ u m.1) ⟨j, Nat.zero_le j.1⟩ =
      groundStateTraj f x₀ u j := by
  induction j using Fin.induction with
  | zero =>
    exact (tailGroundState_head f 0 x₀ (fun m ↦ u m.1)).trans (groundStateTraj_zero f x₀ u).symm
  | succ i ih =>
    rw [tailGroundState_succ f x₀ _ i (Nat.zero_le i.1), ih, groundStateTraj_succ]

private def tailControlEquiv {N : ℕ} (U : Fin N → Type*) (k : Fin N) :
    (∀ m : {m : Fin N // k.castSucc.1 ≤ m.1}, U m.1) ≃
      U k × (∀ m : {m : Fin N // k.succ.1 ≤ m.1}, U m.1) where
  toFun uTail := (uTail ⟨k, le_rfl⟩, fun m ↦ uTail ⟨m.1, (Nat.le_succ k.1).trans m.2⟩)
  invFun p m :=
    if h : m.1.1 = k.1 then cast (congrArg U (Fin.ext h).symm) p.1
    else p.2 ⟨m.1, Nat.lt_of_le_of_ne m.2 (Ne.symm h)⟩
  left_inv uTail := by
    funext m
    dsimp only
    by_cases h : m.1.1 = k.1
    · rw [dite_eq_left h]
      have hm : m = ⟨k, le_rfl⟩ := Subtype.ext (Fin.ext h)
      subst hm
      rfl
    · rw [dite_eq_right h]
  right_inv p := by
    ext x
    · exact dite_eq_left rfl
    · simp only [Fin.val_succ]
      have hne : x.1.1 ≠ k.1 := Nat.ne_of_gt x.2
      rw [dite_eq_right hne]
      rfl

private def tailFinEquivOption {N : ℕ} (k : Fin N) :
    {m : Fin N // k.castSucc.1 ≤ m.1} ≃ Option {m : Fin N // k.succ.1 ≤ m.1} where
  toFun m :=
    if h : m.1.1 = k.1 then none
    else some ⟨m.1, Nat.lt_of_le_of_ne m.2 (Ne.symm h)⟩
  invFun
    | none => ⟨k, le_rfl⟩
    | some m => ⟨m.1, (Nat.le_succ k.1).trans m.2⟩
  left_inv m := by
    by_cases h : m.1.1 = k.1
    · simp only [h, ↓reduceDIte]
      exact Subtype.ext (Fin.ext h.symm)
    · simp [h]
  right_inv
    | none => by simp
    | some m => by
      have hne : m.1.1 ≠ k.1 := Nat.ne_of_gt m.2
      simp [hne]

private def tailZeroFinEquiv (N : ℕ) :
    {m : Fin N // (0 : Fin (N + 1)).1 ≤ m.1} ≃ Fin N where
  toFun m := m.1
  invFun m := ⟨m, Nat.zero_le m.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def tailZeroControlEquiv {N : ℕ} (U : Fin N → Type*) :
    (∀ m : {m : Fin N // (0 : Fin (N + 1)).1 ≤ m.1}, U m.1) ≃ (∀ m : Fin N, U m) where
  toFun uTail m := uTail ⟨m, Nat.zero_le m.1⟩
  invFun u m := u m.1
  left_inv _ := rfl
  right_inv _ := rfl

private lemma groundCostToGo_eq_iInf_tail {N : ℕ} {X R : Fin (N + 1) → Type*}
    {U : Fin N → Type*} (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞) :
    ∀ (k : Fin (N + 1)) (x : X k) (rTail : ∀ t : TailIdx N k, R t.1),
      groundCostToGo f g V k (x, rTail) =
        ⨅ uTail : ∀ m : {m : Fin N // k.1 ≤ m.1}, U m.1,
          V (tailGroundState f k x uTail (tailLastIdx k), rTail (tailLastIdx k)) +
            ∑ m : {m : Fin N // k.1 ≤ m.1},
              g m.1 ((tailGroundState f k x uTail ⟨m.1.castSucc, m.2⟩, uTail m),
                rTail ⟨m.1.castSucc, m.2⟩) := by
  intro k
  induction k using Fin.reverseInduction with
  | last =>
    intro x rTail
    have hempty : IsEmpty {m : Fin N // (Fin.last N).1 ≤ m.1} :=
      ⟨fun m ↦ Nat.not_le_of_gt m.1.2 m.2⟩
    have hunique : Unique (∀ m : {m : Fin N // (Fin.last N).1 ≤ m.1}, U m.1) :=
      ⟨⟨fun m ↦ (Nat.not_le_of_gt m.1.2 m.2).elim⟩,
        fun u ↦ funext fun m ↦ (Nat.not_le_of_gt m.1.2 m.2).elim⟩
    rw [groundCostToGo_last, iInf_unique]
    rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    have hlast_eq : tailLastIdx (Fin.last N) = tailHead (Fin.last N) :=
      tailIdx_last_eq _
    have hX :
        tailGroundState f (Fin.last N) x default (tailLastIdx (Fin.last N)) = x := by
      refine (eq_of_heq
        (tailIdx_heq_apply (tailGroundState f (Fin.last N) x default) hlast_eq)).trans ?_
      exact tailGroundState_head f (Fin.last N) x default
    have hR : rTail (tailLastIdx (Fin.last N)) = rTail (tailHead (Fin.last N)) :=
      eq_of_heq (tailIdx_heq_apply rTail hlast_eq)
    rw [hX, hR]
  | cast k₀ ih =>
    intro x rTail
    rw [groundCostToGo_castSucc]
    have hstep :
        (⨅ u₀ : U k₀, g k₀ ((x, u₀), rTail (tailHead k₀.castSucc)) +
            groundCostToGo f g V k₀.succ (f k₀ (x, u₀), fun t ↦ rTail (tailCastSucc t))) =
          ⨅ p : U k₀ × (∀ m : {m : Fin N // k₀.succ.1 ≤ m.1}, U m.1),
            g k₀ ((x, p.1), rTail (tailHead k₀.castSucc)) +
              (V (tailGroundState f k₀.succ (f k₀ (x, p.1)) p.2 (tailLastIdx k₀.succ),
                  rTail (tailCastSucc (tailLastIdx k₀.succ))) +
                ∑ m : {m : Fin N // k₀.succ.1 ≤ m.1},
                  g m.1 ((tailGroundState f k₀.succ (f k₀ (x, p.1)) p.2 ⟨m.1.castSucc, m.2⟩,
                      p.2 m),
                    rTail (tailCastSucc ⟨m.1.castSucc, m.2⟩))) := by
      rw [iInf_prod]
      refine iInf_congr fun u₀ ↦ ?_
      rw [ih (f k₀ (x, u₀)) (fun t ↦ rTail (tailCastSucc t)), ENNReal.add_iInf]
    rw [hstep]
    refine (Equiv.iInf_congr (tailControlEquiv U k₀) fun uTail ↦ ?_).symm
    have hlast : tailCastSucc (tailLastIdx k₀.succ) = tailLastIdx k₀.castSucc := by
      apply Subtype.ext
      apply Fin.ext
      simp only [tailCastSucc_coe, tailLastIdx_coe]
    have hV_eq :
        tailGroundState f k₀.castSucc x uTail (tailLastIdx k₀.castSucc) =
          tailGroundState f k₀.succ (f k₀ (x, uTail ⟨k₀, le_rfl⟩))
            (fun m ↦ uTail ⟨m.1, (Nat.le_succ k₀.1).trans m.2⟩) (tailLastIdx k₀.succ) := by
      refine (eq_of_heq
        (tailIdx_heq_apply (tailGroundState f k₀.castSucc x uTail) hlast.symm)).trans ?_
      exact tailGroundState_tailCastSucc f x uTail (tailLastIdx k₀.succ)
    have hr_last :
        rTail (tailLastIdx k₀.castSucc) = rTail (tailCastSucc (tailLastIdx k₀.succ)) :=
      eq_of_heq (tailIdx_heq_apply rTail hlast.symm)
    have hsum_eq :
        (∑ m : {m : Fin N // k₀.castSucc.1 ≤ m.1},
          g m.1 ((tailGroundState f k₀.castSucc x uTail ⟨m.1.castSucc, m.2⟩, uTail m),
            rTail ⟨m.1.castSucc, m.2⟩)) =
          g k₀ ((x, uTail ⟨k₀, le_rfl⟩), rTail (tailHead k₀.castSucc)) +
            ∑ m : {m : Fin N // k₀.succ.1 ≤ m.1},
              g m.1 ((tailGroundState f k₀.succ (f k₀ (x, uTail ⟨k₀, le_rfl⟩))
                  (fun m' ↦ uTail ⟨m'.1, (Nat.le_succ k₀.1).trans m'.2⟩) ⟨m.1.castSucc, m.2⟩,
                  uTail ⟨m.1, (Nat.le_succ k₀.1).trans m.2⟩),
                rTail (tailCastSucc ⟨m.1.castSucc, m.2⟩)) := by
      rw [Fintype.sum_equiv (tailFinEquivOption k₀) _
        (fun opt ↦ match opt with
          | none => g k₀ ((x, uTail ⟨k₀, le_rfl⟩), rTail (tailHead k₀.castSucc))
          | some m =>
            g m.1 ((tailGroundState f k₀.succ (f k₀ (x, uTail ⟨k₀, le_rfl⟩))
                (fun m' ↦ uTail ⟨m'.1, (Nat.le_succ k₀.1).trans m'.2⟩) ⟨m.1.castSucc, m.2⟩,
                uTail ⟨m.1, (Nat.le_succ k₀.1).trans m.2⟩),
              rTail (tailCastSucc ⟨m.1.castSucc, m.2⟩)))]
      · exact Fintype.sum_option _
      · intro m
        by_cases h : m.1.1 = k₀.1
        · have hm : m = ⟨k₀, le_rfl⟩ := Subtype.ext (Fin.ext h)
          subst hm
          dsimp only [tailFinEquivOption, Equiv.coe_fn_mk]
          rw [dite_eq_left h]
          have hhead :
              (⟨k₀.castSucc, le_rfl⟩ : TailIdx N k₀.castSucc) = tailHead k₀.castSucc :=
            Subtype.ext rfl
          have hs0 :
              tailGroundState f k₀.castSucc x uTail ⟨k₀.castSucc, le_rfl⟩ = x := by
            refine (eq_of_heq
              (tailIdx_heq_apply (tailGroundState f k₀.castSucc x uTail) hhead)).trans ?_
            exact tailGroundState_head f k₀.castSucc x uTail
          have hr0 :
              rTail ⟨k₀.castSucc, le_rfl⟩ = rTail (tailHead k₀.castSucc) :=
            eq_of_heq (tailIdx_heq_apply rTail hhead)
          rw [hs0, hr0]
        · have hne : m.1.1 ≠ k₀.1 := h
          dsimp only [tailFinEquivOption, Equiv.coe_fn_mk]
          rw [dite_eq_right hne]
          have hcast_m :
              tailCastSucc (⟨m.1.castSucc, Nat.lt_of_le_of_ne m.2 (Ne.symm hne)⟩ :
                  TailIdx N k₀.succ) =
                ⟨m.1.castSucc, m.2⟩ :=
            Subtype.ext (tailCastSucc_coe _)
          have hsm :
              tailGroundState f k₀.castSucc x uTail ⟨m.1.castSucc, m.2⟩ =
                tailGroundState f k₀.succ (f k₀ (x, uTail ⟨k₀, le_rfl⟩))
                  (fun m' ↦ uTail ⟨m'.1, (Nat.le_succ k₀.1).trans m'.2⟩)
                  ⟨m.1.castSucc, Nat.lt_of_le_of_ne m.2 (Ne.symm hne)⟩ := by
            have hsm1 := eq_of_heq
              (tailIdx_heq_apply (tailGroundState f k₀.castSucc x uTail) hcast_m.symm)
            exact hsm1.trans (tailGroundState_tailCastSucc f x uTail
              ⟨m.1.castSucc, Nat.lt_of_le_of_ne m.2 (Ne.symm hne)⟩)
          have hrm :
              rTail ⟨m.1.castSucc, m.2⟩ =
                rTail (tailCastSucc (⟨m.1.castSucc, Nat.lt_of_le_of_ne m.2 (Ne.symm hne)⟩ :
                  TailIdx N k₀.succ)) :=
            eq_of_heq (tailIdx_heq_apply rTail hcast_m.symm)
          rw [hsm, hrm]
    dsimp only [tailControlEquiv, Equiv.coe_fn_mk]
    rw [hV_eq, hr_last, hsum_eq, add_left_comm]

/-- The finite-horizon ground-space optimal control problem equals the ground-space dynamic
programming cost-to-go evaluated at stage `0`, without requiring input spaces to be nonempty. -/
theorem groundOptimalCost_eq_groundCostToGo_zero {N : ℕ} {X R : Fin (N + 1) → Type*}
    {U : Fin N → Type*} (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞)
    (V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞)
    (x₀ : X 0) (r : ∀ k : Fin (N + 1), R k) :
    groundOptimalCost f g V x₀ r = groundCostToGo f g V 0 (x₀, fun t ↦ r t.1) := by
  rw [groundOptimalCost_def, groundCostToGo_eq_iInf_tail f g V 0 x₀ (fun t ↦ r t.1)]
  refine (Equiv.iInf_congr (tailZeroControlEquiv U) fun uTail ↦ ?_).symm
  let u : ∀ k : Fin N, U k := tailZeroControlEquiv U uTail
  have hV_eq :
      tailGroundState f 0 x₀ uTail (tailLastIdx 0) = groundStateTraj f x₀ u (Fin.last N) := by
    have hlast : tailLastIdx 0 = (⟨Fin.last N, Nat.zero_le _⟩ : TailIdx N 0) :=
      Subtype.ext (tailLastIdx_coe 0)
    have h1 :
        tailGroundState f 0 x₀ uTail (tailLastIdx 0) =
          tailGroundState f 0 x₀ (fun m ↦ u m.1) ⟨Fin.last N, Nat.zero_le _⟩ := by
      refine (eq_of_heq (tailIdx_heq_apply (tailGroundState f 0 x₀ uTail) hlast)).trans ?_
      rfl
    exact h1.trans (tailGroundState_zero_eq f x₀ u (Fin.last N))
  have hr_eq : r (tailLastIdx 0).1 = r (Fin.last N) := by
    have hlast : tailLastIdx 0 = (⟨Fin.last N, Nat.zero_le _⟩ : TailIdx N 0) :=
      Subtype.ext (tailLastIdx_coe 0)
    exact eq_of_heq (tailIdx_heq_apply (fun t : TailIdx N 0 ↦ r t.1) hlast)
  have hsum_eq :
      (∑ m : {m : Fin N // (0 : Fin (N + 1)).1 ≤ m.1},
        g m.1 ((tailGroundState f 0 x₀ uTail ⟨m.1.castSucc, m.2⟩, uTail m),
          r (⟨m.1.castSucc, m.2⟩ : TailIdx N 0).1)) =
        ∑ k : Fin N, g k ((groundStateTraj f x₀ u k.castSucc, u k), r k.castSucc) := by
    refine Fintype.sum_equiv (tailZeroFinEquiv N) _ _ fun m ↦ ?_
    have hm_state :
        tailGroundState f 0 x₀ uTail ⟨m.1.castSucc, m.2⟩ =
          groundStateTraj f x₀ u m.1.castSucc :=
      tailGroundState_zero_eq f x₀ u m.1.castSucc
    have hu_eq : uTail m = u m.1 := rfl
    rw [hm_state, hu_eq]
    rfl
  rw [hV_eq, hr_eq, hsum_eq]

end GroundEquivalence

/-! ### Two-marginal reference-independent DP equivalence -/

section TwoMarginalEquivalence

/-- When stage costs do not depend on intermediate references, the two-marginal ground DP cost-to-go
equals the full-tail ground DP cost-to-go. -/
theorem twoMarginalGroundCostToGo_eq_groundCostToGo {N : ℕ} {X : Fin (N + 1) → Type*}
    {U : Fin N → Type*} {R : Type*} (f : ∀ k : Fin N, X k.castSucc × U k → X k.succ)
    (g : ∀ k : Fin N, X k.castSucc × U k → ℝ≥0∞)
    (V : X (Fin.last N) × R → ℝ≥0∞) (k : Fin (N + 1)) (p : X k × (TailIdx N k → R)) :
    twoMarginalGroundCostToGo f g V k (p.1, p.2 (tailLastIdx k)) =
      groundCostToGo (R := fun _ ↦ R) f (fun j q ↦ g j q.1) V k p := by
  induction k using Fin.reverseInduction with
  | last =>
    rw [twoMarginalGroundCostToGo_last, groundCostToGo_last,
      tailIdx_last_eq (tailLastIdx (Fin.last N))]
  | cast j ih =>
    rw [twoMarginalGroundCostToGo_castSucc, groundCostToGo_castSucc]
    refine iInf_congr fun u ↦ ?_
    have hlast : tailCastSucc (tailLastIdx j.succ) = tailLastIdx j.castSucc := by
      apply Subtype.ext
      apply Fin.ext
      simp only [tailCastSucc_coe, tailLastIdx_coe]
    have hih := ih (f j (p.1, u), fun t ↦ p.2 (tailCastSucc t))
    dsimp only at hih
    rw [hlast] at hih
    rw [hih]

end TwoMarginalEquivalence

/-! ### Lower semianalyticity and universal a.e.-measurability -/

section GroundLowerSemiAnalytic

section MultiMarginal

variable {N : ℕ} {X R : Fin (N + 1) → Type*} {U : Fin N → Type*}
  [∀ k, TopologicalSpace (X k)] [∀ k, PolishSpace (X k)]
  [∀ k, MeasurableSpace (X k)] [∀ k, BorelSpace (X k)]
  [∀ k, TopologicalSpace (R k)] [∀ k, PolishSpace (R k)]
  [∀ k, MeasurableSpace (R k)] [∀ k, BorelSpace (R k)]
  [∀ k, TopologicalSpace (U k)] [∀ k, PolishSpace (U k)]
  [∀ k, MeasurableSpace (U k)] [∀ k, BorelSpace (U k)]

private lemma lowerSemiAnalytic_stageStep {k : Fin N}
    {fk : X k.castSucc × U k → X k.succ} (hfk : Measurable fk)
    {gk : (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞} (hgk : LowerSemiAnalytic gk)
    {next : X k.succ × (∀ t : TailIdx N k.succ, R t.1) → ℝ≥0∞}
    (hnext : LowerSemiAnalytic next) :
    LowerSemiAnalytic
      (fun q : (X k.castSucc × (∀ t : TailIdx N k.castSucc, R t.1)) × U k ↦
        gk ((q.1.1, q.2), q.1.2 (tailHead k.castSucc)) +
          next (fk (q.1.1, q.2), fun t ↦ q.1.2 (tailCastSucc t))) := by
  have h1 : LowerSemiAnalytic
      (fun q : (X k.castSucc × (∀ t : TailIdx N k.castSucc, R t.1)) × U k ↦
        gk ((q.1.1, q.2), q.1.2 (tailHead k.castSucc))) :=
    hgk.comp_continuous
      (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
        ((continuous_apply (tailHead k.castSucc)).comp (continuous_snd.comp continuous_fst)))
  have hm_tail :
      Measurable (fun q : (X k.castSucc × (∀ t : TailIdx N k.castSucc, R t.1)) × U k ↦
        fun t : TailIdx N k.succ ↦ q.1.2 (tailCastSucc t)) :=
    measurable_pi_iff.2 fun t ↦
      (measurable_pi_apply (tailCastSucc t)).comp (measurable_snd.comp measurable_fst)
  have hm_next :
      Measurable (fun q : (X k.castSucc × (∀ t : TailIdx N k.castSucc, R t.1)) × U k ↦
        (fk (q.1.1, q.2), fun t ↦ q.1.2 (tailCastSucc t))) :=
    (hfk.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk hm_tail
  have h2 : LowerSemiAnalytic
      (fun q : (X k.castSucc × (∀ t : TailIdx N k.castSucc, R t.1)) × U k ↦
        next (fk (q.1.1, q.2), fun t ↦ q.1.2 (tailCastSucc t))) :=
    hnext.comp_measurable hm_next
  exact h1.add h2

/-- Under Borel measurable dynamics and lower semianalytic stage and terminal costs on Polish Borel
spaces, `groundCostToGo` is lower semianalytic at every stage `k`. -/
theorem lowerSemiAnalytic_groundCostToGo
    {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ}
    {g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞}
    {V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞}
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, LowerSemiAnalytic (g k))
    (hV : LowerSemiAnalytic V) :
    ∀ k, LowerSemiAnalytic (groundCostToGo f g V k) := by
  intro k
  induction k using Fin.reverseInduction with
  | last =>
    have hcont : Continuous
        (fun p : X (Fin.last N) × (∀ t : TailIdx N (Fin.last N), R t.1) ↦
          (p.1, p.2 (tailHead (Fin.last N)))) :=
      continuous_fst.prodMk ((continuous_apply (tailHead (Fin.last N))).comp continuous_snd)
    have heq :
        groundCostToGo f g V (Fin.last N) =
          V ∘ fun p : X (Fin.last N) × (∀ t : TailIdx N (Fin.last N), R t.1) ↦
            (p.1, p.2 (tailHead (Fin.last N))) :=
      funext fun p ↦ groundCostToGo_last f g V p
    rw [heq]
    exact hV.comp_continuous hcont
  | cast j ih =>
    have hstep : LowerSemiAnalytic
        (fun q : (X j.castSucc × (∀ t : TailIdx N j.castSucc, R t.1)) × U j ↦
          g j ((q.1.1, q.2), q.1.2 (tailHead j.castSucc)) +
            groundCostToGo f g V j.succ (f j (q.1.1, q.2), fun t ↦ q.1.2 (tailCastSucc t))) :=
      lowerSemiAnalytic_stageStep (hf j) (hg j) ih
    have heq :
        groundCostToGo f g V j.castSucc =
          fun p : X j.castSucc × (∀ t : TailIdx N j.castSucc, R t.1) ↦
            ⨅ u : U j, g j ((p.1, u), p.2 (tailHead j.castSucc)) +
              groundCostToGo f g V j.succ (f j (p.1, u), fun t ↦ p.2 (tailCastSucc t)) :=
      funext fun p ↦ groundCostToGo_castSucc f g V j p
    rw [heq]
    exact hstep.iInf_fst

/-- Under Borel measurable dynamics, stage costs, and terminal cost on Polish Borel spaces,
`groundCostToGo` is lower semianalytic at every stage `k`. -/
theorem lowerSemiAnalytic_groundCostToGo_of_measurable
    {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ}
    {g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞}
    {V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞}
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, Measurable (g k)) (hV : Measurable V) :
    ∀ k, LowerSemiAnalytic (groundCostToGo f g V k) :=
  lowerSemiAnalytic_groundCostToGo hf (fun k ↦ (hg k).lowerSemiAnalytic) hV.lowerSemiAnalytic

/-- Under Borel measurable dynamics and lower semianalytic stage and terminal costs on Polish Borel
spaces, `groundCostToGo` is a.e.-measurable with respect to every `s`-finite measure `ν`. -/
theorem aemeasurable_groundCostToGo
    {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ}
    {g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞}
    {V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞}
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, LowerSemiAnalytic (g k))
    (hV : LowerSemiAnalytic V) (k : Fin (N + 1))
    (ν : Measure (X k × (∀ t : TailIdx N k, R t.1))) [SFinite ν] :
    AEMeasurable (groundCostToGo f g V k) ν :=
  (lowerSemiAnalytic_groundCostToGo hf hg hV k).aemeasurable ν

/-- Under Borel measurable dynamics, stage costs, and terminal cost on Polish Borel spaces,
`groundCostToGo` is a.e.-measurable with respect to every `s`-finite measure `ν`. -/
theorem aemeasurable_groundCostToGo_of_measurable
    {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ}
    {g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞}
    {V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞}
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, Measurable (g k)) (hV : Measurable V)
    (k : Fin (N + 1)) (ν : Measure (X k × (∀ t : TailIdx N k, R t.1))) [SFinite ν] :
    AEMeasurable (groundCostToGo f g V k) ν :=
  (lowerSemiAnalytic_groundCostToGo_of_measurable hf hg hV k).aemeasurable ν

/-- Lower semianalyticity of the one-step Bellman integrand ordered with control coordinate `U k` on
the right, matching `LowerSemiAnalytic.exists_measurable_ae_le_iInf_add`. -/
theorem lowerSemiAnalytic_stageCost_add_groundCostToGo
    {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ}
    {g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞}
    {V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞}
    (hf : ∀ j, Measurable (f j)) (hg : ∀ j, LowerSemiAnalytic (g j))
    (hV : LowerSemiAnalytic V) (k : Fin N) :
    LowerSemiAnalytic
      (fun q : (X k.castSucc × (∀ t : TailIdx N k.castSucc, R t.1)) × U k ↦
        g k ((q.1.1, q.2), q.1.2 (tailHead k.castSucc)) +
          groundCostToGo f g V k.succ (f k (q.1.1, q.2), fun t ↦ q.1.2 (tailCastSucc t))) :=
  lowerSemiAnalytic_stageStep (hf k) (hg k) (lowerSemiAnalytic_groundCostToGo hf hg hV k.succ)

/-- Lower semianalyticity of the one-step Bellman integrand under Borel measurable stage and
terminal costs. -/
theorem lowerSemiAnalytic_stageCost_add_groundCostToGo_of_measurable
    {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ}
    {g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞}
    {V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞}
    (hf : ∀ j, Measurable (f j)) (hg : ∀ j, Measurable (g j)) (hV : Measurable V)
    (k : Fin N) :
    LowerSemiAnalytic
      (fun q : (X k.castSucc × (∀ t : TailIdx N k.castSucc, R t.1)) × U k ↦
        g k ((q.1.1, q.2), q.1.2 (tailHead k.castSucc)) +
          groundCostToGo f g V k.succ (f k (q.1.1, q.2), fun t ↦ q.1.2 (tailCastSucc t))) :=
  lowerSemiAnalytic_stageCost_add_groundCostToGo hf (fun j ↦ (hg j).lowerSemiAnalytic)
    hV.lowerSemiAnalytic k

/-- Universal a.e.-measurability of the one-step Bellman integrand on `(X k.castSucc × tail) × U k`
for every `s`-finite measure. -/
theorem aemeasurable_stageCost_add_groundCostToGo
    {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ}
    {g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞}
    {V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞}
    (hf : ∀ j, Measurable (f j)) (hg : ∀ j, LowerSemiAnalytic (g j))
    (hV : LowerSemiAnalytic V) (k : Fin N)
    (π : Measure ((X k.castSucc × (∀ t : TailIdx N k.castSucc, R t.1)) × U k)) [SFinite π] :
    AEMeasurable
      (fun q : (X k.castSucc × (∀ t : TailIdx N k.castSucc, R t.1)) × U k ↦
        g k ((q.1.1, q.2), q.1.2 (tailHead k.castSucc)) +
          groundCostToGo f g V k.succ (f k (q.1.1, q.2), fun t ↦ q.1.2 (tailCastSucc t))) π :=
  (lowerSemiAnalytic_stageCost_add_groundCostToGo hf hg hV k).aemeasurable π

/-- Lower semianalyticity of the one-step Bellman integrand ordered on `(X k.castSucc × U k) × tail`
matching transport-plan disintegration. -/
theorem lowerSemiAnalytic_stageCost_add_groundCostToGo_prod
    {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ}
    {g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞}
    {V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞}
    (hf : ∀ j, Measurable (f j)) (hg : ∀ j, LowerSemiAnalytic (g j))
    (hV : LowerSemiAnalytic V) (k : Fin N) :
    LowerSemiAnalytic
      (fun q : (X k.castSucc × U k) × (∀ t : TailIdx N k.castSucc, R t.1) ↦
        g k (q.1, q.2 (tailHead k.castSucc)) +
          groundCostToGo f g V k.succ (f k q.1, fun t ↦ q.2 (tailCastSucc t))) :=
  (lowerSemiAnalytic_stageCost_add_groundCostToGo hf hg hV k).comp_continuous
    (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
      (continuous_snd.comp continuous_fst))

/-- Lower semianalyticity of the one-step Bellman integrand on `(X k.castSucc × U k) × tail`
under Borel measurable stage and terminal costs. -/
theorem lowerSemiAnalytic_stageCost_add_groundCostToGo_prod_of_measurable
    {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ}
    {g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞}
    {V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞}
    (hf : ∀ j, Measurable (f j)) (hg : ∀ j, Measurable (g j)) (hV : Measurable V)
    (k : Fin N) :
    LowerSemiAnalytic
      (fun q : (X k.castSucc × U k) × (∀ t : TailIdx N k.castSucc, R t.1) ↦
        g k (q.1, q.2 (tailHead k.castSucc)) +
          groundCostToGo f g V k.succ (f k q.1, fun t ↦ q.2 (tailCastSucc t))) :=
  lowerSemiAnalytic_stageCost_add_groundCostToGo_prod hf (fun j ↦ (hg j).lowerSemiAnalytic)
    hV.lowerSemiAnalytic k

/-- Universal a.e.-measurability of the one-step Bellman integrand on `(X k.castSucc × U k) × tail`
for every `s`-finite measure `π`. -/
theorem aemeasurable_stageCost_add_groundCostToGo_prod
    {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ}
    {g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞}
    {V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞}
    (hf : ∀ j, Measurable (f j)) (hg : ∀ j, LowerSemiAnalytic (g j))
    (hV : LowerSemiAnalytic V) (k : Fin N)
    (π : Measure ((X k.castSucc × U k) × (∀ t : TailIdx N k.castSucc, R t.1))) [SFinite π] :
    AEMeasurable
      (fun q : (X k.castSucc × U k) × (∀ t : TailIdx N k.castSucc, R t.1) ↦
        g k (q.1, q.2 (tailHead k.castSucc)) +
          groundCostToGo f g V k.succ (f k q.1, fun t ↦ q.2 (tailCastSucc t))) π :=
  (lowerSemiAnalytic_stageCost_add_groundCostToGo_prod hf hg hV k).aemeasurable π

/-- Universal a.e.-measurability of the one-step Bellman integrand on `(X k.castSucc × U k) × tail`
under Borel measurable stage and terminal costs. -/
theorem aemeasurable_stageCost_add_groundCostToGo_prod_of_measurable
    {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ}
    {g : ∀ k : Fin N, (X k.castSucc × U k) × R k.castSucc → ℝ≥0∞}
    {V : X (Fin.last N) × R (Fin.last N) → ℝ≥0∞}
    (hf : ∀ j, Measurable (f j)) (hg : ∀ j, Measurable (g j)) (hV : Measurable V)
    (k : Fin N)
    (π : Measure ((X k.castSucc × U k) × (∀ t : TailIdx N k.castSucc, R t.1))) [SFinite π] :
    AEMeasurable
      (fun q : (X k.castSucc × U k) × (∀ t : TailIdx N k.castSucc, R t.1) ↦
        g k (q.1, q.2 (tailHead k.castSucc)) +
          groundCostToGo f g V k.succ (f k q.1, fun t ↦ q.2 (tailCastSucc t))) π :=
  (lowerSemiAnalytic_stageCost_add_groundCostToGo_prod_of_measurable hf hg hV k).aemeasurable π

end MultiMarginal

section TwoMarginal

variable {N : ℕ} {X : Fin (N + 1) → Type*} {U : Fin N → Type*} {R : Type*}
  [∀ k, TopologicalSpace (X k)] [∀ k, PolishSpace (X k)]
  [∀ k, MeasurableSpace (X k)] [∀ k, BorelSpace (X k)]
  [∀ k, TopologicalSpace (U k)] [∀ k, PolishSpace (U k)]
  [∀ k, MeasurableSpace (U k)] [∀ k, BorelSpace (U k)]
  [TopologicalSpace R] [PolishSpace R] [MeasurableSpace R] [BorelSpace R]

/-- Under Borel measurable dynamics and lower semianalytic stage and terminal costs on Polish Borel
spaces, `twoMarginalGroundCostToGo` is lower semianalytic at every stage `k`. -/
theorem lowerSemiAnalytic_twoMarginalGroundCostToGo
    {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ}
    {g : ∀ k : Fin N, X k.castSucc × U k → ℝ≥0∞}
    {V : X (Fin.last N) × R → ℝ≥0∞}
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, LowerSemiAnalytic (g k))
    (hV : LowerSemiAnalytic V) :
    ∀ k, LowerSemiAnalytic (twoMarginalGroundCostToGo f g V k) := by
  intro k
  have hg' : ∀ j, LowerSemiAnalytic (fun q : (X j.castSucc × U j) × R ↦ g j q.1) :=
    fun j ↦ (hg j).comp_continuous continuous_fst
  have hground := lowerSemiAnalytic_groundCostToGo (R := fun _ ↦ R) hf hg' hV k
  have hcont : Continuous (fun p : X k × R ↦ (p.1, fun _ : TailIdx N k ↦ p.2)) :=
    continuous_fst.prodMk (continuous_pi fun _ ↦ continuous_snd)
  have hcomp := hground.comp_continuous hcont
  have heq :
      twoMarginalGroundCostToGo f g V k =
        (fun p : X k × R ↦
          groundCostToGo (R := fun _ ↦ R) f (fun j q ↦ g j q.1) V k (p.1, fun _ ↦ p.2)) := by
    funext p
    exact twoMarginalGroundCostToGo_eq_groundCostToGo f g V k (p.1, fun _ ↦ p.2)
  rw [heq]
  exact hcomp

/-- Under Borel measurable dynamics, stage costs, and terminal cost on Polish Borel spaces,
`twoMarginalGroundCostToGo` is lower semianalytic at every stage `k`. -/
theorem lowerSemiAnalytic_twoMarginalGroundCostToGo_of_measurable
    {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ}
    {g : ∀ k : Fin N, X k.castSucc × U k → ℝ≥0∞}
    {V : X (Fin.last N) × R → ℝ≥0∞}
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, Measurable (g k)) (hV : Measurable V) :
    ∀ k, LowerSemiAnalytic (twoMarginalGroundCostToGo f g V k) :=
  lowerSemiAnalytic_twoMarginalGroundCostToGo hf (fun k ↦ (hg k).lowerSemiAnalytic)
    hV.lowerSemiAnalytic

/-- Under Borel measurable dynamics and lower semianalytic stage and terminal costs on Polish Borel
spaces, `twoMarginalGroundCostToGo` is a.e.-measurable for every `s`-finite measure `ν`. -/
theorem aemeasurable_twoMarginalGroundCostToGo
    {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ}
    {g : ∀ k : Fin N, X k.castSucc × U k → ℝ≥0∞}
    {V : X (Fin.last N) × R → ℝ≥0∞}
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, LowerSemiAnalytic (g k))
    (hV : LowerSemiAnalytic V) (k : Fin (N + 1)) (ν : Measure (X k × R)) [SFinite ν] :
    AEMeasurable (twoMarginalGroundCostToGo f g V k) ν :=
  (lowerSemiAnalytic_twoMarginalGroundCostToGo hf hg hV k).aemeasurable ν

/-- Under Borel measurable dynamics, stage costs, and terminal cost on Polish Borel spaces,
`twoMarginalGroundCostToGo` is a.e.-measurable for every `s`-finite measure `ν`. -/
theorem aemeasurable_twoMarginalGroundCostToGo_of_measurable
    {f : ∀ k : Fin N, X k.castSucc × U k → X k.succ}
    {g : ∀ k : Fin N, X k.castSucc × U k → ℝ≥0∞}
    {V : X (Fin.last N) × R → ℝ≥0∞}
    (hf : ∀ k, Measurable (f k)) (hg : ∀ k, Measurable (g k)) (hV : Measurable V)
    (k : Fin (N + 1)) (ν : Measure (X k × R)) [SFinite ν] :
    AEMeasurable (twoMarginalGroundCostToGo f g V k) ν :=
  (lowerSemiAnalytic_twoMarginalGroundCostToGo_of_measurable hf hg hV k).aemeasurable ν

end TwoMarginal

end GroundLowerSemiAnalytic

/-! ### Non-vacuity witnesses on ℝ -/

section Witnesses

/-- Non-vacuity witness on `ℝ`: 1-step linear integrator optimal control cost from `x₀ = 0` with
terminal target `2` attains `2`. -/
theorem groundOptimalCost_finOne_real :
    groundOptimalCost (N := 1) (X := fun _ ↦ ℝ) (R := fun _ ↦ ℝ) (U := fun _ ↦ ℝ)
      (fun _ p ↦ p.1 + p.2) (fun _ p ↦ edist p.1.2 0 ^ 2) (fun p ↦ edist p.1 p.2 ^ 2)
      0 (fun _ ↦ (2 : ℝ)) = 2 := by
  rw [groundOptimalCost_eq_groundCostToGo_zero]
  exact groundCostToGo_finOne_real

/-- Non-vacuity witness on `ℝ`: two-marginal 1-step linear integrator cost-to-go from `(0, 2)`
attains `2`. -/
theorem twoMarginalGroundCostToGo_finOne_real :
    twoMarginalGroundCostToGo (N := 1) (X := fun _ ↦ ℝ) (U := fun _ ↦ ℝ) (R := ℝ)
      (fun _ p ↦ p.1 + p.2) (fun _ p ↦ edist p.2 0 ^ 2) (fun p ↦ edist p.1 p.2 ^ 2)
      0 (0, 2) = 2 := by
  have heq := twoMarginalGroundCostToGo_eq_groundCostToGo (N := 1) (X := fun _ ↦ ℝ)
    (U := fun _ ↦ ℝ) (R := ℝ) (fun _ p ↦ p.1 + p.2) (fun _ p ↦ edist p.2 0 ^ 2)
    (fun p ↦ edist p.1 p.2 ^ 2) 0 (0, fun _ ↦ (2 : ℝ))
  exact heq.trans groundCostToGo_finOne_real

/-- Non-vacuity witness for regularity hypotheses: the 1-step `ℝ` linear integrator cost-to-go is
lower semianalytic at every stage. -/
theorem lowerSemiAnalytic_groundCostToGo_finOne_real :
    ∀ k, LowerSemiAnalytic
      (groundCostToGo (N := 1) (X := fun _ ↦ ℝ) (R := fun _ ↦ ℝ) (U := fun _ ↦ ℝ)
        (fun _ p ↦ p.1 + p.2) (fun _ p ↦ edist p.1.2 0 ^ 2)
        (fun p ↦ edist p.1 p.2 ^ 2) k) := by
  refine lowerSemiAnalytic_groundCostToGo_of_measurable (fun _ ↦ ?_) (fun _ ↦ ?_) ?_ <;> fun_prop

/-- Non-vacuity witness for universal measurability: the 1-step `ℝ` linear integrator cost-to-go
is a.e.-measurable with respect to every `s`-finite measure `ν`. -/
theorem aemeasurable_groundCostToGo_finOne_real (k : Fin 2)
    (ν : Measure (ℝ × (TailIdx 1 k → ℝ))) [SFinite ν] :
    AEMeasurable
      (groundCostToGo (N := 1) (X := fun _ ↦ ℝ) (R := fun _ ↦ ℝ) (U := fun _ ↦ ℝ)
        (fun _ p ↦ p.1 + p.2) (fun _ p ↦ edist p.1.2 0 ^ 2)
        (fun p ↦ edist p.1 p.2 ^ 2) k) ν := by
  refine aemeasurable_groundCostToGo_of_measurable (X := fun _ ↦ ℝ) (R := fun _ ↦ ℝ)
    (U := fun _ ↦ ℝ) (fun _ ↦ ?_) (fun _ ↦ ?_) ?_ k ν <;> fun_prop

/-- Non-vacuity witness for two-marginal regularity: the 1-step `ℝ` two-marginal cost-to-go is
lower semianalytic at every stage. -/
theorem lowerSemiAnalytic_twoMarginalGroundCostToGo_finOne_real :
    ∀ k, LowerSemiAnalytic
      (twoMarginalGroundCostToGo (N := 1) (X := fun _ ↦ ℝ) (U := fun _ ↦ ℝ) (R := ℝ)
        (fun _ p ↦ p.1 + p.2) (fun _ p ↦ edist p.2 0 ^ 2)
        (fun p ↦ edist p.1 p.2 ^ 2) k) := by
  refine lowerSemiAnalytic_twoMarginalGroundCostToGo_of_measurable
    (fun _ ↦ ?_) (fun _ ↦ ?_) ?_ <;> fun_prop

end Witnesses

end Papers.arxiv_2302_13550

end
