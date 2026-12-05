module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salar Fattahi, Andres Gomez, "Solution Path
   of Time-varying Markov Random Fields with Discrete Regularization", arXiv:2307.13750,
   https://arxiv.org/abs/2307.13750. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13750.DynamicProgramming

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Convex Subproblem Optimality and Interpolation Dynamic Program ($q \ge 1$)

Formalizes Section 5.3.2 (Lemma 6 `lem:interpolation`, Jensen interpolation `eq:interpolation`, and
the cubic dynamic program `eq:recursion2`) of Salar Fattahi and Andrés Gómez, *"Solution Path of
Time-varying Markov Random Fields with Discrete Regularization"* (`arXiv:2307.13750v1`).

## Main declarations
- `linearInterp`, `jensen_linearInterp_le`, `HasBoundaryOrMidpointValues`,
  `exists_subintervalOptimal_interpolation`: Jensen interpolation and repaired Lemma 6.
- `BoundState`, `boundStateVal`, `MatchesBoundState`, `partialSubproblemObjF`,
  `IsEndpointFeasible`, `interpSegmentTraj`, `interpSegmentCost`, `convexDPValueF1`,
  `convexDPValueF1_mid_mid_eq`, `convexDPValueF1_eq_min_recursion`, `computeConvexSubproblemTable`,
  `convexSubproblemOps`, `computeConvexSubproblemTable_optimal`, `convexSubproblemOps_le`.

## Source correspondence

- Jensen interpolation (`eq:interpolation`, `main_arXiv.tex:692`) -> `linearInterp`,
  `jensen_linearInterp_le`.
- Lemma `lem:interpolation` (`main_arXiv.tex:668-670`) -> `HasBoundaryOrMidpointValues`,
  `exists_subintervalOptimal_interpolation`.
- DP recursion (`eq:recursion2`, `main_arXiv.tex:695-703`) -> `convexDPValueF1`,
  `convexDPValueF1_eq_min_recursion`, `computeConvexSubproblemTable_optimal`,
  `convexSubproblemOps_le`.
-/

@[expose] public section

namespace Papers.arxiv_2307_13750

open Set
open scoped BigOperators

private lemma subproblemObjF_eq_ite {T : ℕ} (q : ℝ) (a b : ℕ) (θ : Fin (T + 1) → ℝ) :
    subproblemObjF q a b θ = if h : a < b ∧ b ≤ T + 1 then
      (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ a ≤ (s : ℕ) ∧ (s : ℕ) + 1 < b),
          temporalPenalty q (θ s.succ - θ s.castSucc)) +
        (if 0 < a then temporalPenalty q (θ ⟨a, by omega⟩) else 0) +
        (if b < T + 1 then temporalPenalty q (θ ⟨b - 1, by omega⟩) else 0) else 0 := rfl
private lemma subproblemValueF_eq_ite {T : ℕ} (q : ℝ) (ℓ u : Fin (T + 1) → ℝ) (a b : ℕ) :
    subproblemValueF q ℓ u a b = if b ≤ T + 1 then
      sInf (subproblemObjF q a b '' {θ | IsSubintervalFeasible ℓ u a b θ}) else 0 := rfl
private lemma subproblemObjF_nonneg_local {T : ℕ} {q : ℝ} (hq : 0 ≤ q) (a b : ℕ)
    (θ : Fin (T + 1) → ℝ) : 0 ≤ subproblemObjF q a b θ := by
  rw [subproblemObjF_eq_ite]; by_cases h : a < b ∧ b ≤ T + 1
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    refine add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ ↦ temporalPenalty_nonneg hq _) ?_) ?_
    · split_ifs <;> [exact temporalPenalty_nonneg hq _; exact le_rfl]
    · split_ifs <;> [exact temporalPenalty_nonneg hq _; exact le_rfl]
  · simp [h]
private lemma subproblemValueF_le_obj {T : ℕ} {q : ℝ} (hq : 0 ≤ q) {ℓ u : Fin (T + 1) → ℝ}
    {a b : ℕ} (hb : b ≤ T + 1) {θ : Fin (T + 1) → ℝ} (hθ : IsSubintervalFeasible ℓ u a b θ) :
    subproblemValueF q ℓ u a b ≤ subproblemObjF q a b θ := by
  rw [subproblemValueF_eq_ite]; simp only [hb, ↓reduceIte]
  exact csInf_le ⟨0, by rintro _ ⟨φ, _, rfl⟩; exact subproblemObjF_nonneg_local hq a b φ⟩
    ⟨θ, hθ, rfl⟩
private lemma le_subproblemValueF_of_forall {T : ℕ} {q : ℝ} {ℓ u : Fin (T + 1) → ℝ}
    (hℓu : ∀ t, ℓ t ≤ u t) {a b : ℕ} (hb : b ≤ T + 1) {c : ℝ}
    (h : ∀ θ, IsSubintervalFeasible ℓ u a b θ → c ≤ subproblemObjF q a b θ) :
    c ≤ subproblemValueF q ℓ u a b := by
  rw [subproblemValueF_eq_ite]; simp only [hb, ↓reduceIte]
  exact le_csInf ⟨subproblemObjF q a b ℓ, ℓ, fun t _ _ ↦ ⟨le_rfl, hℓu t⟩, rfl⟩
    (by rintro _ ⟨θ, hθ, rfl⟩; exact h θ hθ)

/-! ### Section 5.3.2: Case $q \ge 1$, Lemma 6, Jensen interpolation, and cubic DP -/

private lemma convexOn_abs_rpow {q : ℝ} (hq : 1 ≤ q) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x| ^ q) := by
  refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
  calc |α * x + β * y| ^ q ≤ (α * |x| + β * |y|) ^ q :=
        Real.rpow_le_rpow (abs_nonneg _) ((abs_add_le _ _).trans_eq
          (by rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ])) (by linarith)
    _ ≤ α * |x| ^ q + β * |y| ^ q :=
        (convexOn_rpow hq).2 (Set.mem_Ici.mpr (abs_nonneg x))
          (Set.mem_Ici.mpr (abs_nonneg y)) hα hβ hαβ

/-- Piecewise-linear interpolation $\theta_{\tau_1} + \frac{t - \tau_1}{\tau_2 - \tau_1}
(\theta_{\tau_2} - \theta_{\tau_1})$ (`eq:interpolation`). -/
noncomputable def linearInterp (t₁ t₂ : ℕ) (v₁ v₂ : ℝ) (t : ℕ) : ℝ :=
  v₁ + ((t : ℝ) - (t₁ : ℝ)) / ((t₂ : ℝ) - (t₁ : ℝ)) * (v₂ - v₁)

/-- For $q \ge 1$ and $\tau_1 < \tau_2$, linear interpolation between $\theta_{\tau_1}$ and
$\theta_{\tau_2}$ minimizes $\sum_{t=\tau_1}^{\tau_2 - 1} |\theta_{t+1} - \theta_t|^q$ via Jensen's
inequality (`eq:interpolation`). -/
theorem jensen_linearInterp_le {q : ℝ} (hq : 1 ≤ q) {τ₁ τ₂ : ℕ} (hτ : τ₁ < τ₂) (θ : ℕ → ℝ) :
    let θLin := linearInterp τ₁ τ₂ (θ τ₁) (θ τ₂)
    (∑ i ∈ Finset.range (τ₂ - τ₁), temporalPenalty q (θLin (τ₁ + i + 1) - θLin (τ₁ + i))) =
      ((τ₂ - τ₁ : ℕ) : ℝ) * temporalPenalty q ((θ τ₂ - θ τ₁) / ((τ₂ - τ₁ : ℕ) : ℝ)) ∧
    (∑ i ∈ Finset.range (τ₂ - τ₁), temporalPenalty q (θLin (τ₁ + i + 1) - θLin (τ₁ + i))) ≤
      ∑ i ∈ Finset.range (τ₂ - τ₁), temporalPenalty q (θ (τ₁ + i + 1) - θ (τ₁ + i)) := by
  intro θLin; set m := τ₂ - τ₁
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hτ)
  have hqp : 0 < q := by linarith
  have hstep (i : ℕ) : θLin (τ₁ + i + 1) - θLin (τ₁ + i) = (θ τ₂ - θ τ₁) / (m : ℝ) := by
    dsimp only [θLin, linearInterp]
    rw [show (τ₂ : ℝ) - (τ₁ : ℝ) = (m : ℝ) from (Nat.cast_sub hτ.le).symm]
    have := hmR.ne'; field_simp; push_cast; ring
  have hlhs : (∑ i ∈ Finset.range m, temporalPenalty q (θLin (τ₁ + i + 1) - θLin (τ₁ + i))) =
      (m : ℝ) * temporalPenalty q ((θ τ₂ - θ τ₁) / (m : ℝ)) := by
    simp [hstep, Finset.sum_const, nsmul_eq_mul]
  refine ⟨hlhs, hlhs.trans_le ?_⟩
  have hj := (convexOn_abs_rpow hq).map_sum_le (t := Finset.range m) (w := fun _ ↦ (m : ℝ)⁻¹)
    (p := fun i ↦ θ (τ₁ + i + 1) - θ (τ₁ + i)) (fun _ _ ↦ inv_nonneg.mpr hmR.le)
    (by simp [Finset.sum_const, nsmul_eq_mul, hmR.ne']) (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  have htel : (∑ i ∈ Finset.range m, (θ (τ₁ + i + 1) - θ (τ₁ + i))) = θ τ₂ - θ τ₁ := by
    simpa [Nat.add_assoc, show τ₁ + m = τ₂ by omega] using
      Finset.sum_range_sub (fun i ↦ θ (τ₁ + i)) m
  rw [htel, inv_mul_eq_div] at hj
  simp_rw [temporalPenalty_of_pos hqp]
  exact (mul_le_mul_of_nonneg_left hj hmR.le).trans_eq (mul_inv_cancel_left₀ hmR.ne' _)

/-- Optimality characterization for $q \ge 1$ (`lem:interpolation`, repaired with $0$-pinned
endpoint averages when $a > 0$ or $b < T + 1$). -/
def HasBoundaryOrMidpointValues {T : ℕ} (ℓ u : Fin (T + 1) → ℝ) (a b : ℕ)
    (θ : Fin (T + 1) → ℝ) : Prop :=
  (∀ t : Fin (T + 1), ∀ hat : a < (t : ℕ), ∀ htb : (t : ℕ) + 1 < b, ∀ hb : b ≤ T + 1,
    θ t = (θ ⟨(t : ℕ) - 1, by omega⟩ + θ ⟨(t : ℕ) + 1, by omega⟩) / 2 ∨
      θ t = ℓ t ∨ θ t = u t) ∧
  (∀ h2 : a + 1 < b, ∀ hb : b ≤ T + 1,
    ((if 0 < a then θ ⟨a, by omega⟩ = θ ⟨a + 1, by omega⟩ / 2
      else θ ⟨a, by omega⟩ = θ ⟨a + 1, by omega⟩) ∨
      θ ⟨a, by omega⟩ = ℓ ⟨a, by omega⟩ ∨ θ ⟨a, by omega⟩ = u ⟨a, by omega⟩) ∧
    ((if b < T + 1 then θ ⟨b - 1, by omega⟩ = θ ⟨b - 2, by omega⟩ / 2
      else θ ⟨b - 1, by omega⟩ = θ ⟨b - 2, by omega⟩) ∨
      θ ⟨b - 1, by omega⟩ = ℓ ⟨b - 1, by omega⟩ ∨ θ ⟨b - 1, by omega⟩ = u ⟨b - 1, by omega⟩)) ∧
  (∀ h1 : a + 1 = b, ∀ hb : b ≤ T + 1, (0 < a ∨ b < T + 1) →
    θ ⟨a, by omega⟩ = 0 ∨ θ ⟨a, by omega⟩ = ℓ ⟨a, by omega⟩ ∨ θ ⟨a, by omega⟩ = u ⟨a, by omega⟩)

private def clampSubF {T : ℕ} (a b : ℕ) (θ : Fin (T + 1) → ℝ) (t : Fin (T + 1)) : ℝ :=
  if a ≤ (t : ℕ) ∧ (t : ℕ) < b then θ t else 0
private def subintervalFunc {T : ℕ} (f : ℝ → ℝ) (a b : ℕ) (θ : Fin (T + 1) → ℝ) : ℝ :=
  if h : a < b ∧ b ≤ T + 1 then
    (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ a ≤ (s : ℕ) ∧ (s : ℕ) + 1 < b),
        f (θ s.succ - θ s.castSucc)) +
      (if 0 < a then f (θ ⟨a, by omega⟩) else 0) +
      (if b < T + 1 then f (θ ⟨b - 1, by omega⟩) else 0) else 0

private lemma subintervalFunc_eq_sum_clamp {T : ℕ} {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hfev : ∀ z, f (-z) = f z) {a b : ℕ} (hab : a < b) (hb : b ≤ T + 1)
    (θ : Fin (T + 1) → ℝ) :
    subintervalFunc f a b θ =
      ∑ s : Fin T, f (clampSubF a b θ s.succ - clampSubF a b θ s.castSucc) := by
  simp only [subintervalFunc, hab, hb, and_self, ↓reduceDIte]
  have hpt (m : ℕ) (v : ℝ) : (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) + 1 = m), v) =
      if 0 < m ∧ m ≤ T then v else 0 := by
    split_ifs with hm
    · rw [show Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) + 1 = m) = {⟨m - 1, by omega⟩} by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega]; simp
    · exact Finset.sum_eq_zero fun s hs ↦ by
        simp only [Finset.mem_filter] at hs; have := s.isLt; omega
  have ht (s : Fin T) : f (clampSubF a b θ s.succ - clampSubF a b θ s.castSucc) =
      (if a ≤ (s : ℕ) ∧ (s : ℕ) + 1 < b then f (θ s.succ - θ s.castSucc) else 0) +
      (if (s : ℕ) + 1 = a then f (θ ⟨a, by omega⟩) else 0) +
      (if (s : ℕ) + 1 = b then f (θ ⟨b - 1, by omega⟩) else 0) := by
    simp only [clampSubF, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> try omega
    · simp
    · rw [show s.succ = ⟨a, by omega⟩ from Fin.ext (by simp; omega)]; simp
    · rw [show s.castSucc = ⟨b - 1, by omega⟩ from Fin.ext (by simp; omega), zero_sub, hfev]; simp
    · simp [hf0]
  simp_rw [ht, Finset.sum_add_distrib, ← Finset.sum_filter, hpt]
  congr 1; · congr 1; simp [show a ≤ T by omega]
  · simp [show (0 < b ∧ b ≤ T) ↔ b < T + 1 by omega]

private lemma subintervalFunc_update_sub {T : ℕ} {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hfev : ∀ z, f (-z) = f z) {a b : ℕ} (hab : a < b) (hb : b ≤ T + 1)
    (θ : Fin (T + 1) → ℝ) {t : Fin (T + 1)} (hat : a ≤ (t : ℕ)) (htb : (t : ℕ) < b) (x' : ℝ) :
    let y₁ := if ht1 : a < (t : ℕ) then θ ⟨(t : ℕ) - 1, by omega⟩ else 0
    let y₂ := if ht2 : (t : ℕ) + 1 < b then θ ⟨(t : ℕ) + 1, by omega⟩ else 0
    subintervalFunc f a b (Function.update θ t x') - subintervalFunc f a b θ =
      (if 0 < (t : ℕ) then f (x' - y₁) - f (θ t - y₁) else 0) +
      (if (t : ℕ) < T then f (y₂ - x') - f (y₂ - θ t) else 0) := by
  intro y₁ y₂
  rw [subintervalFunc_eq_sum_clamp hf0 hfev hab hb, subintervalFunc_eq_sum_clamp hf0 hfev hab hb,
    ← Finset.sum_sub_distrib]
  have hcl : clampSubF a b (Function.update θ t x') = Function.update (clampSubF a b θ) t x' := by
    ext r; by_cases h : r = t
    · subst h; simp [clampSubF, hat, htb]
    · simp [clampSubF, h]
  rw [hcl]; set g := clampSubF a b θ
  have hgt : g t = θ t := by simp [g, clampSubF, hat, htb]
  have hterm (s : Fin T) :
      f (Function.update g t x' s.succ - Function.update g t x' s.castSucc) -
        f (g s.succ - g s.castSucc) =
      (if (s : ℕ) + 1 = (t : ℕ) then f (x' - y₁) - f (θ t - y₁) else 0) +
      (if (s : ℕ) = (t : ℕ) then f (y₂ - x') - f (y₂ - θ t) else 0) := by
    by_cases h1 : (s : ℕ) + 1 = (t : ℕ)
    · have hs1 : s.succ = t := Fin.ext (by simp [h1])
      have hs2 : s.castSucc ≠ t := fun h ↦ by have := Fin.ext_iff.mp h; simp at this; omega
      have hgy : g s.castSucc = y₁ := by
        simp only [g, clampSubF, Fin.val_castSucc, y₁]
        by_cases hat' : a < (t : ℕ)
        · simp only [hat', ↓reduceDIte, show a ≤ (s : ℕ) ∧ (s : ℕ) < b by omega]
          exact congrArg θ (Fin.ext (by simp; omega))
        · simp [hat', show ¬(a ≤ (s : ℕ) ∧ (s : ℕ) < b) by omega]
      simp [h1, show (s : ℕ) ≠ (t : ℕ) by omega, hs1, hs2, hgt, hgy]
    · by_cases h2 : (s : ℕ) = (t : ℕ)
      · have hs1 : s.castSucc = t := Fin.ext (by simp [h2])
        have hs2 : s.succ ≠ t := fun h ↦ by have := Fin.ext_iff.mp h; simp at this; omega
        have hgy : g s.succ = y₂ := by
          simp only [g, clampSubF, Fin.val_succ, y₂]
          by_cases htb' : (t : ℕ) + 1 < b
          · simp only [htb', ↓reduceDIte, show a ≤ (s : ℕ) + 1 ∧ (s : ℕ) + 1 < b by omega]
            exact congrArg θ (Fin.ext (by simp; omega))
          · simp [htb', show ¬(a ≤ (s : ℕ) + 1 ∧ (s : ℕ) + 1 < b) by omega]
        simp [h2, hs1, hs2, hgt, hgy]
      · have hs1 : s.succ ≠ t := fun h ↦ h1 (by simpa using Fin.ext_iff.mp h)
        have hs2 : s.castSucc ≠ t := fun h ↦ h2 (by simpa using Fin.ext_iff.mp h)
        simp [h1, h2, hs1, hs2]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter]
  congr 1
  · split_ifs with ht0
    · rw [show Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) + 1 = (t : ℕ)) =
          {⟨(t : ℕ) - 1, by omega⟩} by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega]; simp
    · exact Finset.sum_eq_zero fun s hs ↦ by simp only [Finset.mem_filter] at hs; omega
  · split_ifs with htT
    · rw [show Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) = (t : ℕ)) =
          {⟨(t : ℕ), htT⟩} by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]]; simp
    · exact Finset.sum_eq_zero fun s hs ↦ by
        simp only [Finset.mem_filter] at hs; have := s.isLt; omega

private lemma two_neighbor_decrease {q x y₁ y₂ ε : ℝ} (hq : 1 ≤ q) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hne : x ≠ (y₁ + y₂) / 2) :
    let x' := (1 - ε) * x + ε * ((y₁ + y₂) / 2)
    temporalPenalty q (x' - y₁) + temporalPenalty q (y₂ - x') ≤
      temporalPenalty q (x - y₁) + temporalPenalty q (y₂ - x) ∧
    (x' - y₁) ^ 2 + (y₂ - x') ^ 2 < (x - y₁) ^ 2 + (y₂ - x) ^ 2 := by
  intro x'; have hqp : 0 < q := by linarith
  simp_rw [temporalPenalty_of_pos hqp]
  have hconv := (convexOn_abs_rpow hq).2
  have hc1 := hconv (Set.mem_univ (x - y₁)) (Set.mem_univ (y₂ - x)) (a := 1 - ε / 2) (b := ε / 2)
    (by linarith) (by linarith) (by ring)
  have hc2 := hconv (Set.mem_univ (y₂ - x)) (Set.mem_univ (x - y₁)) (a := 1 - ε / 2) (b := ε / 2)
    (by linarith) (by linarith) (by ring)
  simp only [smul_eq_mul] at hc1 hc2
  rw [show (1 - ε / 2) * (x - y₁) + ε / 2 * (y₂ - x) = x' - y₁ by dsimp [x']; ring] at hc1
  rw [show (1 - ε / 2) * (y₂ - x) + ε / 2 * (x - y₁) = y₂ - x' by dsimp [x']; ring] at hc2
  have hsq : ((x - y₁) ^ 2 + (y₂ - x) ^ 2) - ((x' - y₁) ^ 2 + (y₂ - x') ^ 2) =
      2 * ε * (2 - ε) * (x - (y₁ + y₂) / 2) ^ 2 := by dsimp [x']; ring
  have hpos : 0 < 2 * ε * (2 - ε) * (x - (y₁ + y₂) / 2) ^ 2 :=
    mul_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  exact ⟨by linarith, by linarith⟩

private lemma one_neighbor_decrease {q x y ε : ℝ} (hq : 1 ≤ q) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hne : x ≠ y) :
    let x' := (1 - ε) * x + ε * y
    temporalPenalty q (x' - y) ≤ temporalPenalty q (x - y) ∧ (x' - y) ^ 2 < (x - y) ^ 2 := by
  intro x'; have hqp : 0 < q := by linarith
  simp_rw [temporalPenalty_of_pos hqp]
  have hconv := (convexOn_abs_rpow hq).2
  have hc := hconv (Set.mem_univ (x - y)) (Set.mem_univ (0 : ℝ)) (a := 1 - ε) (b := ε)
    (by linarith) hε0.le (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, abs_zero, Real.zero_rpow hqp.ne'] at hc
  rw [show (1 - ε) * (x - y) = x' - y by dsimp [x']; ring] at hc
  have hnn : 0 ≤ ε * |x - y| ^ q := mul_nonneg hε0.le (Real.rpow_nonneg (abs_nonneg _) _)
  have hsq : (x - y) ^ 2 - (x' - y) ^ 2 = ε * (2 - ε) * (x - y) ^ 2 := by dsimp [x']; ring
  have hpos : 0 < ε * (2 - ε) * (x - y) ^ 2 :=
    mul_pos (mul_pos hε0 (by linarith)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  exact ⟨by linarith, by linarith⟩

/-- For $q \ge 1$ and $0 \le a < b \le T + 1$, there exists a feasible subinterval minimizer
achieving `subproblemValueF q ℓ u a b` that satisfies `HasBoundaryOrMidpointValues`
(`lem:interpolation`, repaired). -/
theorem exists_subintervalOptimal_interpolation {T : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {ℓ u : Fin (T + 1) → ℝ} (hℓu : ∀ t, ℓ t ≤ u t) {a b : ℕ} (hab : a < b) (hb : b ≤ T + 1) :
    ∃ θStar : Fin (T + 1) → ℝ, IsSubintervalFeasible ℓ u a b θStar ∧
      subproblemObjF q a b θStar = subproblemValueF q ℓ u a b ∧
      HasBoundaryOrMidpointValues ℓ u a b θStar := by
  have hqp : 0 < q := by linarith
  have hf_eq : subproblemObjF (T := T) q a b = subintervalFunc (temporalPenalty q) a b :=
    funext (subproblemObjF_eq_ite q a b)
  by_cases hT0 : T = 0
  · subst hT0; have ha0 : a = 0 := by omega
    have hb1 : b = 1 := by omega
    subst ha0 hb1
    have hz : ∀ θ : Fin 1 → ℝ, subproblemObjF q 0 1 θ = 0 := fun θ ↦ by
      rw [subproblemObjF_eq_ite]; simp
    refine ⟨ℓ, fun t _ _ ↦ ⟨le_rfl, hℓu t⟩, ?_,
      ⟨fun t h1 h2 _ ↦ by omega, fun h2 _ ↦ by omega, fun _ _ h ↦ by omega⟩⟩
    exact le_antisymm
      (by rw [hz]; exact le_subproblemValueF_of_forall hℓu le_rfl (fun θ _ ↦ (hz θ).ge))
      (subproblemValueF_le_obj hqp.le le_rfl fun t _ _ ↦ ⟨le_rfl, hℓu t⟩)
  let boxSet : Set (Fin (T + 1) → ℝ) := Set.univ.pi fun t ↦ Set.Icc (ℓ t) (u t)
  have hbox_comp : IsCompact boxSet := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcont_func {g : ℝ → ℝ} (hg : Continuous g) :
      Continuous (subintervalFunc (T := T) g a b) := by
    rw [show subintervalFunc (T := T) g a b = fun θ ↦
        (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ a ≤ (s : ℕ) ∧ (s : ℕ) + 1 < b),
          g (θ s.succ - θ s.castSucc)) + (if 0 < a then g (θ ⟨a, by omega⟩) else 0) +
        (if b < T + 1 then g (θ ⟨b - 1, by omega⟩) else 0) from
      funext fun θ ↦ by simp [subintervalFunc, hab, hb]]
    have hsum : Continuous (fun θ : Fin (T + 1) → ℝ ↦
        ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ a ≤ (s : ℕ) ∧ (s : ℕ) + 1 < b),
          g (θ s.succ - θ s.castSucc)) := by
      generalize Finset.univ.filter (fun s : Fin T ↦ a ≤ (s : ℕ) ∧ (s : ℕ) + 1 < b) = S
      induction S using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert s S hs ih =>
        simp_rw [Finset.sum_insert hs]
        exact (hg.comp ((continuous_apply s.succ).sub (continuous_apply s.castSucc))).add ih
    refine (hsum.add ?_).add ?_
    · split_ifs <;> [exact hg.comp (continuous_apply _); exact continuous_const]
    · split_ifs <;> [exact hg.comp (continuous_apply _); exact continuous_const]
  have hpen_cont : Continuous (temporalPenalty q) := by
    rw [funext fun x ↦ temporalPenalty_of_pos hqp x]
    exact continuous_abs.rpow_const fun _ ↦ Or.inr hqp.le
  have hobj_cont : Continuous (subproblemObjF (T := T) q a b) := hf_eq ▸ hcont_func hpen_cont
  obtain ⟨θ₀, hθ₀_box, hθ₀_min⟩ :=
    hbox_comp.exists_isMinOn ⟨ℓ, fun t _ ↦ ⟨le_rfl, hℓu t⟩⟩ hobj_cont.continuousOn
  have hθ₀_val : subproblemObjF q a b θ₀ = subproblemValueF q ℓ u a b := by
    refine le_antisymm (le_subproblemValueF_of_forall hℓu hb fun θ hθ ↦ ?_)
      (subproblemValueF_le_obj hqp.le hb fun t _ _ ↦ hθ₀_box t trivial)
    let θc : Fin (T + 1) → ℝ := fun t ↦ if a ≤ (t : ℕ) ∧ (t : ℕ) < b then θ t else ℓ t
    have hθc_box : θc ∈ boxSet := fun t _ ↦ by
      simp only [θc]; split_ifs with h <;> [exact hθ t h.1 h.2; exact ⟨le_rfl, hℓu t⟩]
    have heq : subproblemObjF q a b θc = subproblemObjF q a b θ := by
      rw [hf_eq, subintervalFunc_eq_sum_clamp (temporalPenalty_zero_right hqp.le)
        (temporalPenalty_neg q) hab hb, subintervalFunc_eq_sum_clamp
        (temporalPenalty_zero_right hqp.le) (temporalPenalty_neg q) hab hb]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [clampSubF, θc]; split_ifs <;> rfl
    exact heq ▸ isMinOn_iff.mp hθ₀_min θc hθc_box
  let E := subintervalFunc (T := T) (fun z ↦ z ^ 2) a b
  let M : Set (Fin (T + 1) → ℝ) := boxSet ∩ {θ | subproblemObjF q a b θ ≤ subproblemObjF q a b θ₀}
  have hM_comp : IsCompact M := hbox_comp.inter_right (isClosed_le hobj_cont continuous_const)
  obtain ⟨θStar, ⟨hStar_box, hStar_le⟩, hStar_E⟩ :=
    hM_comp.exists_isMinOn ⟨θ₀, hθ₀_box, Set.mem_ofPred_eq.mpr le_rfl⟩
      (hcont_func (continuous_pow 2)).continuousOn
  have hStar_val : subproblemObjF q a b θStar = subproblemValueF q ℓ u a b :=
    le_antisymm (hStar_le.trans_eq hθ₀_val)
      (subproblemValueF_le_obj hqp.le hb fun t _ _ ↦ hStar_box t trivial)
  have hcoord (t : Fin (T + 1)) (hat : a ≤ (t : ℕ)) (htb : (t : ℕ) < b)
      (hnℓ : θStar t ≠ ℓ t) (hnu : θStar t ≠ u t) :
      let y₁ := if ht1 : a < (t : ℕ) then θStar ⟨(t : ℕ) - 1, by omega⟩ else 0
      let y₂ := if ht2 : (t : ℕ) + 1 < b then θStar ⟨(t : ℕ) + 1, by omega⟩ else 0
      (0 < (t : ℕ) ∧ (t : ℕ) < T → θStar t = (y₁ + y₂) / 2) ∧
      ((t : ℕ) = 0 ∧ (t : ℕ) < T → θStar t = y₂) ∧
      (0 < (t : ℕ) ∧ (t : ℕ) = T → θStar t = y₁) := by
    intro y₁ y₂
    have hbd := hStar_box t trivial
    have hlt_l : ℓ t < θStar t := lt_of_le_of_ne hbd.1 hnℓ.symm
    have hlt_u : θStar t < u t := lt_of_le_of_ne hbd.2 hnu
    have hpert (m : ℝ) (hobj_d : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → θStar t ≠ m →
        let x' := (1 - ε) * θStar t + ε * m
        subintervalFunc (temporalPenalty q) a b (Function.update θStar t x') ≤
          subintervalFunc (temporalPenalty q) a b θStar ∧
        E (Function.update θStar t x') < E θStar) : θStar t = m := by
      by_contra hne
      let δ := min (θStar t - ℓ t) (u t - θStar t)
      have hδ : 0 < δ := lt_min (sub_pos.mpr hlt_l) (sub_pos.mpr hlt_u)
      let ε := min 1 (δ / (2 * (|m - θStar t| + 1)))
      have hden : 0 < 2 * (|m - θStar t| + 1) := by positivity
      have hε0 : 0 < ε := lt_min zero_lt_one (div_pos hδ hden)
      have hε1 : ε ≤ 1 := min_le_left _ _
      let x' := (1 - ε) * θStar t + ε * m
      have hx'_bd : ℓ t ≤ x' ∧ x' ≤ u t := by
        have habs : |x' - θStar t| ≤ δ / 2 := by
          rw [show x' - θStar t = ε * (m - θStar t) by dsimp [x']; ring, abs_mul,
            abs_of_pos hε0]
          calc ε * |m - θStar t| ≤ (δ / (2 * (|m - θStar t| + 1))) * |m - θStar t| :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
            _ ≤ (δ / (2 * (|m - θStar t| + 1))) * (|m - θStar t| + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (div_pos hδ hden).le
            _ = δ / 2 := by field_simp
        rw [abs_le] at habs
        exact ⟨by linarith [min_le_left (θStar t - ℓ t) (u t - θStar t)],
          by linarith [min_le_right (θStar t - ℓ t) (u t - θStar t)]⟩
      have hupd_box : Function.update θStar t x' ∈ boxSet := fun r _ ↦ by
        by_cases hrt : r = t
        · subst hrt; simpa using hx'_bd
        · simpa [hrt] using hStar_box r trivial
      obtain ⟨hd1, hd2⟩ := hobj_d ε hε0 hε1 hne
      have hupd_M : Function.update θStar t x' ∈ M :=
        ⟨hupd_box, by rw [hf_eq] at hStar_le ⊢; exact hd1.trans hStar_le⟩
      exact (not_lt_of_ge (isMinOn_iff.mp hStar_E _ hupd_M)) hd2
    refine ⟨fun ⟨ht0, htT⟩ ↦ hpert ((y₁ + y₂) / 2) fun ε hε0 hε1 hne ↦ ?_,
      fun ⟨ht0, htT⟩ ↦ hpert y₂ fun ε hε0 hε1 hne ↦ ?_,
      fun ⟨ht0, htT⟩ ↦ hpert y₁ fun ε hε0 hε1 hne ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := two_neighbor_decrease hq hε0 hε1 hne
      have hs1 := subintervalFunc_update_sub (temporalPenalty_zero_right hqp.le)
        (temporalPenalty_neg q) hab hb θStar hat htb ((1 - ε) * θStar t + ε * ((y₁ + y₂) / 2))
      have hs2 := subintervalFunc_update_sub (f := fun z : ℝ ↦ z ^ 2) (by norm_num)
        (fun z ↦ by ring) hab hb θStar hat htb ((1 - ε) * θStar t + ε * ((y₁ + y₂) / 2))
      simp only [ht0, htT, ↓reduceIte] at hs1 hs2
      exact ⟨by linarith, by dsimp [E]; linarith⟩
    · obtain ⟨h1, h2⟩ := one_neighbor_decrease hq hε0 hε1 hne
      have hs1 := subintervalFunc_update_sub (temporalPenalty_zero_right hqp.le)
        (temporalPenalty_neg q) hab hb θStar hat htb ((1 - ε) * θStar t + ε * y₂)
      have hs2 := subintervalFunc_update_sub (f := fun z : ℝ ↦ z ^ 2) (by norm_num)
        (fun z ↦ by ring) hab hb θStar hat htb ((1 - ε) * θStar t + ε * y₂)
      simp only [show ¬0 < (t : ℕ) by omega, htT, ↓reduceIte, zero_add] at hs1 hs2
      rw [← temporalPenalty_neg q (_ - y₂), neg_sub, ← temporalPenalty_neg q (θStar t - y₂),
        neg_sub] at h1
      have h2' : (y₂ - ((1 - ε) * θStar t + ε * y₂)) ^ 2 < (y₂ - θStar t) ^ 2 := by
        linarith [h2, show (y₂ - ((1 - ε) * θStar t + ε * y₂)) ^ 2 =
          (((1 - ε) * θStar t + ε * y₂) - y₂) ^ 2 by ring,
          show (y₂ - θStar t) ^ 2 = (θStar t - y₂) ^ 2 by ring]
      exact ⟨by linarith, by dsimp [E]; linarith⟩
    · obtain ⟨h1, h2⟩ := one_neighbor_decrease hq hε0 hε1 hne
      have hs1 := subintervalFunc_update_sub (temporalPenalty_zero_right hqp.le)
        (temporalPenalty_neg q) hab hb θStar hat htb ((1 - ε) * θStar t + ε * y₁)
      have hs2 := subintervalFunc_update_sub (f := fun z : ℝ ↦ z ^ 2) (by norm_num)
        (fun z ↦ by ring) hab hb θStar hat htb ((1 - ε) * θStar t + ε * y₁)
      simp only [ht0, show ¬(t : ℕ) < T by omega, ↓reduceIte, add_zero] at hs1 hs2
      exact ⟨by linarith, by dsimp [E]; linarith⟩
  refine ⟨θStar, fun t _ _ ↦ hStar_box t trivial, hStar_val, ⟨?_, ?_, ?_⟩⟩
  · intro t hat htb _
    by_cases hbd : θStar t = ℓ t ∨ θStar t = u t
    · exact Or.inr hbd
    · push Not at hbd; left
      have hc := (hcoord t hat.le (by omega) hbd.1 hbd.2).1 ⟨by omega, by omega⟩
      simpa [hat, htb] using hc
  · intro h2 _; constructor
    · let ta : Fin (T + 1) := ⟨a, by omega⟩
      by_cases hbd : θStar ta = ℓ ta ∨ θStar ta = u ta
      · exact Or.inr hbd
      · push Not at hbd; left; split_ifs with ha
        · have hc := (hcoord ta le_rfl (by simp [ta]; omega) hbd.1 hbd.2).1
            ⟨ha, by simp [ta]; omega⟩
          simpa [ta, show a + 1 < b by omega] using hc
        · have hc := (hcoord ta le_rfl (by simp [ta]; omega) hbd.1 hbd.2).2.1
            ⟨by simp [ta]; omega, by simp [ta]; omega⟩
          simpa [ta, show a + 1 < b by omega] using hc
    · let tb : Fin (T + 1) := ⟨b - 1, by omega⟩
      by_cases hbd : θStar tb = ℓ tb ∨ θStar tb = u tb
      · exact Or.inr hbd
      · push Not at hbd; left; split_ifs with hbt
        · have hc := (hcoord tb (by simp [tb]; omega) (by simp [tb]; omega) hbd.1 hbd.2).1
            ⟨by simp [tb]; omega, by simp [tb]; omega⟩
          have hsub : b - 1 - 1 = b - 2 := by omega
          simpa [tb, show a < b - 1 by omega, show ¬(b - 1 + 1 < b) by omega, hsub] using hc
        · have hc := (hcoord tb (by simp [tb]; omega) (by simp [tb]; omega) hbd.1 hbd.2).2.2
            ⟨by simp [tb]; omega, by simp [tb]; omega⟩
          have hsub : b - 1 - 1 = b - 2 := by omega
          simpa [tb, show a < b - 1 by omega, hsub] using hc
  · intro h1 _ hpin
    let ta : Fin (T + 1) := ⟨a, by omega⟩
    by_cases hbd : θStar ta = ℓ ta ∨ θStar ta = u ta
    · exact Or.inr hbd
    · push Not at hbd; left
      have hc := hcoord ta le_rfl (by simp [ta]; omega) hbd.1 hbd.2
      by_cases ha : 0 < a
      · by_cases hbt : b < T + 1
        · simpa [ta, show ¬(a + 1 < b) by omega] using hc.1 ⟨ha, by simp [ta]; omega⟩
        · simpa [ta] using hc.2.2 ⟨ha, by simp [ta]; omega⟩
      · have hbt : b < T + 1 := hpin.resolve_left ha
        simpa [ta, show ¬(a + 1 < b) by omega] using
          hc.2.1 ⟨by simp [ta]; omega, by simp [ta]; omega⟩

/-! #### Cubic interpolation dynamic program (`eq:recursion2`, `main_arXiv.tex:695-703`) -/

/-- Endpoint bound-state indicator $S = \{\mathtt{lb}, \mathtt{mid}, \mathtt{ub}\}$
(`main_arXiv.tex:696`). -/
inductive BoundState : Type | lb | mid | ub deriving DecidableEq, Repr

/-- Endpoint value associated with bound state $s \in S$ at time $t$. -/
def boundStateVal {T : ℕ} (ℓ u : Fin (T + 1) → ℝ) (t : Fin (T + 1)) : BoundState → ℝ
  | .lb => ℓ t | .mid => 0 | .ub => u t
@[simp] lemma boundStateVal_lb {T : ℕ} (ℓ u : Fin (T + 1) → ℝ) (t : Fin (T + 1)) :
    boundStateVal ℓ u t .lb = ℓ t := rfl
@[simp] lemma boundStateVal_mid {T : ℕ} (ℓ u : Fin (T + 1) → ℝ) (t : Fin (T + 1)) :
    boundStateVal ℓ u t .mid = 0 := rfl
@[simp] lemma boundStateVal_ub {T : ℕ} (ℓ u : Fin (T + 1) → ℝ) (t : Fin (T + 1)) :
    boundStateVal ℓ u t .ub = u t := rfl

/-- Endpoint bound-state constraint at time $t$ (`main_arXiv.tex:696`). -/
def MatchesBoundState {T : ℕ} (ℓ u : Fin (T + 1) → ℝ) (t : Fin (T + 1)) : BoundState → ℝ → Prop
  | .lb, x => x = ℓ t | .mid, _ => True | .ub, x => x = u t
@[simp] lemma matchesBoundState_lb {T : ℕ} (ℓ u : Fin (T + 1) → ℝ) (t : Fin (T + 1)) (x : ℝ) :
    MatchesBoundState ℓ u t .lb x ↔ x = ℓ t := Iff.rfl
@[simp] lemma matchesBoundState_mid {T : ℕ} (ℓ u : Fin (T + 1) → ℝ) (t : Fin (T + 1)) (x : ℝ) :
    MatchesBoundState ℓ u t .mid x ↔ True := Iff.rfl
@[simp] lemma matchesBoundState_ub {T : ℕ} (ℓ u : Fin (T + 1) → ℝ) (t : Fin (T + 1)) (x : ℝ) :
    MatchesBoundState ℓ u t .ub x ↔ x = u t := Iff.rfl

/-- Partial pure-temporal objective on $[a, b)$ with endpoint bound states $(s_a, s_b)$. -/
noncomputable def partialSubproblemObjF {T : ℕ} (q : ℝ) (a : ℕ) (sa : BoundState) (b : ℕ)
    (sb : BoundState) (θ : Fin (T + 1) → ℝ) : ℝ :=
  if h : a < b ∧ b ≤ T + 1 then
    (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ a ≤ (s : ℕ) ∧ (s : ℕ) + 1 < b),
        temporalPenalty q (θ s.succ - θ s.castSucc)) +
      (if sa = .mid ∧ 0 < a then temporalPenalty q (θ ⟨a, by omega⟩) else 0) +
      (if sb = .mid ∧ b < T + 1 then temporalPenalty q (θ ⟨b - 1, by omega⟩) else 0) else 0
@[simp] lemma partialSubproblemObjF_mid_mid {T : ℕ} (q : ℝ) (a b : ℕ) (θ : Fin (T + 1) → ℝ) :
    partialSubproblemObjF q a .mid b .mid θ = subproblemObjF q a b θ := by
  simp [partialSubproblemObjF, subproblemObjF_eq_ite]

/-- Box feasibility on $[a, b)$ with endpoint bound states $(s_a, s_b)$ at $a$ and $b - 1$. -/
def IsEndpointFeasible {T : ℕ} (ℓ u : Fin (T + 1) → ℝ) (a : ℕ) (sa : BoundState) (b : ℕ)
    (sb : BoundState) (θ : Fin (T + 1) → ℝ) : Prop :=
  ∃ h : a < b ∧ b ≤ T + 1, IsSubintervalFeasible ℓ u a b θ ∧
    MatchesBoundState ℓ u ⟨a, by omega⟩ sa (θ ⟨a, by omega⟩) ∧
    MatchesBoundState ℓ u ⟨b - 1, by omega⟩ sb (θ ⟨b - 1, by omega⟩)
@[simp] lemma isEndpointFeasible_iff {T : ℕ} {ℓ u : Fin (T + 1) → ℝ} {a : ℕ} {sa : BoundState}
    {b : ℕ} {sb : BoundState} {θ : Fin (T + 1) → ℝ} :
    IsEndpointFeasible ℓ u a sa b sb θ ↔ ∃ h : a < b ∧ b ≤ T + 1, IsSubintervalFeasible ℓ u a b θ ∧
      MatchesBoundState ℓ u ⟨a, by omega⟩ sa (θ ⟨a, by omega⟩) ∧
      MatchesBoundState ℓ u ⟨b - 1, by omega⟩ sb (θ ⟨b - 1, by omega⟩) := Iff.rfl

/-- Candidate affine-interpolated trajectory on $[a, b)$ (`main_arXiv.tex:692-697`). -/
noncomputable def interpSegmentTraj {T : ℕ} (ℓ u : Fin (T + 1) → ℝ) (a : ℕ) (sa : BoundState)
    (b : ℕ) (sb : BoundState) : Fin (T + 1) → ℝ :=
  if h : a < b ∧ b ≤ T + 1 then
    let va := boundStateVal ℓ u ⟨a, by omega⟩ sa; let vb := boundStateVal ℓ u ⟨b - 1, by omega⟩ sb
    if sa = .mid ∧ sb = .mid ∧ ¬(0 < a ∨ b < T + 1) then fun _ ↦
      (Finset.univ.sup' Finset.univ_nonempty ℓ + Finset.univ.inf' Finset.univ_nonempty u) / 2
    else if sa = .mid ∧ a = 0 then fun _ ↦ vb else if sb = .mid ∧ b = T + 1 then fun _ ↦ va
    else let L := if sa = .mid then a - 1 else a; let R := if sb = .mid then b else b - 1
      if L < R then fun r ↦ linearInterp L R va vb (r : ℕ) else fun _ ↦ va
  else 0
/-- Direct-interpolation segment cost $f^0(a, s_a, b, s_b) \in [0, \infty]$. -/
noncomputable def interpSegmentCost {T : ℕ} (q : ℝ) (ℓ u : Fin (T + 1) → ℝ) (a : ℕ)
    (sa : BoundState) (b : ℕ) (sb : BoundState) : ENNReal :=
  let θ := interpSegmentTraj ℓ u a sa b sb
  @ite _ (IsEndpointFeasible ℓ u a sa b sb θ) (Classical.propDecidable _)
    (ENNReal.ofReal (partialSubproblemObjF q a sa b sb θ)) ⊤

/-- Optimal endpoint-constrained subproblem value $f^1(a, s_a, b, s_b)$ (`main_arXiv.tex:698`). -/
noncomputable def convexDPValueF1 {T : ℕ} (q : ℝ) (ℓ u : Fin (T + 1) → ℝ) (a : ℕ)
    (sa : BoundState) (b : ℕ) (sb : BoundState) : ENNReal :=
  if a < b ∧ b ≤ T + 1 then ⨅ (θ : Fin (T + 1) → ℝ) (_ : IsEndpointFeasible ℓ u a sa b sb θ),
    ENNReal.ofReal (partialSubproblemObjF q a sa b sb θ) else 0

/-- At $(\mathtt{mid}, \mathtt{mid})$, $f^1$ recovers $\mathrm{ofReal}(f(a, b))$. -/
theorem convexDPValueF1_mid_mid_eq {T : ℕ} {q : ℝ} (hq : 0 ≤ q) {ℓ u : Fin (T + 1) → ℝ}
    (hℓu : ∀ t, ℓ t ≤ u t) {a b : ℕ} (hab : a < b) (hb : b ≤ T + 1) :
    convexDPValueF1 q ℓ u a .mid b .mid = ENNReal.ofReal (subproblemValueF q ℓ u a b) := by
  simp only [convexDPValueF1, hab, hb, and_self, ↓reduceIte, partialSubproblemObjF_mid_mid]
  refine le_antisymm ?_ (le_iInf₂ fun θ hθ ↦ ENNReal.ofReal_le_ofReal
    (subproblemValueF_le_obj hq hb hθ.2.1))
  have hM : (⨅ (θ : Fin (T + 1) → ℝ) (_ : IsEndpointFeasible ℓ u a .mid b .mid θ),
      ENNReal.ofReal (subproblemObjF q a b θ)) ≠ ⊤ := ((iInf₂_le ℓ
    ⟨⟨hab, hb⟩, fun t _ _ ↦ ⟨le_rfl, hℓu t⟩, trivial, trivial⟩).trans_lt ENNReal.ofReal_lt_top).ne
  exact (ENNReal.ofReal_toReal hM).symm.trans_le (ENNReal.ofReal_le_ofReal
    (le_subproblemValueF_of_forall hℓu hb fun θ hθ ↦ ENNReal.toReal_le_of_le_ofReal
      (subproblemObjF_nonneg_local hq a b θ) (iInf₂_le θ ⟨⟨hab, hb⟩, hθ, trivial, trivial⟩)))

section Helpers
variable {T : ℕ} {q : ℝ} {ℓ u : Fin (T + 1) → ℝ}
private lemma mbs_eq {t : Fin (T + 1)} {s : BoundState} (hs : s ≠ .mid) {x : ℝ} :
    MatchesBoundState ℓ u t s x ↔ x = boundStateVal ℓ u t s := by cases s <;> simp_all
private lemma pobj_nn (hq : 0 ≤ q) (a : ℕ) (sa : BoundState) (b : ℕ) (sb : BoundState)
    (θ : Fin (T + 1) → ℝ) : 0 ≤ partialSubproblemObjF q a sa b sb θ := by
  rw [partialSubproblemObjF]; by_cases h : a < b ∧ b ≤ T + 1
  · simp only [h]; refine add_nonneg (add_nonneg (Finset.sum_nonneg
      fun _ _ ↦ temporalPenalty_nonneg hq _) ?_) ?_ <;>
      [split_ifs <;> [exact temporalPenalty_nonneg hq _; exact le_rfl];
       split_ifs <;> [exact temporalPenalty_nonneg hq _; exact le_rfl]]
  · simp [h]
private lemma pobj_congr (q : ℝ) {a : ℕ} (sa : BoundState) {b : ℕ} (sb : BoundState)
    {θ₁ θ₂ : Fin (T + 1) → ℝ} (h : ∀ r : Fin (T + 1), a ≤ (r : ℕ) → (r : ℕ) < b → θ₁ r = θ₂ r) :
    partialSubproblemObjF q a sa b sb θ₁ = partialSubproblemObjF q a sa b sb θ₂ := by
  by_cases hab : a < b ∧ b ≤ T + 1
  · simp only [partialSubproblemObjF, hab, and_self, ↓reduceDIte]
    have hsum : (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ a ≤ (s : ℕ) ∧ (s : ℕ) + 1 < b),
        temporalPenalty q (θ₁ s.succ - θ₁ s.castSucc)) =
      ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ a ≤ (s : ℕ) ∧ (s : ℕ) + 1 < b),
        temporalPenalty q (θ₂ s.succ - θ₂ s.castSucc) := Finset.sum_congr rfl fun s hs ↦ by
      simp only [Finset.mem_filter] at hs
      rw [h s.succ (by simp; omega) (by simp; omega),
        h s.castSucc (by simp; omega) (by simp; omega)]
    rw [hsum]; congr 1
    · congr 1; split_ifs <;> simp [h ⟨a, by omega⟩ le_rfl hab.1]
    · split_ifs <;> simp [h ⟨b - 1, by omega⟩ (by simp; omega) (by simp; omega)]
  · simp [partialSubproblemObjF, hab]
private lemma glue_ef {a : ℕ} {sa : BoundState} {b : ℕ} {sb : BoundState} {t : Fin (T + 1)}
    (hat : a ≤ (t : ℕ)) (htb : (t : ℕ) < b) (hb : b ≤ T + 1) {s : BoundState}
    (hs : s = .lb ∨ s = .ub) {θ₁ θ₂ : Fin (T + 1) → ℝ}
    (h₁ : IsEndpointFeasible ℓ u a sa ((t : ℕ) + 1) s θ₁)
    (h₂ : IsEndpointFeasible ℓ u (t : ℕ) s b sb θ₂) :
    let θ : Fin (T + 1) → ℝ := fun r ↦ if (r : ℕ) ≤ (t : ℕ) then θ₁ r else θ₂ r
    IsEndpointFeasible ℓ u a sa b sb θ ∧ partialSubproblemObjF q a sa b sb θ =
      partialSubproblemObjF q a sa ((t : ℕ) + 1) s θ₁ +
        partialSubproblemObjF q (t : ℕ) s b sb θ₂ := by
  intro θ; have hsne : s ≠ .mid := by rcases hs with rfl | rfl <;> decide
  have hm1 := (mbs_eq hsne).mp h₁.2.2.2
  rw [show (⟨(t : ℕ) + 1 - 1, by omega⟩ : Fin (T + 1)) = t from Fin.ext (by simp)] at hm1
  have ht_eq : θ₁ t = θ₂ t := hm1.trans ((mbs_eq hsne).mp h₂.2.2.1).symm
  have h1 (r : Fin (T + 1)) (hr : (r : ℕ) < (t : ℕ) + 1) : θ r = θ₁ r := by
    dsimp [θ]; split_ifs <;> first | rfl | omega
  have h2 (r : Fin (T + 1)) (hr : (t : ℕ) ≤ (r : ℕ)) : θ r = θ₂ r := by
    dsimp [θ]; split_ifs with h; exacts [(Fin.ext (by omega) : r = t) ▸ ht_eq, rfl]
  refine ⟨⟨⟨by omega, hb⟩, fun r har hrb ↦ by
    by_cases hrt : (r : ℕ) < (t : ℕ) + 1
    · exact h1 r hrt ▸ h₁.2.1 r har hrt
    · exact h2 r (by omega) ▸ h₂.2.1 r (by omega) hrb,
    h1 ⟨a, by omega⟩ (by simp; omega) ▸ h₁.2.2.1,
    h2 ⟨b - 1, by omega⟩ (by simp; omega) ▸ h₂.2.2.2⟩, ?_⟩
  rw [← pobj_congr q sa s (fun r _ ↦ h1 r), ← pobj_congr q s sb (fun r hr _ ↦ h2 r hr)]
  simp only [partialSubproblemObjF, show a < b ∧ b ≤ T + 1 by omega,
    show a < (t : ℕ) + 1 ∧ (t : ℕ) + 1 ≤ T + 1 by omega, show (t : ℕ) < b by omega,
    and_self, ↓reduceDIte, hsne, false_and, ↓reduceIte, add_zero]
  rw [show (Finset.univ.filter fun r : Fin T ↦ a ≤ (r : ℕ) ∧ (r : ℕ) + 1 < b) =
      (Finset.univ.filter fun r : Fin T ↦ a ≤ (r : ℕ) ∧ (r : ℕ) + 1 < (t : ℕ) + 1) ∪
        (Finset.univ.filter fun r : Fin T ↦ (t : ℕ) ≤ (r : ℕ) ∧ (r : ℕ) + 1 < b) by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega,
    Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega)]; ring
private lemma harm_step {t₁ m : ℕ} {φ : ℕ → ℝ}
    (hm : ∀ j, t₁ < j → j < t₁ + m → φ j = (φ (j - 1) + φ (j + 1)) / 2) {k : ℕ} (hk : k ≤ m) :
    φ (t₁ + k) = φ t₁ + (k : ℝ) * (φ (t₁ + 1) - φ t₁) ∧
      (k < m → φ (t₁ + k + 1) - φ (t₁ + k) = φ (t₁ + 1) - φ t₁) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hv, hd⟩ := ih (by omega); simp only [← Nat.add_assoc]
    refine ⟨by push_cast; linarith [hd (by omega)], fun _ ↦ ?_⟩
    have h := hm (t₁ + k + 1) (by omega) (by omega)
    rw [show t₁ + k + 1 - 1 = t₁ + k by omega] at h; linarith [hd (by omega)]
private lemma harm_int {t₁ t₂ : ℕ} {φ : ℕ → ℝ}
    (hmid : ∀ r : ℕ, t₁ < r → r < t₂ → φ r = (φ (r - 1) + φ (r + 1)) / 2) {r : ℕ}
    (hr1 : t₁ ≤ r) (hr2 : r ≤ t₂) : φ r = linearInterp t₁ t₂ (φ t₁) (φ t₂) r ∧
      ((t₁ < t₂ → φ (t₁ + 1) = φ t₁ ∨ φ t₂ = φ (t₂ - 1)) → φ r = φ t₁ ∧ φ r = φ t₂) := by
  by_cases hτ : t₁ < t₂
  · set m := t₂ - t₁; have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hτ)
    have hms {k} (hk : k ≤ m) := harm_step (fun j h1 h2 ↦ hmid j h1 (by omega)) hk
    have hm_eq := (hms le_rfl).1; have hr_eq := (hms (k := r - t₁) (by omega)).1
    rw [show t₁ + m = t₂ by omega] at hm_eq; rw [show t₁ + (r - t₁) = r by omega] at hr_eq
    refine ⟨?_, fun hend ↦ ?_⟩
    · dsimp only [linearInterp]; rw [hr_eq, show φ t₂ - φ t₁ = (m : ℝ) * (φ (t₁ + 1) - φ t₁) by
        linarith, show (t₂ : ℝ) - (t₁ : ℝ) = (m : ℝ) from (Nat.cast_sub hτ.le).symm,
        show (r : ℝ) - (t₁ : ℝ) = ((r - t₁ : ℕ) : ℝ) from (Nat.cast_sub hr1).symm]
      have := hmR.ne'; field_simp
    · have hd : φ (t₁ + 1) - φ t₁ = 0 := by
        rcases hend hτ with h1 | h2; · linarith
        · have hs := (hms (k := m - 1) (by omega)).2 (by omega)
          rw [show t₁ + (m - 1) + 1 = t₂ by omega, show t₁ + (m - 1) = t₂ - 1 by omega] at hs
          linarith
      rw [hd, mul_zero, add_zero] at hm_eq hr_eq; exact ⟨hr_eq, hr_eq.trans hm_eq.symm⟩
  · obtain ⟨rfl, rfl⟩ : t₁ = r ∧ t₂ = r := ⟨by omega, by omega⟩
    exact ⟨by simp [linearInterp], fun _ ↦ ⟨rfl, rfl⟩⟩
private lemma tail_seg_le (hq0 : 0 ≤ q) {θ : Fin (T + 1) → ℝ} {a' b : ℕ} {sa' sb : BoundState}
    (hf' : IsEndpointFeasible ℓ u a' sa' b sb θ)
    (hharm : ∀ t : Fin (T + 1), (if sa' = .mid then a' ≤ (t : ℕ) else a' < (t : ℕ)) →
      (if sb = .mid then (t : ℕ) < b else (t : ℕ) + 1 < b) →
      let y₁ := if h1 : a' < (t : ℕ) then θ ⟨(t : ℕ) - 1, by omega⟩ else 0
      let y₂ := if h2 : (t : ℕ) + 1 < b then θ ⟨(t : ℕ) + 1, by have := hf'.1.2; omega⟩ else 0
      (0 < (t : ℕ) ∧ (t : ℕ) < T → θ t = (y₁ + y₂) / 2) ∧
      ((t : ℕ) = 0 ∧ (t : ℕ) < T → θ t = y₂) ∧ (0 < (t : ℕ) ∧ (t : ℕ) = T → θ t = y₁)) :
    interpSegmentCost q ℓ u a' sa' b sb ≤
      ENNReal.ofReal (partialSubproblemObjF q a' sa' b sb θ) := by
  classical
  obtain ⟨⟨hab', hb⟩, hsub, hma, hmb⟩ := hf'
  let φ (j : ℕ) : ℝ := if h : a' ≤ j ∧ j < b then θ ⟨j, by omega⟩ else 0
  have hpi {j : ℕ} (h1 : a' ≤ j) (h2 : j < b) : φ j = θ ⟨j, by omega⟩ := by
    dsimp [φ]; simp only [h1, h2, and_self, ↓reduceDIte]
  have hpo {j : ℕ} (h : ¬(a' ≤ j ∧ j < b)) : φ j = 0 := by dsimp [φ]; simp only [h, ↓reduceDIte]
  let L := if sa' = .mid then (if 0 < a' then a' - 1 else 0) else a'
  let R := if sb = .mid then (if b < T + 1 then b else T) else b - 1
  have hLa : L ≤ a' := by dsimp [L]; split_ifs <;> omega
  have hRb : b - 1 ≤ R ∧ R ≤ T := by dsimp [R]; split_ifs <;> omega
  have hmid_LR (j : ℕ) (h1 : L < j) (h2 : j < R) : φ j = (φ (j - 1) + φ (j + 1)) / 2 := by
    have hjL : if sa' = .mid then a' ≤ j else a' < j := by
      dsimp [L] at h1; by_cases hs : sa' = .mid <;> simp only [hs, ↓reduceIte] at h1 ⊢ <;>
        [split_ifs at h1 <;> omega; omega]
    have hjR : if sb = .mid then j < b else j + 1 < b := by
      dsimp [R] at h2; by_cases hs : sb = .mid <;> simp only [hs, ↓reduceIte] at h2 ⊢ <;>
        [split_ifs at h2 <;> omega; omega]
    have hja : a' ≤ j := by
      by_cases hs : sa' = .mid <;> simp only [hs, ↓reduceIte] at hjL <;> omega
    have hjb : j < b := by
      by_cases hs : sb = .mid <;> simp only [hs, ↓reduceIte] at hjR <;> omega
    let jf : Fin (T + 1) := ⟨j, by omega⟩
    have hc := (hharm jf hjL hjR).1 ⟨by dsimp [jf]; omega, by dsimp [jf]; exact h2.trans_le hRb.2⟩
    have h1' : φ (j - 1) = if h : a' < j then θ ⟨j - 1, by omega⟩ else 0 := by
      split_ifs with h <;> [exact hpi (by omega) (by omega); exact hpo (by omega)]
    have h2' : φ (j + 1) = if h : j + 1 < b then θ ⟨j + 1, by omega⟩ else 0 := by
      split_ifs with h <;> [exact hpi (by omega) h; exact hpo (by omega)]
    rw [hpi hja hjb, h1', h2']; exact hc
  have hNeuL (hsa : sa' = .mid ∧ a' = 0) (hlt : L < R) : φ 1 = φ 0 := by
    have hL0 : L = 0 := by simp [L, hsa]
    have hb0 : if sb = .mid then (0 : ℕ) < b else (0 : ℕ) + 1 < b := by
      dsimp [R] at hlt; rw [hL0] at hlt
      by_cases hs : sb = .mid <;> simp only [hs, ↓reduceIte] at hlt ⊢ <;> omega
    have hc := (hharm 0 (by simp [hsa.1, hsa.2]) hb0).2.1 ⟨rfl, by simp; omega⟩
    have ha0 : a' = 0 := hsa.2; rw [show φ 0 = θ 0 from hpi (by omega) (by omega)]
    by_cases h1 : 1 < b <;> [rw [hpi (by omega) h1]; rw [hpo (by omega)]] <;>
      simpa [ha0, h1] using hc.symm
  have hNeuR (hsb : sb = .mid ∧ b = T + 1) (hlt : L < R) : φ R = φ (R - 1) := by
    have hRT : R = T := by simp [R, hsb]
    have haT : if sa' = .mid then a' ≤ T else a' < T := by
      dsimp [L] at hlt; rw [hRT] at hlt
      by_cases hs : sa' = .mid <;> simp only [hs, ↓reduceIte] at hlt ⊢ <;>
        [split_ifs at hlt <;> omega; omega]
    have hc := (hharm ⟨T, Nat.lt_succ_self T⟩ haT (by simp [hsb.1, hsb.2])).2.2
      ⟨by rw [hRT] at hlt; dsimp; omega, rfl⟩
    have hbT : b = T + 1 := hsb.2; rw [hRT, hpi (by omega) (by omega)]
    by_cases haT' : a' < T <;> [rw [hpi (by omega) (by omega)]; rw [hpo (by omega)]] <;>
      simpa [hbT, haT'] using hc
  by_cases hfull : sa' = .mid ∧ sb = .mid ∧ ¬(0 < a' ∨ b < T + 1)
  · rcases hfull with ⟨rfl, rfl, hpin⟩
    obtain ⟨rfl, rfl⟩ : a' = 0 ∧ b = T + 1 := ⟨by omega, by omega⟩
    let sℓ := Finset.univ.sup' Finset.univ_nonempty ℓ
    let iu := Finset.univ.inf' Finset.univ_nonempty u
    have hc (t : Fin (T + 1)) : θ t = θ 0 := by
      by_cases hT0 : T = 0; · exact congrArg θ (Fin.ext (by omega))
      have hRT : R = T := by simp [R]
      have hL0 : L = 0 := by simp [L]
      have hN1 := hNeuL ⟨rfl, rfl⟩ (by rw [hL0, hRT]; omega)
      simpa [hL0, hpi (by omega) t.isLt, hpi (by omega) (Nat.succ_pos T)] using
        ((harm_int hmid_LR (r := (t : ℕ)) (by rw [hL0]; exact Nat.zero_le _)
          (by rw [hRT]; exact Nat.le_of_lt_succ t.isLt)).2 fun _ ↦ .inl (by simp [hL0, hN1])).1
    have hsi : sℓ ≤ iu := (Finset.sup'_le _ _ fun t _ ↦ hc t ▸ (hsub t (by omega) t.isLt).1).trans
      (Finset.le_inf' _ _ fun t _ ↦ hc t ▸ (hsub t (by omega) t.isLt).2)
    have hcf : IsEndpointFeasible ℓ u 0 .mid (T + 1) .mid (fun _ ↦ (sℓ + iu) / 2) :=
      ⟨⟨Nat.succ_pos T, le_rfl⟩, fun t _ _ ↦ ⟨by linarith [Finset.le_sup' ℓ (Finset.mem_univ t)],
        by linarith [Finset.inf'_le u (Finset.mem_univ t)]⟩, trivial, trivial⟩
    have htr : interpSegmentTraj ℓ u 0 .mid (T + 1) .mid = fun _ ↦ (sℓ + iu) / 2 := by
      simp [interpSegmentTraj, Nat.succ_pos T, sℓ, iu]
    have hpo0 : partialSubproblemObjF (T := T) q 0 .mid (T + 1) .mid
        (fun _ ↦ (sℓ + iu) / 2) = 0 := by
      simp [partialSubproblemObjF, Nat.succ_pos T, temporalPenalty_zero_right hq0]
    simp only [interpSegmentCost, htr, hcf, ↓reduceIte, hpo0, ENNReal.ofReal_zero]; exact bot_le
  · have hLv (h : ¬(sa' = .mid ∧ a' = 0)) : φ L = boundStateVal ℓ u ⟨a', by omega⟩ sa' := by
      cases sa' with
      | mid => have ha0 : 0 < a' := Nat.pos_of_ne_zero fun ha ↦ h ⟨rfl, ha⟩
               simp only [L, ha0, ↓reduceIte, boundStateVal_mid]; exact hpo (by omega)
      | _ => simp only [L, boundStateVal_lb, boundStateVal_ub]
             exact (hpi le_rfl hab').trans ((mbs_eq (by decide)).mp hma)
    have hRv (h : ¬(sb = .mid ∧ b = T + 1)) : φ R = boundStateVal ℓ u ⟨b - 1, by omega⟩ sb := by
      cases sb with
      | mid => have hbT : b < T + 1 := lt_of_le_of_ne hb fun ht ↦ h ⟨rfl, ht⟩
               simp only [R, hbT, ↓reduceIte, boundStateVal_mid]; exact hpo (by omega)
      | _ => have hR : R = b - 1 := by simp [R]
             rw [hR]; simp only [boundStateVal_lb, boundStateVal_ub]
             exact (hpi (by omega) (by omega)).trans ((mbs_eq (by decide)).mp hmb)
    have heq (r : Fin (T + 1)) (har : a' ≤ (r : ℕ)) (hrb : (r : ℕ) < b) :
        interpSegmentTraj ℓ u a' sa' b sb r = θ r := by
      rw [← hpi har hrb]
      simp only [interpSegmentTraj, hab', hb, and_self, ↓reduceDIte, hfull, ↓reduceIte]
      have hLr : L ≤ (r : ℕ) := hLa.trans har
      have hrR : (r : ℕ) ≤ R := (Nat.le_pred_of_lt hrb).trans hRb.1
      by_cases hf1 : sa' = .mid ∧ a' = 0
      · have hf2 : ¬(sb = .mid ∧ b = T + 1) := fun h2 ↦ hfull ⟨hf1.1, h2.1, by omega⟩
        simp only [hf1, and_self, ↓reduceIte]; rw [← hRv hf2]
        exact ((harm_int hmid_LR hLr hrR).2 fun hlt ↦
          .inl (by rw [show L = 0 by simp [L, hf1]]; exact hNeuL hf1 hlt)).2.symm
      · simp only [hf1, ↓reduceIte]; by_cases hf2 : sb = .mid ∧ b = T + 1
        · simp only [hf2, and_self, ↓reduceIte]; rw [← hLv hf1]
          exact ((harm_int hmid_LR hLr hrR).2 fun hlt ↦ .inr (hNeuR hf2 hlt)).1.symm
        · simp only [hf2, ↓reduceIte]
          have hL' : L = if sa' = .mid then a' - 1 else a' := by
            by_cases hs : sa' = .mid
            · have ha0 : 0 < a' := Nat.pos_of_ne_zero fun ha0 ↦ hf1 ⟨hs, ha0⟩; simp [L, hs, ha0]
            · simp [L, hs]
          have hR' : R = if sb = .mid then b else b - 1 := by
            by_cases hs : sb = .mid
            · have hbT : b < T + 1 := lt_of_le_of_ne hb fun hbT ↦ hf2 ⟨hs, hbT⟩; simp [R, hs, hbT]
            · simp [R, hs]
          have hh := (harm_int hmid_LR hLr hrR).1; rw [hLv hf1, hRv hf2] at hh; rw [← hL', ← hR']
          by_cases hLR' : L < R <;> simp only [hLR', ↓reduceIte]
          · exact hh.symm
          · have hrL : (r : ℕ) = L ∧ R = L := by omega
            simpa [hrL.1, hrL.2, linearInterp] using hh.symm
    have hf0 : IsEndpointFeasible ℓ u a' sa' b sb (interpSegmentTraj ℓ u a' sa' b sb) :=
      ⟨⟨hab', hb⟩, fun r h1 h2 ↦ heq r h1 h2 ▸ hsub r h1 h2, heq ⟨a', by omega⟩ le_rfl hab' ▸ hma,
        heq ⟨b - 1, by omega⟩ (by simp; omega) (by simp; omega) ▸ hmb⟩
    rw [interpSegmentCost, ite_eq_left_iff.mpr fun h ↦ absurd hf0 h, pobj_congr q sa' sb heq]
end Helpers

/-- Exact Bellman recursion for $f^1(a, s_a, b, s_b)$ (`eq:recursion2`, `main_arXiv.tex:700`). -/
theorem convexDPValueF1_eq_min_recursion {T : ℕ} {q : ℝ} (hq : 1 ≤ q) {ℓ u : Fin (T + 1) → ℝ}
    (hℓu : ∀ t, ℓ t ≤ u t) {a b : ℕ} (hab : a < b) (hb : b ≤ T + 1) (sa sb : BoundState) :
    convexDPValueF1 q ℓ u a sa b sb = min (interpSegmentCost q ℓ u a sa b sb)
      (⨅ (t : Fin (T + 1)) (_ : a ≤ (t : ℕ) ∧ if sb = .mid then (t : ℕ) < b else (t : ℕ) + 1 < b)
        (s : BoundState) (_ : s = .lb ∨ s = .ub),
        convexDPValueF1 q ℓ u a sa ((t : ℕ) + 1) s + interpSegmentCost q ℓ u (t : ℕ) s b sb) := by
  classical
  have hq0 : 0 ≤ q := (by linarith); have pnn := pobj_nn (T := T) hq0
  refine le_antisymm (le_min ?_ (le_iInf₂ fun t ht ↦ le_iInf₂ fun s hs ↦ ?_)) ?_
  · simp only [interpSegmentCost, convexDPValueF1, hab, hb, and_self, ↓reduceIte]
    split_ifs with hf <;> [exact iInf₂_le _ hf; exact le_top]
  · have htb : (t : ℕ) < b := by split_ifs at ht <;> omega
    rw [interpSegmentCost]; split_ifs with hf2
    · simp only [convexDPValueF1, hab, hb, show a < (t : ℕ) + 1 ∧ (t : ℕ) + 1 ≤ T + 1 by omega,
        and_self, ↓reduceIte]; rw [ENNReal.iInf_add]; refine le_iInf fun θ₁ ↦ ?_
      rw [ENNReal.iInf_add]; refine le_iInf fun hf1 ↦ ?_
      obtain ⟨hfg, hobjg⟩ := glue_ef ht.1 htb hb hs hf1 hf2
      rw [← ENNReal.ofReal_add (pnn _ _ _ _ _) (pnn _ _ _ _ _), ← hobjg]; exact iInf₂_le _ hfg
    · simp
  · by_cases hex : ∃ θ₀, IsEndpointFeasible ℓ u a sa b sb θ₀
    · obtain ⟨θ₀, hfeas₀⟩ := hex
      let isPin (t : Fin (T + 1)) : Prop :=
        ((t : ℕ) = a ∧ sa ≠ .mid) ∨ ((t : ℕ) = b - 1 ∧ sb ≠ .mid)
      let ℓ' := fun t ↦ if isPin t then θ₀ t else ℓ t
      let u' := fun t ↦ if isPin t then θ₀ t else u t
      have hℓ'u' : ∀ t, ℓ' t ≤ u' t := fun t ↦ by
        dsimp [ℓ', u']; split_ifs <;> [exact le_rfl; exact hℓu t]
      have hfeas_iff {θ : Fin (T + 1) → ℝ} :
          IsSubintervalFeasible ℓ' u' a b θ ↔ IsEndpointFeasible ℓ u a sa b sb θ := by
        refine ⟨fun h ↦ ⟨⟨hab, hb⟩, fun t hat htb ↦ ?_, ?_, ?_⟩, fun h t hat htb ↦ ?_⟩
        · have ht := h t hat htb; dsimp [ℓ', u'] at ht; split_ifs at ht
          · rw [le_antisymm ht.2 ht.1]; exact hfeas₀.2.1 t hat htb
          · exact ht
        · by_cases hsa : sa = .mid; · simp [hsa]
          · have hta := h ⟨a, by omega⟩ le_rfl hab
            simp only [ℓ', u', isPin, hsa, ne_eq, not_false_eq_true, and_true, true_or, ↓reduceIte]
              at hta; rw [le_antisymm hta.2 hta.1]; exact hfeas₀.2.2.1
        · by_cases hsb : sb = .mid; · simp [hsb]
          · have htb := h ⟨b - 1, by omega⟩ (by simp; omega) (by simp; omega)
            simp only [ℓ', u', isPin, hsb, ne_eq, not_false_eq_true, and_true, or_true, ↓reduceIte]
              at htb; rw [le_antisymm htb.2 htb.1]; exact hfeas₀.2.2.2
        · dsimp [ℓ', u']; split_ifs with hp
          · suffices θ t = θ₀ t by rw [this]; exact ⟨le_rfl, le_rfl⟩
            rcases hp with ⟨hta, hsa⟩ | ⟨htb', hsb⟩
            · rw [show t = ⟨a, by omega⟩ from Fin.ext hta]
              exact ((mbs_eq hsa).mp h.2.2.1).trans ((mbs_eq hsa).mp hfeas₀.2.2.1).symm
            · rw [show t = ⟨b - 1, by omega⟩ from Fin.ext htb']
              exact ((mbs_eq hsb).mp h.2.2.2).trans ((mbs_eq hsb).mp hfeas₀.2.2.2).symm
          · exact h.2.1 t hat htb
      let C : ℝ := (if sa ≠ .mid ∧ 0 < a then temporalPenalty q (θ₀ ⟨a, by omega⟩) else 0) +
        (if sb ≠ .mid ∧ b < T + 1 then temporalPenalty q (θ₀ ⟨b - 1, by omega⟩) else 0)
      have hobj_eq {θ : Fin (T + 1) → ℝ} (hθ : IsEndpointFeasible ℓ u a sa b sb θ) :
          subproblemObjF q a b θ = partialSubproblemObjF q a sa b sb θ + C := by
        simp only [subproblemObjF_eq_ite, partialSubproblemObjF, hab, hb, and_self, ↓reduceDIte, C]
        have ha_eq : sa ≠ .mid → θ ⟨a, by omega⟩ = θ₀ ⟨a, by omega⟩ := fun hsa ↦
          ((mbs_eq hsa).mp hθ.2.2.1).trans ((mbs_eq hsa).mp hfeas₀.2.2.1).symm
        have hb_eq : sb ≠ .mid → θ ⟨b - 1, by omega⟩ = θ₀ ⟨b - 1, by omega⟩ := fun hsb ↦
          ((mbs_eq hsb).mp hθ.2.2.2).trans ((mbs_eq hsb).mp hfeas₀.2.2.2).symm
        by_cases h1 : 0 < a <;> by_cases h2 : b < T + 1 <;> cases sa <;> cases sb <;>
          simp [h1, h2] at ha_eq hb_eq ⊢ <;> simp [ha_eq, hb_eq] <;> ring
      obtain ⟨θStar, hStar_sub, hStar_val, hStar_hm⟩ :=
        exists_subintervalOptimal_interpolation hq hℓ'u' hab hb
      have hfeas : IsEndpointFeasible ℓ u a sa b sb θStar := hfeas_iff.mp hStar_sub
      have hmin_lb : ENNReal.ofReal (partialSubproblemObjF q a sa b sb θStar) ≤
          convexDPValueF1 q ℓ u a sa b sb := by
        simp only [convexDPValueF1, hab, hb, and_self, ↓reduceIte]
        refine le_iInf₂ fun θ hθ ↦ ENNReal.ofReal_le_ofReal ?_
        have hle := subproblemValueF_le_obj hq0 hb (hfeas_iff.mpr hθ)
        rw [← hStar_val, hobj_eq hfeas, hobj_eq hθ] at hle; linarith
      refine le_trans ?_ hmin_lb
      have hharm {a' : ℕ} {sa' : BoundState} (ha' : (a' = a ∧ sa' = sa) ∨ (a ≤ a' ∧ sa' ≠ .mid))
          (hno : ∀ t : Fin (T + 1), (if sa' = .mid then a' ≤ (t : ℕ) else a' < (t : ℕ)) →
            (if sb = .mid then (t : ℕ) < b else (t : ℕ) + 1 < b) → θStar t ≠ ℓ t ∧ θStar t ≠ u t)
          (t : Fin (T + 1)) (ht1 : if sa' = .mid then a' ≤ (t : ℕ) else a' < (t : ℕ))
          (ht2 : if sb = .mid then (t : ℕ) < b else (t : ℕ) + 1 < b) :
          let y₁ := if h1 : a' < (t : ℕ) then θStar ⟨(t : ℕ) - 1, by omega⟩ else 0
          let y₂ := if h2 : (t : ℕ) + 1 < b then θStar ⟨(t : ℕ) + 1, by omega⟩ else 0
          (0 < (t : ℕ) ∧ (t : ℕ) < T → θStar t = (y₁ + y₂) / 2) ∧
          ((t : ℕ) = 0 ∧ (t : ℕ) < T → θStar t = y₂) ∧
          (0 < (t : ℕ) ∧ (t : ℕ) = T → θStar t = y₁) := by
        intro y₁ y₂
        have hat : a ≤ (t : ℕ) := by
          rcases ha' with ⟨rfl, rfl⟩ | ⟨h, _⟩ <;> split_ifs at ht1 <;> omega
        have htb : (t : ℕ) < b := by split_ifs at ht2 <;> omega
        have hnp : ¬isPin t := by
          rintro (⟨hta, hsa⟩ | ⟨htb', hsb⟩)
          · rcases ha' with ⟨rfl, rfl⟩ | ⟨_, hs'⟩ <;>
              [simp only [hsa, ↓reduceIte] at ht1; simp only [hs', ↓reduceIte] at ht1] <;> omega
          · simp only [hsb, ↓reduceIte] at ht2; omega
        have hne' : θStar t ≠ ℓ' t ∧ θStar t ≠ u' t := by simpa [ℓ', u', hnp] using hno t ht1 ht2
        have hya : a' < (t : ℕ) ↔ a < (t : ℕ) := by
          rcases ha' with ⟨rfl, rfl⟩ | ⟨h, hs'⟩; · rfl
          simp only [hs', ↓reduceIte] at ht1; exact iff_of_true ht1 (by omega)
        by_cases hlt_a : a < (t : ℕ)
        · have hy1 : y₁ = θStar ⟨(t : ℕ) - 1, by omega⟩ := by simp [y₁, hya.mpr hlt_a]
          by_cases hlt_b : (t : ℕ) + 1 < b
          · have hc := (hStar_hm.1 t hlt_a hlt_b hb).resolve_right (not_or.mpr hne')
            have hy2 : y₂ = θStar ⟨(t : ℕ) + 1, by omega⟩ := by simp [y₂, hlt_b]
            rw [hy1, hy2]; exact ⟨fun _ ↦ hc, fun ⟨h0, _⟩ ↦ by omega, fun ⟨_, hT⟩ ↦ by omega⟩
          · have htb_fin : t = ⟨b - 1, by omega⟩ := Fin.ext (by simp; omega)
            have hb2 : (⟨b - 2, by omega⟩ : Fin (T + 1)) = ⟨(t : ℕ) - 1, by omega⟩ :=
              Fin.ext (by simp [htb_fin]; omega)
            have hc := (hStar_hm.2.1 (by omega) hb).2.resolve_right (htb_fin ▸ not_or.mpr hne')
            simp only [← htb_fin, hb2] at hc; have hy2 : y₂ = 0 := by simp [y₂, hlt_b]
            rw [hy1, hy2]; split_ifs at hc with hbt
            · exact ⟨fun _ ↦ by linarith, fun ⟨h0, _⟩ ↦ by omega, fun ⟨_, hT⟩ ↦ by omega⟩
            · exact ⟨fun ⟨_, hT⟩ ↦ by omega, fun ⟨h0, _⟩ ↦ by omega, fun _ ↦ hc⟩
        · have hta_fin : t = ⟨a, by omega⟩ := Fin.ext (by simp; omega)
          have hy1 : y₁ = 0 := by simp [y₁, show ¬a' < (t : ℕ) by rw [hya]; exact hlt_a]
          by_cases hlt_b : (t : ℕ) + 1 < b
          · have ha1 : (⟨a + 1, by omega⟩ : Fin (T + 1)) = ⟨(t : ℕ) + 1, by omega⟩ :=
              Fin.ext (by simp [hta_fin])
            have hc := (hStar_hm.2.1 (by omega) hb).1.resolve_right (hta_fin ▸ not_or.mpr hne')
            simp only [← hta_fin, ha1] at hc
            have hy2 : y₂ = θStar ⟨(t : ℕ) + 1, by omega⟩ := by simp [y₂, hlt_b]
            rw [hy1, hy2]; split_ifs at hc with ha0
            · exact ⟨fun _ ↦ by linarith, fun ⟨h0, _⟩ ↦ by omega, fun ⟨_, hT⟩ ↦ by omega⟩
            · exact ⟨fun ⟨h0, _⟩ ↦ by omega, fun _ ↦ hc, fun ⟨_, hT⟩ ↦ by omega⟩
          · have hy2 : y₂ = 0 := by simp [y₂, hlt_b]
            rw [hy1, hy2]; refine ⟨fun ⟨h0, hT⟩ ↦ ?_, fun ⟨h0, hT⟩ ↦ ?_, fun ⟨h0, hT⟩ ↦ ?_⟩ <;>
              have hc := (hStar_hm.2.2 (by omega) hb (by omega)).resolve_right
                (hta_fin ▸ not_or.mpr hne') <;> rw [← hta_fin] at hc <;> linarith
      let B := Finset.univ.filter fun t : Fin (T + 1) ↦
        (if sa = .mid then a ≤ (t : ℕ) else a < (t : ℕ)) ∧
          (if sb = .mid then (t : ℕ) < b else (t : ℕ) + 1 < b) ∧ (θStar t = ℓ t ∨ θStar t = u t)
      by_cases hB : B.Nonempty
      · let tMax := B.max' hB
        obtain ⟨hsa_t, hsb_t, hbd_t⟩ := (Finset.mem_filter.mp (Finset.max'_mem B hB)).2
        have hat : a ≤ (tMax : ℕ) := (by split_ifs at hsa_t <;> omega)
        have htb : (tMax : ℕ) < b := (by split_ifs at hsb_t <;> omega)
        let s : BoundState := if θStar tMax = ℓ tMax then .lb else .ub
        have hs : s = .lb ∨ s = .ub := by dsimp [s]; split_ifs <;> [exact .inl rfl; exact .inr rfl]
        have hsne : s ≠ .mid := by dsimp [s]; split_ifs <;> decide
        have hms : MatchesBoundState ℓ u tMax s (θStar tMax) := by
          dsimp [s]; split_ifs with h <;> [exact h; exact hbd_t.resolve_left h]
        have hf1 : IsEndpointFeasible ℓ u a sa ((tMax : ℕ) + 1) s θStar :=
          ⟨⟨by omega, by omega⟩, fun r h1 h2 ↦ hfeas.2.1 r h1 (by omega), hfeas.2.2.1, by
            simpa [show (⟨(tMax : ℕ) + 1 - 1, by omega⟩ : Fin (T + 1)) = tMax from
              Fin.ext (by simp)] using hms⟩
        have hf2 : IsEndpointFeasible ℓ u (tMax : ℕ) s b sb θStar :=
          ⟨⟨htb, hb⟩, fun r h1 h2 ↦ hfeas.2.1 r (hat.trans h1) h2, hms, hfeas.2.2.2⟩
        have hv1 : convexDPValueF1 q ℓ u a sa ((tMax : ℕ) + 1) s ≤
            ENNReal.ofReal (partialSubproblemObjF q a sa ((tMax : ℕ) + 1) s θStar) := by
          simp only [convexDPValueF1, show a < (tMax : ℕ) + 1 ∧ (tMax : ℕ) + 1 ≤ T + 1 by omega,
            and_self, ↓reduceIte]; exact iInf₂_le θStar hf1
        have hno2 : ∀ t : Fin (T + 1), (if s = .mid then (tMax : ℕ) ≤ (t : ℕ) else
            (tMax : ℕ) < (t : ℕ)) → (if sb = .mid then (t : ℕ) < b else (t : ℕ) + 1 < b) →
            θStar t ≠ ℓ t ∧ θStar t ≠ u t := fun t ht1 ht2 ↦ by
          simp only [hsne, ↓reduceIte] at ht1
          have hsa' : if sa = .mid then a ≤ (t : ℕ) else a < (t : ℕ) := by split_ifs <;> omega
          exact not_or.mp fun hbd ↦ absurd (Fin.le_def.mp (Finset.le_max' B t
            (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hsa', ht2, hbd⟩))) (by omega)
        have hv2 := tail_seg_le hq0 hf2 (hharm (.inr ⟨hat, hsne⟩) hno2)
        have hgl := (glue_ef (q := q) hat htb hb hs hf1 hf2).2; simp only [ite_self] at hgl
        refine min_le_of_right_le (iInf₂_le_of_le tMax ⟨hat, hsb_t⟩
          (iInf₂_le_of_le s hs ((add_le_add hv1 hv2).trans_eq ?_)))
        rw [← ENNReal.ofReal_add (pnn _ _ _ _ _) (pnn _ _ _ _ _), ← hgl]
      · refine min_le_of_left_le (tail_seg_le hq0 hfeas (hharm (.inl ⟨rfl, rfl⟩) fun t ht1 ht2 ↦
          not_or.mp fun hbd ↦ hB ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht1, ht2, hbd⟩⟩))
    · simp only [convexDPValueF1, hab, hb, and_self, ↓reduceIte]
      rw [iInf_eq_top.mpr fun θ ↦ iInf_eq_top.mpr fun h ↦ (hex ⟨θ, h⟩).elim]; exact le_top

end Papers.arxiv_2307_13750
end
public section
namespace Papers.arxiv_2307_13750

private lemma foldr_min_pair {α β : Type*} (g : α → ENNReal × β) (init : ENNReal × β) :
    ∀ l : List α, let res := l.foldr (fun x acc ↦ if (g x).1 < acc.1 then g x else acc) init
      res.1 = (⨅ x ∈ l, (g x).1) ⊓ init.1 ∧ (res = init ∨ ∃ x ∈ l, res = g x)
  | [] => by simp
  | a :: l => by
    obtain ⟨h1, h2⟩ := foldr_min_pair g init l; simp only [List.foldr_cons]
    have hi : (⨅ x ∈ a :: l, (g x).1) = (g a).1 ⊓ ⨅ x ∈ l, (g x).1 := le_antisymm
      (le_inf (iInf₂_le a List.mem_cons_self)
        (le_iInf₂ fun x hx ↦ iInf₂_le x (List.mem_cons_of_mem a hx)))
      (le_iInf₂ fun x hx ↦ by rcases List.mem_cons.mp hx with rfl | h <;>
        [exact inf_le_left; exact inf_le_of_right_le (iInf₂_le x h)])
    rw [hi, inf_assoc, ← h1]; split_ifs with h <;>
      [exact ⟨(min_eq_left h.le).symm, .inr ⟨a, List.mem_cons_self, rfl⟩⟩;
       exact ⟨(min_eq_right (not_lt.mp h)).symm,
         h2.imp id fun ⟨x, hx, he⟩ ↦ ⟨x, List.mem_cons_of_mem a hx, he⟩⟩]

private def dpCands (T a b : ℕ) (sb : BoundState) : List (Fin (T + 1) × BoundState) :=
  ((List.finRange (T + 1)).filter fun t : Fin (T + 1) ↦
    decide (a ≤ (t : ℕ) ∧ if sb = .mid then (t : ℕ) < b else (t : ℕ) + 1 < b)).flatMap
    fun t ↦ [(t, .lb), (t, .ub)]

private noncomputable def dpRec (T : ℕ) (f0 : ℕ → BoundState → ℕ → BoundState →
    ENNReal × (Fin (T + 1) → ℝ)) :
    ℕ → ℕ → BoundState → ℕ → BoundState → ENNReal × (Fin (T + 1) → ℝ)
  | 0, _, _, _, _ => (⊤, 0)
  | n + 1, a, sa, b, sb =>
    if a < b ∧ b ≤ T + 1 ∧ 2 * (b - a) + (if sb = .mid then 1 else 0) = n + 1 then
      let prev := dpRec T f0 n
      let g (ts : Fin (T + 1) × BoundState) : ENNReal × (Fin (T + 1) → ℝ) :=
        let p1 := prev a sa ((ts.1 : ℕ) + 1) ts.2; let p2 := f0 (ts.1 : ℕ) ts.2 b sb
        (p1.1 + p2.1, fun r : Fin (T + 1) ↦ if (r : ℕ) ≤ (ts.1 : ℕ) then p1.2 r else p2.2 r)
      (dpCands T a b sb).foldr (fun ts acc ↦ if (g ts).1 < acc.1 then g ts else acc) (f0 a sa b sb)
    else dpRec T f0 n a sa b sb

/-- Bottom-up $\mathcal{O}(T^3)$ DP solver for $q \ge 1$ (`eq:recursion2`). -/
noncomputable def computeConvexSubproblemTable (T : ℕ) (q : ℝ) (ℓ u : Fin (T + 1) → ℝ)
    (a b : ℕ) : ℝ × (Fin (T + 1) → ℝ) :=
  if a < b ∧ b ≤ T + 1 then
    let f0 (a' : ℕ) (sa' : BoundState) (b' : ℕ) (sb' : BoundState) :=
      (interpSegmentCost q ℓ u a' sa' b' sb', interpSegmentTraj ℓ u a' sa' b' sb')
    let res := dpRec T f0 (2 * (T + 1) + 1) a .mid b .mid; (res.1.toReal, res.2)
  else (0, 0)

/-- Total inner-loop operations of `computeConvexSubproblemTable` across $0 \le a < b \le T + 1$. -/
def convexSubproblemOps (T : ℕ) : ℕ :=
  ∑ d : Fin (T + 1), 9 * (T + 1 - (d : ℕ)) * (((d : ℕ) + 1) + 2 * ((d : ℕ) + 1))

/-- `computeConvexSubproblemTable` returns an optimal trajectory and value for $q \ge 1$. -/
theorem computeConvexSubproblemTable_optimal {T : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {ℓ u : Fin (T + 1) → ℝ} (hℓu : ∀ t, ℓ t ≤ u t) {a b : ℕ} (hab : a < b) (hb : b ≤ T + 1) :
    let res := computeConvexSubproblemTable T q ℓ u a b
    IsSubintervalFeasible ℓ u a b res.2 ∧ subproblemObjF q a b res.2 = res.1 ∧
      res.1 = subproblemValueF q ℓ u a b := by
  classical
  have hq0 : 0 ≤ q := (by linarith); have pnn := pobj_nn (T := T) hq0
  let f0 (a' : ℕ) (sa' : BoundState) (b' : ℕ) (sb' : BoundState) :=
    (interpSegmentCost q ℓ u a' sa' b' sb', interpSegmentTraj ℓ u a' sa' b' sb')
  have hf0 {a' b' : ℕ} {sa' sb' : BoundState} (hlt : (f0 a' sa' b' sb').1 < ⊤) :
      IsEndpointFeasible ℓ u a' sa' b' sb' (f0 a' sa' b' sb').2 ∧
        ENNReal.ofReal (partialSubproblemObjF q a' sa' b' sb' (f0 a' sa' b' sb').2) =
          (f0 a' sa' b' sb').1 := by
    dsimp [f0, interpSegmentCost] at hlt ⊢
    split_ifs at hlt ⊢ with h <;> [exact ⟨h, rfl⟩; exact (lt_irrefl _ hlt).elim]
  have hdp : ∀ (N a' : ℕ) (sa' : BoundState) (b' : ℕ) (sb' : BoundState), a' < b' → b' ≤ T + 1 →
      2 * (b' - a') + (if sb' = .mid then 1 else 0) ≤ N →
      let p := dpRec T f0 N a' sa' b' sb'
      p.1 = convexDPValueF1 q ℓ u a' sa' b' sb' ∧ (p.1 < ⊤ →
        IsEndpointFeasible ℓ u a' sa' b' sb' p.2 ∧
          ENNReal.ofReal (partialSubproblemObjF q a' sa' b' sb' p.2) = p.1) := by
    intro N; induction N with
    | zero => intro a' sa' b' sb' hab' _ hrk; omega
    | succ n ih =>
      intro a' sa' b' sb' hab' hb' hrk; dsimp only; rw [dpRec]
      by_cases heq : 2 * (b' - a') + (if sb' = .mid then 1 else 0) = n + 1
      · simp only [hab', hb', heq, and_self, ↓reduceIte]
        have hcands (ts : Fin (T + 1) × BoundState) : ts ∈ dpCands T a' b' sb' ↔
            (a' ≤ (ts.1 : ℕ) ∧ if sb' = .mid then (ts.1 : ℕ) < b' else (ts.1 : ℕ) + 1 < b') ∧
              (ts.2 = .lb ∨ ts.2 = .ub) := by
          rcases ts with ⟨t, s⟩; cases s <;> simp [dpCands]
        have hrec {t : Fin (T + 1)} {s : BoundState}
            (ht : a' ≤ (t : ℕ) ∧ (if sb' = .mid then (t : ℕ) < b' else (t : ℕ) + 1 < b'))
            (hs : s = .lb ∨ s = .ub) := ih a' sa' ((t : ℕ) + 1) s (by omega)
          (by split_ifs at ht <;> omega) (by
            have hsne : s ≠ .mid := (by rcases hs with rfl | rfl <;> decide)
            simp [hsne]; split_ifs at ht heq <;> omega)
        obtain ⟨hmin, hch⟩ := foldr_min_pair (fun ts : Fin (T + 1) × BoundState ↦
          let p1 := dpRec T f0 n a' sa' ((ts.1 : ℕ) + 1) ts.2; let p2 := f0 (ts.1 : ℕ) ts.2 b' sb'
          (p1.1 + p2.1, fun r : Fin (T + 1) ↦ if (r : ℕ) ≤ (ts.1 : ℕ) then p1.2 r else p2.2 r))
          (f0 a' sa' b' sb') (dpCands T a' b' sb')
        refine ⟨by
          rw [hmin, inf_comm, convexDPValueF1_eq_min_recursion hq hℓu hab' hb' sa' sb']; congr 1
          refine le_antisymm (le_iInf₂ fun t ht ↦ le_iInf₂ fun s hs ↦
            (iInf₂_le (t, s) ((hcands _).mpr ⟨ht, hs⟩)).trans_eq
              (by dsimp [f0]; rw [(hrec ht hs).1])) (le_iInf₂ fun ts hts ↦ ?_)
          obtain ⟨ht, hs⟩ := (hcands ts).mp hts; dsimp [f0]; rw [(hrec ht hs).1]
          exact iInf₂_le_of_le ts.1 ht (iInf₂_le ts.2 hs), fun hlt ↦ ?_⟩
        rcases hch with hinit | ⟨ts, hts, hgt⟩
        · rw [hinit] at hlt ⊢; exact hf0 hlt
        · obtain ⟨ht, hs⟩ := (hcands ts).mp hts; rw [hgt] at hlt ⊢
          obtain ⟨hlt1, hlt2⟩ := ENNReal.add_lt_top.mp hlt
          obtain ⟨hf1, ho1⟩ := (hrec ht hs).2 hlt1; obtain ⟨hf2, ho2⟩ := hf0 hlt2
          obtain ⟨hfg, hog⟩ := glue_ef (q := q) ht.1 (by split_ifs at ht <;> omega) hb' hs hf1 hf2
          exact ⟨hfg, by dsimp; rw [hog, ENNReal.ofReal_add (pnn _ _ _ _ _) (pnn _ _ _ _ _),
            ho1, ho2]⟩
      · simp only [heq, and_false, ↓reduceIte]; exact ih a' sa' b' sb' hab' hb' (by omega)
  obtain ⟨hv, htr⟩ := hdp (2 * (T + 1) + 1) a .mid b .mid hab hb (by simp; omega)
  rw [convexDPValueF1_mid_mid_eq hq0 hℓu hab hb] at hv
  obtain ⟨hfeas, hobj⟩ := htr (hv ▸ ENNReal.ofReal_lt_top)
  rw [hv, partialSubproblemObjF_mid_mid] at hobj
  have hfn : 0 ≤ subproblemValueF q ℓ u a b :=
    le_subproblemValueF_of_forall hℓu hb fun _ _ ↦ subproblemObjF_nonneg_local hq0 a b _
  have hobj_eq := (ENNReal.ofReal_eq_ofReal_iff (subproblemObjF_nonneg_local hq0 a b _) hfn).mp hobj
  have hres : computeConvexSubproblemTable T q ℓ u a b =
      ((dpRec T f0 (2 * (T + 1) + 1) a .mid b .mid).1.toReal,
        (dpRec T f0 (2 * (T + 1) + 1) a .mid b .mid).2) := by
    simp only [computeConvexSubproblemTable, hab, hb, and_self, ↓reduceIte]; rfl
  dsimp only; rw [hres]; dsimp only
  rw [hv, ENNReal.toReal_ofReal hfn]; exact ⟨hfeas.2.1, hobj_eq, rfl⟩

/-- `computeConvexSubproblemTable` performs at most $27 (T + 1)^3$ inner-loop operations. -/
theorem convexSubproblemOps_le (T : ℕ) : convexSubproblemOps T ≤ 27 * (T + 1) ^ 3 :=
  (Finset.sum_le_sum (g := fun _ : Fin (T + 1) ↦ 27 * (T + 1) ^ 2) fun d _ ↦
    (Nat.mul_le_mul (Nat.mul_le_mul_left 9 (Nat.sub_le _ _))
      (Nat.add_le_add (Nat.succ_le_of_lt d.isLt)
        (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt d.isLt)))).trans_eq (by ring)).trans_eq <| by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

end Papers.arxiv_2307_13750
end
