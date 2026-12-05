module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "XOR Lemmas for
   Communication via Marginal Information", arXiv:2312.03076v2, https://arxiv.org/abs/2312.03076v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03076.Defs
public import Papers.arxiv_2312_03076.DivConcentrateDefs
import Papers.arxiv_2312_03076.Consequences
import Papers.arxiv_2312_03076.ConsequencesKL
import Papers.arxiv_2312_03076.DivConcentrate
import Papers.arxiv_2312_03076.ProtocolMarginal
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Frontiers, Chain Recursion, and Divergence Tail Bound (`external-info.tex`)

Helper definitions and lemmas for Section 7.3 (`external-info.tex:1-270`) of Iyer and Rao,
*XOR Lemmas for Communication via Marginal Information* (arXiv:2312.03076):

* `extScanGt`, `extFrontA`, `extFrontB`, `extFront`: Alice's, Bob's, and combined Step-3
  divergence-threshold frontiers (`external-info.tex:9-20, 111-115`), with `IsFrontier` and
  `32 * β` / `64 * β` divergence increment bounds.
* `extChainPt`, `extChainLen`: the unique deterministic frontier chain `1 = ℓ_0 < ... < ℓ_s = C`
  traversed on `(x, y, m)`, with step-count bound `s ≤ d_C(x, y, m) / (20 * β) + 1`.
* `step3ChainRec`, `step3_chain_bounds`: exact finite Markov-chain upper and lower bounds on the
  probability of reaching `C` within `T` rejection-sampling trials.
* `q_divCost_gt_le`: stopping-time + Hoeffding–Azuma + Markov tail bound on
  `q({ d_C(x, y, m) > 2 * M_eff * 2^(10 * t) } ∩ S)` (`external-info.tex:191-224`).
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section SimExternalDefs

variable {X Y : Type*}

/-! ### Generic threshold scan and `IsFrontier` properties -/

/-- Scan `cur, cur + 1, ..., cur + fuel - 1` and return the smallest `j` with `thr < f j`, or `C`
if none satisfies `thr < f j`. -/
@[expose] noncomputable def extScanGt (C : ℕ) (f : ℕ → ℝ) (thr : ℝ) : ℕ → ℕ → ℕ
  | 0, _ => C
  | fuel + 1, cur => @ite _ (thr < f cur) (Classical.propDecidable _) (cur)
    (extScanGt C f thr fuel (cur + 1))

theorem extScanGt_bounds {C : ℕ} (f : ℕ → ℝ) (thr : ℝ) :
    ∀ (fuel cur : ℕ), cur + fuel = C →
      cur ≤ extScanGt C f thr fuel cur ∧ extScanGt C f thr fuel cur ≤ C := by
  classical
  intro fuel; induction fuel with
  | zero => intro cur h; dsimp [extScanGt]; omega
  | succ fuel ih =>
    intro cur h; dsimp [extScanGt]
    split_ifs
    · omega
    · have := ih (cur + 1) (by omega); omega

theorem extScanGt_le_of_lt {C : ℕ} (f : ℕ → ℝ) (thr : ℝ) :
    ∀ (fuel cur : ℕ), cur + fuel = C →
      ∀ j, cur ≤ j → j < extScanGt C f thr fuel cur → f j ≤ thr := by
  classical
  intro fuel; induction fuel with
  | zero =>
    intro cur h j hj1 hj2; dsimp [extScanGt] at hj2; omega
  | succ fuel ih =>
    intro cur h j hj1 hj2; dsimp [extScanGt] at hj2
    split_ifs at hj2 with hgt
    · omega
    · by_cases hjc : j = cur
      · subst hjc; exact not_lt.mp hgt
      · exact ih (cur + 1) (by omega) j (by omega) hj2

theorem extScanGt_gt_of_lt_C {C : ℕ} (f : ℕ → ℝ) (thr : ℝ) :
    ∀ (fuel cur : ℕ), cur + fuel = C →
      extScanGt C f thr fuel cur < C → thr < f (extScanGt C f thr fuel cur) := by
  classical
  intro fuel; induction fuel with
  | zero => intro cur _ hlt; dsimp [extScanGt] at hlt; omega
  | succ fuel ih =>
    intro cur h hlt; dsimp [extScanGt] at hlt ⊢
    split_ifs at hlt ⊢ with hgt
    · exact hgt
    · exact ih (cur + 1) (by omega) hlt

theorem extScanGt_eq_of_agree {C : ℕ} {f₁ f₂ : ℕ → ℝ} {thr : ℝ} :
    ∀ (fuel cur : ℕ), cur + fuel = C →
      (∀ j, cur ≤ j → j ≤ min (extScanGt C f₁ thr fuel cur) (extScanGt C f₂ thr fuel cur) →
        f₁ j = f₂ j) →
      extScanGt C f₁ thr fuel cur = extScanGt C f₂ thr fuel cur := by
  classical
  intro fuel; induction fuel with
  | zero => intro _ _ _; rfl
  | succ fuel ih =>
    intro cur h hagree
    have hb1 := (extScanGt_bounds f₁ thr (fuel + 1) cur h).1
    have hb2 := (extScanGt_bounds f₂ thr (fuel + 1) cur h).1
    have hcur_eq : f₁ cur = f₂ cur := hagree cur le_rfl (le_min hb1 hb2)
    dsimp [extScanGt]
    by_cases hgt : thr < f₁ cur
    · have hgt2 : thr < f₂ cur := hcur_eq ▸ hgt
      simp [hgt, hgt2]
    · have hgt2 : ¬(thr < f₂ cur) := hcur_eq ▸ hgt
      simp only [hgt, hgt2, ↓reduceIte]
      refine ih (cur + 1) (by omega) fun j hj1 hj2 => hagree j (by omega) ?_
      dsimp [extScanGt]
      simp only [hgt, hgt2, ↓reduceIte]; exact hj2

/-! ### Alice's, Bob's, and Combined Step-3 Frontiers (`external-info.tex:9-20, 111-115`) -/

/-- Alice's Step-3 threshold index `r^A_{ℓ+1}(x, m)` (`external-info.tex:10-13`). -/
@[expose] noncomputable def extFrontA {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (β : ℝ) (ℓ : Fin (C + 1)) (x : X) (m : Transcript M) : ℕ :=
  extScanGt C (divCostA p x m) (divCostA p x m ℓ.val + 20 * β) (C - (ℓ.val + 1)) (ℓ.val + 1)

/-- Bob's Step-3 threshold index `r^B_{ℓ+1}(y, m)` (`external-info.tex:15-18`). -/
@[expose] noncomputable def extFrontB {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (β : ℝ) (ℓ : Fin (C + 1)) (y : Y) (m : Transcript M) : ℕ :=
  extScanGt C (divCostB p y m) (divCostB p y m ℓ.val + 20 * β) (C - (ℓ.val + 1)) (ℓ.val + 1)

/-- Combined Step-3 frontier `r(x, y, m) = min(r^A_{ℓ+1}(x, m), r^B_{ℓ+1}(y, m))`
(`external-info.tex:112`). -/
@[expose] noncomputable def extFront {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (β : ℝ) (ℓ : Fin (C + 1))
    (x : X) (y : Y) (m : Transcript M) : ℕ :=
  min (extFrontA p β ℓ x m) (extFrontB p β ℓ y m)

theorem divCostA_congr_prefix {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (x : X) {m₁ m₂ : Transcript M} {k : ℕ}
    (hagree : ∀ i : Fin (C + 1), i.val < k → m₁ i = m₂ i) {j : ℕ} (hj : j ≤ k) :
    divCostA p x m₁ j = divCostA p x m₂ j := by
  simp_rw [divCostA_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : 2 ≤ i.val ∧ i.val ≤ j ∧ i.val % 2 = 1
  · simp only [hi, and_self, ↓reduceIte]
    simp_rw [divStepA_eq]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hle_eq : prefixLE (Function.update m₁ i v) i = prefixLE (Function.update m₂ i v) i := by
      funext ⟨u, hu⟩; dsimp only [prefixLE_apply]
      by_cases hui : u = i
      · subst hui; simp
      · have hlt : u.val < i.val := by
          have : u.val ≠ i.val := fun h => hui (Fin.ext h); omega
        simp [Function.update_of_ne hui, hagree u (lt_of_lt_of_le hlt (le_trans hi.2.1 hj))]
    have hlt_eq : prefixLT (Function.update m₁ i v) i = prefixLT (Function.update m₂ i v) i :=
      funext fun u => congrFun hle_eq ⟨u.1, le_of_lt u.2⟩
    have hc1 : condMsgGivenX p i x (Function.update m₁ i v) =
        condMsgGivenX p i x (Function.update m₂ i v) := by
      simp_rw [condMsgGivenX_eq_div]; rw [hle_eq, hlt_eq]
    have hc2 : condMsgGivenPrefix p i (Function.update m₁ i v) =
        condMsgGivenPrefix p i (Function.update m₂ i v) := by
      simp_rw [condMsgGivenPrefix_eq_div]; rw [hle_eq, hlt_eq]
    rw [hc1, hc2]
  · simp [hi]

theorem divCostB_congr_prefix {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (y : Y) {m₁ m₂ : Transcript M} {k : ℕ}
    (hagree : ∀ i : Fin (C + 1), i.val < k → m₁ i = m₂ i) {j : ℕ} (hj : j ≤ k) :
    divCostB p y m₁ j = divCostB p y m₂ j := by
  simp_rw [divCostB_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : 2 ≤ i.val ∧ i.val ≤ j ∧ i.val % 2 = 0
  · simp only [hi, and_self, ↓reduceIte]
    simp_rw [divStepB_eq]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hle_eq : prefixLE (Function.update m₁ i v) i = prefixLE (Function.update m₂ i v) i := by
      funext ⟨u, hu⟩; dsimp only [prefixLE_apply]
      by_cases hui : u = i
      · subst hui; simp
      · have hlt : u.val < i.val := by
          have : u.val ≠ i.val := fun h => hui (Fin.ext h); omega
        simp [Function.update_of_ne hui, hagree u (lt_of_lt_of_le hlt (le_trans hi.2.1 hj))]
    have hlt_eq : prefixLT (Function.update m₁ i v) i = prefixLT (Function.update m₂ i v) i :=
      funext fun u => congrFun hle_eq ⟨u.1, le_of_lt u.2⟩
    have hc1 : condMsgGivenY p i y (Function.update m₁ i v) =
        condMsgGivenY p i y (Function.update m₂ i v) := by
      simp_rw [condMsgGivenY_eq_div]; rw [hle_eq, hlt_eq]
    have hc2 : condMsgGivenPrefix p i (Function.update m₁ i v) =
        condMsgGivenPrefix p i (Function.update m₂ i v) := by
      simp_rw [condMsgGivenPrefix_eq_div]; rw [hle_eq, hlt_eq]
    rw [hc1, hc2]
  · simp [hi]

theorem extFront_bounds {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (β : ℝ) {ℓ : Fin (C + 1)} (hℓ : ℓ.val < C)
    (x : X) (y : Y) (m : Transcript M) :
    ℓ.val < extFront p β ℓ x y m ∧ extFront p β ℓ x y m ≤ C := by
  have hbA := extScanGt_bounds (C := C) (divCostA p x m) (divCostA p x m ℓ.val + 20 * β)
    (C - (ℓ.val + 1)) (ℓ.val + 1) (by omega)
  have hbB := extScanGt_bounds (C := C) (divCostB p y m) (divCostB p y m ℓ.val + 20 * β)
    (C - (ℓ.val + 1)) (ℓ.val + 1) (by omega)
  dsimp [extFront, extFrontA, extFrontB]
  exact ⟨lt_min (by omega) (by omega), le_trans (min_le_left _ _) hbA.2⟩

theorem isFrontier_extFront {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (β : ℝ) {ℓ : Fin (C + 1)} (hℓ_ge : 1 ≤ ℓ.val)
    (hℓ_lt : ℓ.val < C) :
    IsFrontier (extFront p β ℓ) := by
  refine ⟨fun x y m => ?_, fun x y m₁ m₂ hagree => ?_⟩
  · have hb := extFront_bounds p β hℓ_lt x y m
    exact ⟨by omega, hb.2⟩
  · set a₁ := extFrontA p β ℓ x m₁
    set b₁ := extFrontB p β ℓ y m₁
    set a₂ := extFrontA p β ℓ x m₂
    set b₂ := extFrontB p β ℓ y m₂
    set k := min (min a₁ b₁) (min a₂ b₂)
    have hbA₁ := extScanGt_bounds (C := C) (divCostA p x m₁) (divCostA p x m₁ ℓ.val + 20 * β)
      (C - (ℓ.val + 1)) (ℓ.val + 1) (by omega)
    have hbB₁ := extScanGt_bounds (C := C) (divCostB p y m₁) (divCostB p y m₁ ℓ.val + 20 * β)
      (C - (ℓ.val + 1)) (ℓ.val + 1) (by omega)
    have hbA₂ := extScanGt_bounds (C := C) (divCostA p x m₂) (divCostA p x m₂ ℓ.val + 20 * β)
      (C - (ℓ.val + 1)) (ℓ.val + 1) (by omega)
    have hbB₂ := extScanGt_bounds (C := C) (divCostB p y m₂) (divCostB p y m₂ ℓ.val + 20 * β)
      (C - (ℓ.val + 1)) (ℓ.val + 1) (by omega)
    have hk_ge : ℓ.val + 1 ≤ k := le_min (le_min hbA₁.1 hbB₁.1) (le_min hbA₂.1 hbB₂.1)
    have hk_le : k ≤ C := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) hbA₁.2)
    have hlt_k : ∀ i : Fin (C + 1), i.val < k → m₁ i = m₂ i :=
      fun i hi => hagree i (le_of_lt hi)
    have hdA : ∀ j ≤ k, divCostA p x m₁ j = divCostA p x m₂ j :=
      fun j hj => divCostA_congr_prefix p x hlt_k hj
    have hdB : ∀ j ≤ k, divCostB p y m₁ j = divCostB p y m₂ j :=
      fun j hj => divCostB_congr_prefix p y hlt_k hj
    have hthrA : divCostA p x m₁ ℓ.val + 20 * β = divCostA p x m₂ ℓ.val + 20 * β := by
      rw [hdA ℓ.val (by omega)]
    have hthrB : divCostB p y m₁ ℓ.val + 20 * β = divCostB p y m₂ ℓ.val + 20 * β := by
      rw [hdB ℓ.val (by omega)]
    change min a₁ b₁ = min a₂ b₂
    by_cases hkC : k = C
    · have h1 : min a₁ b₁ ≤ C := le_trans (min_le_left _ _) hbA₁.2
      have h2 : min a₂ b₂ ≤ C := le_trans (min_le_left _ _) hbA₂.2
      have h3 : k ≤ min a₁ b₁ := min_le_left _ _
      have h4 : k ≤ min a₂ b₂ := min_le_right _ _
      omega
    · have hk_lt_C : k < C := lt_of_le_of_ne hk_le hkC
      -- At least one of `a₁, b₁, a₂, b₂` equals `k < C`; if `a₁ = k` then `a₂ ≤ k` (and symm).
      have ha1_imp : a₁ = k → min a₂ b₂ ≤ k := fun ha1 => by
        have hgt1 : divCostA p x m₁ ℓ.val + 20 * β < divCostA p x m₁ a₁ :=
          extScanGt_gt_of_lt_C (C := C) (divCostA p x m₁) (divCostA p x m₁ ℓ.val + 20 * β)
            (C - (ℓ.val + 1)) (ℓ.val + 1) (by omega) (show a₁ < C by omega)
        rw [ha1, hthrA, hdA k le_rfl] at hgt1
        by_contra hgt_k; push Not at hgt_k
        have ha2_gt : k < a₂ := lt_of_lt_of_le hgt_k (min_le_left _ _)
        have hle := extScanGt_le_of_lt (C := C) (divCostA p x m₂) (divCostA p x m₂ ℓ.val + 20 * β)
          (C - (ℓ.val + 1)) (ℓ.val + 1) (by omega) k hk_ge ha2_gt
        linarith
      have hb1_imp : b₁ = k → min a₂ b₂ ≤ k := fun hb1 => by
        have hgt1 : divCostB p y m₁ ℓ.val + 20 * β < divCostB p y m₁ b₁ :=
          extScanGt_gt_of_lt_C (C := C) (divCostB p y m₁) (divCostB p y m₁ ℓ.val + 20 * β)
            (C - (ℓ.val + 1)) (ℓ.val + 1) (by omega) (show b₁ < C by omega)
        rw [hb1, hthrB, hdB k le_rfl] at hgt1
        by_contra hgt_k; push Not at hgt_k
        have hb2_gt : k < b₂ := lt_of_lt_of_le hgt_k (min_le_right _ _)
        have hle' := extScanGt_le_of_lt (C := C) (divCostB p y m₂) (divCostB p y m₂ ℓ.val + 20 * β)
          (C - (ℓ.val + 1)) (ℓ.val + 1) (by omega) k hk_ge hb2_gt
        linarith
      have ha2_imp : a₂ = k → min a₁ b₁ ≤ k := fun ha2 => by
        have hgt2 : divCostA p x m₂ ℓ.val + 20 * β < divCostA p x m₂ a₂ :=
          extScanGt_gt_of_lt_C (C := C) (divCostA p x m₂) (divCostA p x m₂ ℓ.val + 20 * β)
            (C - (ℓ.val + 1)) (ℓ.val + 1) (by omega) (show a₂ < C by omega)
        rw [ha2, ← hthrA, ← hdA k le_rfl] at hgt2
        by_contra hgt_k; push Not at hgt_k
        have ha1_gt : k < a₁ := lt_of_lt_of_le hgt_k (min_le_left _ _)
        have hle := extScanGt_le_of_lt (C := C) (divCostA p x m₁) (divCostA p x m₁ ℓ.val + 20 * β)
          (C - (ℓ.val + 1)) (ℓ.val + 1) (by omega) k hk_ge ha1_gt
        linarith
      have hb2_imp : b₂ = k → min a₁ b₁ ≤ k := fun hb2 => by
        have hgt2 : divCostB p y m₂ ℓ.val + 20 * β < divCostB p y m₂ b₂ :=
          extScanGt_gt_of_lt_C (C := C) (divCostB p y m₂) (divCostB p y m₂ ℓ.val + 20 * β)
            (C - (ℓ.val + 1)) (ℓ.val + 1) (by omega) (show b₂ < C by omega)
        rw [hb2, ← hthrB, ← hdB k le_rfl] at hgt2
        by_contra hgt_k; push Not at hgt_k
        have hb1_gt : k < b₁ := lt_of_lt_of_le hgt_k (min_le_right _ _)
        have hle := extScanGt_le_of_lt (C := C) (divCostB p y m₁) (divCostB p y m₁ ℓ.val + 20 * β)
          (C - (ℓ.val + 1)) (ℓ.val + 1) (by omega) k hk_ge hb1_gt
        linarith
      have hmin1_ge : k ≤ min a₁ b₁ := min_le_left _ _
      have hmin2_ge : k ≤ min a₂ b₂ := min_le_right _ _
      have hcases : a₁ = k ∨ b₁ = k ∨ a₂ = k ∨ b₂ = k := by
        dsimp [k] at *; omega
      rcases hcases with h | h | h | h
      · have h1 : min a₁ b₁ ≤ k := by rw [← h]; exact min_le_left _ _
        have h2 := ha1_imp h; omega
      · have h1 : min a₁ b₁ ≤ k := by rw [← h]; exact min_le_right _ _
        have h2 := hb1_imp h; omega
      · have h2 : min a₂ b₂ ≤ k := by rw [← h]; exact min_le_left _ _
        have h1 := ha2_imp h; omega
      · have h2 : min a₂ b₂ ≤ k := by rw [← h]; exact min_le_right _ _
        have h1 := hb2_imp h; omega

theorem divCostA_mono [Finite X] [Finite Y] {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (x : X) (m : Transcript M) {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    divCostA p x m j₁ ≤ divCostA p x m j₂ := by
  simp_rw [divCostA_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h1 : 2 ≤ i.val ∧ i.val ≤ j₁ ∧ i.val % 2 = 1
  · have h2 : 2 ≤ i.val ∧ i.val ≤ j₂ ∧ i.val % 2 = 1 := ⟨h1.1, le_trans h1.2.1 hle, h1.2.2⟩
    simp [h1, h2]
  · simp only [h1, ↓reduceIte]
    split_ifs <;> [exact divStepA_nonneg p x m i; exact le_rfl]

theorem divCostB_mono [Finite X] [Finite Y] {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (y : Y) (m : Transcript M) {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    divCostB p y m j₁ ≤ divCostB p y m j₂ := by
  simp_rw [divCostB_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h1 : 2 ≤ i.val ∧ i.val ≤ j₁ ∧ i.val % 2 = 0
  · have h2 : 2 ≤ i.val ∧ i.val ≤ j₂ ∧ i.val % 2 = 0 := ⟨h1.1, le_trans h1.2.1 hle, h1.2.2⟩
    simp [h1, h2]
  · simp only [h1, ↓reduceIte]
    split_ifs <;> [exact divStepB_nonneg p y m i; exact le_rfl]

theorem divCost_mono [Finite X] [Finite Y] {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (x : X) (y : Y) (m : Transcript M) {j₁ j₂ : ℕ}
    (hle : j₁ ≤ j₂) :
    divCost p x y m j₁ ≤ divCost p x y m j₂ :=
  add_le_add (divCostA_mono p x m hle) (divCostB_mono p y m hle)

theorem divCostA_succ_le_of_smooth [Finite X] [Finite Y]
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) (hsm : IsBetaSmooth p β)
    {x : X} {y : Y} {m : Transcript M} (hmem : (x, y, m) ∈ p.support)
    {j : ℕ} (hj : j < C) :
    divCostA p x m (j + 1) ≤ divCostA p x m j + 12 * β := by
  by_cases hj0 : j = 0
  · subst hj0
    have h0 : divCostA p x m 1 = 0 := Finset.sum_eq_zero fun i _ => by split_ifs <;> [omega; rfl]
    have h0' : divCostA p x m 0 = 0 := Finset.sum_eq_zero fun i _ => by split_ifs <;> [omega; rfl]
    rw [h0, h0']; linarith
  · let j1 : Fin (C + 1) := ⟨j + 1, by omega⟩
    have hsplit : divCostA p x m (j + 1) - divCostA p x m j =
        if j1.val % 2 = 1 then divStepA p x m j1 else 0 := by
      simp_rw [divCostA_eq]; rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single j1]
      · have hge2 : 2 ≤ j1.val := by dsimp [j1]; omega
        have hle : j1.val ≤ j + 1 := le_rfl
        have hnle : ¬(j1.val ≤ j) := by dsimp [j1]; omega
        by_cases hodd : j1.val % 2 = 1 <;> simp [hge2, hle, hnle, hodd]
      · intro i _ hi
        have hne : i.val ≠ j + 1 := fun h => hi (Fin.ext h)
        have hiff : i.val ≤ j + 1 ↔ i.val ≤ j := by omega
        by_cases h : 2 ≤ i.val ∧ i.val ≤ j ∧ i.val % 2 = 1
        · have h' : 2 ≤ i.val ∧ i.val ≤ j + 1 ∧ i.val % 2 = 1 := ⟨h.1, hiff.mpr h.2.1, h.2.2⟩
          simp [h, h']
        · have h' : ¬(2 ≤ i.val ∧ i.val ≤ j + 1 ∧ i.val % 2 = 1) :=
            fun hc => h ⟨hc.1, hiff.mp hc.2.1, hc.2.2⟩
          simp [h, h']
      · intro hc; exact absurd (Finset.mem_univ _) hc
    have hstep : (if j1.val % 2 = 1 then divStepA p x m j1 else 0) ≤ 12 * β := by
      split_ifs with hodd
      · exact divStepA_le_of_smooth hp hβ0 hβ1 hsm hmem (by dsimp [j1]; omega) hodd
      · linarith
    linarith

theorem divCostB_succ_le_of_smooth [Finite X] [Finite Y]
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) (hsm : IsBetaSmooth p β)
    {x : X} {y : Y} {m : Transcript M} (hmem : (x, y, m) ∈ p.support)
    {j : ℕ} (hj : j < C) :
    divCostB p y m (j + 1) ≤ divCostB p y m j + 12 * β := by
  by_cases hj0 : j = 0
  · subst hj0
    have h0 : divCostB p y m 1 = 0 := Finset.sum_eq_zero fun i _ => by split_ifs <;> [omega; rfl]
    have h0' : divCostB p y m 0 = 0 := Finset.sum_eq_zero fun i _ => by split_ifs <;> [omega; rfl]
    rw [h0, h0']; linarith
  · let j1 : Fin (C + 1) := ⟨j + 1, by omega⟩
    have hsplit : divCostB p y m (j + 1) - divCostB p y m j =
        if j1.val % 2 = 0 then divStepB p y m j1 else 0 := by
      simp_rw [divCostB_eq]; rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single j1]
      · have hge2 : 2 ≤ j1.val := by dsimp [j1]; omega
        have hle : j1.val ≤ j + 1 := le_rfl
        have hnle : ¬(j1.val ≤ j) := by dsimp [j1]; omega
        by_cases hev : j1.val % 2 = 0 <;> simp [hge2, hle, hnle, hev]
      · intro i _ hi
        have hne : i.val ≠ j + 1 := fun h => hi (Fin.ext h)
        have hiff : i.val ≤ j + 1 ↔ i.val ≤ j := by omega
        by_cases h : 2 ≤ i.val ∧ i.val ≤ j ∧ i.val % 2 = 0
        · have h' : 2 ≤ i.val ∧ i.val ≤ j + 1 ∧ i.val % 2 = 0 := ⟨h.1, hiff.mpr h.2.1, h.2.2⟩
          simp [h, h']
        · have h' : ¬(2 ≤ i.val ∧ i.val ≤ j + 1 ∧ i.val % 2 = 0) :=
            fun hc => h ⟨hc.1, hiff.mp hc.2.1, hc.2.2⟩
          simp [h, h']
      · intro hc; exact absurd (Finset.mem_univ _) hc
    have hstep : (if j1.val % 2 = 0 then divStepB p y m j1 else 0) ≤ 12 * β := by
      split_ifs with hev
      · exact divStepB_le_of_smooth hp hβ0 hβ1 hsm hmem (by dsimp [j1]; omega) hev
      · linarith
    linarith

theorem divCost_succ_le_of_smooth [Finite X] [Finite Y]
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) (hsm : IsBetaSmooth p β)
    {x : X} {y : Y} {m : Transcript M} (hmem : (x, y, m) ∈ p.support)
    {j : ℕ} (hj : j < C) :
    divCost p x y m (j + 1) ≤ divCost p x y m j + 12 * β := by
  by_cases hj0 : j = 0
  · subst hj0
    have h1 : divCost p x y m 1 = 0 := by
      dsimp [divCost_eq, divCostA_eq, divCostB_eq]
      rw [Finset.sum_eq_zero (fun _ _ => by split_ifs <;> [omega; rfl]),
          Finset.sum_eq_zero (fun _ _ => by split_ifs <;> [omega; rfl]), add_zero]
    have h0 : divCost p x y m 0 = 0 := by
      dsimp [divCost_eq, divCostA_eq, divCostB_eq]
      rw [Finset.sum_eq_zero (fun _ _ => by split_ifs <;> [omega; rfl]),
          Finset.sum_eq_zero (fun _ _ => by split_ifs <;> [omega; rfl]), add_zero]
    rw [h1, h0]; linarith
  · by_cases hodd : (j + 1) % 2 = 1
    · have hB_eq : divCostB p y m (j + 1) = divCostB p y m j := by
        simp_rw [divCostB_eq]; refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hev : i.val % 2 = 0
        · have hne : i.val ≠ j + 1 := by omega
          have hiff : i.val ≤ j + 1 ↔ i.val ≤ j := by omega
          simp [hev, hiff]
        · simp [hev]
      dsimp [divCost_eq]; rw [hB_eq]
      linarith [divCostA_succ_le_of_smooth hp hβ0 hβ1 hsm hmem hj]
    · have hA_eq : divCostA p x m (j + 1) = divCostA p x m j := by
        simp_rw [divCostA_eq]; refine Finset.sum_congr rfl fun i _ => ?_
        by_cases ho : i.val % 2 = 1
        · have hne : i.val ≠ j + 1 := by omega
          have hiff : i.val ≤ j + 1 ↔ i.val ≤ j := by omega
          simp [ho, hiff]
        · simp [ho]
      dsimp [divCost_eq]; rw [hA_eq]
      linarith [divCostB_succ_le_of_smooth hp hβ0 hβ1 hsm hmem hj]

/-- Divergence increment bounds for `extFront`: on `p.support` (`ℓ < C`),
`d^A_r - d^A_ℓ ≤ 32 * β`, `d^B_r - d^B_ℓ ≤ 32 * β`, `d_r - d_ℓ ≤ 64 * β`, and if `r < C` then
`20 * β < d_r - d_ℓ`. -/
theorem extFront_divCost_bounds [Finite X] [Finite Y]
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) (hsm : IsBetaSmooth p β)
    {ℓ : Fin (C + 1)} (hℓ_lt : ℓ.val < C)
    {x : X} {y : Y} {m : Transcript M} (hmem : (x, y, m) ∈ p.support) :
    let r := extFront p β ℓ x y m
    divCostA p x m r - divCostA p x m ℓ.val ≤ 32 * β ∧
    divCostB p y m r - divCostB p y m ℓ.val ≤ 32 * β ∧
    divCost p x y m r - divCost p x y m ℓ.val ≤ 64 * β ∧
    (r < C → 20 * β < divCost p x y m r - divCost p x y m ℓ.val) := by
  intro r
  have hr_b := extFront_bounds p β hℓ_lt x y m
  have hr_gt : ℓ.val < r := hr_b.1
  have hr_le : r ≤ C := hr_b.2
  have hkm1_lt : r - 1 < C := by omega
  have hr_eq : r - 1 + 1 = r := by omega
  have hdA_prev : divCostA p x m (r - 1) ≤ divCostA p x m ℓ.val + 20 * β := by
    by_cases h1 : r - 1 = ℓ.val
    · rw [h1]; linarith
    · refine extScanGt_le_of_lt (C := C) (divCostA p x m) (divCostA p x m ℓ.val + 20 * β)
        (C - (ℓ.val + 1)) (ℓ.val + 1) (by omega) (r - 1) (by omega) ?_
      have : r ≤ extFrontA p β ℓ x m := min_le_left _ _
      dsimp [extFrontA] at this; omega
  have hdB_prev : divCostB p y m (r - 1) ≤ divCostB p y m ℓ.val + 20 * β := by
    by_cases h1 : r - 1 = ℓ.val
    · rw [h1]; linarith
    · refine extScanGt_le_of_lt (C := C) (divCostB p y m) (divCostB p y m ℓ.val + 20 * β)
        (C - (ℓ.val + 1)) (ℓ.val + 1) (by omega) (r - 1) (by omega) ?_
      have : r ≤ extFrontB p β ℓ y m := min_le_right _ _
      dsimp [extFrontB] at this; omega
  have hdA_step := divCostA_succ_le_of_smooth hp hβ0 hβ1 hsm hmem hkm1_lt
  have hdB_step := divCostB_succ_le_of_smooth hp hβ0 hβ1 hsm hmem hkm1_lt
  rw [hr_eq] at hdA_step hdB_step
  have hA_ub : divCostA p x m r - divCostA p x m ℓ.val ≤ 32 * β := by linarith
  have hB_ub : divCostB p y m r - divCostB p y m ℓ.val ≤ 32 * β := by linarith
  refine ⟨hA_ub, hB_ub, by dsimp [divCost_eq]; linarith, fun hr_lt => ?_⟩
  have hmin_or : r = extFrontA p β ℓ x m ∨ r = extFrontB p β ℓ y m := min_choice _ _
  rcases hmin_or with hrA | hrB
  · have hgt : divCostA p x m ℓ.val + 20 * β < divCostA p x m (extFrontA p β ℓ x m) :=
      extScanGt_gt_of_lt_C (C := C) (divCostA p x m) (divCostA p x m ℓ.val + 20 * β)
        (C - (ℓ.val + 1)) (ℓ.val + 1) (by omega) (by rw [hrA] at hr_lt; exact hr_lt)
    rw [← hrA] at hgt
    have hB_nn := divCostB_mono p y m (le_of_lt hr_gt)
    dsimp [divCost_eq]; linarith
  · have hgt : divCostB p y m ℓ.val + 20 * β < divCostB p y m (extFrontB p β ℓ y m) :=
      extScanGt_gt_of_lt_C (C := C) (divCostB p y m) (divCostB p y m ℓ.val + 20 * β)
        (C - (ℓ.val + 1)) (ℓ.val + 1) (by omega) (by rw [hrB] at hr_lt; exact hr_lt)
    rw [← hrB] at hgt
    have hA_nn := divCostA_mono p x m (le_of_lt hr_gt)
    dsimp [divCost_eq]; linarith

/-! ### Deterministic Frontier Chain `1 = ℓ_0 < ℓ_1 < ... < ℓ_s = C` -/

/-- `j`-th frontier point `ℓ_j` starting from `ℓ_0 = 1` (`1 ≤ C`). -/
@[expose] noncomputable def extChainPt {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (β : ℝ) (x : X) (y : Y) (m : Transcript M) : ℕ → ℕ
  | 0 => min 1 C
  | j + 1 =>
    let cur := extChainPt p β x y m j
    if h : cur < C then extFront p β ⟨cur, Nat.lt_succ_of_lt h⟩ x y m else C

theorem extChainPt_bounds {C : ℕ} (hC : 1 ≤ C) {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (β : ℝ) (x : X) (y : Y) (m : Transcript M) :
    ∀ j : ℕ, min (1 + j) C ≤ extChainPt p β x y m j ∧ extChainPt p β x y m j ≤ C := by
  intro j; induction j with
  | zero => dsimp [extChainPt]; omega
  | succ j ih =>
    dsimp [extChainPt]
    split_ifs with hlt
    · have hb := extFront_bounds p β
        (ℓ := ⟨extChainPt p β x y m j, Nat.lt_succ_of_lt hlt⟩) hlt x y m
      dsimp at hb; omega
    · omega

/-- Fuel-bounded recursion helper for `extChainLen`. -/
@[expose] noncomputable def extChainLenAux {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (β : ℝ) (x : X) (y : Y) (m : Transcript M) : ℕ → ℕ → ℕ
  | 0, cur => cur
  | fuel + 1, cur =>
    if extChainPt p β x y m cur = C then cur else extChainLenAux p β x y m fuel (cur + 1)

/-- Number of accepted Step-3 hops `s` needed for `extChainPt` to reach `C`. -/
@[expose] noncomputable def extChainLen {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (β : ℝ) (x : X) (y : Y) (m : Transcript M) : ℕ :=
  extChainLenAux p β x y m C 0

theorem extChainLen_spec {C : ℕ} (hC : 1 ≤ C) {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (β : ℝ) (x : X) (y : Y) (m : Transcript M) :
    let s := extChainLen p β x y m
    s ≤ C - 1 ∧ extChainPt p β x y m s = C ∧
    ∀ j < s, extChainPt p β x y m j < C := by
  have hC_end : extChainPt p β x y m (C - 1) = C := by
    have hb := extChainPt_bounds hC p β x y m (C - 1); omega
  have hgo : ∀ (fuel cur : ℕ), cur + fuel = C →
      (∀ u < cur, extChainPt p β x y m u < C) →
      let s := extChainLenAux p β x y m fuel cur
      cur ≤ s ∧ s ≤ C - 1 ∧ extChainPt p β x y m s = C ∧
      ∀ j < s, extChainPt p β x y m j < C := by
    intro fuel; induction fuel with
    | zero =>
      intro cur h hprev
      exfalso; have := hprev (C - 1) (by omega); omega
    | succ fuel ih =>
      intro cur h hprev; dsimp only [extChainLenAux]
      by_cases heq : extChainPt p β x y m cur = C
      · have hite : (if extChainPt p β x y m cur = C then cur
            else extChainLenAux p β x y m fuel (cur + 1)) = cur := by simp [eq_true heq]
        rw [hite]
        have hle : cur ≤ C - 1 := by
          by_contra hgt; have := hprev (C - 1) (by omega); omega
        exact ⟨le_rfl, hle, heq, hprev⟩
      · have hite : (if extChainPt p β x y m cur = C then cur
            else extChainLenAux p β x y m fuel (cur + 1)) =
            extChainLenAux p β x y m fuel (cur + 1) := by simp [eq_false heq]
        rw [hite]
        have hlt : extChainPt p β x y m cur < C :=
          lt_of_le_of_ne (extChainPt_bounds hC p β x y m cur).2 heq
        have hres := ih (cur + 1) (by omega) fun u hu => by
          by_cases huc : u = cur
          · subst huc; exact hlt
          · exact hprev u (by omega)
        exact ⟨by omega, hres.2.1, hres.2.2.1, hres.2.2.2⟩
  have h0 := hgo C 0 (by omega) (fun _ hu => by omega)
  exact ⟨h0.2.1, h0.2.2.1, h0.2.2.2⟩

theorem extChainLen_le_divCost [Finite X] [Finite Y]
    {C : ℕ} (hC : 1 ≤ C) {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) (hsm : IsBetaSmooth p β)
    {x : X} {y : Y} {m : Transcript M} (hmem : (x, y, m) ∈ p.support) :
    (extChainLen p β x y m : ℝ) ≤ divCost p x y m C / (20 * β) + 1 := by
  set s := extChainLen p β x y m
  obtain ⟨hs_le, hs_eq, hs_lt⟩ := extChainLen_spec hC p β x y m
  by_cases hs0 : s ≤ 1
  · have hd_nn : 0 ≤ divCost p x y m C :=
      add_nonneg
        (Finset.sum_nonneg fun i _ => by split_ifs <;> [exact divStepA_nonneg p x m i; rfl])
        (Finset.sum_nonneg fun i _ => by split_ifs <;> [exact divStepB_nonneg p y m i; rfl])
    have hs_real : (s : ℝ) ≤ 1 := by exact_mod_cast hs0
    have hdiv_nn : 0 ≤ divCost p x y m C / (20 * β) := div_nonneg hd_nn (by positivity)
    linarith
  · have hs_gt1 : 1 < s := by omega
    have hstep_gt : ∀ j : ℕ, j + 1 < s →
        20 * β ≤ divCost p x y m (extChainPt p β x y m (j + 1)) -
          divCost p x y m (extChainPt p β x y m j) := by
      intro j hj
      have hj_lt : extChainPt p β x y m j < C := hs_lt j (by omega)
      have hj1_lt : extChainPt p β x y m (j + 1) < C := hs_lt (j + 1) hj
      have hj1_eq : extChainPt p β x y m (j + 1) =
          extFront p β ⟨extChainPt p β x y m j, Nat.lt_succ_of_lt hj_lt⟩ x y m := by
        dsimp [extChainPt]; simp [hj_lt]
      rw [hj1_eq]
      exact le_of_lt ((extFront_divCost_bounds hp hβ0 hβ1 hsm hj_lt hmem).2.2.2
        (hj1_eq ▸ hj1_lt))
    have htel : ∀ k : ℕ, k < s →
        (k : ℝ) * (20 * β) ≤ divCost p x y m (extChainPt p β x y m k) -
          divCost p x y m (extChainPt p β x y m 0) := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hstep_gt k hk
        push_cast; linarith
    have hk := htel (s - 1) (by omega)
    have hd0 : divCost p x y m (extChainPt p β x y m 0) = 0 := by
      dsimp [extChainPt]; rw [min_eq_left hC]
      dsimp [divCost_eq, divCostA_eq, divCostB_eq]
      rw [Finset.sum_eq_zero (fun _ _ => by split_ifs <;> [omega; rfl]),
          Finset.sum_eq_zero (fun _ _ => by split_ifs <;> [omega; rfl]), add_zero]
    have hd_mono : divCost p x y m (extChainPt p β x y m (s - 1)) ≤ divCost p x y m C :=
      divCost_mono p x y m (extChainPt_bounds hC p β x y m (s - 1)).2
    rw [hd0, sub_zero] at hk
    have hs_sub : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
    rw [hs_sub] at hk
    have hdiv : (s : ℝ) - 1 ≤ divCost p x y m C / (20 * β) := by
      rw [le_div_iff₀ (by positivity : 0 < 20 * β)]; linarith
    linarith

/-! ### Finite Markov-Chain Recursion for Step-3 Rejection Sampling -/

/-- Exact probability of reaching state `s` from state `j` within `n` Step-3 trials when trial
from state `j < s` accepts some proposal with probability `W j` and accepts the target prefix
with probability `P_step j`. -/
@[expose] noncomputable def step3ChainRec (s : ℕ) (P_step W : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => if s ≤ j then 1 else 0
  | n + 1, j =>
    if s ≤ j then 1
    else (1 - W j) * step3ChainRec s P_step W n j + P_step j * step3ChainRec s P_step W n (j + 1)

/-- Normalized deficit recursion `U(n, j)` (`U(0, j) = 1` for `j < s`, `U(n, s) = 0`). -/
@[expose] noncomputable def step3DeficitRec (s : ℕ) (W : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => if s ≤ j then 0 else 1
  | n + 1, j =>
    if s ≤ j then 0
    else (1 - W j) * step3DeficitRec s W n j + W j * step3DeficitRec s W n (j + 1)

/-- Upper and lower bounds on `step3ChainRec s P_step W T 0`:
if `0 ≤ P_step j ≤ W j ≤ 1` and `1 / 8 ≤ W j` for all `j < s`, then for `1 ≤ T`,
`(∏_{j < s} P_step j / W j) * (1 - 8 * s / T) ≤ step3ChainRec s P_step W T 0 ≤
  ∏_{j < s} P_step j / W j`. -/
theorem step3_chain_bounds (s : ℕ) (P_step W : ℕ → ℝ)
    (hP_nn : ∀ j < s, 0 ≤ P_step j)
    (_hPW : ∀ j < s, P_step j ≤ W j)
    (hW_lb : ∀ j < s, (1 / 8 : ℝ) ≤ W j)
    (hW_ub : ∀ j < s, W j ≤ 1)
    {T : ℕ} (hT : 1 ≤ T) :
    let f_lim : ℕ → ℝ := fun j => ∏ u ∈ Finset.Ico j s, (P_step u / W u)
    f_lim 0 * (1 - 8 * (s : ℝ) / (T : ℝ)) ≤ step3ChainRec s P_step W T 0 ∧
    step3ChainRec s P_step W T 0 ≤ f_lim 0 := by
  intro f_lim
  have hW_pos : ∀ j < s, 0 < W j := fun j hj => lt_of_lt_of_le (by norm_num) (hW_lb j hj)
  have hflim_step : ∀ j < s, f_lim j = (P_step j / W j) * f_lim (j + 1) := fun j hj => by
    dsimp [f_lim]
    rw [← Finset.mul_prod_erase (Finset.Ico j s) _ (Finset.left_mem_Ico.mpr hj)]
    congr 2
    ext u; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
  have hflim_s : ∀ j, s ≤ j → f_lim j = 1 := fun j hj => by
    dsimp [f_lim]; rw [Finset.Ico_eq_empty (not_lt.mpr hj), Finset.prod_empty]
  have hflim_nn : ∀ j, 0 ≤ f_lim j := fun j =>
    Finset.prod_nonneg fun u hu => by
      have hus : u < s := (Finset.mem_Ico.mp hu).2
      exact div_nonneg (hP_nn u hus) (hW_pos u hus).le
  -- Exact identity: `step3ChainRec n j + f_lim j * step3DeficitRec n j = f_lim j`.
  have hexact : ∀ n j,
      step3ChainRec s P_step W n j + f_lim j * step3DeficitRec s W n j = f_lim j := by
    intro n; induction n with
    | zero =>
      intro j; dsimp [step3ChainRec, step3DeficitRec]
      split_ifs with h
      · rw [mul_zero, add_zero, hflim_s j h]
      · rw [zero_add, mul_one]
    | succ n ih =>
      intro j; dsimp [step3ChainRec, step3DeficitRec]
      split_ifs with h
      · rw [mul_zero, add_zero, hflim_s j h]
      · push Not at h
        have ih0 := ih j
        have ih1 := ih (j + 1)
        have hstep := hflim_step j h
        have hWj : W j * (P_step j / W j) = P_step j := mul_div_cancel₀ _ (hW_pos j h).ne'
        calc
          (1 - W j) * step3ChainRec s P_step W n j +
              P_step j * step3ChainRec s P_step W n (j + 1) +
              f_lim j * ((1 - W j) * step3DeficitRec s W n j +
                W j * step3DeficitRec s W n (j + 1))
            = (1 - W j) * (step3ChainRec s P_step W n j + f_lim j * step3DeficitRec s W n j) +
              P_step j * (step3ChainRec s P_step W n (j + 1) +
                f_lim (j + 1) * step3DeficitRec s W n (j + 1)) := by
              rw [hstep]
              calc
                _ = (1 - W j) * (step3ChainRec s P_step W n j +
                      (P_step j / W j * f_lim (j + 1)) * step3DeficitRec s W n j) +
                    P_step j * step3ChainRec s P_step W n (j + 1) +
                    (W j * (P_step j / W j)) * f_lim (j + 1) *
                      step3DeficitRec s W n (j + 1) := by ring
                _ = _ := by rw [hWj]; ring
          _ = (1 - W j) * f_lim j + P_step j * f_lim (j + 1) := by rw [ih0, ih1]
          _ = (1 - W j) * f_lim j + W j * f_lim j := by
              rw [hstep]
              calc
                (1 - W j) * (P_step j / W j * f_lim (j + 1)) + P_step j * f_lim (j + 1) =
                    (1 - W j) * (P_step j / W j * f_lim (j + 1)) +
                      (W j * (P_step j / W j)) * f_lim (j + 1) := by rw [hWj]
                _ = _ := by ring
          _ = f_lim j := by ring
  -- Bounds on `step3DeficitRec`: `0 ≤ U(n, j) ≤ 1` and `U(n + 1, j) ≤ U(n, j)`.
  have hU_bounds : ∀ n j, 0 ≤ step3DeficitRec s W n j ∧ step3DeficitRec s W n j ≤ 1 := by
    intro n; induction n with
    | zero => intro j; dsimp [step3DeficitRec]; split_ifs <;> constructor <;> norm_num
    | succ n ih =>
      intro j; dsimp [step3DeficitRec]; split_ifs with h
      · exact ⟨le_rfl, zero_le_one⟩
      · push Not at h
        have h1m : 0 ≤ 1 - W j := sub_nonneg.mpr (hW_ub j h)
        have hW0 : 0 ≤ W j := (hW_pos j h).le
        exact ⟨add_nonneg (mul_nonneg h1m (ih j).1) (mul_nonneg hW0 (ih (j + 1)).1),
          by nlinarith [(ih j).2, (ih (j + 1)).2]⟩
  have hU_anti : ∀ n j, step3DeficitRec s W (n + 1) j ≤ step3DeficitRec s W n j := by
    intro n; induction n with
    | zero =>
      intro j
      conv_rhs => dsimp [step3DeficitRec]
      by_cases h : s ≤ j
      · conv_lhs => dsimp [step3DeficitRec]
        simp [eq_true h]
      · simp only [eq_false h, ↓reduceIte]
        exact (hU_bounds 1 j).2
    | succ n ih =>
      intro j
      have hL : step3DeficitRec s W (n + 1 + 1) j =
          if s ≤ j then 0
          else (1 - W j) * step3DeficitRec s W (n + 1) j +
            W j * step3DeficitRec s W (n + 1) (j + 1) := rfl
      have hR : step3DeficitRec s W (n + 1) j =
          if s ≤ j then 0
          else (1 - W j) * step3DeficitRec s W n j +
            W j * step3DeficitRec s W n (j + 1) := rfl
      conv_lhs => rw [hL]
      conv_rhs => rw [hR]
      by_cases h : s ≤ j
      · simp [eq_true h]
      · simp only [eq_false h, ↓reduceIte]
        have hlt : j < s := not_le.mp h
        have h1m : 0 ≤ 1 - W j := sub_nonneg.mpr (hW_ub j hlt)
        have hW0 : 0 ≤ W j := (hW_pos j hlt).le
        exact add_le_add (mul_le_mul_of_nonneg_left (ih j) h1m)
          (mul_le_mul_of_nonneg_left (ih (j + 1)) hW0)
  have hU_mono_anti : ∀ m n, m ≤ n → step3DeficitRec s W n 0 ≤ step3DeficitRec s W m 0 := by
    intro m n hmn; induction hmn with
    | refl => exact le_rfl
    | step _ ih => exact le_trans (hU_anti _ 0) ih
  -- Telescoping sum over `n < T` for each `j < s`:
  have hsum_step : ∀ j < s,
      (∑ n ∈ Finset.range T, step3DeficitRec s W n j) -
      (∑ n ∈ Finset.range T, step3DeficitRec s W n (j + 1)) ≤ 8 := by
    intro j hj
    have hrec_diff : ∀ n, W j * (step3DeficitRec s W n j - step3DeficitRec s W n (j + 1)) =
        step3DeficitRec s W n j - step3DeficitRec s W (n + 1) j := fun n => by
      have : step3DeficitRec s W (n + 1) j =
          (1 - W j) * step3DeficitRec s W n j + W j * step3DeficitRec s W n (j + 1) := by
        dsimp [step3DeficitRec]; simp [not_le.mpr hj]
      linarith
    have htel_all : ∀ K : ℕ, ∑ n ∈ Finset.range K,
        (step3DeficitRec s W n j - step3DeficitRec s W (n + 1) j) =
        step3DeficitRec s W 0 j - step3DeficitRec s W K j := by
      intro K; induction K with
      | zero => simp
      | succ k ihk => rw [Finset.sum_range_succ, ihk]; ring
    have htel_T := htel_all T
    have hmul_sum : W j * ((∑ n ∈ Finset.range T, step3DeficitRec s W n j) -
        (∑ n ∈ Finset.range T, step3DeficitRec s W n (j + 1))) ≤ 1 := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      simp_rw [hrec_diff]
      rw [htel_T]
      linarith [(hU_bounds 0 j).2, (hU_bounds T j).1]
    have h18 := hW_lb j hj
    by_cases hdiff_nn : 0 ≤ (∑ n ∈ Finset.range T, step3DeficitRec s W n j) -
        (∑ n ∈ Finset.range T, step3DeficitRec s W n (j + 1))
    · nlinarith
    · linarith
  have hsum_0 : ∑ n ∈ Finset.range T, step3DeficitRec s W n 0 ≤ 8 * (s : ℝ) := by
    have htel_j : ∀ k ≤ s,
        (∑ n ∈ Finset.range T, step3DeficitRec s W n 0) -
        (∑ n ∈ Finset.range T, step3DeficitRec s W n k) ≤ 8 * (k : ℝ) := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := hsum_step k (by omega)
        push_cast; linarith
    have hs_zero : ∑ n ∈ Finset.range T, step3DeficitRec s W n s = 0 :=
      Finset.sum_eq_zero fun n _ => by cases n <;> simp [step3DeficitRec]
    have h := htel_j s le_rfl
    rw [hs_zero, sub_zero] at h; exact h
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hUT_le : step3DeficitRec s W T 0 ≤ 8 * (s : ℝ) / (T : ℝ) := by
    rw [le_div_iff₀ hT_pos]
    have hle_sum : (T : ℝ) * step3DeficitRec s W T 0 ≤
        ∑ n ∈ Finset.range T, step3DeficitRec s W n 0 := by
      calc
        (T : ℝ) * step3DeficitRec s W T 0 =
            ∑ _n ∈ Finset.range T, step3DeficitRec s W T 0 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Finset.range T, step3DeficitRec s W n 0 :=
          Finset.sum_le_sum fun n hn =>
            hU_mono_anti n T (le_of_lt (Finset.mem_range.mp hn))
    linarith
  have hf_eq : step3ChainRec s P_step W T 0 = f_lim 0 * (1 - step3DeficitRec s W T 0) := by
    linarith [hexact T 0]
  rw [hf_eq]
  refine ⟨mul_le_mul_of_nonneg_left (by linarith) (hflim_nn 0), ?_⟩
  nlinarith [hflim_nn 0, (hU_bounds T 0).1]

/-! ### Stopping-Time Divergence Tail Bound `q_divCost_gt_le` (`external-info.tex:191-224`) -/

private theorem sum_mul_max_logb_le_of_sum_le_one {α : Type*} [Fintype α]
    (a : PMF α) (w : α → ℝ) (hw_nn : ∀ x, 0 ≤ w x) (hw_sum : ∑ x : α, w x ≤ 1) :
    ∑ x : α, (a x).toReal * max 0 (Real.logb 2 (w x / (a x).toReal)) ≤ 1 := by
  have he_log2 : 1 ≤ Real.exp 1 * Real.log 2 := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith
  calc
    (∑ x : α, (a x).toReal * max 0 (Real.logb 2 (w x / (a x).toReal))) ≤
        ∑ x : α, w x / (Real.exp 1 * Real.log 2) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have hwx := hw_nn x
      by_cases ha : (a x).toReal = 0
      · simp only [ha, zero_mul]; positivity
      · have hapos : 0 < (a x).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm ha)
        by_cases hba : w x ≤ (a x).toReal
        · have hlog_le : Real.logb 2 (w x / (a x).toReal) ≤ 0 :=
            Real.logb_nonpos (by norm_num) (div_nonneg hwx hapos.le) ((div_le_one hapos).mpr hba)
          rw [max_eq_left hlog_le, mul_zero]; positivity
        · push Not at hba
          have hbpos : 0 < w x := lt_trans hapos hba
          have hlog_pos : 0 ≤ Real.logb 2 (w x / (a x).toReal) :=
            Real.logb_nonneg (by norm_num) ((one_le_div hapos).mpr hba.le)
          rw [max_eq_right hlog_pos, Real.logb]
          have hlog_u : Real.log (w x / (a x).toReal) ≤ (w x / (a x).toReal) / Real.exp 1 := by
            have h1 := Real.log_le_sub_one_of_pos (div_pos (div_pos hbpos hapos) (Real.exp_pos 1))
            rw [Real.log_div (div_pos hbpos hapos).ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
            linarith
          have hmul := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hlog_u (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le)
            hapos.le
          have heq : (a x).toReal * ((w x / (a x).toReal) / Real.exp 1 / Real.log 2) =
              w x / (Real.exp 1 * Real.log 2) := by field_simp [hapos.ne']
          linarith
    _ = (∑ x : α, w x) / (Real.exp 1 * Real.log 2) := by rw [← Finset.sum_div]
    _ ≤ 1 / (Real.exp 1 * Real.log 2) := div_le_div_of_nonneg_right hw_sum (by positivity)
    _ ≤ 1 := by rw [div_le_one (by positivity)]; exact he_log2

/-- **Divergence Tail Bound (`external-info.tex:191-224`)**:
For a `β`-smooth (`0 < β ≤ 1 / 4`) protocol `p` (`1 ≤ C`) and rectangular distribution `q` with
`extMarginalInfoDist I q p f ≤ Mval` (`I ≥ 1`, `K ≥ 20`, `M_eff = Mval + K * I`, `t = M_eff / I`),
we have `q({ d_C(x, y, m) > 2 * M_eff * 2^(10 * t) } ∩ S_K) ≤ 10 * 2^(-10 * t)`. -/
theorem q_divCost_gt_le [Fintype X] [Fintype Y]
    {C : ℕ} (hC : 1 ≤ C) {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    {p q : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 4) (hsm : IsBetaSmooth p β)
    {g₁ : X → Transcript M → ℝ} {g₂ : Y → Transcript M → ℝ}
    (hg : ∀ x y m, (x, y, m) ∈ q.support →
      0 < g₁ x m ∧ 0 < g₂ y m ∧ (q (x, y, m)).toReal / (p (x, y, m)).toReal = g₁ x m * g₂ y m)
    {f : X → Y → Bool} {I Mval K : ℝ} (hI : 1 ≤ I) (hK : 20 ≤ K)
    (hM : extMarginalInfoDist I q p f ≤ (Mval : EReal)) :
    let M_eff := Mval + K * I
    let t := M_eff / I
    (q.toOuterMeasure ({ u : X × Y × Transcript M |
        2 * (M_eff * (2 : ℝ) ^ (10 * t)) < divCost p u.1 u.2.1 u.2.2 C } ∩
      setS g₁ g₂ I Mval K)).toReal ≤ 10 * (2 : ℝ) ^ (-10 * t) := by
  classical
  intro M_eff t
  have hI_pos : 0 < I := by linarith
  have hM_nn : 0 ≤ Mval := extMarginalInfoDist_nonneg hI_pos.le hM
  have hMeff_ge : 20 ≤ M_eff := by dsimp [M_eff]; nlinarith
  have ht_ge : 20 ≤ t := by dsimp [t, M_eff]; rw [le_div_iff₀ hI_pos]; nlinarith
  have hpt := extMarginalInfoDist_le_iff.mp hM
  have hsupp : q.support ⊆ p.support := fun ⟨x, y, m⟩ h =>
    (pmf_toReal_pos_iff p _).mp (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (hpt x y m h).1))
  let A : ℝ := M_eff * (2 : ℝ) ^ (10 * t)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let F : Set (X × Y × Transcript M) := { u | 2 * A < divCost p u.1 u.2.1 u.2.2 C }
  let r_F : X → Y → Transcript M → ℕ := fun x y m =>
    extScanGt C (divCost p x y m) (2 * A) (C - 1) 1
  have hr_F_bounds : ∀ x y m, 1 ≤ r_F x y m ∧ r_F x y m ≤ C :=
    fun x y m => extScanGt_bounds (C := C) (divCost p x y m) (2 * A) (C - 1) 1 (by omega)
  have hr_F : IsFrontier r_F := by
    refine ⟨hr_F_bounds, fun x y m₁ m₂ hagree => ?_⟩
    refine extScanGt_eq_of_agree (C := C) (C - 1) 1 (by omega) fun j _ hj => ?_
    have hlt_j : ∀ i : Fin (C + 1), i.val < j → m₁ i = m₂ i :=
      fun i hi => hagree i (le_trans (le_of_lt hi) hj)
    dsimp [divCost_eq]
    rw [divCostA_congr_prefix p x hlt_j le_rfl, divCostB_congr_prefix p y hlt_j le_rfl]
  have hd_rF_ub : ∀ x y m, (x, y, m) ∈ p.support →
    divCost p x y m (r_F x y m) ≤ 2 * A + 12 * β := by
    intro x y m hmem
    have hb := hr_F_bounds x y m
    have hprev : divCost p x y m (r_F x y m - 1) ≤ 2 * A := by
      by_cases h1 : r_F x y m = 1
      · rw [h1, Nat.sub_self]
        have h0 : divCost p x y m 0 = 0 := by
          dsimp [divCost_eq, divCostA_eq, divCostB_eq]
          rw [Finset.sum_eq_zero (fun _ _ => by split_ifs <;> [omega; rfl]),
              Finset.sum_eq_zero (fun _ _ => by split_ifs <;> [omega; rfl]), add_zero]
        rw [h0]; positivity
      · exact extScanGt_le_of_lt (C := C) (divCost p x y m) (2 * A) (C - 1) 1 (by omega)
          (r_F x y m - 1) (by omega) (by dsimp [r_F] at hb ⊢; omega)
    have hstep := divCost_succ_le_of_smooth hp hβ0 hβ1 hsm hmem (show r_F x y m - 1 < C by omega)
    rw [show r_F x y m - 1 + 1 = r_F x y m by omega] at hstep
    linarith
  let L_r : X × Y × Transcript M → ℝ := fun u =>
    ∑ i : Fin (C + 1), if 2 ≤ i.val ∧ i.val ≤ r_F u.1 u.2.1 u.2.2 then
      Real.logb 2 (condMsgGivenXY p i u.1 u.2.1 u.2.2 / condMsgGivenPrefix p i u.2.2) else 0
  let H_r : Set (X × Y × Transcript M) := { u | L_r u ≤ A }
  -- Part 1: `F ∩ H_r ⊆ badFrontier p r_F A`, hence `q(F ∩ H_r ∩ S) ≤ 2 * 2^(-10 * t)`.
  have hFH_sub : F ∩ H_r ⊆ badFrontier p r_F A := by
    intro ⟨x, y, m⟩ ⟨hF, hH⟩
    have hgt : 2 * A < divCost p x y m (r_F x y m) := by
      by_cases hlt : r_F x y m < C
      · exact extScanGt_gt_of_lt_C (C := C) (divCost p x y m) (2 * A) (C - 1) 1 (by omega) hlt
      · have heq : r_F x y m = C := le_antisymm (hr_F_bounds x y m).2 (not_lt.mp hlt)
        rw [heq]; exact hF
    simp only [mem_badFrontier]
    have : A ≤ divCost p x y m (r_F x y m) - L_r (x, y, m) := by dsimp [H_r] at hH; linarith
    exact this.trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))
  have hp_FH : (p.toOuterMeasure (F ∩ H_r)).toReal ≤
      2 * Real.exp (-A ^ 2 / (72 * (2 * A + 12 * β))) := by
    have hconc := (lemma_divconcentrate hp hβ0 hβ1 hsm hr_F
      (show 0 < 2 * A + 12 * β by positivity) hA_pos hd_rF_ub).1
    exact (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
      (p.toOuterMeasure.mono hFH_sub)).trans hconc
  have hq_FHS : (q.toOuterMeasure (F ∩ H_r ∩ setS g₁ g₂ I Mval K)).toReal ≤
      2 * (2 : ℝ) ^ (-10 * t) := by
    have hqp_S : ∀ u ∈ setS g₁ g₂ I Mval K ∩ q.support,
        (q u).toReal ≤ (2 : ℝ) ^ (3 * t) * (p u).toReal := by
      rintro ⟨x, y, m⟩ ⟨hS, hqm⟩
      have hp_pos : 0 < (p (x, y, m)).toReal := (pmf_toReal_pos_iff _ _).mpr (hsupp hqm)
      obtain ⟨hg1, hg2, hqp⟩ := hg x y m hqm
      have hS' : |(Int.ceil (Real.logb 2 (g₁ x m)) : ℝ) + Real.logb 2 (g₂ y m)| ≤ 3 * t := by
        have hKr : 3 * (Mval + K * I) / I = 3 * t := by dsimp [t, M_eff]; ring
        rw [← hKr]; exact hS
      have hlog : Real.logb 2 (g₁ x m * g₂ y m) ≤ 3 * t := by
        rw [Real.logb_mul hg1.ne' hg2.ne']
        linarith [Int.le_ceil (Real.logb 2 (g₁ x m)), (abs_le.mp hS').2]
      have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog
      rw [Real.rpow_logb (by norm_num) (by norm_num) (mul_pos hg1 hg2), ← hqp] at hpow
      exact (div_le_iff₀ hp_pos).mp hpow
    have hle_p : (q.toOuterMeasure (F ∩ H_r ∩ setS g₁ g₂ I Mval K)).toReal ≤
        (2 : ℝ) ^ (3 * t) * (p.toOuterMeasure (F ∩ H_r)).toReal := by
      rw [PMF.toOuterMeasure_apply_toReal, PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases hqu : u ∈ q.support
      · by_cases h1 : u ∈ F ∩ H_r
        · by_cases hS : u ∈ setS g₁ g₂ I Mval K
          · have : u ∈ F ∩ H_r ∩ setS g₁ g₂ I Mval K := ⟨h1, hS⟩
            simp only [this, h1, ↓reduceIte]; exact hqp_S u ⟨hS, hqu⟩
          · have : u ∉ F ∩ H_r ∩ setS g₁ g₂ I Mval K := fun hc => hS hc.2
            simp only [this, h1, ↓reduceIte]; positivity
        · have : u ∉ F ∩ H_r ∩ setS g₁ g₂ I Mval K := fun hc => h1 hc.1
          simp [this, h1]
      · have hq0 : (q u).toReal = 0 := by
          rw [(q.apply_eq_zero_iff _).mpr hqu, ENNReal.toReal_zero]
        simp only [hq0]; split_ifs <;> positivity
    have hA_big : 216 * (13 * t * Real.log 2) ≤ A := by
      have hln2_lt : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hln2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h2_10t : 512 * (10 * t - 8) ≤ (2 : ℝ) ^ (10 * t) := by
        have hsplit : (2 : ℝ) ^ (10 * t) = 1024 * (2 : ℝ) ^ (10 * t - 10) := by
          rw [show (10 * t : ℝ) = 10 + (10 * t - 10) by ring, Real.rpow_add (by norm_num)]
          norm_num
        have hlin : 1 + (10 * t - 10) / 2 ≤ (2 : ℝ) ^ (10 * t - 10) := by
          rw [Real.rpow_def_of_pos (by norm_num)]
          have : (10 * t - 10) / 2 ≤ Real.log 2 * (10 * t - 10) := by nlinarith
          linarith [Real.add_one_le_exp (Real.log 2 * (10 * t - 10))]
        rw [hsplit]; linarith
      dsimp [A]; nlinarith
    have hA_ge3 : (3 : ℝ) ≤ A := by
      have hln2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have htl : 10 ≤ t * Real.log 2 := by nlinarith
      linarith
    have hexp_le : Real.exp (-A ^ 2 / (72 * (2 * A + 12 * β))) ≤ (2 : ℝ) ^ (-13 * t) := by
      have hden : 72 * (2 * A + 12 * β) ≤ 216 * A := by linarith
      have hdiv : A / 216 ≤ A ^ 2 / (72 * (2 * A + 12 * β)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith
      rw [Real.rpow_def_of_pos (by norm_num)]
      refine Real.exp_le_exp.mpr ?_
      have h13 : 13 * t * Real.log 2 ≤ A / 216 := by linarith
      have hcomm : Real.log 2 * (-13 * t) = -(13 * t * Real.log 2) := by ring
      rw [hcomm, neg_div]
      linarith
    calc
      (q.toOuterMeasure (F ∩ H_r ∩ setS g₁ g₂ I Mval K)).toReal
        ≤ (2 : ℝ) ^ (3 * t) * (2 * Real.exp (-A ^ 2 / (72 * (2 * A + 12 * β)))) :=
          hle_p.trans (mul_le_mul_of_nonneg_left hp_FH (by positivity))
      _ ≤ (2 : ℝ) ^ (3 * t) * (2 * (2 : ℝ) ^ (-13 * t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
            (by positivity)
      _ = 2 * ((2 : ℝ) ^ (3 * t) * (2 : ℝ) ^ (-13 * t)) := by ring
      _ = 2 * (2 : ℝ) ^ (-10 * t) := by rw [← Real.rpow_add (by norm_num)]; ring_nf
  -- Part 2: Markov tail bound `q(H_rᶜ) ≤ 4 * 2^(-10 * t)` via stopped telescoping identity.
  let i1 : Fin (C + 1) := ⟨1, by omega⟩
  let w₁ : X × Y × Transcript M → ℝ := fun u =>
    (margXY p (u.1, u.2.1)).toReal * (margPrefixLE p i1 (prefixLE u.2.2 i1)).toReal *
      (p u).toReal / (margXYPrefixLE p i1 (u.1, u.2.1, prefixLE u.2.2 i1)).toReal
  let w₂ : X × Y × Transcript M → ℝ := fun u =>
    let k : Fin (C + 1) := ⟨r_F u.1 u.2.1 u.2.2, Nat.lt_succ_of_le (hr_F_bounds u.1 u.2.1 u.2.2).2⟩
    (margXYPrefixLE p k (u.1, u.2.1, prefixLE u.2.2 k)).toReal * (margM p u.2.2).toReal /
      (margPrefixLE p k (prefixLE u.2.2 k)).toReal
  have hw₁_nn : ∀ u, 0 ≤ w₁ u := fun _ =>
    div_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have hw₂_nn : ∀ u, 0 ≤ w₂ u := fun _ =>
    div_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have hw₁_sum : ∑ u : X × Y × Transcript M, w₁ u ≤ 1 := by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have hxy : ∀ x y, (∑ m : Transcript M, w₁ (x, y, m)) ≤ (margXY p (x, y)).toReal := fun x y => by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun m : Transcript M => prefixLE m i1)
        (fun _ _ => Finset.mem_univ _)]
      have hfib : ∀ pre : PrefixLE M i1,
          (∑ m ∈ Finset.univ.filter (fun m => prefixLE m i1 = pre), w₁ (x, y, m)) ≤
          (margXY p (x, y)).toReal * (margPrefixLE p i1 pre).toReal := fun pre => by
        by_cases hden : (margXYPrefixLE p i1 (x, y, pre)).toReal = 0
        · refine (le_of_eq (Finset.sum_eq_zero fun m hm => ?_)).trans (by positivity)
          dsimp [w₁]; rw [(Finset.mem_filter.mp hm).2, hden, div_zero]
        · have hsum_p : ∑ m ∈ Finset.univ.filter (fun m => prefixLE m i1 = pre),
              (p (x, y, m)).toReal = (margXYPrefixLE p i1 (x, y, pre)).toReal := by
            rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal, Finset.sum_filter,
              Fintype.sum_prod_type, Finset.sum_eq_single x]
            · rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
              · exact Finset.sum_congr rfl fun m _ => by
                  by_cases h : prefixLE m i1 = pre
                  · simp [h]
                  · have h' : pre ≠ prefixLE m i1 := Ne.symm h; simp [h, h']
              · intro y' _ hy'; exact Finset.sum_eq_zero fun _ _ => by simp [hy'.symm]
              · intro hc; exact absurd (Finset.mem_univ _) hc
            · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ => by simp [hx'.symm]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          have hrew : ∑ m ∈ Finset.univ.filter (fun m => prefixLE m i1 = pre), w₁ (x, y, m) =
              ((margXY p (x, y)).toReal * (margPrefixLE p i1 pre).toReal /
                (margXYPrefixLE p i1 (x, y, pre)).toReal) *
              (∑ m ∈ Finset.univ.filter (fun m => prefixLE m i1 = pre),
                (p (x, y, m)).toReal) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm => ?_
            dsimp [w₁]; rw [(Finset.mem_filter.mp hm).2]; ring
          rw [hrew, hsum_p, div_mul_cancel₀ _ hden]
      exact (Finset.sum_le_sum fun pre _ => hfib pre).trans_eq
        (by rw [← Finset.mul_sum, PMF.sum_toReal, mul_one])
    exact (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hxy x y).trans_eq
      ((Fintype.sum_prod_type _).symm.trans (PMF.sum_toReal _))
  have hw₂_sum : ∑ u : X × Y × Transcript M, w₂ u ≤ 1 := by
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have hxy : ∀ x y, (∑ m : Transcript M, w₂ (x, y, m)) ≤ (margXY p (x, y)).toReal := fun x y => by
      let stopPair : Transcript M → Sigma (fun k : Fin (C + 1) => PrefixLE M k) :=
        fun m => ⟨⟨r_F x y m, Nat.lt_succ_of_le (hr_F_bounds x y m).2⟩,
          prefixLE m ⟨r_F x y m, Nat.lt_succ_of_le (hr_F_bounds x y m).2⟩⟩
      have hstop_iff : ∀ (m : Transcript M) (k : Fin (C + 1)) (pre : PrefixLE M k),
          stopPair m = ⟨k, pre⟩ ↔ r_F x y m = k.val ∧ prefixLE m k = pre := by
        intro m ⟨kv, hk⟩ pre
        constructor
        · intro hs
          have hr : r_F x y m = kv := congrArg (fun s => s.1.val) hs
          refine ⟨hr, ?_⟩
          subst hr
          exact eq_of_heq (Sigma.mk.inj_iff.mp hs).2
        · rintro ⟨hr, hp_eq⟩
          subst hr
          dsimp only [stopPair]
          exact congrArg (Sigma.mk _) hp_eq
      rw [← Finset.sum_fiberwise_of_maps_to (g := stopPair) (fun _ _ => Finset.mem_univ _)]
      have hfib : ∀ sp : Sigma (fun k : Fin (C + 1) => PrefixLE M k),
          (∑ m ∈ Finset.univ.filter (fun m => stopPair m = sp), w₂ (x, y, m)) ≤
          ∑ m ∈ Finset.univ.filter (fun m => stopPair m = sp), (p (x, y, m)).toReal := by
        rintro ⟨k, pre⟩
        by_cases hne_f : (Finset.univ.filter (fun m => stopPair m = ⟨k, pre⟩)).Nonempty
        · obtain ⟨m₀, hm₀⟩ := hne_f
          obtain ⟨hr₀, hpre₀⟩ := (hstop_iff m₀ k pre).mp (Finset.mem_filter.mp hm₀).2
          -- Every `m` with `prefixLE m k = pre` has `r_F x y m = k.val` by `IsFrontier`!
          have hcyl : Finset.univ.filter (fun m => stopPair m = ⟨k, pre⟩) =
              Finset.univ.filter (fun m => prefixLE m k = pre) := by
            ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hstop_iff]
            refine ⟨fun h => h.2, fun hpm => ⟨?_, hpm⟩⟩
            rw [← hr₀]
            refine (hr_F.2 x y m₀ m fun j hj => ?_).symm
            have hjk : j.val ≤ k.val := le_trans hj (le_trans (min_le_left _ _) (le_of_eq hr₀))
            exact (congrFun hpre₀ ⟨j, hjk⟩).trans (congrFun hpm ⟨j, hjk⟩).symm
          rw [hcyl]
          have hp_cyl : ∑ m ∈ Finset.univ.filter (fun m => prefixLE m k = pre),
              (p (x, y, m)).toReal = (margXYPrefixLE p k (x, y, pre)).toReal := by
            rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal, Finset.sum_filter,
              Fintype.sum_prod_type, Finset.sum_eq_single x]
            · rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
              · exact Finset.sum_congr rfl fun m _ => by
                  by_cases h : prefixLE m k = pre
                  · simp [h]
                  · have h' : pre ≠ prefixLE m k := Ne.symm h; simp [h, h']
              · intro y' _ hy'; exact Finset.sum_eq_zero fun _ _ => by simp [hy'.symm]
              · intro hc; exact absurd (Finset.mem_univ _) hc
            · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ => by simp [hx'.symm]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          have hm_cyl : ∑ m ∈ Finset.univ.filter (fun m => prefixLE m k = pre),
              (margM p m).toReal = (margPrefixLE p k pre).toReal := by
            rw [margPrefixLE_eq_map, PMF.map_apply_toReal, Finset.sum_filter]
            simp_rw [margM_apply_toReal, Fintype.sum_prod_type]
            have hswap : (∑ m : Transcript M,
                if prefixLE m k = pre then ∑ x' : X, ∑ y' : Y, (p (x', y', m)).toReal else 0) =
                ∑ x' : X, ∑ y' : Y, ∑ m : Transcript M,
                  if pre = prefixLE m k then (p (x', y', m)).toReal else 0 := by
              calc
                _ = ∑ m : Transcript M, ∑ x' : X, ∑ y' : Y,
                      if pre = prefixLE m k then (p (x', y', m)).toReal else 0 :=
                  Finset.sum_congr rfl fun m _ => by
                    by_cases h : prefixLE m k = pre
                    · simp [h]
                    · have h' : pre ≠ prefixLE m k := Ne.symm h; simp [h, h']
                _ = ∑ x' : X, ∑ m : Transcript M, ∑ y' : Y, _ := Finset.sum_comm
                _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            exact hswap
          rw [hp_cyl]
          by_cases hden : (margPrefixLE p k pre).toReal = 0
          · refine (le_of_eq (Finset.sum_eq_zero fun m hm => ?_)).trans ENNReal.toReal_nonneg
            have hpm := (Finset.mem_filter.mp hm).2
            have hm_sp : m ∈ Finset.univ.filter (fun m => stopPair m = ⟨k, pre⟩) := hcyl ▸ hm
            have hr_m : r_F x y m = k.val :=
              ((hstop_iff m k pre).mp (Finset.mem_filter.mp hm_sp).2).1
            dsimp only [w₂]
            have hk_eq : (⟨r_F x y m, Nat.lt_succ_of_le (hr_F_bounds x y m).2⟩ : Fin (C + 1)) = k :=
              Fin.ext hr_m
            rw [hk_eq, hpm, hden, div_zero]
          · refine le_of_eq ?_
            have hrew : ∑ m ∈ Finset.univ.filter (fun m => prefixLE m k = pre), w₂ (x, y, m) =
                ((margXYPrefixLE p k (x, y, pre)).toReal / (margPrefixLE p k pre).toReal) *
                ∑ m ∈ Finset.univ.filter (fun m => prefixLE m k = pre), (margM p m).toReal := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm => ?_
              have hpm := (Finset.mem_filter.mp hm).2
              have hm_sp : m ∈ Finset.univ.filter (fun m => stopPair m = ⟨k, pre⟩) := hcyl ▸ hm
              have hr_m : r_F x y m = k.val :=
                ((hstop_iff m k pre).mp (Finset.mem_filter.mp hm_sp).2).1
              dsimp only [w₂]
              have hk_eq : (⟨r_F x y m, Nat.lt_succ_of_le (hr_F_bounds x y m).2⟩ :
                  Fin (C + 1)) = k := Fin.ext hr_m
              rw [hk_eq, hpm]; ring
            rw [hrew, hm_cyl, div_mul_cancel₀ _ hden]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne_f]; simp
      refine (Finset.sum_le_sum fun sp _ => hfib sp).trans_eq ?_
      rw [Finset.sum_fiberwise_of_maps_to (g := stopPair) (fun _ _ => Finset.mem_univ _)]
      rw [margXY_eq_map, PMF.map_apply_toReal, Fintype.sum_prod_type, Finset.sum_eq_single x]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
        · simp
        · intro y' _ hy'; exact Finset.sum_eq_zero fun _ _ => by simp [hy'.symm]
        · intro hc; exact absurd (Finset.mem_univ _) hc
      · intro x' _ hx'; exact Finset.sum_eq_zero fun _ _ => by simp [hx'.symm]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    exact (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hxy x y).trans_eq
      ((Fintype.sum_prod_type _).symm.trans (PMF.sum_toReal _))
  -- On `setS ∩ q.support`, `logb 2 (q / p) ≤ 3 * t`, so `max 0 (L_r u)` is bounded by `R0, w₁, w₂`.
  have hqp_log_S : ∀ u ∈ setS g₁ g₂ I Mval K ∩ q.support,
      Real.logb 2 ((q u).toReal / (p u).toReal) ≤ 3 * t := by
    rintro ⟨x, y, m⟩ ⟨hS, hqm⟩
    obtain ⟨hg1, hg2, hqp⟩ := hg x y m hqm
    have hS' : |(Int.ceil (Real.logb 2 (g₁ x m)) : ℝ) + Real.logb 2 (g₂ y m)| ≤ 3 * t := by
      have hKr : 3 * (Mval + K * I) / I = 3 * t := by dsimp [t, M_eff]; ring
      rw [← hKr]; exact hS
    rw [hqp, Real.logb_mul hg1.ne' hg2.ne']
    linarith [Int.le_ceil (Real.logb 2 (g₁ x m)), (abs_le.mp hS').2]
  have hLr_ub_S : ∀ u ∈ setS g₁ g₂ I Mval K ∩ q.support,
      max 0 (L_r u) ≤
        max 0 (Real.logb 2 (((p u).toReal / (margXY p (u.1, u.2.1)).toReal) /
          (margM p u.2.2).toReal)) +
        max 0 (Real.logb 2 (w₁ u / (q u).toReal)) +
        max 0 (Real.logb 2 (w₂ u / (q u).toReal)) + 6 * t := by
    rintro ⟨x, y, m⟩ ⟨hS, hqm⟩
    have hpm := hsupp hqm
    have hq_pos := marg_pos_of_mem_support hqm
    have hp_pos := marg_pos_of_mem_support hpm
    let k : Fin (C + 1) := ⟨r_F x y m, Nat.lt_succ_of_le (hr_F_bounds x y m).2⟩
    have hk_ge1 : 1 ≤ k.val := (hr_F_bounds x y m).1
    have hxy_pos : ∀ j : Fin (C + 1), 0 < (margXYPrefixLE p j (x, y, prefixLE m j)).toReal :=
      fun j => lt_of_lt_of_le hp_pos.1 (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
        (by rw [margXYPrefixLE_eq_map]
            exact PMF.le_map_apply p (fun u => (u.1, u.2.1, prefixLE u.2.2 j)) (x, y, m)))
    have hm_pos : ∀ j : Fin (C + 1), 0 < (margPrefixLE p j (prefixLE m j)).toReal :=
      fun j => lt_of_lt_of_le hp_pos.1 (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
        (by rw [margPrefixLE_eq_map]
            exact PMF.le_map_apply p (fun u => prefixLE u.2.2 j) (x, y, m)))
    have hlt_eq_le : ∀ (i : Fin (C + 1)) (hi : 1 ≤ i.val),
        (margXYPrefixLT p i (x, y, prefixLT m i)).toReal =
          (margXYPrefixLE p ⟨i.val - 1, by omega⟩ (x, y, prefixLE m ⟨i.val - 1, by omega⟩)).toReal ∧
        (margPrefixLT p i (prefixLT m i)).toReal =
          (margPrefixLE p ⟨i.val - 1, by omega⟩ (prefixLE m ⟨i.val - 1, by omega⟩)).toReal := by
      intro i hi
      let i0 : Fin (C + 1) := ⟨i.val - 1, by omega⟩
      have hi0_lt : ∀ u : { u : Fin (C + 1) // u.val ≤ i0.val }, u.1.val < i.val :=
        fun u => Nat.lt_of_le_of_lt u.2 (Nat.sub_lt hi Nat.zero_lt_one)
      have hi_le : ∀ u : { u : Fin (C + 1) // u.val < i.val }, u.1.val ≤ i0.val :=
        fun u => Nat.le_sub_one_of_lt u.2
      have hiff : ∀ m' : Transcript M,
          prefixLT m i = prefixLT m' i ↔ prefixLE m i0 = prefixLE m' i0 := fun m' =>
        ⟨fun h => funext fun u => congrFun h ⟨u.1, hi0_lt u⟩,
         fun h => funext fun u => congrFun h ⟨u.1, hi_le u⟩⟩
      refine ⟨?_, ?_⟩
      · rw [margXYPrefixLT_eq_map, margXYPrefixLE_eq_map, PMF.map_apply_toReal,
        PMF.map_apply_toReal]
        exact Finset.sum_congr rfl fun t _ => by simp only [Prod.mk.injEq, hiff]; rfl
      · rw [margPrefixLT_eq_map, margPrefixLE_eq_map, PMF.map_apply_toReal, PMF.map_apply_toReal]
        exact Finset.sum_congr rfl fun t _ => by simp only [hiff]; rfl
    have htel_log : ∀ (n : ℕ) (hn1 : 1 ≤ n) (hnC : n ≤ C),
        (∑ i : Fin (C + 1), if 2 ≤ i.val ∧ i.val ≤ n then
          Real.logb 2 (condMsgGivenXY p i x y m / condMsgGivenPrefix p i m) else 0) =
        Real.logb 2
          (((margXYPrefixLE p ⟨n, by omega⟩ (x, y, prefixLE m ⟨n, by omega⟩)).toReal /
            (margPrefixLE p ⟨n, by omega⟩ (prefixLE m ⟨n, by omega⟩)).toReal) /
           ((margXYPrefixLE p i1 (x, y, prefixLE m i1)).toReal /
            (margPrefixLE p i1 (prefixLE m i1)).toReal)) := by
      intro n; induction n with
      | zero => intro h; omega
      | succ n ih =>
        intro hn1 hnC
        by_cases hn0 : n = 0
        · subst hn0
          have h0 : (∑ i : Fin (C + 1), if 2 ≤ i.val ∧ i.val ≤ 1 then
              Real.logb 2 (condMsgGivenXY p i x y m / condMsgGivenPrefix p i m) else 0) = 0 :=
            Finset.sum_eq_zero fun i _ => by simp; omega
          rw [h0]
          have hi1_eq : (⟨1, by omega⟩ : Fin (C + 1)) = i1 := rfl
          rw [hi1_eq, div_self (div_pos (hxy_pos i1) (hm_pos i1)).ne', Real.logb_one]
        · have ih' := ih (by omega) (by omega)
          let n1 : Fin (C + 1) := ⟨n + 1, by omega⟩
          let n0 : Fin (C + 1) := ⟨n, by omega⟩
          have hsplit_s : (∑ i : Fin (C + 1), if 2 ≤ i.val ∧ i.val ≤ n + 1 then
              Real.logb 2 (condMsgGivenXY p i x y m / condMsgGivenPrefix p i m) else 0) =
              (∑ i : Fin (C + 1), if 2 ≤ i.val ∧ i.val ≤ n then
                Real.logb 2 (condMsgGivenXY p i x y m / condMsgGivenPrefix p i m) else 0) +
              Real.logb 2 (condMsgGivenXY p n1 x y m / condMsgGivenPrefix p n1 m) := by
            rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ n1)]
            conv_rhs =>
              arg 1
              rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ n1)]
            have hge2 : 2 ≤ n1.val := by dsimp [n1]; omega
            have hle1 : n1.val ≤ n + 1 := by dsimp [n1]; omega
            have hnle : ¬(n1.val ≤ n) := by dsimp [n1]; omega
            simp only [hge2, hle1, hnle, and_self, and_false, ↓reduceIte, add_zero]
            congr 1; refine Finset.sum_congr rfl fun i hi => ?_
            have hne : i.val ≠ n + 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
            have hiff : i.val ≤ n + 1 ↔ i.val ≤ n := by omega
            simp [hiff]
          rw [hsplit_s, ih']
          have hlt_n1 := hlt_eq_le n1 (by dsimp [n1]; omega)
          have hn0_eq : (⟨n1.val - 1, by omega⟩ : Fin (C + 1)) = n0 := Fin.ext (by dsimp [n1, n0])
          have hcxy : condMsgGivenXY p n1 x y m =
              (margXYPrefixLE p n1 (x, y, prefixLE m n1)).toReal /
                (margXYPrefixLE p n0 (x, y, prefixLE m n0)).toReal := by
            simp_rw [condMsgGivenXY_eq_div]; rw [hlt_n1.1, hn0_eq]
          have hcp : condMsgGivenPrefix p n1 m =
              (margPrefixLE p n1 (prefixLE m n1)).toReal /
                (margPrefixLE p n0 (prefixLE m n0)).toReal := by
            simp_rw [condMsgGivenPrefix_eq_div]; rw [hlt_n1.2, hn0_eq]
          rw [hcxy, hcp, ← Real.logb_mul
            (div_pos (div_pos (hxy_pos n0) (hm_pos n0)) (div_pos (hxy_pos i1) (hm_pos i1))).ne'
            (div_pos (div_pos (hxy_pos n1) (hxy_pos n0)) (div_pos (hm_pos n1) (hm_pos n0))).ne']
          congr 1
          have h1 := (hxy_pos n0).ne'; have h2 := (hm_pos n0).ne'
          have h3 := (hxy_pos i1).ne'; have h4 := (hm_pos i1).ne'
          have h5 := (hm_pos n1).ne'
          dsimp only [n1, n0] at h1 h2 h5 ⊢
          field_simp
    have hLr_eq := htel_log (r_F x y m) hk_ge1 (hr_F_bounds x y m).2
    dsimp only [L_r]; rw [hLr_eq]
    set R0 := ((p (x, y, m)).toReal / (margXY p (x, y)).toReal) / (margM p m).toReal
    have hR0_pos : 0 < R0 := div_pos (div_pos hp_pos.1 hp_pos.2.1) hp_pos.2.2.2.2.1
    have hw1_pos : 0 < w₁ (x, y, m) := by
      dsimp [w₁]; exact div_pos (mul_pos (mul_pos hp_pos.2.1 (hm_pos i1)) hp_pos.1) (hxy_pos i1)
    have hw2_pos : 0 < w₂ (x, y, m) := by
      dsimp [w₂]; exact div_pos (mul_pos (hxy_pos k) hp_pos.2.2.2.2.1) (hm_pos k)
    have hprod_id :
        (((margXYPrefixLE p k (x, y, prefixLE m k)).toReal /
          (margPrefixLE p k (prefixLE m k)).toReal) /
         ((margXYPrefixLE p i1 (x, y, prefixLE m i1)).toReal /
          (margPrefixLE p i1 (prefixLE m i1)).toReal)) =
        R0 * (w₁ (x, y, m) / (q (x, y, m)).toReal) * (w₂ (x, y, m) / (q (x, y, m)).toReal) *
          (((q (x, y, m)).toReal / (p (x, y, m)).toReal) *
           ((q (x, y, m)).toReal / (p (x, y, m)).toReal)) := by
      dsimp [R0, w₁, w₂, k]
      have h1 := hp_pos.1.ne'; have h2 := hp_pos.2.1.ne'; have h3 := hp_pos.2.2.2.2.1.ne'
      have h4 := hq_pos.1.ne'; have h5 := (hxy_pos i1).ne'; have h6 := (hm_pos i1).ne'
      have h7 := (hm_pos k).ne'
      field_simp
    change max 0 (Real.logb 2
        (((margXYPrefixLE p k (x, y, prefixLE m k)).toReal /
          (margPrefixLE p k (prefixLE m k)).toReal) /
         ((margXYPrefixLE p i1 (x, y, prefixLE m i1)).toReal /
          (margPrefixLE p i1 (prefixLE m i1)).toReal))) ≤ _
    rw [hprod_id,
      Real.logb_mul (mul_pos (mul_pos hR0_pos (div_pos hw1_pos hq_pos.1))
        (div_pos hw2_pos hq_pos.1)).ne'
        (mul_pos (div_pos hq_pos.1 hp_pos.1) (div_pos hq_pos.1 hp_pos.1)).ne',
      Real.logb_mul (mul_pos hR0_pos (div_pos hw1_pos hq_pos.1)).ne'
        (div_pos hw2_pos hq_pos.1).ne',
      Real.logb_mul hR0_pos.ne' (div_pos hw1_pos hq_pos.1).ne',
      Real.logb_mul (div_pos hq_pos.1 hp_pos.1).ne' (div_pos hq_pos.1 hp_pos.1).ne']
    have hlog_qp := hqp_log_S (x, y, m) ⟨hS, hqm⟩
    refine max_le ?_ ?_
    · linarith [le_max_left 0 (Real.logb 2 R0),
        le_max_left 0 (Real.logb 2 (w₁ (x, y, m) / (q (x, y, m)).toReal)),
        le_max_left 0 (Real.logb 2 (w₂ (x, y, m) / (q (x, y, m)).toReal))]
    · linarith [le_max_right 0 (Real.logb 2 R0),
        le_max_right 0 (Real.logb 2 (w₁ (x, y, m) / (q (x, y, m)).toReal)),
        le_max_right 0 (Real.logb 2 (w₂ (x, y, m) / (q (x, y, m)).toReal))]
  -- Markov's inequality on `H_rᶜ ∩ setS`:
  have hq_HcS : (q.toOuterMeasure (H_rᶜ ∩ setS g₁ g₂ I Mval K)).toReal ≤
      8 * (2 : ℝ) ^ (-10 * t) := by
    have hA_markov : A * (q.toOuterMeasure (H_rᶜ ∩ setS g₁ g₂ I Mval K)).toReal ≤
        ∑ u : X × Y × Transcript M,
          if u ∈ setS g₁ g₂ I Mval K then (q u).toReal * max 0 (L_r u) else 0 := by
      rw [PMF.toOuterMeasure_apply_toReal, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases hS : u ∈ setS g₁ g₂ I Mval K
      · by_cases hHc : u ∈ H_rᶜ
        · have hgt : A < L_r u := not_le.mp (show ¬L_r u ≤ A from hHc)
          have hmem : u ∈ H_rᶜ ∩ setS g₁ g₂ I Mval K := ⟨hHc, hS⟩
          simp only [hmem, hS, ↓reduceIte]
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_max_of_le_right hgt.le)
            ENNReal.toReal_nonneg
        · have hmem : u ∉ H_rᶜ ∩ setS g₁ g₂ I Mval K := fun hc => hHc hc.1
          simp only [hmem, hS, ↓reduceIte, mul_zero]
          exact mul_nonneg ENNReal.toReal_nonneg (le_max_left 0 _)
      · have hmem : u ∉ H_rᶜ ∩ setS g₁ g₂ I Mval K := fun hc => hS hc.2
        simp [hmem, hS]
    have hE_sum : (∑ u : X × Y × Transcript M,
          if u ∈ setS g₁ g₂ I Mval K then (q u).toReal * max 0 (L_r u) else 0) ≤
        8 * M_eff := by
      calc
        _ ≤ ∑ u : X × Y × Transcript M, (q u).toReal *
              (max 0 (Real.logb 2 (((p u).toReal / (margXY p (u.1, u.2.1)).toReal) /
                  (margM p u.2.2).toReal)) +
               max 0 (Real.logb 2 (w₁ u / (q u).toReal)) +
               max 0 (Real.logb 2 (w₂ u / (q u).toReal)) + 6 * t) := by
          refine Finset.sum_le_sum fun u _ => ?_
          by_cases hqu : u ∈ q.support
          · by_cases hS : u ∈ setS g₁ g₂ I Mval K
            · simp only [hS, ↓reduceIte]
              exact mul_le_mul_of_nonneg_left (hLr_ub_S u ⟨hS, hqu⟩) ENNReal.toReal_nonneg
            · simp only [hS, ↓reduceIte]
              refine mul_nonneg ENNReal.toReal_nonneg ?_
              linarith [le_max_left 0 (Real.logb 2 (((p u).toReal /
                  (margXY p (u.1, u.2.1)).toReal) / (margM p u.2.2).toReal)),
                le_max_left 0 (Real.logb 2 (w₁ u / (q u).toReal)),
                le_max_left 0 (Real.logb 2 (w₂ u / (q u).toReal))]
          · have hq0 : (q u).toReal = 0 := by
              rw [(q.apply_eq_zero_iff _).mpr hqu, ENNReal.toReal_zero]
            simp [hq0]
        _ = (∑ u, (q u).toReal * max 0 (Real.logb 2 (((p u).toReal /
                (margXY p (u.1, u.2.1)).toReal) / (margM p u.2.2).toReal))) +
            (∑ u, (q u).toReal * max 0 (Real.logb 2 (w₁ u / (q u).toReal))) +
            (∑ u, (q u).toReal * max 0 (Real.logb 2 (w₂ u / (q u).toReal))) +
            6 * t := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          have hconst : ∑ u : X × Y × Transcript M, (q u).toReal * (6 * t) = 6 * t := by
            rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
          rw [hconst]
        _ ≤ (Mval + Mval / I + 2) + 1 + 1 + 6 * t := by
          have h0 := claim_E_abs_log_mext hI hM
          have h1 := sum_mul_max_logb_le_of_sum_le_one q w₁ hw₁_nn hw₁_sum
          have h2 := sum_mul_max_logb_le_of_sum_le_one q w₂ hw₂_nn hw₂_sum
          linarith
        _ ≤ 8 * M_eff := by
          have ht_le : t ≤ M_eff := by
            dsimp [t]; exact div_le_self (by linarith) hI
          have hMI_le : Mval / I ≤ t := by
            dsimp [t, M_eff]; exact div_le_div_of_nonneg_right (by nlinarith) hI_pos.le
          have hKI : 20 ≤ K * I := by nlinarith
          dsimp [M_eff] at *; linarith
    have hle_div : (q.toOuterMeasure (H_rᶜ ∩ setS g₁ g₂ I Mval K)).toReal ≤ (8 * M_eff) / A := by
      rw [le_div_iff₀ hA_pos]; linarith [hA_markov, hE_sum]
    refine hle_div.trans_eq ?_
    dsimp [A]
    have hMe_ne : M_eff ≠ 0 := by linarith
    rw [show (8 * M_eff) / (M_eff * (2 : ℝ) ^ (10 * t)) =
        8 * ((2 : ℝ) ^ (10 * t))⁻¹ by field_simp [hMe_ne],
      ← Real.rpow_neg (by norm_num), show -(10 * t) = -10 * t by ring]
  -- Combine `F ∩ setS ⊆ (F ∩ H_r ∩ setS) ∪ (H_rᶜ ∩ setS)`!
  have hsub_tot : F ∩ setS g₁ g₂ I Mval K ⊆
      (F ∩ H_r ∩ setS g₁ g₂ I Mval K) ∪ (H_rᶜ ∩ setS g₁ g₂ I Mval K) := by
    intro u ⟨hF, hS⟩
    by_cases hH : u ∈ H_r
    · exact Or.inl ⟨⟨hF, hH⟩, hS⟩
    · exact Or.inr ⟨hH, hS⟩
  have hmono : (q.toOuterMeasure (F ∩ setS g₁ g₂ I Mval K)).toReal ≤
      (q.toOuterMeasure ((F ∩ H_r ∩ setS g₁ g₂ I Mval K) ∪
        (H_rᶜ ∩ setS g₁ g₂ I Mval K))).toReal :=
    ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (q.toOuterMeasure.mono hsub_tot)
  have hunion : (q.toOuterMeasure ((F ∩ H_r ∩ setS g₁ g₂ I Mval K) ∪
        (H_rᶜ ∩ setS g₁ g₂ I Mval K))).toReal ≤
      (q.toOuterMeasure (F ∩ H_r ∩ setS g₁ g₂ I Mval K)).toReal +
      (q.toOuterMeasure (H_rᶜ ∩ setS g₁ g₂ I Mval K)).toReal := by
    simp_rw [PMF.toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases h1 : u ∈ F ∩ H_r ∩ setS g₁ g₂ I Mval K <;>
      by_cases h2 : u ∈ H_rᶜ ∩ setS g₁ g₂ I Mval K <;>
      simp only [Set.mem_union, h1, h2, or_self, or_true, true_or, ↓reduceIte] <;>
      linarith [ENNReal.toReal_nonneg (a := q u)]
  change (q.toOuterMeasure (F ∩ setS g₁ g₂ I Mval K)).toReal ≤ 10 * (2 : ℝ) ^ (-10 * t)
  linarith [hmono, hunion, hq_FHS, hq_HcS]

end SimExternalDefs

section SimExternalDefsAPI

theorem extFront_eq {X Y : Type*} {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (β : ℝ) (ℓ : Fin (C + 1))
    (x : X) (y : Y) (m : Transcript M) :
    extFront p β ℓ x y m = min (extFrontA p β ℓ x m) (extFrontB p β ℓ y m) := rfl

@[simp] theorem extChainPt_zero {X Y : Type*} {C : ℕ} {M : Fin (C + 1) → Type}
    [∀ j, Fintype (M j)] (p : PMF (X × Y × Transcript M)) (β : ℝ)
    (x : X) (y : Y) (m : Transcript M) :
    extChainPt p β x y m 0 = min 1 C := rfl

@[simp] theorem extChainPt_succ {X Y : Type*} {C : ℕ} {M : Fin (C + 1) → Type}
    [∀ j, Fintype (M j)] (p : PMF (X × Y × Transcript M)) (β : ℝ)
    (x : X) (y : Y) (m : Transcript M) (j : ℕ) :
    extChainPt p β x y m (j + 1) =
      let cur := extChainPt p β x y m j
      if h : cur < C then extFront p β ⟨cur, Nat.lt_succ_of_lt h⟩ x y m else C := rfl

@[simp] theorem step3ChainRec_zero (s : ℕ) (P_step W : ℕ → ℝ) (j : ℕ) :
    step3ChainRec s P_step W 0 j = if s ≤ j then 1 else 0 := rfl

@[simp] theorem step3ChainRec_succ (s : ℕ) (P_step W : ℕ → ℝ) (n j : ℕ) :
    step3ChainRec s P_step W (n + 1) j =
      if s ≤ j then 1
      else (1 - W j) * step3ChainRec s P_step W n j +
        P_step j * step3ChainRec s P_step W n (j + 1) := rfl

end SimExternalDefsAPI

end Papers.arxiv_2312_03076
