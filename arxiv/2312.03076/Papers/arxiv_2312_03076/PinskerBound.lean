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
public import Papers.arxiv_2312_03076.MarginalInfoBounds
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pinsker $\ell_1$ Bound on Message Distributions (`eqn:pinskerbound-1`)

Formalizes the Pinsker $\ell_1$ bound (`consequences.tex:281`, `eqn:pinskerbound-1`):
$$\mathbb{E}_{q(xym)}\Big[\sum_{i = 2}^C \|p(m_i \mid x m_{< i}) - p(m_i \mid y m_{< i})\|_1\Big]
  \le 8 \sqrt{C \cdot \mathsf{M}}.$$
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section PinskerBound

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Conditional distribution $p(m_i \mid x, m_{<i})$ as a `PMF (M i)` when `p(x, m_{<i}) > 0`. -/
private noncomputable def condMsgPMFX {r : ℕ} {M : Fin (r + 1) → Type*} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (i : Fin (r + 1)) (x : X) (m : Transcript M)
    (hpos : 0 < (margXPrefixLT p i (x, prefixLT m i)).toReal) : PMF (M i) := by
  classical
  refine PMF.ofFintype (fun v => ENNReal.ofReal (condMsgGivenX p i x (Function.update m i v))) ?_
  have hreal : ∑ v : M i, condMsgGivenX p i x (Function.update m i v) = 1 := by
    have hlt_eq : ∀ v : M i, prefixLT (Function.update m i v) i = prefixLT m i :=
      fun v => funext fun j => by
        have : j.1 ≠ i := by intro h; have := congrArg Fin.val h; have := j.2; omega
        simp [prefixLT_apply, Function.update, this]
    simp_rw [condMsgGivenX_eq_div, hlt_eq]
    rw [← Finset.sum_div, div_eq_one_iff_eq hpos.ne']
    have hm1 : ∀ v : M i, (margXPrefixLE p i (x, prefixLE (Function.update m i v) i)).toReal =
        ∑ t : X × Y × Transcript M,
          if (x, prefixLE (Function.update m i v) i) =
            (t.1, prefixLE t.2.2 i) then (p t).toReal else 0 :=
      fun v => by rw [margXPrefixLE_eq_map, PMF.map_apply_toReal]
    simp_rw [hm1]
    rw [Finset.sum_comm, margXPrefixLT_eq_map, PMF.map_apply_toReal]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hpre : (x, prefixLT m i) = (t.1, prefixLT t.2.2 i)
    · rw [Finset.sum_eq_single (t.2.2 i)]
      · have heq1 : (x, prefixLE (Function.update m i (t.2.2 i)) i) = (t.1, prefixLE t.2.2 i) := by
          simp only [Prod.mk.injEq] at hpre ⊢
          refine ⟨hpre.1, funext fun j => ?_⟩
          by_cases hj : j.1 = i
          · rcases j with ⟨j1, hj1⟩; dsimp only at hj; subst hj; simp [prefixLE_apply]
          · have hj_lt : j.1.val < i.val := by
              have := j.2; have : j.1.val ≠ i.val := fun h => hj (Fin.ext h); omega
            simpa [prefixLE_apply, prefixLT_apply, Function.update, hj] using congrFun hpre.2 ⟨j.1,
              hj_lt⟩
        simp [hpre, heq1]
      · intro v _ hv
        have hne : (x, prefixLE (Function.update m i v) i) ≠ (t.1, prefixLE t.2.2 i) := by
          intro heq; simp only [Prod.mk.injEq] at heq
          have h := congrFun heq.2 ⟨i, le_rfl⟩
          simp only [prefixLE_apply, Function.update_self] at h
          exact hv h
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hpre, ↓reduceIte]
      refine Finset.sum_eq_zero fun v _ => ?_
      have hne : (x, prefixLE (Function.update m i v) i) ≠ (t.1, prefixLE t.2.2 i) := by
        intro heq; apply hpre; simp only [Prod.mk.injEq] at heq ⊢
        refine ⟨heq.1, funext fun j => ?_⟩
        have hj_ne : j.1 ≠ i := by intro h; have := congrArg Fin.val h; have := j.2; omega
        simpa [prefixLE_apply, prefixLT_apply, Function.update, hj_ne] using congrFun heq.2 ⟨j.1,
          le_of_lt j.2⟩
      simp [hne]
  calc
    ∑ v : M i, ENNReal.ofReal (condMsgGivenX p i x (Function.update m i v))
      = ENNReal.ofReal (∑ v : M i, condMsgGivenX p i x (Function.update m i v)) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ =>
          div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).symm
    _ = 1 := by rw [hreal, ENNReal.ofReal_one]

/-- Conditional distribution $p(m_i \mid y, m_{<i})$ as a `PMF (M i)` when `p(y, m_{<i}) > 0`. -/
private noncomputable def condMsgPMFY {r : ℕ} {M : Fin (r + 1) → Type*} [∀ j, Fintype (M j)]
    (p : PMF (X × Y × Transcript M)) (i : Fin (r + 1)) (y : Y) (m : Transcript M)
    (hpos : 0 < (margYPrefixLT p i (y, prefixLT m i)).toReal) : PMF (M i) := by
  classical
  refine PMF.ofFintype (fun v => ENNReal.ofReal (condMsgGivenY p i y (Function.update m i v))) ?_
  have hreal : ∑ v : M i, condMsgGivenY p i y (Function.update m i v) = 1 := by
    have hlt_eq : ∀ v : M i, prefixLT (Function.update m i v) i = prefixLT m i :=
      fun v => funext fun j => by
        have : j.1 ≠ i := by intro h; have := congrArg Fin.val h; have := j.2; omega
        simp [prefixLT_apply, Function.update, this]
    simp_rw [condMsgGivenY_eq_div, hlt_eq]
    rw [← Finset.sum_div, div_eq_one_iff_eq hpos.ne']
    have hm1 : ∀ v : M i, (margYPrefixLE p i (y, prefixLE (Function.update m i v) i)).toReal =
        ∑ t : X × Y × Transcript M,
          if (y, prefixLE (Function.update m i v) i) =
            (t.2.1, prefixLE t.2.2 i) then (p t).toReal else 0 :=
      fun v => by rw [margYPrefixLE_eq_map, PMF.map_apply_toReal]
    simp_rw [hm1]
    rw [Finset.sum_comm, margYPrefixLT_eq_map, PMF.map_apply_toReal]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hpre : (y, prefixLT m i) = (t.2.1, prefixLT t.2.2 i)
    · rw [Finset.sum_eq_single (t.2.2 i)]
      · have heq1 : (y, prefixLE (Function.update m i (t.2.2 i)) i) =
        (t.2.1, prefixLE t.2.2 i) := by
          simp only [Prod.mk.injEq] at hpre ⊢
          refine ⟨hpre.1, funext fun j => ?_⟩
          by_cases hj : j.1 = i
          · rcases j with ⟨j1, hj1⟩; dsimp only at hj; subst hj; simp [prefixLE_apply]
          · have hj_lt : j.1.val < i.val := by
              have := j.2; have : j.1.val ≠ i.val := fun h => hj (Fin.ext h); omega
            simpa [prefixLE_apply, prefixLT_apply, Function.update, hj] using congrFun hpre.2 ⟨j.1,
              hj_lt⟩
        simp [hpre, heq1]
      · intro v _ hv
        have hne : (y, prefixLE (Function.update m i v) i) ≠ (t.2.1, prefixLE t.2.2 i) := by
          intro heq; simp only [Prod.mk.injEq] at heq
          have h := congrFun heq.2 ⟨i, le_rfl⟩
          simp only [prefixLE_apply, Function.update_self] at h
          exact hv h
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hpre, ↓reduceIte]
      refine Finset.sum_eq_zero fun v _ => ?_
      have hne : (y, prefixLE (Function.update m i v) i) ≠ (t.2.1, prefixLE t.2.2 i) := by
        intro heq; apply hpre; simp only [Prod.mk.injEq] at heq ⊢
        refine ⟨heq.1, funext fun j => ?_⟩
        have hj_ne : j.1 ≠ i := by intro h; have := congrArg Fin.val h; have := j.2; omega
        simpa [prefixLE_apply, prefixLT_apply, Function.update, hj_ne] using congrFun heq.2 ⟨j.1,
          le_of_lt j.2⟩
      simp [hne]
  calc
    ∑ v : M i, ENNReal.ofReal (condMsgGivenY p i y (Function.update m i v))
      = ENNReal.ofReal (∑ v : M i, condMsgGivenY p i y (Function.update m i v)) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ =>
          div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).symm
    _ = 1 := by rw [hreal, ENNReal.ofReal_one]

/-- Conditional distribution $q(m_i \mid x, y, m_{<i})$ as a `PMF (M i)` when `q(x, y, m_{<i}) > 0`.
-/
private noncomputable def condMsgPMFXY {r : ℕ} {M : Fin (r + 1) → Type*} [∀ j, Fintype (M j)]
    (q : PMF (X × Y × Transcript M)) (i : Fin (r + 1)) (x : X) (y : Y) (m : Transcript M)
    (hpos : 0 < (margXYPrefixLT q i (x, y, prefixLT m i)).toReal) : PMF (M i) := by
  classical
  refine PMF.ofFintype (fun v => ENNReal.ofReal (condMsgGivenXY q i x y (Function.update m i v))) ?_
  have hreal : ∑ v : M i, condMsgGivenXY q i x y (Function.update m i v) = 1 := by
    have hlt_eq : ∀ v : M i, prefixLT (Function.update m i v) i = prefixLT m i :=
      fun v => funext fun j => by
        have : j.1 ≠ i := by intro h; have := congrArg Fin.val h; have := j.2; omega
        simp [prefixLT_apply, Function.update, this]
    simp_rw [condMsgGivenXY_eq_div, hlt_eq]
    rw [← Finset.sum_div, div_eq_one_iff_eq hpos.ne']
    have hm1 : ∀ v : M i, (margXYPrefixLE q i (x, y, prefixLE (Function.update m i v) i)).toReal =
        ∑ t : X × Y × Transcript M,
          if (x, y, prefixLE (Function.update m i v) i) =
            (t.1, t.2.1, prefixLE t.2.2 i) then (q t).toReal else 0 :=
      fun v => by rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
    simp_rw [hm1]
    rw [Finset.sum_comm, margXYPrefixLT_eq_map, PMF.map_apply_toReal]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hpre : (x, y, prefixLT m i) = (t.1, t.2.1, prefixLT t.2.2 i)
    · rw [Finset.sum_eq_single (t.2.2 i)]
      · have heq1 : (x, y, prefixLE (Function.update m i (t.2.2 i)) i) =
        (t.1, t.2.1, prefixLE t.2.2 i) := by
          simp only [Prod.mk.injEq] at hpre ⊢
          refine ⟨hpre.1, hpre.2.1, funext fun j => ?_⟩
          by_cases hj : j.1 = i
          · rcases j with ⟨j1, hj1⟩; dsimp only at hj; subst hj; simp [prefixLE_apply]
          · have hj_lt : j.1.val < i.val := by
              have := j.2; have : j.1.val ≠ i.val := fun h => hj (Fin.ext h); omega
            simpa [prefixLE_apply, prefixLT_apply, Function.update,
              hj] using congrFun hpre.2.2 ⟨j.1, hj_lt⟩
        simp [hpre, heq1]
      · intro v _ hv
        have hne : (x, y, prefixLE (Function.update m i v) i) ≠ (t.1, t.2.1, prefixLE t.2.2 i) := by
          intro heq; simp only [Prod.mk.injEq] at heq
          have h := congrFun heq.2.2 ⟨i, le_rfl⟩
          simp only [prefixLE_apply, Function.update_self] at h
          exact hv h
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hpre, ↓reduceIte]
      refine Finset.sum_eq_zero fun v _ => ?_
      have hne : (x, y, prefixLE (Function.update m i v) i) ≠ (t.1, t.2.1, prefixLE t.2.2 i) := by
        intro heq; apply hpre; simp only [Prod.mk.injEq] at heq ⊢
        refine ⟨heq.1, heq.2.1, funext fun j => ?_⟩
        have hj_ne : j.1 ≠ i := by intro h; have := congrArg Fin.val h; have := j.2; omega
        simpa [prefixLE_apply, prefixLT_apply, Function.update, hj_ne] using congrFun heq.2.2 ⟨j.1,
          le_of_lt j.2⟩
      simp [hne]
  calc
    (∑ v : M i, ENNReal.ofReal (condMsgGivenXY q i x y (Function.update m i v))) =
        ENNReal.ofReal (∑ v : M i, condMsgGivenXY q i x y (Function.update m i v)) :=
      (ENNReal.ofReal_sum_of_nonneg fun _ _ =>
        div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).symm
    _ = ENNReal.ofReal 1 := by rw [hreal]
    _ = 1 := ENNReal.ofReal_one

/-- Helper: expected conditional KL divergence over `q` equals the expectation of the pointwise
log-ratio for `condMsgGivenXY / condMsgGivenX`. -/
private theorem sum_q_kl_condMsgX {C : ℕ} {M : Fin (C + 1) → Type*} [∀ j, Fintype (M j)]
    {p q : PMF (X × Y × Transcript M)} (_hsupp : q.support ⊆ p.support) (i : Fin (C + 1)) :
    (∑ t : X × Y × Transcript M, (q t).toReal *
      (∑ v : M i, condMsgGivenXY q i t.1 t.2.1 (Function.update t.2.2 i v) *
        Real.logb 2 (condMsgGivenXY q i t.1 t.2.1 (Function.update t.2.2 i v) /
          condMsgGivenX p i t.1 (Function.update t.2.2 i v)))) =
    ∑ t : X × Y × Transcript M, (q t).toReal *
      Real.logb 2 (condMsgGivenXY q i t.1 t.2.1 t.2.2 / condMsgGivenX p i t.1 t.2.2) := by
  classical
  -- Both sides depend only on `(t.1, t.2.1, prefixLT t.2.2 i)` and `t.2.2 i`: group by fiber `u`!
  let proj : X × Y × Transcript M → X × Y × PrefixLT M i := fun t => (t.1, t.2.1, prefixLT t.2.2 i)
  have hdep_xy : ∀ (t₁ t₂ : X × Y × Transcript M) (v : M i), proj t₁ = proj t₂ →
      condMsgGivenXY q i t₁.1 t₁.2.1 (Function.update t₁.2.2 i v) =
      condMsgGivenXY q i t₂.1 t₂.2.1 (Function.update t₂.2.2 i v) := by
    intro t₁ t₂ v h; simp only [proj, Prod.mk.injEq] at h
    rcases h with ⟨h1, h2, h3⟩
    have hle : prefixLE (Function.update t₁.2.2 i v) i = prefixLE (Function.update t₂.2.2 i v) i :=
      funext fun j => by
        by_cases hj : j.1 = i
        · rcases j with ⟨j1, hj1⟩; dsimp only at hj; subst hj; simp [prefixLE_apply]
        · have hj_lt : j.1.val < i.val := by
            have := j.2; have : j.1.val ≠ i.val := fun h' => hj (Fin.ext h'); omega
          simpa [prefixLE_apply, prefixLT_apply, Function.update, hj] using congrFun h3 ⟨j.1, hj_lt⟩
    have hlt : prefixLT (Function.update t₁.2.2 i v) i = prefixLT (Function.update t₂.2.2 i v) i :=
      funext fun j => by
        have hj_ne : j.1 ≠ i := by intro h'; have := congrArg Fin.val h'; have := j.2; omega
        simpa [prefixLT_apply, Function.update, hj_ne] using congrFun h3 j
    simp only [condMsgGivenXY_eq_div, h1, h2, hle, hlt]
  have hdep_x : ∀ (t₁ t₂ : X × Y × Transcript M) (v : M i), proj t₁ = proj t₂ →
      condMsgGivenX p i t₁.1 (Function.update t₁.2.2 i v) =
      condMsgGivenX p i t₂.1 (Function.update t₂.2.2 i v) := by
    intro t₁ t₂ v h; simp only [proj, Prod.mk.injEq] at h
    rcases h with ⟨h1, _, h3⟩
    have hle : prefixLE (Function.update t₁.2.2 i v) i = prefixLE (Function.update t₂.2.2 i v) i :=
      funext fun j => by
        by_cases hj : j.1 = i
        · rcases j with ⟨j1, hj1⟩; dsimp only at hj; subst hj; simp [prefixLE_apply]
        · have hj_lt : j.1.val < i.val := by
            have := j.2; have : j.1.val ≠ i.val := fun h' => hj (Fin.ext h'); omega
          simpa [prefixLE_apply, prefixLT_apply, Function.update, hj] using congrFun h3 ⟨j.1, hj_lt⟩
    have hlt : prefixLT (Function.update t₁.2.2 i v) i = prefixLT (Function.update t₂.2.2 i v) i :=
      funext fun j => by
        have hj_ne : j.1 ≠ i := by intro h'; have := congrArg Fin.val h'; have := j.2; omega
        simpa [prefixLT_apply, Function.update, hj_ne] using congrFun h3 j
    simp only [condMsgGivenX_eq_div, h1, hle, hlt]
  -- Partition both sums over `u : X × Y × PrefixLT M i` and `v : M i`.
  rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t :=
    Finset.univ) (fun _ _ => Finset.mem_univ _),
    ← Finset.sum_fiberwise_of_maps_to (g := proj) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hfib : (Finset.univ.filter fun t : X × Y × Transcript M => proj t = u).Nonempty
  · obtain ⟨t₀, ht₀⟩ := hfib
    have ht₀_eq : proj t₀ = u := (Finset.mem_filter.mp ht₀).2
    -- Rewrite LHS fiber sum using `t₀`.
    have hL : (∑ t ∈ Finset.univ.filter (fun t => proj t = u), (q t).toReal *
        (∑ v : M i, condMsgGivenXY q i t.1 t.2.1 (Function.update t.2.2 i v) *
          Real.logb 2 (condMsgGivenXY q i t.1 t.2.1 (Function.update t.2.2 i v) /
            condMsgGivenX p i t.1 (Function.update t.2.2 i v)))) =
        (margXYPrefixLT q i u).toReal *
          ∑ v : M i, condMsgGivenXY q i t₀.1 t₀.2.1 (Function.update t₀.2.2 i v) *
            Real.logb 2 (condMsgGivenXY q i t₀.1 t₀.2.1 (Function.update t₀.2.2 i v) /
              condMsgGivenX p i t₀.1 (Function.update t₀.2.2 i v)) := by
      have hcongr : ∀ t ∈ Finset.univ.filter (fun t => proj t = u),
          (∑ v : M i, condMsgGivenXY q i t.1 t.2.1 (Function.update t.2.2 i v) *
            Real.logb 2 (condMsgGivenXY q i t.1 t.2.1 (Function.update t.2.2 i v) /
              condMsgGivenX p i t.1 (Function.update t.2.2 i v))) =
          ∑ v : M i, condMsgGivenXY q i t₀.1 t₀.2.1 (Function.update t₀.2.2 i v) *
            Real.logb 2 (condMsgGivenXY q i t₀.1 t₀.2.1 (Function.update t₀.2.2 i v) /
              condMsgGivenX p i t₀.1 (Function.update t₀.2.2 i v)) := fun t ht => by
        have hproj : proj t = proj t₀ := (Finset.mem_filter.mp ht).2.trans ht₀_eq.symm
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hdep_xy t t₀ v hproj, hdep_x t t₀ v hproj]
      rw [Finset.sum_congr rfl fun t ht => by rw [hcongr t ht]]
      rw [← Finset.sum_mul]
      congr 1
      rw [margXYPrefixLT_eq_map, PMF.map_apply_toReal, Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => by
        by_cases h : proj t = u
        · simp [proj, h]
        · have hne : u ≠ proj t := fun hc => h hc.symm
          simp [proj, h, hne]
    -- Rewrite RHS fiber sum by sub-filtering by `t.2.2 i = v`.
    have hR : (∑ t ∈ Finset.univ.filter (fun t => proj t = u), (q t).toReal *
        Real.logb 2 (condMsgGivenXY q i t.1 t.2.1 t.2.2 / condMsgGivenX p i t.1 t.2.2)) =
        (margXYPrefixLT q i u).toReal *
          ∑ v : M i, condMsgGivenXY q i t₀.1 t₀.2.1 (Function.update t₀.2.2 i v) *
            Real.logb 2 (condMsgGivenXY q i t₀.1 t₀.2.1 (Function.update t₀.2.2 i v) /
              condMsgGivenX p i t₀.1 (Function.update t₀.2.2 i v)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : X × Y × Transcript M => t.2.2 i)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hcongr : ∀ t ∈ (Finset.univ.filter (fun t => proj t = u)).filter (fun t => t.2.2 i = v),
          Real.logb 2 (condMsgGivenXY q i t.1 t.2.1 t.2.2 / condMsgGivenX p i t.1 t.2.2) =
          Real.logb 2 (condMsgGivenXY q i t₀.1 t₀.2.1 (Function.update t₀.2.2 i v) /
            condMsgGivenX p i t₀.1 (Function.update t₀.2.2 i v)) := fun t ht => by
        have ht1 : proj t = proj t₀ :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.trans ht₀_eq.symm
        have ht2 : t.2.2 i = v := (Finset.mem_filter.mp ht).2
        have hupd : Function.update t.2.2 i v = t.2.2 := by rw [← ht2, Function.update_eq_self]
        rw [← hupd, hdep_xy t t₀ v ht1, hdep_x t t₀ v ht1]
      rw [Finset.sum_congr rfl fun t ht => by rw [hcongr t ht]]
      rw [← Finset.sum_mul, ← mul_assoc]
      by_cases hu0 : (margXYPrefixLT q i u).toReal = 0
      · have hq0 : ∀ t ∈ (Finset.univ.filter (fun t => proj t = u)).filter (fun t => t.2.2 i = v),
            (q t).toReal = 0 := fun t ht => by
          by_contra hne
          have hmem : t ∈ q.support := (pmf_toReal_pos_iff q _).mp
            (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne))
          have hle : (q t).toReal ≤ (margXYPrefixLT q i u).toReal := by
            have hp_eq : proj t = u := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
            rw [margXYPrefixLT_eq_map, PMF.map_apply_toReal]
            exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
              (Finset.mem_univ t)).trans' (by simp [proj, hp_eq])
          linarith [(pmf_toReal_pos_iff q _).mpr hmem]
        rw [Finset.sum_eq_zero hq0, zero_mul, hu0, zero_mul, zero_mul]
      · congr 1
        have hpre_eq : (t₀.1, t₀.2.1, prefixLT (Function.update t₀.2.2 i v) i) = u := by
          rw [← ht₀_eq]; simp only [proj, Prod.mk.injEq, true_and]
          funext j; have : j.1 ≠ i := by intro h; have := congrArg Fin.val h; have := j.2; omega
          simp [prefixLT_apply, Function.update, this]
        simp_rw [condMsgGivenXY_eq_div]
        rw [show prefixLT (Function.update t₀.2.2 i v) i = u.2.2 from by
          have := congrArg (fun z => z.2.2) hpre_eq; exact this]
        have hu_eq : (t₀.1, t₀.2.1, u.2.2) = u := by
          have := hpre_eq; simpa [show prefixLT (Function.update t₀.2.2 i v) i = u.2.2 from
            congrArg (fun z => z.2.2) hpre_eq] using this
        rw [hu_eq, mul_div_cancel₀ _ hu0]
        rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hiff : ((t₀.1, t₀.2.1, prefixLE (Function.update t₀.2.2 i v) i) =
            (t.1, t.2.1, prefixLE t.2.2 i)) ↔ (proj t = u ∧ t.2.2 i = v) := by
          simp only [proj, Prod.mk.injEq]
          constructor
          · rintro ⟨h1, h2, h3⟩
            have hv : t.2.2 i = v := by
              have := congrFun h3 ⟨i, le_rfl⟩; simpa [prefixLE_apply] using this.symm
            have hlt : prefixLT t.2.2 i = u.2.2 := by
              rw [← (show prefixLT t₀.2.2 i = u.2.2 from congrArg (fun z => z.2.2) ht₀_eq)]
              funext j
              have hj_ne : j.1 ≠ i := by intro h; have := congrArg Fin.val h; have := j.2; omega
              have := congrFun h3 ⟨j.1, le_of_lt j.2⟩
              simpa [prefixLE_apply, prefixLT_apply, Function.update, hj_ne] using this.symm
            have hx : t.1 = u.1 := h1.symm.trans (congrArg Prod.fst ht₀_eq)
            have hy : t.2.1 = u.2.1 := h2.symm.trans (congrArg (fun z => z.2.1) ht₀_eq)
            exact ⟨Prod.ext hx (Prod.ext hy hlt), hv⟩
          · rintro ⟨hproj, hv⟩
            have hx : t.1 = u.1 := congrArg Prod.fst hproj
            have hy : t.2.1 = u.2.1 := congrArg (fun z => z.2.1) hproj
            have hlt : prefixLT t.2.2 i = u.2.2 := congrArg (fun z => z.2.2) hproj
            have hx0 : t₀.1 = t.1 := (congrArg Prod.fst ht₀_eq).trans hx.symm
            have hy0 : t₀.2.1 = t.2.1 := (congrArg (fun z => z.2.1) ht₀_eq).trans hy.symm
            refine ⟨hx0, hy0, funext fun j => ?_⟩
            by_cases hj : j.1 = i
            · rcases j with ⟨j1, hj1⟩; dsimp only at hj; subst hj; simp [prefixLE_apply, hv]
            · have hj_lt : j.1.val < i.val := by
                have := j.2; have : j.1.val ≠ i.val := fun h => hj (Fin.ext h); omega
              have hlt0 : prefixLT t₀.2.2 i = prefixLT t.2.2 i :=
                (congrArg (fun z => z.2.2) ht₀_eq).trans hlt.symm
              simpa [prefixLE_apply, prefixLT_apply, Function.update, hj] using congrFun hlt0 ⟨j.1,
                hj_lt⟩
        by_cases h1 : proj t = u
        · by_cases h2 : t.2.2 i = v
          · have hc : proj t = u ∧ t.2.2 i = v := ⟨h1, h2⟩
            simp only [h1, h2, hiff.mpr hc, ↓reduceIte]
          · have hnc : ¬(proj t = u ∧ t.2.2 i = v) := fun hc => h2 hc.2
            simp only [h1, h2, mt hiff.mp hnc, ↓reduceIte]
        · have hnc : ¬(proj t = u ∧ t.2.2 i = v) := fun hc => h1 hc.1
          simp only [h1, mt hiff.mp hnc, ↓reduceIte]
    rw [hL, hR]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hfib]

/-- Symmetric helper for `condMsgGivenY`. -/
private theorem sum_q_kl_condMsgY {C : ℕ} {M : Fin (C + 1) → Type*} [∀ j, Fintype (M j)]
    {p q : PMF (X × Y × Transcript M)} (hsupp : q.support ⊆ p.support) (i : Fin (C + 1)) :
    (∑ t : X × Y × Transcript M, (q t).toReal *
      (∑ v : M i, condMsgGivenXY q i t.1 t.2.1 (Function.update t.2.2 i v) *
        Real.logb 2 (condMsgGivenXY q i t.1 t.2.1 (Function.update t.2.2 i v) /
          condMsgGivenY p i t.2.1 (Function.update t.2.2 i v)))) =
    ∑ t : X × Y × Transcript M, (q t).toReal *
      Real.logb 2 (condMsgGivenXY q i t.1 t.2.1 t.2.2 / condMsgGivenY p i t.2.1 t.2.2) := by
  classical
  -- Reduce to `sum_q_kl_condMsgX` by swapping `X` and `Y`!
  let sw : X × Y × Transcript M ≃ Y × X × Transcript M :=
    { toFun := fun t => (t.2.1, t.1, t.2.2)
      invFun := fun t => (t.2.1, t.1, t.2.2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let q' : PMF (Y × X × Transcript M) := q.map sw
  let p' : PMF (Y × X × Transcript M) := p.map sw
  have hsupp' : q'.support ⊆ p'.support := by
    intro t ht; rw [PMF.mem_support_map_iff] at ht ⊢
    obtain ⟨s, hs, rfl⟩ := ht; exact ⟨s, hsupp hs, rfl⟩
  have hmain := sum_q_kl_condMsgX (p := p') (q := q') hsupp' i
  have hmap_q : ∀ t, q' (sw t) = q t := fun t => by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single t]
    · simp [sw]
    · intro s _ hs; simp [show sw t ≠ sw s from fun h => hs (sw.injective h.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hxy : ∀ x y m, condMsgGivenXY q' i y x m = condMsgGivenXY q i x y m := fun x y m => by
    simp_rw [condMsgGivenXY_eq_div]
    have h1 : margXYPrefixLE q' i (y, x, prefixLE m i) =
      margXYPrefixLE q i (x, y, prefixLE m i) := by
      rw [margXYPrefixLE_eq_map, margXYPrefixLE_eq_map, PMF.map_apply, PMF.map_apply, tsum_fintype,
        tsum_fintype,
        ← Equiv.sum_comp sw]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hmap_q t]
      have hiff : ((y, x, prefixLE m i) = (t.2.1, t.1, prefixLE t.2.2 i)) ↔
          ((x, y, prefixLE m i) = (t.1, t.2.1, prefixLE t.2.2 i)) := by
        simp only [Prod.mk.injEq]; tauto
      by_cases h : (x, y, prefixLE m i) = (t.1, t.2.1, prefixLE t.2.2 i) <;> simp [sw, h, hiff]
    have h2 : margXYPrefixLT q' i (y, x, prefixLT m i) =
      margXYPrefixLT q i (x, y, prefixLT m i) := by
      rw [margXYPrefixLT_eq_map, margXYPrefixLT_eq_map, PMF.map_apply, PMF.map_apply, tsum_fintype,
        tsum_fintype,
        ← Equiv.sum_comp sw]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hmap_q t]
      have hiff : ((y, x, prefixLT m i) = (t.2.1, t.1, prefixLT t.2.2 i)) ↔
          ((x, y, prefixLT m i) = (t.1, t.2.1, prefixLT t.2.2 i)) := by
        simp only [Prod.mk.injEq]; tauto
      by_cases h : (x, y, prefixLT m i) = (t.1, t.2.1, prefixLT t.2.2 i) <;> simp [sw, h, hiff]
    rw [h1, h2]
  have hy : ∀ y m, condMsgGivenX p' i y m = condMsgGivenY p i y m := fun y m => by
    simp_rw [condMsgGivenX_eq_div, condMsgGivenY_eq_div]
    have h1 : margXPrefixLE p' i (y, prefixLE m i) = margYPrefixLE p i (y, prefixLE m i) := by
      simp [p', margXPrefixLE_eq_map, margYPrefixLE_eq_map, PMF.map_comp, Function.comp_def, sw]
    have h2 : margXPrefixLT p' i (y, prefixLT m i) = margYPrefixLT p i (y, prefixLT m i) := by
      simp [p', margXPrefixLT_eq_map, margYPrefixLT_eq_map, PMF.map_comp, Function.comp_def, sw]
    rw [h1, h2]
  rw [← Equiv.sum_comp sw, ← Equiv.sum_comp sw] at hmain
  refine Eq.trans ?_ (hmain.trans ?_)
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [hmap_q t]; dsimp only [sw, Equiv.coe_fn_mk]
    congr 1; refine Finset.sum_congr rfl fun v _ => ?_
    rw [hxy, hy]
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [hmap_q t]; dsimp only [sw, Equiv.coe_fn_mk]; rw [hxy, hy]

/-- Private helper: `∑_{i ≥ 2} E_q[log₂(q(m_i|xy m_{<i}) / p(m_i|x m_{<i}))] ≤ 2 * Mval`. -/
private theorem kl_sum_x_le {C : ℕ} {M : Fin (C + 1) → Type*} [∀ j, Fintype (M j)]
    {p q : PMF (X × Y × Transcript M)} {f : X → Y → Bool} {I Mval : ℝ} (hI : 1 ≤ I)
    (hM : marginalInfoDist I q p f ≤ (Mval : EReal)) :
    (∑ i : { i : Fin (C + 1) // 2 ≤ i.val },
      ∑ t : X × Y × Transcript M, (q t).toReal *
        Real.logb 2 (condMsgGivenXY q i.1 t.1 t.2.1 t.2.2 / condMsgGivenX p i.1 t.1 t.2.2)) ≤
      2 * Mval := by
  classical
  have hpt := marginalInfoDist_le_iff.mp hM
  have hsupp : q.support ⊆ p.support := fun ⟨x, y, m⟩ h =>
    (pmf_toReal_pos_iff p _).mp (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (hpt x y m h).1))
  have hcoord_nn : ∀ i : Fin (C + 1),
      0 ≤ ∑ t : X × Y × Transcript M, (q t).toReal *
        Real.logb 2 (condMsgGivenXY q i t.1 t.2.1 t.2.2 / condMsgGivenX p i t.1 t.2.2) := by
    intro i
    rw [← sum_q_kl_condMsgX hsupp i]
    refine Finset.sum_nonneg fun ⟨x, y, m⟩ _ => ?_
    by_cases hmem : (x, y, m) ∈ q.support
    · refine mul_nonneg ENNReal.toReal_nonneg ?_
      have hq_pos : 0 < (margXYPrefixLT q i (x, y, prefixLT m i)).toReal := by
        have h1 := (pmf_toReal_pos_iff q _).mpr hmem
        have hle : (q (x, y, m)).toReal ≤ (margXYPrefixLT q i (x, y, prefixLT m i)).toReal := by
          rw [margXYPrefixLT_eq_map, PMF.map_apply_toReal]
          exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
            (Finset.mem_univ (x, y, m))).trans' (by simp)
        linarith
      have hp_pos : 0 < (margXPrefixLT p i (x, prefixLT m i)).toReal := by
        have h1 := (pmf_toReal_pos_iff p _).mpr (hsupp hmem)
        have hle : (p (x, y, m)).toReal ≤ (margXPrefixLT p i (x, prefixLT m i)).toReal := by
          rw [margXPrefixLT_eq_map, PMF.map_apply_toReal]
          exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
            (Finset.mem_univ (x, y, m))).trans' (by simp)
        linarith
      let a := condMsgPMFXY q i x y m hq_pos
      let b := condMsgPMFX p i x m hp_pos
      have ha_eq : ∀ v, (a v).toReal = condMsgGivenXY q i x y (Function.update m i v) := fun v => by
        dsimp only [a, condMsgPMFXY]
        rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal
          (show 0 ≤ condMsgGivenXY q i x y (Function.update m i v) from
            div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      have hb_eq : ∀ v, (b v).toReal = condMsgGivenX p i x (Function.update m i v) := fun v => by
        dsimp only [b, condMsgPMFX]
        rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal
          (show 0 ≤ condMsgGivenX p i x (Function.update m i v) from
            div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      have hkl := klDivBits_nonneg (a := a) (b := b) fun v hv => by
        have hav := (pmf_toReal_pos_iff a v).mpr hv
        rw [ha_eq] at hav
        have hnum_q : 0 < (margXYPrefixLE q i (x, y,
          prefixLE (Function.update m i v) i)).toReal := by
          simp_rw [condMsgGivenXY_eq_div] at hav
          exact (div_pos_iff.mp hav).resolve_right (fun h => not_lt.mpr ENNReal.toReal_nonneg h.2)
            |>.1
        have hex : ∃ u : X × Y × Transcript M, u ∈ q.support ∧
            (u.1, u.2.1, prefixLE u.2.2 i) = (x, y, prefixLE (Function.update m i v) i) := by
          by_contra hall; push Not at hall
          have : (margXYPrefixLE q i (x, y, prefixLE (Function.update m i v) i)).toReal = 0 := by
            rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
            refine Finset.sum_eq_zero fun u _ => ?_
            split_ifs with hu
            · have h0 : q u = 0 := (q.apply_eq_zero_iff u).mpr (fun h => hall u h hu.symm)
              simp [h0]
            · rfl
          linarith
        obtain ⟨u, huq, hueq⟩ := hex
        have hup := hsupp huq
        have hnum_p : 0 < (margXPrefixLE p i (x, prefixLE (Function.update m i v) i)).toReal := by
          have h1 := (pmf_toReal_pos_iff p _).mpr hup
          have hle : (p u).toReal ≤
            (margXPrefixLE p i (x, prefixLE (Function.update m i v) i)).toReal := by
            rw [margXPrefixLE_eq_map, PMF.map_apply_toReal]
            have hEq : (x, prefixLE (Function.update m i v) i) = (u.1, prefixLE u.2.2 i) := by
              simp only [Prod.mk.injEq] at hueq ⊢; exact ⟨hueq.1.symm, hueq.2.2.symm⟩
            exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
              (Finset.mem_univ u)).trans' (by simp [hEq])
          linarith
        exact (pmf_toReal_pos_iff b v).mp (by
          rw [hb_eq]
          exact div_pos hnum_p (by
            have hlt_eq : prefixLT (Function.update m i v) i = prefixLT m i := funext fun j => by
              have : j.1 ≠ i := by intro h; have := congrArg Fin.val h; have := j.2; omega
              simp [prefixLT_apply, Function.update, this]
            rw [hlt_eq]; exact hp_pos))
      simpa [klDivBits_eq_sum, ha_eq, hb_eq] using hkl
    · rw [(q.apply_eq_zero_iff _).mpr hmem, ENNReal.toReal_zero, zero_mul]
  have hfull_le : (∑ i : Fin (C + 1),
      ∑ t : X × Y × Transcript M, (q t).toReal *
        Real.logb 2 (condMsgGivenXY q i t.1 t.2.1 t.2.2 / condMsgGivenX p i t.1 t.2.2)) ≤
      2 * Mval := by
    rw [Finset.sum_comm]
    have htele : ∀ t ∈ q.support,
        (∑ i : Fin (C + 1),
          Real.logb 2 (condMsgGivenXY q i t.1 t.2.1 t.2.2 / condMsgGivenX p i t.1 t.2.2)) =
        Real.logb 2 (((q t).toReal / (margXY q (t.1, t.2.1)).toReal) /
          ((margXM p (t.1, t.2.2)).toReal / (margX p t.1).toReal)) := by
      intro ⟨x, y, m⟩ hmem
      have hpos := marg_pos_of_mem_support hmem; have hpm := marg_pos_of_mem_support (hsupp hmem)
      have hsub_le : ∀ (j : Fin (C + 1)),
          0 < (margXYPrefixLE q j (x, y, prefixLE m j)).toReal ∧
          0 < (margXYPrefixLT q j (x, y, prefixLT m j)).toReal ∧
          0 < (margXPrefixLE p j (x, prefixLE m j)).toReal ∧
          0 < (margXPrefixLT p j (x, prefixLT m j)).toReal := fun j =>
        ⟨lt_of_lt_of_le hpos.1 (by
          rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
          exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
            (Finset.mem_univ (x, y, m))).trans' (by simp)),
         lt_of_lt_of_le hpos.1 (by
          rw [margXYPrefixLT_eq_map, PMF.map_apply_toReal]
          exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
            (Finset.mem_univ (x, y, m))).trans' (by simp)),
         lt_of_lt_of_le hpm.1 (by
          rw [margXPrefixLE_eq_map, PMF.map_apply_toReal]
          exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
            (Finset.mem_univ (x, y, m))).trans' (by simp)),
         lt_of_lt_of_le hpm.1 (by
          rw [margXPrefixLT_eq_map, PMF.map_apply_toReal]
          exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
            (Finset.mem_univ (x, y, m))).trans' (by simp))⟩
      have hterm : ∀ j : Fin (C + 1),
          Real.logb 2 (condMsgGivenXY q j x y m / condMsgGivenX p j x m) =
          (Real.logb 2 (margXYPrefixLE q j (x, y, prefixLE m j)).toReal -
           Real.logb 2 (margXPrefixLE p j (x, prefixLE m j)).toReal) -
          (Real.logb 2 (margXYPrefixLT q j (x, y, prefixLT m j)).toReal -
           Real.logb 2 (margXPrefixLT p j (x, prefixLT m j)).toReal) := fun j => by
        have hj := hsub_le j; simp_rw [condMsgGivenXY_eq_div, condMsgGivenX_eq_div]
        rw [Real.logb_div (div_pos hj.1 hj.2.1).ne' (div_pos hj.2.2.1 hj.2.2.2).ne',
          Real.logb_div hj.1.ne' hj.2.1.ne', Real.logb_div hj.2.2.1.ne' hj.2.2.2.ne']; ring
      simp_rw [hterm]
      have hsum_tele : ∀ (n : ℕ) (hn : n < C + 1),
          (∑ j ∈ Finset.range (n + 1),
            if h : j < C + 1 then
              (Real.logb 2 (margXYPrefixLE q ⟨j, h⟩ (x, y, prefixLE m ⟨j, h⟩)).toReal -
               Real.logb 2 (margXPrefixLE p ⟨j, h⟩ (x, prefixLE m ⟨j, h⟩)).toReal) -
              (Real.logb 2 (margXYPrefixLT q ⟨j, h⟩ (x, y, prefixLT m ⟨j, h⟩)).toReal -
               Real.logb 2 (margXPrefixLT p ⟨j, h⟩ (x, prefixLT m ⟨j, h⟩)).toReal)
            else 0) =
          (Real.logb 2 (margXYPrefixLE q ⟨n, hn⟩ (x, y, prefixLE m ⟨n, hn⟩)).toReal -
           Real.logb 2 (margXPrefixLE p ⟨n, hn⟩ (x, prefixLE m ⟨n, hn⟩)).toReal) -
          (Real.logb 2 (margXY q (x, y)).toReal - Real.logb 2 (margX p x).toReal) := by
        intro n; induction n with
        | zero =>
          intro hn
          have h0q : (margXYPrefixLT q ⟨0, hn⟩ (x, y, prefixLT m ⟨0, hn⟩)).toReal =
            (margXY q (x, y)).toReal := by
            rw [margXYPrefixLT_eq_map, margXY_eq_map, PMF.map_apply, PMF.map_apply, tsum_fintype,
              tsum_fintype]
            congr 1; refine Finset.sum_congr rfl fun u _ => ?_
            have hiff : ((x, y, prefixLT m ⟨0, hn⟩) = (u.1, u.2.1, prefixLT u.2.2 ⟨0, hn⟩)) ↔
              ((x, y) = (u.1, u.2.1)) := by
              simp only [Prod.mk.injEq]; exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2,
                funext fun k => by have hk := k.2; dsimp at hk; omega⟩⟩
            by_cases h : (x, y) = (u.1, u.2.1)
            · simp only [h, hiff.mpr h, ↓reduceIte]
            · simp only [h, mt hiff.mp h, ↓reduceIte]
          have h0p : (margXPrefixLT p ⟨0, hn⟩ (x, prefixLT m ⟨0, hn⟩)).toReal =
              (margX p x).toReal := by
            rw [margXPrefixLT_eq_map, margX_eq_map, PMF.map_apply, PMF.map_apply, tsum_fintype,
              tsum_fintype]
            congr 1; refine Finset.sum_congr rfl fun u _ => ?_
            have hiff : ((x, prefixLT m ⟨0, hn⟩) = (u.1, prefixLT u.2.2 ⟨0, hn⟩)) ↔ (x = u.1) := by
              simp only [Prod.mk.injEq]; exact ⟨fun h => h.1, fun h => ⟨h,
                funext fun k => by have hk := k.2; dsimp at hk; omega⟩⟩
            by_cases h : (x, prefixLT m ⟨0, hn⟩) = (u.1, prefixLT u.2.2 ⟨0, hn⟩)
            · simp only [h, ↓reduceIte]; simp only [hiff.mp h, ↓reduceIte]
            · simp only [h, mt hiff.mpr h, ↓reduceIte]
          rw [Finset.sum_range_one]; simp only [hn, ↓reduceDIte, h0q, h0p]
        | succ n ih =>
          intro hn; rw [Finset.sum_range_succ, ih (by omega)]; simp only [hn, ↓reduceDIte]
          have hsq : (margXYPrefixLT q ⟨n + 1, hn⟩ (x, y, prefixLT m ⟨n + 1, hn⟩)).toReal =
              (margXYPrefixLE q ⟨n, by omega⟩ (x, y, prefixLE m ⟨n, by omega⟩)).toReal := by
            rw [margXYPrefixLT_eq_map, margXYPrefixLE_eq_map, PMF.map_apply, PMF.map_apply,
              tsum_fintype,
              tsum_fintype]
            congr 1; refine Finset.sum_congr rfl fun u _ => ?_
            have hiff : ((x, y, prefixLT m ⟨n + 1, hn⟩) =
              (u.1, u.2.1, prefixLT u.2.2 ⟨n + 1, hn⟩)) ↔
                ((x, y, prefixLE m ⟨n, by omega⟩) =
                  (u.1, u.2.1, prefixLE u.2.2 ⟨n, by omega⟩)) := by
              simp only [Prod.mk.injEq]; constructor
              · rintro ⟨h1, h2, h3⟩
                exact ⟨h1, h2, funext fun k =>
                  congrFun h3 ⟨k.1, by have hk := k.2; dsimp only at hk ⊢; omega⟩⟩
              · rintro ⟨h1, h2, h3⟩
                exact ⟨h1, h2, funext fun k =>
                  congrFun h3 ⟨k.1, by have hk := k.2; dsimp only at hk ⊢; omega⟩⟩
            by_cases h : (x, y, prefixLT m ⟨n + 1, hn⟩) = (u.1, u.2.1, prefixLT u.2.2 ⟨n + 1, hn⟩)
            · simp [h, hiff.mp h]
            · simp [h, mt hiff.mpr h]
          have hsp : (margXPrefixLT p ⟨n + 1, hn⟩ (x, prefixLT m ⟨n + 1, hn⟩)).toReal =
              (margXPrefixLE p ⟨n, by omega⟩ (x, prefixLE m ⟨n, by omega⟩)).toReal := by
            rw [margXPrefixLT_eq_map, margXPrefixLE_eq_map, PMF.map_apply, PMF.map_apply,
              tsum_fintype,
              tsum_fintype]
            congr 1; refine Finset.sum_congr rfl fun u _ => ?_
            have hiff : ((x, prefixLT m ⟨n + 1, hn⟩) = (u.1, prefixLT u.2.2 ⟨n + 1, hn⟩)) ↔
                ((x, prefixLE m ⟨n, by omega⟩) = (u.1, prefixLE u.2.2 ⟨n, by omega⟩)) := by
              simp only [Prod.mk.injEq]; constructor
              · rintro ⟨h1, h3⟩
                exact ⟨h1, funext fun k =>
                  congrFun h3 ⟨k.1, by have hk := k.2; dsimp only at hk ⊢; omega⟩⟩
              · rintro ⟨h1, h3⟩
                exact ⟨h1, funext fun k =>
                  congrFun h3 ⟨k.1, by have hk := k.2; dsimp only at hk ⊢; omega⟩⟩
            by_cases h : (x, prefixLT m ⟨n + 1, hn⟩) = (u.1, prefixLT u.2.2 ⟨n + 1, hn⟩)
            · simp [h, hiff.mp h]
            · simp [h, mt hiff.mpr h]
          rw [hsq, hsp]; ring
      have hfin : (∑ j : Fin (C + 1),
          ((Real.logb 2 (margXYPrefixLE q j (x, y, prefixLE m j)).toReal -
            Real.logb 2 (margXPrefixLE p j (x, prefixLE m j)).toReal) -
           (Real.logb 2 (margXYPrefixLT q j (x, y, prefixLT m j)).toReal -
            Real.logb 2 (margXPrefixLT p j (x, prefixLT m j)).toReal))) =
          (Real.logb 2 (margXYPrefixLE q ⟨C, Nat.lt_succ_self C⟩ (x, y, prefixLE m ⟨C,
            Nat.lt_succ_self C⟩)).toReal -
           Real.logb 2 (margXPrefixLE p ⟨C, Nat.lt_succ_self C⟩ (x, prefixLE m ⟨C,
             Nat.lt_succ_self C⟩)).toReal) -
          (Real.logb 2 (margXY q (x, y)).toReal - Real.logb 2 (margX p x).toReal) := by
        rw [← hsum_tele C (Nat.lt_succ_self C)]
        symm
        rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < C + 1 then
          (Real.logb 2 (margXYPrefixLE q ⟨j, h⟩ (x, y, prefixLE m ⟨j, h⟩)).toReal -
           Real.logb 2 (margXPrefixLE p ⟨j, h⟩ (x, prefixLE m ⟨j, h⟩)).toReal) -
          (Real.logb 2 (margXYPrefixLT q ⟨j, h⟩ (x, y, prefixLT m ⟨j, h⟩)).toReal -
           Real.logb 2 (margXPrefixLT p ⟨j, h⟩ (x, prefixLT m ⟨j, h⟩)).toReal) else 0)]
        refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]
      rw [hfin]
      have hCq : (margXYPrefixLE q ⟨C, Nat.lt_succ_self C⟩ (x, y, prefixLE m ⟨C,
        Nat.lt_succ_self C⟩)).toReal = (q (x, y, m)).toReal := by
        rw [margXYPrefixLE_eq_map, PMF.map_apply, tsum_fintype, Finset.sum_eq_single (x, y, m)]
        · simp
        · intro u _ hu
          have hne : (x, y, prefixLE m ⟨C, Nat.lt_succ_self C⟩) ≠
            (u.1, u.2.1, prefixLE u.2.2 ⟨C, Nat.lt_succ_self C⟩) := by
            intro h; apply hu; rcases u with ⟨x', y', m'⟩; simp only [Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, hm'⟩
            exact Prod.ext rfl (Prod.ext rfl (funext fun k =>
              (congrFun hm' ⟨k, Nat.le_of_lt_succ k.isLt⟩).symm))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hCp : (margXPrefixLE p ⟨C, Nat.lt_succ_self C⟩ (x, prefixLE m ⟨C,
        Nat.lt_succ_self C⟩)).toReal = (margXM p (x, m)).toReal := by
        rw [margXPrefixLE_eq_map, margXM_eq_map, PMF.map_apply, PMF.map_apply, tsum_fintype,
          tsum_fintype]
        congr 1; refine Finset.sum_congr rfl fun u _ => ?_
        have hiff : ((x, prefixLE m ⟨C, Nat.lt_succ_self C⟩) =
          (u.1, prefixLE u.2.2 ⟨C, Nat.lt_succ_self C⟩)) ↔ ((x, m) = (u.1, u.2.2)) := by
          simp only [Prod.mk.injEq]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, funext fun k => congrFun h2 ⟨k,
            Nat.le_of_lt_succ k.isLt⟩⟩,
            fun ⟨h1, h2⟩ => ⟨h1, funext fun k => by simp [prefixLE_apply, h2]⟩⟩
        by_cases h : (x, m) = (u.1, u.2.2) <;> simp [h, hiff]
      rw [hCq, hCp,
        Real.logb_div (div_pos hpos.1 hpos.2.1).ne' (div_pos hpm.2.2.2.2.2.1 hpm.2.2.1).ne',
        Real.logb_div hpos.1.ne' hpos.2.1.ne', Real.logb_div hpm.2.2.2.2.2.1.ne' hpm.2.2.1.ne']
      ring
    have hrewrite : (∑ t : X × Y × Transcript M, ∑ i : Fin (C + 1), (q t).toReal *
        Real.logb 2 (condMsgGivenXY q i t.1 t.2.1 t.2.2 / condMsgGivenX p i t.1 t.2.2)) =
        ∑ t : X × Y × Transcript M, (q t).toReal *
          Real.logb 2 (((q t).toReal / (margXY q (t.1, t.2.1)).toReal) /
            ((margXM p (t.1, t.2.2)).toReal / (margX p t.1).toReal)) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.mul_sum]
      by_cases hmem : t ∈ q.support
      · rw [htele t hmem]
      · rw [(q.apply_eq_zero_iff t).mpr hmem, ENNReal.toReal_zero, zero_mul, zero_mul]
    rw [hrewrite]
    have h1 := sum_q_logb_condXGivenYM_nonneg hsupp
    have h2 := sum_q_logb_condYGivenXM_nonneg hsupp
    have h3 : 0 ≤ ∑ t : X × Y × Transcript M,
      (q t).toReal * Real.logb 2 ((q t).toReal / (p t).toReal) :=
      klDivBits_nonneg hsupp
    have h4 : 0 ≤ ∑ t : X × Y × Transcript M, (q t).toReal *
        ((-12 * I / deltaConst) * Real.logb 2 |condAdv q f t.2.2|) := by
      refine Finset.sum_nonneg fun ⟨x, y, m⟩ _ => ?_
      by_cases hmem : (x, y, m) ∈ q.support
      · exact mul_nonneg ENNReal.toReal_nonneg
          (mul_nonneg_of_nonpos_of_nonpos (by simp_rw [deltaConst_eq_val]; linarith)
            (Real.logb_nonpos (by norm_num) (abs_nonneg _) (abs_condAdv_le_one q f m)))
      · rw [(q.apply_eq_zero_iff _).mpr hmem, ENNReal.toReal_zero, zero_mul]
    have hall : (∑ t : X × Y × Transcript M, (q t).toReal *
        Real.logb 2 (condXGivenYM q t.1 t.2.1 t.2.2 / condXGivenY (margXY p) t.1 t.2.1)) +
        (∑ t : X × Y × Transcript M, (q t).toReal *
          Real.logb 2 (condYGivenXM q t.1 t.2.1 t.2.2 / condYGivenX (margXY p) t.1 t.2.1)) +
        I * (∑ t : X × Y × Transcript M, (q t).toReal * Real.logb 2 ((q t).toReal / (p t).toReal)) +
        (∑ t : X × Y × Transcript M, (q t).toReal *
          ((-12 * I / deltaConst) * Real.logb 2 |condAdv q f t.2.2|)) ≤ Mval := by
      have hcomb : ∀ t : X × Y × Transcript M, t ∈ q.support →
          Real.logb 2 (condXGivenYM q t.1 t.2.1 t.2.2 / condXGivenY (margXY p) t.1 t.2.1) +
          Real.logb 2 (condYGivenXM q t.1 t.2.1 t.2.2 / condYGivenX (margXY p) t.1 t.2.1) +
          I * Real.logb 2 ((q t).toReal / (p t).toReal) +
          (-12 * I / deltaConst) * Real.logb 2 |condAdv q f t.2.2| ≤ Mval :=
            fun ⟨x, y, m⟩ hmem => by
        obtain ⟨_, ha0, hlog⟩ := hpt x y m hmem
        have hpos := marg_pos_of_mem_support hmem; have hpm := marg_pos_of_mem_support (hsupp hmem)
        have hmy : ((margXY p).map Prod.snd y).toReal = (margY p y).toReal := by
          simp [margXY_eq_map, margY_eq_map, PMF.map_comp, Function.comp_def]
        have hmx : ((margXY p).map Prod.fst x).toReal = (margX p x).toReal := by
          simp [margXY_eq_map, margX_eq_map, PMF.map_comp, Function.comp_def]
        have hc1 : 0 < condXGivenYM q x y m / condXGivenY (margXY p) x y :=
          div_pos (div_pos hpos.1 hpos.2.2.2.2.2.2)
            (by simp_rw [condXGivenY_eq_div]; rw [hmy]; exact div_pos hpm.2.1 hpm.2.2.2.1)
        have hc2 : 0 < condYGivenXM q x y m / condYGivenX (margXY p) x y :=
          div_pos (div_pos hpos.1 hpos.2.2.2.2.2.1)
            (by simp_rw [condYGivenX_eq_div]; rw [hmx]; exact div_pos hpm.2.1 hpm.2.2.1)
        have hc3 : 0 < (q (x, y, m)).toReal / (p (x, y, m)).toReal := div_pos hpos.1 hpm.1
        have hc4 : 0 < |condAdv q f m| := abs_pos.mpr ha0
        rw [← Real.logb_rpow_eq_mul_logb_of_pos hc3, ← Real.logb_rpow_eq_mul_logb_of_pos hc4,
          ← Real.logb_mul (by positivity) (by positivity),
          ← Real.logb_mul (by positivity) (by positivity),
          ← Real.logb_mul (by positivity) (by positivity)]
        exact hlog
      calc
        _ = ∑ t : X × Y × Transcript M, (q t).toReal *
            (Real.logb 2 (condXGivenYM q t.1 t.2.1 t.2.2 / condXGivenY (margXY p) t.1 t.2.1) +
             Real.logb 2 (condYGivenXM q t.1 t.2.1 t.2.2 / condYGivenX (margXY p) t.1 t.2.1) +
             I * Real.logb 2 ((q t).toReal / (p t).toReal) +
             (-12 * I / deltaConst) * Real.logb 2 |condAdv q f t.2.2|) := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; congr 1; refine Finset.sum_congr rfl fun t _ => by ring
        _ ≤ ∑ t : X × Y × Transcript M, (q t).toReal * Mval := by
          refine Finset.sum_le_sum fun t _ => ?_
          by_cases hmem : t ∈ q.support
          · exact mul_le_mul_of_nonneg_left (hcomb t hmem) ENNReal.toReal_nonneg
          · rw [(q.apply_eq_zero_iff t).mpr hmem, ENNReal.toReal_zero, zero_mul, zero_mul]
        _ = Mval := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
    have hkl_qp : ∑ t : X × Y × Transcript M,
      (q t).toReal * Real.logb 2 ((q t).toReal / (p t).toReal) ≤ Mval :=
      (le_mul_of_one_le_left h3 hI).trans (by linarith)
    have hkl_y : ∑ t : X × Y × Transcript M, (q t).toReal *
        Real.logb 2 (condYGivenXM q t.1 t.2.1 t.2.2 / condYGivenX (margXY p) t.1 t.2.1) ≤ Mval := by
      have : 0 ≤ I * ∑ t : X × Y × Transcript M,
        (q t).toReal * Real.logb 2 ((q t).toReal / (p t).toReal) :=
        mul_nonneg (by linarith) h3
      linarith
    have hkl_xy : 0 ≤ ∑ t : X × Y × Transcript M, (q t).toReal *
        Real.logb 2 ((margXY q (t.1, t.2.1)).toReal / (margXY p (t.1, t.2.1)).toReal) := by
      have hr : (∑ t : X × Y × Transcript M, (q t).toReal *
          Real.logb 2 ((margXY q (t.1, t.2.1)).toReal / (margXY p (t.1, t.2.1)).toReal)) =
          klDivBits (margXY q) (margXY p) := by
        simp_rw [klDivBits_eq_sum]; rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_mul]; congr 1
        rw [margXY_eq_map, PMF.map_apply_toReal, Fintype.sum_prod_type, Finset.sum_eq_single x]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
          · exact Finset.sum_congr rfl fun m _ => by simp
          · intro y' _ hy'; exact Finset.sum_eq_zero fun m _ => by simp [hy'.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x' _ hx'; exact Finset.sum_eq_zero fun ym _ => by simp [hx'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hr]; refine klDivBits_nonneg fun xy hxy => ?_
      rw [margXY_eq_map, PMF.mem_support_map_iff] at hxy ⊢
      obtain ⟨t, ht, rfl⟩ := hxy; exact ⟨t, hsupp ht, rfl⟩
    have hkl_yxm : 0 ≤ ∑ t : X × Y × Transcript M, (q t).toReal *
        Real.logb 2 (condYGivenXM q t.1 t.2.1 t.2.2 / ((p t).toReal / (margXM p (t.1,
          t.2.2)).toReal)) := by
      have hrew : (∑ t : X × Y × Transcript M, (q t).toReal *
          Real.logb 2 (condYGivenXM q t.1 t.2.1 t.2.2 / ((p t).toReal / (margXM p (t.1,
            t.2.2)).toReal))) =
          ∑ xm : X × Transcript M, (margXM q xm).toReal *
            ∑ y : Y, condYGivenXM q xm.1 y xm.2 *
              Real.logb 2 (condYGivenXM q xm.1 y xm.2 / ((p (xm.1, y,
                xm.2)).toReal / (margXM p xm).toReal)) := by
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hxm : (margXM q (x, m)).toReal = 0
        · have hq0 : (q (x, y, m)).toReal = 0 := by
            by_contra hne; have hm :=
              (pmf_toReal_pos_iff q _).mp (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hne))
            linarith [(marg_pos_of_mem_support hm).2.2.2.2.2.1]
          simp [hxm, hq0]
        · simp_rw [condYGivenXM_eq_div]; rw [← mul_assoc, mul_div_cancel₀ _ hxm]
      rw [hrew]; refine Finset.sum_nonneg fun ⟨x0, m0⟩ _ => ?_
      by_cases hxm : (margXM q (x0, m0)).toReal = 0
      · simp [hxm]
      · refine mul_nonneg ENNReal.toReal_nonneg ?_
        have hex : ∃ y : Y, (x0, y, m0) ∈ q.support := by
          by_contra h; push Not at h
          have hzero : (margXM q (x0, m0)).toReal = 0 := by
            rw [margXM_eq_map, PMF.map_apply_toReal]
            refine Finset.sum_eq_zero fun t _ => ?_
            split_ifs with ht
            · have h0 : q t = 0 := (q.apply_eq_zero_iff t).mpr (by
                rcases t with ⟨x', y', m'⟩
                simp only [Prod.mk.injEq] at ht; rcases ht with ⟨rfl, rfl⟩; exact h y')
              simp [h0]
            · rfl
          exact hxm hzero
        obtain ⟨y₀, hy₀⟩ := hex
        have hpxm_pos : 0 < (margXM p (x0, m0)).toReal :=
          (marg_pos_of_mem_support (hsupp hy₀)).2.2.2.2.2.1
        have ha_s : ∑ y : Y, ENNReal.ofReal (condYGivenXM q x0 y m0) = 1 := by
          have hr : ∑ y : Y, condYGivenXM q x0 y m0 = 1 := by
            simp_rw [condYGivenXM_eq_div]; rw [← Finset.sum_div, div_eq_one_iff_eq hxm]
            rw [margXM_eq_map, PMF.map_apply_toReal, Fintype.sum_prod_type, Finset.sum_eq_single x0]
            · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m0]
              · exact Finset.sum_congr rfl fun y _ => by simp
              · intro m' _ hm'; exact Finset.sum_eq_zero fun y _ => by simp [hm'.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro x' _ hx'; exact Finset.sum_eq_zero fun ym _ => by simp [hx'.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
            show 0 ≤ condYGivenXM q x0 _ m0 from
              div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg), hr, ENNReal.ofReal_one]
        have hb_s : ∑ y : Y, ENNReal.ofReal ((p (x0, y, m0)).toReal / (margXM p (x0, m0)).toReal) =
          1 := by
          have hr : ∑ y : Y, (p (x0, y, m0)).toReal / (margXM p (x0, m0)).toReal = 1 := by
            rw [← Finset.sum_div, div_eq_one_iff_eq hpxm_pos.ne']
            rw [margXM_eq_map, PMF.map_apply_toReal, Fintype.sum_prod_type, Finset.sum_eq_single x0]
            · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m0]
              · exact Finset.sum_congr rfl fun y _ => by simp
              · intro m' _ hm'; exact Finset.sum_eq_zero fun y _ => by simp [hm'.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro x' _ hx'; exact Finset.sum_eq_zero fun ym _ => by simp [hx'.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
            div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg), hr, ENNReal.ofReal_one]
        let a : PMF Y := PMF.ofFintype (fun y => ENNReal.ofReal (condYGivenXM q x0 y m0)) ha_s
        let b : PMF Y := PMF.ofFintype
          (fun y => ENNReal.ofReal ((p (x0, y, m0)).toReal / (margXM p (x0, m0)).toReal)) hb_s
        have ha_y : ∀ y, (a y).toReal = condYGivenXM q x0 y m0 := fun y => by
          dsimp only [a]; rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal
            (show 0 ≤ condYGivenXM q x0 y m0 from
              div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
        have hb_y : ∀ y, (b y).toReal = (p (x0, y, m0)).toReal / (margXM p (x0, m0)).toReal :=
          fun y => by
          dsimp only [b]; rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal
            (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
        have hkl := klDivBits_nonneg (a := a) (b := b) fun y hy => by
          have hqy : 0 < (q (x0, y, m0)).toReal := by
            have := (pmf_toReal_pos_iff a y).mpr hy
            rw [ha_y] at this
            simp_rw [condYGivenXM_eq_div] at this
            exact (div_pos_iff.mp this).resolve_right
              (fun h => not_lt.mpr ENNReal.toReal_nonneg h.2) |>.1
          have hpy := hsupp ((pmf_toReal_pos_iff q _).mp hqy)
          exact (pmf_toReal_pos_iff b y).mp (by
            rw [hb_y]; exact div_pos (marg_pos_of_mem_support hpy).1 hpxm_pos)
        simpa [klDivBits_eq_sum, ha_y, hb_y] using hkl
    have hid : (∑ t : X × Y × Transcript M, (q t).toReal *
        Real.logb 2 (((q t).toReal / (margXY q (t.1, t.2.1)).toReal) /
          ((margXM p (t.1, t.2.2)).toReal / (margX p t.1).toReal))) +
        (∑ t : X × Y × Transcript M, (q t).toReal *
          Real.logb 2 ((margXY q (t.1, t.2.1)).toReal / (margXY p (t.1, t.2.1)).toReal)) +
        (∑ t : X × Y × Transcript M, (q t).toReal *
          Real.logb 2 (condYGivenXM q t.1 t.2.1 t.2.2 / ((p t).toReal / (margXM p (t.1,
            t.2.2)).toReal))) =
        (∑ t : X × Y × Transcript M, (q t).toReal * Real.logb 2 ((q t).toReal / (p t).toReal)) +
        (∑ t : X × Y × Transcript M, (q t).toReal *
          Real.logb 2 (condYGivenXM q t.1 t.2.1 t.2.2 / condYGivenX (margXY p) t.1 t.2.1)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ⟨x, y, m⟩ _ => ?_
      by_cases hmem : (x, y, m) ∈ q.support
      · rw [← mul_add, ← mul_add, ← mul_add]; congr 1
        have hpos := marg_pos_of_mem_support hmem; have hpm := marg_pos_of_mem_support (hsupp hmem)
        have hmx : ((margXY p).map Prod.fst x).toReal = (margX p x).toReal := by
          simp [margX_eq_map, margXY_eq_map, PMF.map_comp, Function.comp_def]
        simp_rw [condYGivenXM_eq_div, condYGivenX_eq_div]; rw [hmx]
        have hpa := div_pos (div_pos hpos.1 hpos.2.1) (div_pos hpm.2.2.2.2.2.1 hpm.2.2.1)
        have hpb := div_pos hpos.2.1 hpm.2.1
        have hpc := div_pos (div_pos hpos.1 hpos.2.2.2.2.2.1) (div_pos hpm.1 hpm.2.2.2.2.2.1)
        rw [← Real.logb_mul hpa.ne' hpb.ne',
          ← Real.logb_mul (mul_pos hpa hpb).ne' hpc.ne',
          ← Real.logb_mul (div_pos hpos.1 hpm.1).ne'
            (div_pos (div_pos hpos.1 hpos.2.2.2.2.2.1) (div_pos hpm.2.1 hpm.2.2.1)).ne']
        congr 1
        have h1' := hpos.1.ne'; have h2' := hpos.2.1.ne'; have h3' := hpos.2.2.2.2.2.1.ne'
        have h4' := hpm.1.ne'; have h5' := hpm.2.1.ne'; have h6' := hpm.2.2.1.ne'; have h7' :=
          hpm.2.2.2.2.2.1.ne'
        field_simp
      · rw [(q.apply_eq_zero_iff _).mpr hmem, ENNReal.toReal_zero]; simp
    linarith
  calc
    (∑ i : { i : Fin (C + 1) // 2 ≤ i.val },
        ∑ t : X × Y × Transcript M, (q t).toReal *
          Real.logb 2 (condMsgGivenXY q i.1 t.1 t.2.1 t.2.2 / condMsgGivenX p i.1 t.1 t.2.2)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (C + 1) => 2 ≤ i.val),
          ∑ t : X × Y × Transcript M, (q t).toReal *
            Real.logb 2 (condMsgGivenXY q i t.1 t.2.1 t.2.2 / condMsgGivenX p i t.1 t.2.2) :=
      by
        symm
        exact Finset.sum_subtype (Finset.univ.filter (fun i : Fin (C + 1) => 2 ≤ i.val))
          (fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
          (fun i => ∑ t : X × Y × Transcript M, (q t).toReal *
            Real.logb 2 (condMsgGivenXY q i t.1 t.2.1 t.2.2 / condMsgGivenX p i t.1 t.2.2))
    _ ≤ ∑ i : Fin (C + 1),
          ∑ t : X × Y × Transcript M, (q t).toReal *
            Real.logb 2 (condMsgGivenXY q i t.1 t.2.1 t.2.2 / condMsgGivenX p i t.1 t.2.2) :=
      Finset.sum_le_univ_sum_of_nonneg hcoord_nn
    _ ≤ 2 * Mval := hfull_le

/-- **Equation (`eqn:pinskerbound-1`, `consequences.tex:281`)**:
If `marginalInfoDist I q p f ≤ Mval` with `I ≥ 1`, then
$$\mathbb{E}_{q(xym)}\Big[\sum_{i = 2}^C \|p(m_i \mid x m_{< i}) - p(m_i \mid y m_{< i})\|_1\Big]
  \le 8 \sqrt{C \cdot \mathsf{M}}.$$ -/
theorem lemma_pinsker_l1_bound {C : ℕ} {M : Fin (C + 1) → Type*} [∀ j, Fintype (M j)]
    {p q : PMF (X × Y × Transcript M)} {f : X → Y → Bool} {I Mval : ℝ} (hI : 1 ≤ I)
    (hM : marginalInfoDist I q p f ≤ (Mval : EReal)) :
    (∑ t : X × Y × Transcript M, (q t).toReal *
      ∑ i : { i : Fin (C + 1) // 2 ≤ i.val },
        ∑ v : M i.1,
          |condMsgGivenX p i.1 t.1 (Function.update t.2.2 i.1 v) -
           condMsgGivenY p i.1 t.2.1 (Function.update t.2.2 i.1 v)|) ≤
      8 * Real.sqrt ((C : ℝ) * Mval) := by
  classical
  have hM_nn : 0 ≤ Mval := marginalInfoDist_nonneg (by linarith) hM
  have hpt := marginalInfoDist_le_iff.mp hM
  have hsupp : q.support ⊆ p.support := fun ⟨x, y, m⟩ h =>
    (pmf_toReal_pos_iff p _).mp (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (hpt x y m h).1))
  have hkl_sum_x : (∑ i : { i : Fin (C + 1) // 2 ≤ i.val },
      ∑ t : X × Y × Transcript M, (q t).toReal *
        Real.logb 2 (condMsgGivenXY q i.1 t.1 t.2.1 t.2.2 / condMsgGivenX p i.1 t.1 t.2.2)) ≤
      2 * Mval := kl_sum_x_le hI hM
  have hkl_sum_y : (∑ i : { i : Fin (C + 1) // 2 ≤ i.val },
      ∑ t : X × Y × Transcript M, (q t).toReal *
        Real.logb 2 (condMsgGivenXY q i.1 t.1 t.2.1 t.2.2 / condMsgGivenY p i.1 t.2.1 t.2.2)) ≤
      2 * Mval := by
    let sw : X × Y × Transcript M ≃ Y × X × Transcript M :=
      { toFun := fun t => (t.2.1, t.1, t.2.2)
        invFun := fun t => (t.2.1, t.1, t.2.2)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    let q' : PMF (Y × X × Transcript M) := q.map sw
    let p' : PMF (Y × X × Transcript M) := p.map sw
    have hmap_q : ∀ t, q' (sw t) = q t := fun t => by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single t]
      · simp [sw]
      · intro s _ hs; simp [show sw t ≠ sw s from fun h => hs (sw.injective h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmap_p : ∀ t, p' (sw t) = p t := fun t => by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single t]
      · simp [sw]
      · intro s _ hs; simp [show sw t ≠ sw s from fun h => hs (sw.injective h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hM' : marginalInfoDist I q' p' (fun y x => f x y) ≤ (Mval : EReal) := by
      rw [marginalInfoDist_le_iff] at hM ⊢
      intro y x m hmem
      have hmem' : (x, y, m) ∈ q.support := by
        have := (pmf_toReal_pos_iff q' (y, x, m)).mpr hmem
        rw [show (y, x, m) = sw (x, y, m) from rfl, hmap_q] at this
        exact (pmf_toReal_pos_iff q _).mp this
      obtain ⟨hp0, ha0, hlog⟩ := hM x y m hmem'
      have hcx : condXGivenYM q' y x m = condYGivenXM q x y m := by
        simp_rw [condXGivenYM_eq_div, condYGivenXM_eq_div]; rw [show (y, x, m) =
          sw (x, y, m) from rfl, hmap_q]
        have hm : margYM q' (x, m) = margXM q (x, m) := by
          simp [q', margYM_eq_map, margXM_eq_map, PMF.map_comp, Function.comp_def, sw]
        rw [hm]
      have hcy : condYGivenXM q' y x m = condXGivenYM q x y m := by
        simp_rw [condYGivenXM_eq_div, condXGivenYM_eq_div]; rw [show (y, x, m) =
          sw (x, y, m) from rfl, hmap_q]
        have hm : margXM q' (y, m) = margYM q (y, m) := by
          simp [q', margXM_eq_map, margYM_eq_map, PMF.map_comp, Function.comp_def, sw]
        rw [hm]
      have hpx : condXGivenY (margXY p') y x = condYGivenX (margXY p) x y := by
        simp_rw [condXGivenY_eq_div, condYGivenX_eq_div]
        have h1 : margXY p' (y, x) = margXY p (x, y) := by
          rw [margXY_eq_map, margXY_eq_map, PMF.map_apply, PMF.map_apply, tsum_fintype,
            tsum_fintype,
            ← Equiv.sum_comp sw]
          refine Finset.sum_congr rfl fun t _ => ?_; rw [hmap_p t]; simp [sw, Prod.mk.injEq,
            and_comm]
        have h2 : (margXY p').map Prod.snd x = (margXY p).map Prod.fst x := by
          simp [p', margXY_eq_map, PMF.map_comp, Function.comp_def, sw]
        rw [h1, h2]
      have hpy : condYGivenX (margXY p') y x = condXGivenY (margXY p) x y := by
        simp_rw [condYGivenX_eq_div, condXGivenY_eq_div]
        have h1 : margXY p' (y, x) = margXY p (x, y) := by
          rw [margXY_eq_map, margXY_eq_map, PMF.map_apply, PMF.map_apply, tsum_fintype,
            tsum_fintype,
            ← Equiv.sum_comp sw]
          refine Finset.sum_congr rfl fun t _ => ?_; rw [hmap_p t]; simp [sw, Prod.mk.injEq,
            and_comm]
        have h2 : (margXY p').map Prod.fst y = (margXY p).map Prod.snd y := by
          simp [p', margXY_eq_map, PMF.map_comp, Function.comp_def, sw]
        rw [h1, h2]
      have hadv : condAdv q' (fun y x => f x y) m = condAdv q f m := by
        simp_rw [condAdv_eq_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
        simp_rw [condXYGivenM_eq_div]; rw [show (y', x', m) = sw (x', y', m) from rfl, hmap_q]
        have hm : margM q' m = margM q m := by
          simp [q', margM_eq_map, PMF.map_comp, Function.comp_def, sw]
        rw [hm]
      rw [show (y, x, m) = sw (x, y, m) from rfl, hmap_p, hmap_q, hcx, hcy, hpx, hpy, hadv]
      exact ⟨hp0, ha0,
        by simpa only [mul_comm (condYGivenXM q x y m / condYGivenX (margXY p) x y)] using hlog⟩
    have hmain := kl_sum_x_le hI hM'
    refine le_trans ?_ hmain
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [← Equiv.sum_comp sw]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hxy : condMsgGivenXY q' i.1 (sw t).1 (sw t).2.1 (sw t).2.2 =
      condMsgGivenXY q i.1 t.1 t.2.1 t.2.2 := by
      simp_rw [condMsgGivenXY_eq_div]
      have h1 : margXYPrefixLE q' i.1 (t.2.1, t.1, prefixLE t.2.2 i.1) =
        margXYPrefixLE q i.1 (t.1, t.2.1, prefixLE t.2.2 i.1) := by
        rw [margXYPrefixLE_eq_map, margXYPrefixLE_eq_map, PMF.map_apply, PMF.map_apply,
          tsum_fintype,
          tsum_fintype, ← Equiv.sum_comp sw]
        refine Finset.sum_congr rfl fun s _ => ?_; rw [hmap_q s]
        have hiff : ((t.2.1, t.1, prefixLE t.2.2 i.1) = (s.2.1, s.1, prefixLE s.2.2 i.1)) ↔
            ((t.1, t.2.1, prefixLE t.2.2 i.1) = (s.1, s.2.1, prefixLE s.2.2 i.1)) := by
          simp only [Prod.mk.injEq]; tauto
        by_cases h : (t.1, t.2.1, prefixLE t.2.2 i.1) = (s.1, s.2.1, prefixLE s.2.2 i.1) <;>
          simp [sw, h, hiff]
      have h2 : margXYPrefixLT q' i.1 (t.2.1, t.1, prefixLT t.2.2 i.1) =
        margXYPrefixLT q i.1 (t.1, t.2.1, prefixLT t.2.2 i.1) := by
        rw [margXYPrefixLT_eq_map, margXYPrefixLT_eq_map, PMF.map_apply, PMF.map_apply,
          tsum_fintype,
          tsum_fintype, ← Equiv.sum_comp sw]
        refine Finset.sum_congr rfl fun s _ => ?_; rw [hmap_q s]
        have hiff : ((t.2.1, t.1, prefixLT t.2.2 i.1) = (s.2.1, s.1, prefixLT s.2.2 i.1)) ↔
            ((t.1, t.2.1, prefixLT t.2.2 i.1) = (s.1, s.2.1, prefixLT s.2.2 i.1)) := by
          simp only [Prod.mk.injEq]; tauto
        by_cases h : (t.1, t.2.1, prefixLT t.2.2 i.1) = (s.1, s.2.1, prefixLT s.2.2 i.1) <;>
          simp [sw, h, hiff]
      rw [show (sw t).1 = t.2.1 from rfl, show (sw t).2.1 = t.1 from rfl, show (sw t).2.2 =
        t.2.2 from rfl, h1, h2]
    have hy : condMsgGivenX p' i.1 (sw t).1 (sw t).2.2 = condMsgGivenY p i.1 t.2.1 t.2.2 := by
      simp_rw [condMsgGivenX_eq_div, condMsgGivenY_eq_div]
      have h1 : margXPrefixLE p' i.1 (t.2.1, prefixLE t.2.2 i.1) =
        margYPrefixLE p i.1 (t.2.1, prefixLE t.2.2 i.1) := by
        simp [p', margXPrefixLE_eq_map, margYPrefixLE_eq_map, PMF.map_comp, Function.comp_def, sw]
      have h2 : margXPrefixLT p' i.1 (t.2.1, prefixLT t.2.2 i.1) =
        margYPrefixLT p i.1 (t.2.1, prefixLT t.2.2 i.1) := by
        simp [p', margXPrefixLT_eq_map, margYPrefixLT_eq_map, PMF.map_comp, Function.comp_def, sw]
      rw [show (sw t).1 = t.2.1 from rfl, show (sw t).2.2 = t.2.2 from rfl, h1, h2]
    rw [hmap_q t, hxy, hy]
  -- Step 2: Pointwise triangle inequality + Pinsker on each `(i, t ∈ q.support)`, then
  -- Cauchy–Schwarz!
  let DX : { i : Fin (C + 1) // 2 ≤ i.val } → X × Y × Transcript M → ℝ := fun i t =>
    ∑ v : M i.1, condMsgGivenXY q i.1 t.1 t.2.1 (Function.update t.2.2 i.1 v) *
      Real.logb 2 (condMsgGivenXY q i.1 t.1 t.2.1 (Function.update t.2.2 i.1 v) /
        condMsgGivenX p i.1 t.1 (Function.update t.2.2 i.1 v))
  let DY : { i : Fin (C + 1) // 2 ≤ i.val } → X × Y × Transcript M → ℝ := fun i t =>
    ∑ v : M i.1, condMsgGivenXY q i.1 t.1 t.2.1 (Function.update t.2.2 i.1 v) *
      Real.logb 2 (condMsgGivenXY q i.1 t.1 t.2.1 (Function.update t.2.2 i.1 v) /
        condMsgGivenY p i.1 t.2.1 (Function.update t.2.2 i.1 v))
  have hpt_pinsker : ∀ (i : { i : Fin (C + 1) // 2 ≤ i.val }) (t : X × Y × Transcript M),
      t ∈ q.support →
      0 ≤ DX i t ∧ 0 ≤ DY i t ∧
      (∑ v : M i.1,
        |condMsgGivenX p i.1 t.1 (Function.update t.2.2 i.1 v) -
         condMsgGivenY p i.1 t.2.1 (Function.update t.2.2 i.1 v)|) ≤
        2 * Real.sqrt (DX i t) + 2 * Real.sqrt (DY i t) := by
    intro i ⟨x, y, m⟩ hmem
    have hq_pos : 0 < (margXYPrefixLT q i.1 (x, y, prefixLT m i.1)).toReal := by
      have h1 := (pmf_toReal_pos_iff q _).mpr hmem
      have hle : (q (x, y, m)).toReal ≤ (margXYPrefixLT q i.1 (x, y, prefixLT m i.1)).toReal := by
        rw [margXYPrefixLT_eq_map, PMF.map_apply_toReal]
        exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
          (Finset.mem_univ (x, y, m))).trans' (by simp)
      linarith
    have hpx_pos : 0 < (margXPrefixLT p i.1 (x, prefixLT m i.1)).toReal := by
      have h1 := (pmf_toReal_pos_iff p _).mpr (hsupp hmem)
      have hle : (p (x, y, m)).toReal ≤ (margXPrefixLT p i.1 (x, prefixLT m i.1)).toReal := by
        rw [margXPrefixLT_eq_map, PMF.map_apply_toReal]
        exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
          (Finset.mem_univ (x, y, m))).trans' (by simp)
      linarith
    have hpy_pos : 0 < (margYPrefixLT p i.1 (y, prefixLT m i.1)).toReal := by
      have h1 := (pmf_toReal_pos_iff p _).mpr (hsupp hmem)
      have hle : (p (x, y, m)).toReal ≤ (margYPrefixLT p i.1 (y, prefixLT m i.1)).toReal := by
        rw [margYPrefixLT_eq_map, PMF.map_apply_toReal]
        exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
          (Finset.mem_univ (x, y, m))).trans' (by simp)
      linarith
    let a := condMsgPMFXY q i.1 x y m hq_pos
    let bx := condMsgPMFX p i.1 x m hpx_pos
    let by_ := condMsgPMFY p i.1 y m hpy_pos
    have ha_eq : ∀ v, (a v).toReal =
        condMsgGivenXY q i.1 x y (Function.update m i.1 v) := fun v => by
      dsimp only [a, condMsgPMFXY]
      rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal
        (show 0 ≤ condMsgGivenXY q i.1 x y (Function.update m i.1 v) from
          div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    have hbx_eq : ∀ v, (bx v).toReal =
        condMsgGivenX p i.1 x (Function.update m i.1 v) := fun v => by
      dsimp only [bx, condMsgPMFX]
      rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal
        (show 0 ≤ condMsgGivenX p i.1 x (Function.update m i.1 v) from
          div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    have hby_eq : ∀ v, (by_ v).toReal =
        condMsgGivenY p i.1 y (Function.update m i.1 v) := fun v => by
      dsimp only [by_, condMsgPMFY]
      rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal
        (show 0 ≤ condMsgGivenY p i.1 y (Function.update m i.1 v) from
          div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    have hsup_x : a.support ⊆ bx.support := by
      intro v hv
      have hav := (pmf_toReal_pos_iff a v).mpr hv
      rw [ha_eq] at hav
      have hnum_q : 0 < (margXYPrefixLE q i.1 (x, y,
        prefixLE (Function.update m i.1 v) i.1)).toReal := by
        simp_rw [condMsgGivenXY_eq_div] at hav
        exact (div_pos_iff.mp hav).resolve_right (fun h => not_lt.mpr ENNReal.toReal_nonneg h.2)
          |>.1
      have hex : ∃ u : X × Y × Transcript M, u ∈ q.support ∧
          (u.1, u.2.1, prefixLE u.2.2 i.1) = (x, y, prefixLE (Function.update m i.1 v) i.1) := by
        by_contra hall; push Not at hall
        have : (margXYPrefixLE q i.1 (x, y, prefixLE (Function.update m i.1 v) i.1)).toReal =
          0 := by
          rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
          refine Finset.sum_eq_zero fun u _ => ?_
          split_ifs with hu
          · have h0 : q u = 0 := (q.apply_eq_zero_iff u).mpr (fun h => hall u h hu.symm); simp [h0]
          · rfl
        linarith
      obtain ⟨u, huq, hueq⟩ := hex
      have hnum_p : 0 < (margXPrefixLE p i.1 (x,
        prefixLE (Function.update m i.1 v) i.1)).toReal := by
        have h1 := (pmf_toReal_pos_iff p _).mpr (hsupp huq)
        have hle : (p u).toReal ≤
          (margXPrefixLE p i.1 (x, prefixLE (Function.update m i.1 v) i.1)).toReal := by
          rw [margXPrefixLE_eq_map, PMF.map_apply_toReal]
          have hEq : (x, prefixLE (Function.update m i.1 v) i.1) = (u.1, prefixLE u.2.2 i.1) := by
            simp only [Prod.mk.injEq] at hueq ⊢; exact ⟨hueq.1.symm, hueq.2.2.symm⟩
          exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
            (Finset.mem_univ u)).trans' (by simp [hEq])
        linarith
      exact (pmf_toReal_pos_iff bx v).mp (by
        rw [hbx_eq]
        exact div_pos hnum_p (by
          have hlt_eq : prefixLT (Function.update m i.1 v) i.1 = prefixLT m i.1 :=
            funext fun j => by
              have : j.1 ≠ i.1 := by intro h; have := congrArg Fin.val h; have := j.2; omega
              simp [prefixLT_apply, Function.update, this]
          rw [hlt_eq]; exact hpx_pos))
    have hsup_y : a.support ⊆ by_.support := by
      intro v hv
      have hav := (pmf_toReal_pos_iff a v).mpr hv
      rw [ha_eq] at hav
      have hnum_q : 0 < (margXYPrefixLE q i.1 (x, y,
        prefixLE (Function.update m i.1 v) i.1)).toReal := by
        simp_rw [condMsgGivenXY_eq_div] at hav
        exact (div_pos_iff.mp hav).resolve_right (fun h => not_lt.mpr ENNReal.toReal_nonneg h.2)
          |>.1
      have hex : ∃ u : X × Y × Transcript M, u ∈ q.support ∧
          (u.1, u.2.1, prefixLE u.2.2 i.1) = (x, y, prefixLE (Function.update m i.1 v) i.1) := by
        by_contra hall; push Not at hall
        have : (margXYPrefixLE q i.1 (x, y, prefixLE (Function.update m i.1 v) i.1)).toReal =
          0 := by
          rw [margXYPrefixLE_eq_map, PMF.map_apply_toReal]
          refine Finset.sum_eq_zero fun u _ => ?_
          split_ifs with hu
          · have h0 : q u = 0 := (q.apply_eq_zero_iff u).mpr (fun h => hall u h hu.symm); simp [h0]
          · rfl
        linarith
      obtain ⟨u, huq, hueq⟩ := hex
      have hnum_p : 0 < (margYPrefixLE p i.1 (y,
        prefixLE (Function.update m i.1 v) i.1)).toReal := by
        have h1 := (pmf_toReal_pos_iff p _).mpr (hsupp huq)
        have hle : (p u).toReal ≤
          (margYPrefixLE p i.1 (y, prefixLE (Function.update m i.1 v) i.1)).toReal := by
          rw [margYPrefixLE_eq_map, PMF.map_apply_toReal]
          have hEq : (y, prefixLE (Function.update m i.1 v) i.1) = (u.2.1, prefixLE u.2.2 i.1) := by
            simp only [Prod.mk.injEq] at hueq ⊢; exact ⟨hueq.2.1.symm, hueq.2.2.symm⟩
          exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> positivity)
            (Finset.mem_univ u)).trans' (by simp [hEq])
        linarith
      exact (pmf_toReal_pos_iff by_ v).mp (by
        rw [hby_eq]
        exact div_pos hnum_p (by
          have hlt_eq : prefixLT (Function.update m i.1 v) i.1 = prefixLT m i.1 :=
            funext fun j => by
              have : j.1 ≠ i.1 := by intro h; have := congrArg Fin.val h; have := j.2; omega
              simp [prefixLT_apply, Function.update, this]
          rw [hlt_eq]; exact hpy_pos))
    have hDx : DX i (x, y, m) = klDivBits a bx := by
      simp [DX, klDivBits_eq_sum, ha_eq, hbx_eq]
    have hDy : DY i (x, y, m) = klDivBits a by_ := by
      simp [DY, klDivBits_eq_sum, ha_eq, hby_eq]
    have hpx_l1 := pinsker_l1_bits hsup_x
    have hpy_l1 := pinsker_l1_bits hsup_y
    refine ⟨hDx ▸ klDivBits_nonneg hsup_x, hDy ▸ klDivBits_nonneg hsup_y, ?_⟩
    rw [hDx, hDy]
    calc
      (∑ v : M i.1, |condMsgGivenX p i.1 x (Function.update m i.1 v) -
          condMsgGivenY p i.1 y (Function.update m i.1 v)|) =
          ∑ v : M i.1, |(bx v).toReal - (by_ v).toReal| := by
        simp [hbx_eq, hby_eq]
      _ ≤ l1Dist a bx + l1Dist a by_ := by
        simp_rw [l1Dist_eq_sum]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun v _ => ?_
        have := abs_sub_le (bx v).toReal (a v).toReal (by_ v).toReal
        rwa [abs_sub_comm (bx v).toReal (a v).toReal] at this
      _ ≤ 2 * Real.sqrt (klDivBits a bx) + 2 * Real.sqrt (klDivBits a by_) := by linarith
  -- Apply Cauchy–Schwarz on `S_x = ∑_{i,t} q(t) * √(DX i t)` and `S_y = ∑_{i,t} q(t) * √(DY i t)`.
  have hcard_le : (Fintype.card { i : Fin (C + 1) // 2 ≤ i.val } : ℝ) ≤ (C : ℝ) := by
    have h1 : Fintype.card { i : Fin (C + 1) // 2 ≤ i.val } ≤ C := by
      rw [Fintype.card_subtype]
      have hsub : (Finset.univ.filter fun i : Fin (C + 1) => 2 ≤ i.val) ⊆
          Finset.univ.erase (0 : Fin (C + 1)) := by
        intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_erase.mpr ⟨by intro h0; subst h0; simp at hi, Finset.mem_univ i⟩
      have := Finset.card_le_card hsub
      simpa using this
    exact_mod_cast h1
  have hCS : ∀ (D : { i : Fin (C + 1) // 2 ≤ i.val } → X × Y × Transcript M → ℝ),
      (∀ i t, t ∈ q.support → 0 ≤ D i t) →
      (∑ i : { i : Fin (C + 1) // 2 ≤ i.val }, ∑ t : X × Y × Transcript M, (q t).toReal * D i t) ≤
        2 * Mval →
      (∑ i : { i : Fin (C + 1) // 2 ≤
        i.val }, ∑ t : X × Y × Transcript M, (q t).toReal * Real.sqrt (D i t)) ≤
        Real.sqrt (2 * (C : ℝ) * Mval) := by
    intro D hD_nn hD_sum
    have hsq : (∑ p : { i : Fin (C + 1) // 2 ≤ i.val } × (X × Y × Transcript M),
        Real.sqrt (q p.2).toReal * (Real.sqrt (q p.2).toReal * Real.sqrt (D p.1 p.2))) ^ 2 ≤
        (∑ p : { i : Fin (C + 1) // 2 ≤
          i.val } × (X × Y × Transcript M), (Real.sqrt (q p.2).toReal) ^ 2) *
        (∑ p : { i : Fin (C + 1) // 2 ≤ i.val } × (X × Y × Transcript M),
          (Real.sqrt (q p.2).toReal * Real.sqrt (D p.1 p.2)) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hL : (∑ p : { i : Fin (C + 1) // 2 ≤ i.val } × (X × Y × Transcript M),
        Real.sqrt (q p.2).toReal * (Real.sqrt (q p.2).toReal * Real.sqrt (D p.1 p.2))) =
        ∑ i, ∑ t, (q t).toReal * Real.sqrt (D i t) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
    have hR1 : (∑ p : { i : Fin (C + 1) // 2 ≤ i.val } × (X × Y × Transcript M),
        (Real.sqrt (q p.2).toReal) ^ 2) = (Fintype.card { i : Fin (C + 1) // 2 ≤ i.val } : ℝ) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg, PMF.sum_toReal]
      simp [Finset.sum_const, nsmul_eq_mul]
    have hR2 : (∑ p : { i : Fin (C + 1) // 2 ≤ i.val } × (X × Y × Transcript M),
        (Real.sqrt (q p.2).toReal * Real.sqrt (D p.1 p.2)) ^ 2) =
        ∑ i, ∑ t, (q t).toReal * D i t := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
      by_cases hmem : t ∈ q.support
      · rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt (hD_nn i t hmem)]
      · rw [(q.apply_eq_zero_iff t).mpr hmem, ENNReal.toReal_zero, Real.sqrt_zero, zero_mul,
          zero_pow (by norm_num), zero_mul]
    rw [hL, hR1, hR2] at hsq
    have hprod_le : (Fintype.card { i : Fin (C + 1) // 2 ≤ i.val } : ℝ) *
        (∑ i, ∑ t, (q t).toReal * D i t) ≤ 2 * (C : ℝ) * Mval := by
      have hsum_nn : 0 ≤ ∑ i, ∑ t, (q t).toReal * D i t :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun t _ => by
          by_cases hm : t ∈ q.support
          · exact mul_nonneg ENNReal.toReal_nonneg (hD_nn i t hm)
          · rw [(q.apply_eq_zero_iff t).mpr hm, ENNReal.toReal_zero, zero_mul]
      calc
        _ ≤ (C : ℝ) * (2 * Mval) := mul_le_mul hcard_le hD_sum hsum_nn (by positivity)
        _ = 2 * (C : ℝ) * Mval := by ring
    exact Real.le_sqrt_of_sq_le (hsq.trans hprod_le)
  have hSx := hCS DX (fun i t h => (hpt_pinsker i t h).1) (by
    have h1 : (∑ i, ∑ t, (q t).toReal * DX i t) =
        ∑ i : { i : Fin (C + 1) // 2 ≤ i.val },
          ∑ t : X × Y × Transcript M, (q t).toReal *
            Real.logb 2 (condMsgGivenXY q i.1 t.1 t.2.1 t.2.2 / condMsgGivenX p i.1 t.1 t.2.2) :=
      Finset.sum_congr rfl fun i _ => sum_q_kl_condMsgX hsupp i.1
    rw [h1]; exact hkl_sum_x)
  have hSy := hCS DY (fun i t h => (hpt_pinsker i t h).2.1) (by
    have h1 : (∑ i, ∑ t, (q t).toReal * DY i t) =
        ∑ i : { i : Fin (C + 1) // 2 ≤ i.val },
          ∑ t : X × Y × Transcript M, (q t).toReal *
            Real.logb 2 (condMsgGivenXY q i.1 t.1 t.2.1 t.2.2 / condMsgGivenY p i.1 t.2.1 t.2.2) :=
      Finset.sum_congr rfl fun i _ => sum_q_kl_condMsgY hsupp i.1
    rw [h1]; exact hkl_sum_y)
  calc
    (∑ t : X × Y × Transcript M, (q t).toReal *
      ∑ i : { i : Fin (C + 1) // 2 ≤ i.val },
        ∑ v : M i.1,
          |condMsgGivenX p i.1 t.1 (Function.update t.2.2 i.1 v) -
           condMsgGivenY p i.1 t.2.1 (Function.update t.2.2 i.1 v)|) =
        ∑ i : { i : Fin (C + 1) // 2 ≤ i.val }, ∑ t : X × Y × Transcript M, (q t).toReal *
          ∑ v : M i.1,
            |condMsgGivenX p i.1 t.1 (Function.update t.2.2 i.1 v) -
             condMsgGivenY p i.1 t.2.1 (Function.update t.2.2 i.1 v)| := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ i : { i : Fin (C + 1) // 2 ≤ i.val }, ∑ t : X × Y × Transcript M, (q t).toReal *
          (2 * Real.sqrt (DX i t) + 2 * Real.sqrt (DY i t)) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun t _ => ?_
      by_cases hmem : t ∈ q.support
      · exact mul_le_mul_of_nonneg_left (hpt_pinsker i t hmem).2.2 ENNReal.toReal_nonneg
      · rw [(q.apply_eq_zero_iff t).mpr hmem, ENNReal.toReal_zero, zero_mul, zero_mul]
    _ = 2 * (∑ i, ∑ t, (q t).toReal * Real.sqrt (DX i t)) +
        2 * (∑ i, ∑ t, (q t).toReal * Real.sqrt (DY i t)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
    _ ≤ 2 * Real.sqrt (2 * (C : ℝ) * Mval) + 2 * Real.sqrt (2 * (C : ℝ) * Mval) := by linarith
    _ = 4 * Real.sqrt (2 * ((C : ℝ) * Mval)) := by ring_nf
    _ ≤ 8 * Real.sqrt ((C : ℝ) * Mval) := by
      have hsq2 : Real.sqrt (2 * ((C : ℝ) * Mval)) ≤ 2 * Real.sqrt ((C : ℝ) * Mval) := by
        rw [Real.sqrt_mul (by norm_num)]
        have h2 : Real.sqrt 2 ≤ 2 := by
          exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
      linarith

end PinskerBound

end Papers.arxiv_2312_03076
