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
public import Papers.arxiv_2312_03076.MarginalInfoBounds
public import Papers.arxiv_2312_03076.SendFin
public import Papers.arxiv_2312_03076.SimBoundedRoundDefs
public import Papers.arxiv_2312_03076.SimExternalDefs
public import Papers.arxiv_2312_03076.SimReject
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simulation Protocol & Bad-Event Analysis for External Marginal Information (`external-info.tex`)

Constructs the 5-step public-coin simulation protocol $\Gamma$ of Section 7.3
(`external-info.tex:34-109`) on a $\beta$-smooth protocol distribution $p$, proves its depth bound,
and establishes the bad-event upper bound $\Gamma(\mathcal{G} \wedge \neg\mathsf{Good}) \le
(6 t + 4) \varepsilon$ (`eq:mext-negative`).
-/

public section

namespace Papers.arxiv_2312_03076

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal

section SimExternalProto

universe u

/-! ### Prefix completion and marginal conditional PMFs for Steps 2 and 3 -/

/-- Canonical transcript extending `pre : PrefixLE M k` with `Classical.arbitrary` after `k`. -/
@[expose] noncomputable def extExtendPrefix {C : ℕ} {M : Fin (C + 1) → Type}
    [∀ j, Nonempty (M j)] (k : Fin (C + 1)) (pre : PrefixLE M k) : Transcript M :=
  fun j => if hj : j.val ≤ k.val then pre ⟨j, hj⟩ else Classical.arbitrary (M j)

@[simp]
theorem prefixLE_extExtendPrefix {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Nonempty (M j)]
    (k : Fin (C + 1)) (pre : PrefixLE M k) :
    prefixLE (extExtendPrefix k pre) k = pre := by
  funext ⟨j, hj⟩; simp [prefixLE_apply, extExtendPrefix, hj]

theorem extExtendPrefix_C {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Nonempty (M j)]
    (m : Transcript M) :
    extExtendPrefix ⟨C, Nat.lt_succ_self C⟩ (prefixLE m ⟨C, Nat.lt_succ_self C⟩) = m := by
  funext j
  have hj : j.val ≤ C := Nat.le_of_lt_succ j.isLt
  simp [extExtendPrefix, prefixLE_apply, hj]

/-- Canonical transcript with round `0` equal to `m0` and arbitrary later coordinates. -/
@[expose] noncomputable def extBaseM0 {C : ℕ} {M : Fin (C + 1) → Type}
    [∀ j, Nonempty (M j)] (m0 : M 0) : Transcript M :=
  fun j => if hj : j = 0 then hj ▸ m0 else Classical.arbitrary (M j)

theorem prefixLT_one_eq_extBaseM0 {C : ℕ} (hC : 1 ≤ C) {M : Fin (C + 1) → Type}
    [∀ j, Nonempty (M j)] (m : Transcript M) :
    prefixLT m ⟨1, by omega⟩ = prefixLT (extBaseM0 (m 0)) ⟨1, by omega⟩ := by
  funext ⟨j, hj⟩
  have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
  subst hj0; rfl

/-- Marginal conditional PMF `p(m₁ | m₀)` on `M ⟨1, _⟩` for Step 2 (`external-info.tex:37`). -/
noncomputable def extCondPMFPrefix1 {X Y : Type u} [Fintype X] [Fintype Y]
    {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    (p : PMF (X × Y × Transcript M)) (m0 : M 0) : PMF (M ⟨1, by omega⟩) := by
  classical
  let i1 : Fin (C + 1) := ⟨1, by omega⟩
  let base := extBaseM0 (M := M) m0
  by_cases hden : (margPrefixLT p i1 (prefixLT base i1)).toReal = 0
  · exact PMF.pure (Classical.arbitrary _)
  · refine PMF.ofFintype
      (fun v => ENNReal.ofReal (condMsgGivenPrefix p i1 (Function.update base i1 v))) ?_
    have hpos : 0 < (margPrefixLT p i1 (prefixLT base i1)).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hden)
    have hpre_lt : ∀ v : M i1, prefixLT (Function.update base i1 v) i1 = prefixLT base i1 :=
      fun v => funext fun j => by simp [prefixLT_apply, Function.update_of_ne (Fin.ne_of_lt j.2)]
    have hsum1 : ∑ v : M i1, condMsgGivenPrefix p i1 (Function.update base i1 v) = 1 := by
      simp_rw [condMsgGivenPrefix_eq_div]; simp_rw [hpre_lt]
      rw [← Finset.sum_div, div_eq_one_iff_eq hpos.ne']
      rw [margPrefixLT_eq_map, PMF.map_apply_toReal]; simp_rw [margPrefixLE_eq_map,
        PMF.map_apply_toReal]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : prefixLT base i1 = prefixLT u.2.2 i1
      · simp only [hu, ↓reduceIte]; rw [Finset.sum_eq_single (u.2.2 i1)]
        · have heq : prefixLE (Function.update base i1 (u.2.2 i1)) i1 = prefixLE u.2.2 i1 := by
            funext ⟨j, hj⟩; dsimp only [prefixLE_apply]
            by_cases hji : j = i1
            · subst hji; simp
            · have hlt : j.val < i1.val := by
                have : j.val ≠ i1.val := fun h => hji (Fin.ext h); omega
              simpa [prefixLT_apply, Function.update_of_ne hji] using congrFun hu ⟨j, hlt⟩
          simp [heq]
        · intro v _ hv; split_ifs with h'
          · exfalso; apply hv; simpa [prefixLE_apply] using congrFun h' ⟨i1, le_rfl⟩
          · rfl
        · intro hc; exact absurd (Finset.mem_univ _) hc
      · simp only [hu, ↓reduceIte]; refine Finset.sum_eq_zero fun v _ => ?_
        split_ifs with h'
        · exfalso; apply hu; funext j
          simpa [prefixLE_apply, prefixLT_apply, Function.update_of_ne (Fin.ne_of_lt j.2)] using
            congrFun h' ⟨j.1, le_of_lt j.2⟩
        · rfl
    have hc_nn : ∀ v, 0 ≤ condMsgGivenPrefix p i1 (Function.update base i1 v) := fun _ =>
      div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => hc_nn v), hsum1, ENNReal.ofReal_one]

theorem extCondPMFPrefix1_apply_toReal {X Y : Type u} [Fintype X] [Fintype Y]
    {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    (p : PMF (X × Y × Transcript M)) (m : Transcript M)
    (hpos : 0 < (margPrefixLT p ⟨1, by omega⟩ (prefixLT m ⟨1, by omega⟩)).toReal) :
    (extCondPMFPrefix1 hC p (m 0) (m ⟨1, by omega⟩)).toReal =
      condMsgGivenPrefix p ⟨1, by omega⟩ m := by
  let i1 : Fin (C + 1) := ⟨1, by omega⟩
  have hlt : prefixLT (extBaseM0 (M := M) (m 0)) i1 = prefixLT m i1 :=
    (prefixLT_one_eq_extBaseM0 (by omega) m).symm
  have hden : (margPrefixLT p i1 (prefixLT (extBaseM0 (M := M) (m 0)) i1)).toReal ≠ 0 := by
    rw [hlt]; exact hpos.ne'
  dsimp only [extCondPMFPrefix1]
  rw [dite_eq_right hden, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (by simp_rw [condMsgGivenPrefix_eq_div]; positivity)]
  simp_rw [condMsgGivenPrefix_eq_div]
  have hle : prefixLE (Function.update (extBaseM0 (M := M) (m 0)) i1 (m i1)) i1 =
      prefixLE m i1 := by
    funext ⟨j, hj⟩; dsimp only [prefixLE_apply]
    by_cases hj1 : j = i1
    · subst hj1; simp
    · have hj0 : j = 0 := Fin.ext (by
        have : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
        have h0val : (0 : Fin (C + 1)).val = 0 := rfl
        dsimp [i1] at hj; omega)
      subst hj0; simp [Function.update_of_ne hj1, extBaseM0]
  have hlt2 : prefixLT (Function.update (extBaseM0 (M := M) (m 0)) i1 (m i1)) i1 =
      prefixLT m i1 := funext fun k => congrFun hle ⟨k.1, le_of_lt k.2⟩
  rw [hle, hlt2]

/-- Conditional transcript distribution `p(m' | prefixLE m' ℓ = pre)` for Step 3(a)
(`external-info.tex:40`). -/
noncomputable def extCondTransPMF {X Y : Type u} [Fintype X] [Fintype Y]
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    (p : PMF (X × Y × Transcript M))
    (sp : Sigma (fun ℓ : Fin (C + 1) => PrefixLE M ℓ)) : PMF (Transcript M) := by
  classical
  let ℓ := sp.1; let pre := sp.2
  by_cases hden : (margPrefixLE p ℓ pre).toReal = 0
  · exact PMF.pure (extExtendPrefix ℓ pre)
  · refine PMF.ofFintype (fun m' => ENNReal.ofReal
      (if prefixLE m' ℓ = pre then (margM p m').toReal / (margPrefixLE p ℓ pre).toReal else 0)) ?_
    have hsum1 : (∑ m' : Transcript M,
        if prefixLE m' ℓ = pre then (margM p m').toReal / (margPrefixLE p ℓ pre).toReal
        else 0) = 1 := by
      have hnum : (∑ m' : Transcript M,
          if prefixLE m' ℓ = pre then (margM p m').toReal else 0) =
          (margPrefixLE p ℓ pre).toReal := by
        rw [margPrefixLE_eq_map, PMF.map_apply_toReal]
        simp_rw [margM_apply_toReal, Fintype.sum_prod_type]
        calc
          (∑ m' : Transcript M,
              if prefixLE m' ℓ = pre then ∑ x : X, ∑ y : Y, (p (x, y, m')).toReal else 0)
            = ∑ m' : Transcript M, ∑ x : X, ∑ y : Y,
                if pre = prefixLE m' ℓ then (p (x, y, m')).toReal else 0 :=
              Finset.sum_congr rfl fun m' _ => by
                by_cases h : prefixLE m' ℓ = pre
                · simp [h]
                · have h' : pre ≠ prefixLE m' ℓ := Ne.symm h; simp [h, h']
          _ = ∑ x : X, ∑ m' : Transcript M, ∑ y : Y, _ := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      have hdiv : (∑ m' : Transcript M,
          if prefixLE m' ℓ = pre then (margM p m').toReal / (margPrefixLE p ℓ pre).toReal
          else 0) =
          (∑ m' : Transcript M, if prefixLE m' ℓ = pre then (margM p m').toReal else 0) /
            (margPrefixLE p ℓ pre).toReal := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun m' _ => by split_ifs <;> simp
      rw [hdiv, hnum, div_self hden]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by split_ifs <;> positivity),
      hsum1, ENNReal.ofReal_one]

theorem extCondTransPMF_apply_toReal {X Y : Type u} [Fintype X] [Fintype Y]
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    (p : PMF (X × Y × Transcript M)) (ℓ : Fin (C + 1)) (pre : PrefixLE M ℓ)
    (hpos : 0 < (margPrefixLE p ℓ pre).toReal) (m' : Transcript M) :
    (extCondTransPMF p ⟨ℓ, pre⟩ m').toReal =
      @ite _ (prefixLE m' ℓ =
        pre) (Classical.propDecidable _) ((margM p m').toReal / (margPrefixLE p ℓ pre).toReal) (0)
          := by
  classical
  dsimp only [extCondTransPMF]
  rw [dite_eq_right hpos.ne', PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (by split_ifs <;> positivity)]
  split_ifs <;> rfl

theorem extCondTransPMF_of_eq_zero {X Y : Type u} [Fintype X] [Fintype Y]
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    (p : PMF (X × Y × Transcript M)) (sp : Sigma (fun ℓ : Fin (C + 1) => PrefixLE M ℓ))
    (h0 : (margPrefixLE p sp.1 sp.2).toReal = 0) :
    extCondTransPMF p sp = PMF.pure (extExtendPrefix sp.1 sp.2) := by
  dsimp only [extCondTransPMF]
  exact dite_eq_left h0

/-- Alice's Step-3(b) acceptance probability on `(x, ℓ, k, pre_k)` (`external-info.tex:42-44`,
with exact odd-round range `ℓ < i ≤ k` matching `external-info.tex:116`). -/
@[expose] noncomputable def extProbAccA {X Y : Type u}
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Nonempty (M j)]
    (p : PMF (X × Y × Transcript M))
    (u : X × Sigma (fun k : Fin (C + 1) => Fin (C + 1) × PrefixLE M k)) : ℝ :=
  let x := u.1; let k := u.2.1; let ℓ := u.2.2.1; let mtil := extExtendPrefix k u.2.2.2
  min 1 ((1 / 2 : ℝ) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin (C + 1) =>
        ℓ.val < i.val ∧ i.val ≤ k.val ∧ i.val % 2 = 1),
      if condMsgGivenPrefix p i mtil = 0 then 0
      else condMsgGivenX p i x mtil / condMsgGivenPrefix p i mtil)

/-- Bob's Step-3(c) acceptance probability on `(y, ℓ, k, pre_k)` (`external-info.tex:45-47`,
with exact even-round range `ℓ < i ≤ k` matching `external-info.tex:117`). -/
@[expose] noncomputable def extProbAccB {X Y : Type u}
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Nonempty (M j)]
    (p : PMF (X × Y × Transcript M))
    (u : Y × Sigma (fun k : Fin (C + 1) => Fin (C + 1) × PrefixLE M k)) : ℝ :=
  let y := u.1; let k := u.2.1; let ℓ := u.2.2.1; let mtil := extExtendPrefix k u.2.2.2
  min 1 ((1 / 2 : ℝ) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin (C + 1) =>
        ℓ.val < i.val ∧ i.val ≤ k.val ∧ i.val % 2 = 0),
      if condMsgGivenPrefix p i mtil = 0 then 0
      else condMsgGivenY p i y mtil / condMsgGivenPrefix p i mtil)

theorem extProbAccA_bounds {X Y : Type u}
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Nonempty (M j)]
    (p : PMF (X × Y × Transcript M))
    (u : X × Sigma (fun k : Fin (C + 1) => Fin (C + 1) × PrefixLE M k)) :
    0 ≤ extProbAccA p u ∧ extProbAccA p u ≤ 1 := by
  dsimp [extProbAccA]
  refine ⟨le_min zero_le_one (mul_nonneg (by norm_num) (Finset.prod_nonneg fun _ _ => ?_)),
    min_le_left _ _⟩
  split_ifs
  · exact le_rfl
  · exact div_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

theorem extProbAccB_bounds {X Y : Type u}
    {C : ℕ} {M : Fin (C + 1) → Type} [∀ j, Nonempty (M j)]
    (p : PMF (X × Y × Transcript M))
    (u : Y × Sigma (fun k : Fin (C + 1) => Fin (C + 1) × PrefixLE M k)) :
    0 ≤ extProbAccB p u ∧ extProbAccB p u ≤ 1 := by
  dsimp [extProbAccB]
  refine ⟨le_min zero_le_one (mul_nonneg (by norm_num) (Finset.prod_nonneg fun _ _ => ?_)),
    min_le_left _ _⟩
  split_ifs
  · exact le_rfl
  · exact div_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-! ### Context bundle `SimExtCtx` on a `β`-smooth protocol `p` -/

/-- Context packaging all randomness sources and parameters for the Section 7.3 protocol on a
`β`-smooth protocol `p` (`2 ≤ C`, `0 < β ≤ 1 / 64`, `extMarginalInfo I p f ≤ α' * I`). -/
structure SimExtCtx {X Y : Type u} [Fintype X] [Fintype Y]
    {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type}
    [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    (p : PMF (X × Y × Transcript M))
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 64)
    (f : X → Y → Bool) (α' I : ℝ) where
  hp : IsProtocolDist p
  hsm : IsBetaSmooth p β
  hα' : 0 < α'
  hI : 1 ≤ I
  /-- Near-optimal rectangular distribution `q` witnessing `extMarginalInfoDist ≤ α' * I + 1`. -/
  q : PMF (X × Y × Transcript M)
  hq_rect : IsRectangularDist (margXY p) q
  hq_ub : extMarginalInfoDist I q p f ≤ ((α' * I + 1 : ℝ) : EReal)
  /-- Alice-side density factor `g₁(x, m)`. -/
  g₁ : X → Transcript M → ℝ
  /-- Bob-side density factor `g₂(y, m)`. -/
  g₂ : Y → Transcript M → ℝ
  hg₁_nn : ∀ x m, 0 ≤ g₁ x m
  hg₂_nn : ∀ y m, 0 ≤ g₂ y m
  hfac : ∀ x y m, (x, y, m) ∈ q.support →
    0 < g₁ x m ∧ 0 < g₂ y m ∧ (q (x, y, m)).toReal / (p (x, y, m)).toReal = g₁ x m * g₂ y m
  hfac_supp : ∀ x y m, (x, y, m) ∈ p.support → 0 < g₁ x m → 0 < g₂ y m → (x, y, m) ∈ q.support
  /-- Bound `B` on the hash integer domain `[-B, B]`. -/
  B : ℕ
  hB_g1 : ∀ (x : X) (_y : Y) (m : Transcript M),
    -(B : ℤ) ≤ Int.ceil (Real.logb 2 (g₁ x m)) ∧
    Int.ceil (Real.logb 2 (g₁ x m)) ≤ (B : ℤ)
  hB_cand : ∀ (_x : X) (y : Y) (m : Transcript M),
    ∀ z ∈ candZ (g₂ y m) (3 * (((α' * I + 1) + 20 * I) / I)),
    -(B : ℤ) ≤ z ∧ z ≤ (B : ℤ)
  /-- Round-1 simulation package from `round_sim`. -/
  pkg1 : RoundSimPkg
    (fun (a : X × M 0) => condPMFX p ⟨1, by omega⟩ a.1 (prefixLT (extBaseM0 a.2) ⟨1, by omega⟩))
    (fun (b : Y × M 0) => extCondPMFPrefix1 hC p b.2)
    (5 * ((α' * I + 1) + 20 * I))
    (1 / (2 : ℝ) ^ (12 * (((α' * I + 1) + 20 * I) / I) + 20))
  /-- Cardinality of the Step-3 proposal randomness space. -/
  N_prop : ℕ
  hN_prop : 0 < N_prop
  /-- Distribution over Step-3 proposal randomness. -/
  ν_prop : PMF (Fin N_prop)
  /-- Proposal sampler producing a transcript conditioned on a prefix. -/
  samp_prop : Sigma (fun ℓ : Fin (C + 1) => PrefixLE M ℓ) → Fin N_prop → Transcript M
  hsamp_prop : ∀ sp z, (ν_prop.map (samp_prop sp) z).toReal = (extCondTransPMF p sp z).toReal
  /-- Alice's Step-3 acceptance coin space. -/
  Ω_ζA : Type
  /-- Finiteness of `Ω_ζA`. -/
  instFΩζA : Fintype Ω_ζA
  /-- Distribution on `Ω_ζA`. -/
  ν_ζA : PMF Ω_ζA
  /-- Alice's Step-3 acceptance indicator. -/
  acc_ζA : X × Sigma (fun k : Fin (C + 1) => Fin (C + 1) × PrefixLE M k) → Ω_ζA → Bool
  hacc_ζA : ∀ u, (∑ ω : Ω_ζA, if acc_ζA u ω = true then (ν_ζA ω).toReal else 0) = extProbAccA p u
  /-- Bob's Step-3 acceptance coin space. -/
  Ω_ζB : Type
  /-- Finiteness of `Ω_ζB`. -/
  instFΩζB : Fintype Ω_ζB
  /-- Distribution on `Ω_ζB`. -/
  ν_ζB : PMF Ω_ζB
  /-- Bob's Step-3 acceptance indicator. -/
  acc_ζB : Y × Sigma (fun k : Fin (C + 1) => Fin (C + 1) × PrefixLE M k) → Ω_ζB → Bool
  hacc_ζB : ∀ u, (∑ ω : Ω_ζB, if acc_ζB u ω = true then (ν_ζB ω).toReal else 0) = extProbAccB p u
  /-- Alice's Step-4 rejection coin space. -/
  Ω_ηA : Type
  /-- Finiteness of `Ω_ηA`. -/
  instFΩηA : Fintype Ω_ηA
  /-- Distribution on `Ω_ηA`. -/
  ν_ηA : PMF Ω_ηA
  /-- Alice's Step-4 acceptance indicator. -/
  accηA : X × Transcript M → Ω_ηA → Bool
  haccηA_prob : ∀ u, (∑ ω : Ω_ηA, if accηA u ω = true then (ν_ηA ω).toReal else 0) =
    if 0 < g₁ u.1 u.2 then g₁ u.1 u.2 * (2 : ℝ) ^ (-(Int.ceil (Real.logb 2 (g₁ u.1 u.2)) : ℝ))
    else 0
  /-- Bob's Step-4 rejection coin space. -/
  Ω_ηB : Type
  /-- Finiteness of `Ω_ηB`. -/
  instFΩηB : Fintype Ω_ηB
  /-- Distribution on `Ω_ηB`. -/
  ν_ηB : PMF Ω_ηB
  /-- Bob's Step-4 acceptance indicator. -/
  accηB : (Y × Transcript M) × ℤ → Ω_ηB → Bool
  haccηB_prob : ∀ u, -(B : ℤ) ≤ u.2 → u.2 ≤ (B : ℤ) →
    (∑ ω : Ω_ηB, if accηB u ω = true then (ν_ηB ω).toReal else 0) =
      if 0 < g₂ u.1.1 u.1.2 then
        min 1 (g₂ u.1.1 u.1.2 * (2 : ℝ) ^ ((u.2 : ℝ) - 3 * (((α' * I + 1) + 20 * I) / I)))
      else 0

/-- Target marginal-information upper bound `M = α' * I + 1`. -/
@[expose] def SimExtCtx.Mval {X Y : Type u} [Fintype X] [Fintype Y]
    {C : ℕ} {hC : 2 ≤ C} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    {p : PMF (X × Y × Transcript M)} {β : ℝ} {hβ0 : 0 < β} {hβ1 : β ≤ 1 / 64}
    {f : X → Y → Bool} {α' I : ℝ}
    (_c : SimExtCtx hC p hβ0 hβ1 f α' I) : ℝ := α' * I + 1

/-- Effective marginal information `M_eff = Mval + 20 * I`. -/
@[expose] def SimExtCtx.M_eff {X Y : Type u} [Fintype X] [Fintype Y]
    {C : ℕ} {hC : 2 ≤ C} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    {p : PMF (X × Y × Transcript M)} {β : ℝ} {hβ0 : 0 < β} {hβ1 : β ≤ 1 / 64}
    {f : X → Y → Bool} {α' I : ℝ}
    (c : SimExtCtx hC p hβ0 hβ1 f α' I) : ℝ := c.Mval + 20 * I

/-- Normalized marginal-information ratio `t = M_eff / I`. -/
@[expose] noncomputable def SimExtCtx.t {X Y : Type u} [Fintype X] [Fintype Y]
    {C : ℕ} {hC : 2 ≤ C} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    {p : PMF (X × Y × Transcript M)} {β : ℝ} {hβ0 : 0 < β} {hβ1 : β ≤ 1 / 64}
    {f : X → Y → Bool} {α' I : ℝ}
    (_c : SimExtCtx hC p hβ0 hβ1 f α' I) : ℝ := ((α' * I + 1) + 20 * I) / I

/-- Log-ratio window `K_ratio = 3 * t`. -/
@[expose] noncomputable def SimExtCtx.K_ratio {X Y : Type u} [Fintype X] [Fintype Y]
    {C : ℕ} {hC : 2 ≤ C} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    {p : PMF (X × Y × Transcript M)} {β : ℝ} {hβ0 : 0 < β} {hβ1 : β ≤ 1 / 64}
    {f : X → Y → Bool} {α' I : ℝ}
    (c : SimExtCtx hC p hβ0 hβ1 f α' I) : ℝ := 3 * c.t

/-- Error parameter `ε = 2^{-(12 * t + 20)}`. -/
@[expose] noncomputable def SimExtCtx.ε {X Y : Type u} [Fintype X] [Fintype Y]
    {C : ℕ} {hC : 2 ≤ C} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    {p : PMF (X × Y × Transcript M)} {β : ℝ} {hβ0 : 0 < β} {hβ1 : β ≤ 1 / 64}
    {f : X → Y → Bool} {α' I : ℝ}
    (_c : SimExtCtx hC p hβ0 hβ1 f α' I) : ℝ :=
  1 / (2 : ℝ) ^ (12 * (((α' * I + 1) + 20 * I) / I) + 20)

/-- Hash range size `H = ⌈1 / ε⌉ + 2`. -/
@[expose] noncomputable def SimExtCtx.H {X Y : Type u} [Fintype X] [Fintype Y]
    {C : ℕ} {hC : 2 ≤ C} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    {p : PMF (X × Y × Transcript M)} {β : ℝ} {hβ0 : 0 < β} {hβ1 : β ≤ 1 / 64}
    {f : X → Y → Bool} {α' I : ℝ}
    (c : SimExtCtx hC p hβ0 hβ1 f α' I) : ℕ := Nat.ceil (1 / c.ε) + 2

/-- Maximum number of Step-3 rejection-sampling iterations `T_cap`. -/
@[expose] noncomputable def SimExtCtx.T_cap {X Y : Type u} [Fintype X] [Fintype Y]
    {C : ℕ} {hC : 2 ≤ C} {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    {p : PMF (X × Y × Transcript M)} {β : ℝ} {hβ0 : 0 < β} {hβ1 : β ≤ 1 / 64}
    {f : X → Y → Bool} {α' I : ℝ}
    (c : SimExtCtx hC p hβ0 hβ1 f α' I) : ℕ :=
  Nat.ceil (c.M_eff * (2 : ℝ) ^ (15 * c.t) / β) + 1

/-- Existence of `SimExtCtx` whenever `extMarginalInfo I p f ≤ α' * I`. -/
theorem exists_simExtCtx {X Y : Type u} [Fintype X] [Fintype Y]
    {C : ℕ} (hC : 2 ≤ C) {M : Fin (C + 1) → Type} [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
    {p : PMF (X × Y × Transcript M)} (hp : IsProtocolDist p)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 64) (hsm : IsBetaSmooth p β)
    {f : X → Y → Bool} {α' I : ℝ} (hα' : 0 < α') (hI : 1 ≤ I)
    (hM_inf : extMarginalInfo I p f ≤ ((α' * I : ℝ) : EReal)) :
    Nonempty (SimExtCtx hC p hβ0 hβ1 f α' I) := by
  classical
  have hI_pos : 0 < I := by linarith
  let Mval : ℝ := α' * I + 1
  let M_eff : ℝ := Mval + 20 * I
  let t : ℝ := M_eff / I
  let K_ratio : ℝ := 3 * t
  let L : ℝ := 5 * M_eff
  let ε : ℝ := 1 / (2 : ℝ) ^ (12 * t + 20)
  have ht_ge : 20 ≤ t := by dsimp [t, M_eff, Mval]; rw [le_div_iff₀ hI_pos]; nlinarith
  have hL_nn : 0 ≤ L := by dsimp [L, M_eff, Mval]; nlinarith
  have hε0 : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 / 2 := by
    dsimp [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
    linarith [Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show (1 : ℝ) ≤ 12 * t + 20 by linarith)]
  have hlt : extMarginalInfo I p f < (Mval : EReal) :=
    lt_of_le_of_lt hM_inf (EReal.coe_lt_coe_iff.mpr (by dsimp [Mval]; linarith))
  obtain ⟨v, ⟨q, hq_rect, rfl⟩, hv_lt⟩ := sInf_lt_iff.mp hlt
  have hq_ub : extMarginalInfoDist I q p f ≤ (Mval : EReal) := hv_lt.le
  have hpt := extMarginalInfoDist_le_iff.mp hq_ub
  have hsupp : q.support ⊆ p.support := fun ⟨x, y, m⟩ h =>
    (pmf_toReal_pos_iff p _).mp (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm (hpt x y m h).1))
  obtain ⟨g₁, g₂, hg₁_nn, hg₂_nn, hfac, hfac_supp⟩ :=
    exists_g1_g2_factorization_strict hp hq_rect hsupp
  let fB : X × Y × Transcript M → ℕ := fun u =>
    Int.natAbs (Int.ceil (Real.logb 2 (g₁ u.1 u.2.2))) +
    Int.natAbs (Int.floor (-Real.logb 2 (g₂ u.2.1 u.2.2) - K_ratio)) +
    Int.natAbs (Int.ceil (-Real.logb 2 (g₂ u.2.1 u.2.2) + K_ratio))
  let B : ℕ := (Finset.univ.image fB).sup id
  have hB_g1 : ∀ x y m, -(B : ℤ) ≤ Int.ceil (Real.logb 2 (g₁ x m)) ∧
      Int.ceil (Real.logb 2 (g₁ x m)) ≤ (B : ℤ) := fun x y m => by
    have h2 := Finset.le_sup (f := id) (Finset.mem_image_of_mem fB (Finset.mem_univ (x, y, m)))
    have hle : Int.natAbs (Int.ceil (Real.logb 2 (g₁ x m))) ≤ B := by
      dsimp [B, fB] at h2 ⊢; omega
    omega
  have hB_cand : ∀ x y m, ∀ z ∈ candZ (g₂ y m) K_ratio, -(B : ℤ) ≤ z ∧ z ≤ (B : ℤ) :=
    fun x y m z hz => by
      rw [mem_candZ_iff] at hz
      have h2 := Finset.le_sup (f := id) (Finset.mem_image_of_mem fB (Finset.mem_univ (x, y, m)))
      have hb1 : Int.natAbs (Int.floor (-Real.logb 2 (g₂ y m) - K_ratio)) ≤ B := by
        dsimp [B, fB] at h2 ⊢; omega
      have hb2 : Int.natAbs (Int.ceil (-Real.logb 2 (g₂ y m) + K_ratio)) ≤ B := by
        dsimp [B, fB] at h2 ⊢; omega
      omega
  let pkg1 := mkRoundSimPkg
    (fun (a : X × M 0) => condPMFX p ⟨1, by omega⟩ a.1 (prefixLT (extBaseM0 a.2) ⟨1, by omega⟩))
    (fun (b : Y × M 0) => extCondPMFPrefix1 hC p b.2)
    hL_nn hε0 hε1
  obtain ⟨N_prop, ν_prop, samp_prop, hsamp_prop⟩ :=
    exists_family_samplePMF (extCondTransPMF p)
  have hN_prop : 0 < N_prop := by obtain ⟨w, _⟩ := ν_prop.support_nonempty; exact w.pos
  obtain ⟨Ω_ζA, instFΩζA, ν_ζA, acc_ζA, hacc_ζA, _⟩ :=
    exists_exact_threshold_pmf (extProbAccA p) (extProbAccA_bounds p)
  obtain ⟨Ω_ζB, instFΩζB, ν_ζB, acc_ζB, hacc_ζB, _⟩ :=
    exists_exact_threshold_pmf (extProbAccB p) (extProbAccB_bounds p)
  let tηA : X × Transcript M → ℝ := fun u =>
    if 0 < g₁ u.1 u.2 then g₁ u.1 u.2 * (2 : ℝ) ^ (-(Int.ceil (Real.logb 2 (g₁ u.1 u.2)) : ℝ))
    else 0
  have htηA : ∀ u, 0 ≤ tηA u ∧ tηA u ≤ 1 := fun ⟨x, m⟩ => by
    dsimp [tηA]; split_ifs with hv
    · refine ⟨by positivity, ?_⟩
      have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show Real.logb 2 (g₁ x m) - (Int.ceil (Real.logb 2 (g₁ x m)) : ℝ) ≤ 0 by
          linarith [Int.le_ceil (Real.logb 2 (g₁ x m))])
      rwa [sub_eq_add_neg, Real.rpow_add (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hv, Real.rpow_zero] at hle
    · exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨Ω_ηA, instFΩηA, ν_ηA, accηA, haccηA_prob, _⟩ := exists_exact_threshold_pmf tηA htηA
  let toIntB : Fin (2 * B + 1) → ℤ := fun k => (k.val : ℤ) - (B : ℤ)
  let fromIntB : ℤ → Fin (2 * B + 1) := fun z =>
    if h : 0 ≤ z + (B : ℤ) ∧ z + (B : ℤ) < (2 * B + 1 : ℤ)
    then ⟨(z + (B : ℤ)).toNat, by omega⟩ else ⟨0, by omega⟩
  have htoFromB : ∀ z : ℤ, -(B : ℤ) ≤ z → z ≤ (B : ℤ) → toIntB (fromIntB z) = z := by
    intro z hz1 hz2
    have hcond : 0 ≤ z + (B : ℤ) ∧ z + (B : ℤ) < (2 * B + 1 : ℤ) := by omega
    dsimp only [toIntB, fromIntB]
    rw [dite_eq_left hcond]
    dsimp only
    omega
  let tηB : (Y × Transcript M) × ℤ → ℝ := fun u =>
    if 0 < g₂ u.1.1 u.1.2 then min 1 (g₂ u.1.1 u.1.2 * (2 : ℝ) ^ ((u.2 : ℝ) - K_ratio)) else 0
  have htηB : ∀ u : (Y × Transcript M) × Fin (2 * B + 1),
      0 ≤ tηB (u.1, toIntB u.2) ∧ tηB (u.1, toIntB u.2) ≤ 1 := fun ⟨_, _⟩ => by
    dsimp [tηB]; split_ifs with hv
    · exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
    · exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨Ω_ηB, instFΩηB, ν_ηB, accηB_fin, haccηB_fin, _⟩ :=
    exists_exact_threshold_pmf
      (fun u : (Y × Transcript M) × Fin (2 * B + 1) => tηB (u.1, toIntB u.2)) htηB
  let accηB : (Y × Transcript M) × ℤ → Ω_ηB → Bool := fun u ω => accηB_fin (u.1, fromIntB u.2) ω
  have haccηB_prob : ∀ u, -(B : ℤ) ≤ u.2 → u.2 ≤ (B : ℤ) →
      (∑ ω : Ω_ηB, if accηB u ω = true then (ν_ηB ω).toReal else 0) = tηB u := fun u h1 h2 => by
    simpa [accηB, htoFromB u.2 h1 h2] using haccηB_fin (u.1, fromIntB u.2)
  exact ⟨{
    hp := hp, hsm := hsm, hα' := hα', hI := hI, q := q, hq_rect := hq_rect, hq_ub := hq_ub,
    g₁ := g₁, g₂ := g₂, hg₁_nn := hg₁_nn, hg₂_nn := hg₂_nn, hfac := hfac, hfac_supp := hfac_supp,
    B := B, hB_g1 := hB_g1, hB_cand := hB_cand, pkg1 := pkg1,
    N_prop := N_prop, hN_prop := hN_prop, ν_prop := ν_prop, samp_prop := samp_prop,
    hsamp_prop := hsamp_prop,
    Ω_ζA := Ω_ζA, instFΩζA := instFΩζA, ν_ζA := ν_ζA, acc_ζA := acc_ζA, hacc_ζA := hacc_ζA,
    Ω_ζB := Ω_ζB, instFΩζB := instFΩζB, ν_ζB := ν_ζB, acc_ζB := acc_ζB, hacc_ζB := hacc_ζB,
    Ω_ηA := Ω_ηA, instFΩηA := instFΩηA, ν_ηA := ν_ηA, accηA := accηA, haccηA_prob := haccηA_prob,
    Ω_ηB := Ω_ηB, instFΩηB := instFΩηB, ν_ηB := ν_ηB, accηB := accηB, haccηB_prob := haccηB_prob
  }⟩

/-! ### Step-3 state evolution, full protocol `extDetProto`, and `extBad_le` -/

section WithCtx

variable {X Y : Type u} [Fintype X] [Fintype Y]
  {C : ℕ} {hC : 2 ≤ C} {M : Fin (C + 1) → Type}
  [∀ j, Fintype (M j)] [∀ j, Nonempty (M j)]
  {p : PMF (X × Y × Transcript M)} {β : ℝ} {hβ0 : 0 < β} {hβ1 : β ≤ 1 / 64}
  {f : X → Y → Bool} {α' I : ℝ}

/-- `Fintype` instance for `c.pkg1.R`. -/
local instance instFR1_ext (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Fintype c.pkg1.R := c.pkg1.instFR
/-- `Fintype` instance for `c.pkg1.Msg`. -/
local instance instFMsg1_ext (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Fintype c.pkg1.Msg :=
  c.pkg1.instFMsg
/-- `Fintype` instance for `c.Ω_ζA`. -/
local instance instFΩζA_ext (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Fintype c.Ω_ζA := c.instFΩζA
/-- `Fintype` instance for `c.Ω_ζB`. -/
local instance instFΩζB_ext (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Fintype c.Ω_ζB := c.instFΩζB
/-- `Fintype` instance for `c.Ω_ηA`. -/
local instance instFΩηA_ext (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Fintype c.Ω_ηA := c.instFΩηA
/-- `Fintype` instance for `c.Ω_ηB`. -/
local instance instFΩηB_ext (c : SimExtCtx hC p hβ0 hβ1 f α' I) : Fintype c.Ω_ηB := c.instFΩηB

/-- Single Step-3 trial randomness `(ω_prop, ω_ζA, ω_ζB)`. -/
abbrev extTrialOmega (c : SimExtCtx hC p hβ0 hβ1 f α' I) :=
  Fin c.N_prop × c.Ω_ζA × c.Ω_ζB

/-- Randomness for all `T_cap` Step-3 trials. -/
abbrev extStep3Omega (c : SimExtCtx hC p hβ0 hβ1 f α' I) :=
  Fin c.T_cap → extTrialOmega c

/-- Hash randomness `h : Fin (2 * B + 1) → Fin H`. -/
abbrev extHash (c : SimExtCtx hC p hβ0 hβ1 f α' I) := Fin (2 * c.B + 1) → Fin c.H

/-- Full shared randomness space of the Section 7.3 protocol. -/
abbrev extOmega (c : SimExtCtx hC p hβ0 hβ1 f α' I) :=
  M 0 × c.pkg1.R × extStep3Omega c × c.Ω_ηA × c.Ω_ηB × extHash c

lemma extH_pos (c : SimExtCtx hC p hβ0 hβ1 f α' I) : 0 < c.H := by dsimp [SimExtCtx.H]; omega

lemma extT_pos (c : SimExtCtx hC p hβ0 hβ1 f α' I) : 0 < c.t := by
  have hα' := c.hα'; have hI : 0 < I := by linarith [c.hI]
  dsimp [SimExtCtx.t]; positivity

lemma extKr_pos (c : SimExtCtx hC p hβ0 hβ1 f α' I) : 0 < c.K_ratio := by
  have := extT_pos c; dsimp [SimExtCtx.K_ratio]; linarith

lemma extEps_pos (c : SimExtCtx hC p hβ0 hβ1 f α' I) : 0 < c.ε := by
  dsimp [SimExtCtx.ε]; positivity

/-- Single-trial PMF `ν_prop × ν_ζA × ν_ζB`. -/
@[expose] noncomputable def extNuTrial (c : SimExtCtx hC p hβ0 hβ1 f α' I) :
    PMF (extTrialOmega c) :=
  pmfProd c.ν_prop (pmfProd c.ν_ζA c.ν_ζB)

/-- Product PMF over all `T_cap` Step-3 trials. -/
@[expose] noncomputable def extNuStep3 (c : SimExtCtx hC p hβ0 hβ1 f α' I) :
    PMF (extStep3Omega c) :=
  PMF.pi fun _ => extNuTrial c

/-- Uniform PMF over `extHash c`. -/
@[expose] noncomputable def extNuHash (c : SimExtCtx hC p hβ0 hβ1 f α' I) : PMF (extHash c) :=
  @PMF.uniformOfFintype (extHash c) _ ⟨fun _ => ⟨0, extH_pos c⟩⟩

/-- Full shared-randomness PMF `extNu c`. -/
@[expose] noncomputable def extNu (c : SimExtCtx hC p hβ0 hβ1 f α' I) : PMF (extOmega c) :=
  pmfProd (margM0 p) (pmfProd c.pkg1.ρ (pmfProd (extNuStep3 c)
    (pmfProd c.ν_ηA (pmfProd c.ν_ηB (extNuHash c)))))

/-- Prefix state `(ℓ, pre : PrefixLE M ℓ)` maintained during Step 3. -/
abbrev ExtPrefixState (C : ℕ) (M : Fin (C + 1) → Type) :=
  Sigma (fun ℓ : Fin (C + 1) => PrefixLE M ℓ)

/-- Initial Step-3 prefix `(1, (m0, m1))`. -/
@[expose] noncomputable def extInitState (m0 : M 0) (m1 : M ⟨1, by omega⟩) :
    ExtPrefixState C M :=
  ⟨⟨1, by omega⟩, prefixLE (Function.update (extBaseM0 m0) ⟨1, by omega⟩ m1) ⟨1, by omega⟩⟩

/-- One Step-3 transition when Alice and Bob hold `(stA, stB)` on trial randomness `tr`. -/
@[expose] noncomputable def extStep3Pair (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (tr : extTrialOmega c)
    (stA stB : ExtPrefixState C M) : ExtPrefixState C M × ExtPrefixState C M :=
  let mtilA := c.samp_prop stA tr.1
  let mtilB := c.samp_prop stB tr.1
  let rA : Fin (C + 1) :=
    if hA : stA.1.val < C then
      ⟨extFrontA p β stA.1 x mtilA, Nat.lt_succ_of_le
        (extScanGt_bounds _ _ (C - (stA.1.val + 1)) (stA.1.val + 1) (by omega)).2⟩
    else ⟨C, Nat.lt_succ_self C⟩
  let rB : Fin (C + 1) :=
    if hB : stB.1.val < C then
      ⟨extFrontB p β stB.1 y mtilB, Nat.lt_succ_of_le
        (extScanGt_bounds _ _ (C - (stB.1.val + 1)) (stB.1.val + 1) (by omega)).2⟩
    else ⟨C, Nat.lt_succ_self C⟩
  let k : Fin (C + 1) := ⟨min rA.val rB.val, lt_of_le_of_lt (min_le_left _ _) rA.isLt⟩
  let zA : Bool := stA.1.val < C && c.acc_ζA (x, ⟨k, stA.1, prefixLE mtilA k⟩) tr.2.1
  let zB : Bool := stB.1.val < C && c.acc_ζB (y, ⟨k, stB.1, prefixLE mtilB k⟩) tr.2.2
  if zA && zB then (⟨k, prefixLE mtilA k⟩, ⟨k, prefixLE mtilB k⟩) else (stA, stB)

/-- Single-state Step-3 transition when Alice and Bob hold the same state `st` (i.e. `stA = stB`).
-/
@[expose] noncomputable def extStep3Single (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (tr : extTrialOmega c) (st : ExtPrefixState C M) : ExtPrefixState C M :=
  if hlt : st.1.val < C then
    let mtil := c.samp_prop st tr.1
    let kv := extFront p β st.1 x y mtil
    let k : Fin (C + 1) := ⟨kv, Nat.lt_succ_of_le (extFront_bounds p β hlt x y mtil).2⟩
    let zA := c.acc_ζA (x, ⟨k, st.1, prefixLE mtil k⟩) tr.2.1
    let zB := c.acc_ζB (y, ⟨k, st.1, prefixLE mtil k⟩) tr.2.2
    if zA && zB then ⟨k, prefixLE mtil k⟩ else st
  else st

theorem extStep3Pair_diag (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (tr : extTrialOmega c) (st : ExtPrefixState C M) :
    extStep3Pair c x y tr st st = (extStep3Single c x y tr st, extStep3Single c x y tr st) := by
  dsimp only [extStep3Pair, extStep3Single]
  by_cases hlt : st.1.val < C
  · simp only [hlt, decide_true, Bool.true_and, ↓reduceDIte]
    let rA : Fin (C + 1) :=
      if hA : st.1.val < C then
        ⟨extFrontA p β st.1 x (c.samp_prop st tr.1), Nat.lt_succ_of_le
          (extScanGt_bounds _ _ (C - (st.1.val + 1)) (st.1.val + 1) (by omega)).2⟩
      else ⟨C, Nat.lt_succ_self C⟩
    let rB : Fin (C + 1) :=
      if hB : st.1.val < C then
        ⟨extFrontB p β st.1 y (c.samp_prop st tr.1), Nat.lt_succ_of_le
          (extScanGt_bounds _ _ (C - (st.1.val + 1)) (st.1.val + 1) (by omega)).2⟩
      else ⟨C, Nat.lt_succ_self C⟩
    have hk : (⟨min rA.val rB.val, lt_of_le_of_lt (min_le_left _ _) rA.isLt⟩ : Fin (C + 1)) =
        ⟨extFront p β st.1 x y (c.samp_prop st tr.1),
          Nat.lt_succ_of_le (extFront_bounds p β hlt x y (c.samp_prop st tr.1)).2⟩ :=
      Fin.ext (by simp [rA, rB, hlt, extFront_eq])
    change (if (c.acc_ζA (x, ⟨⟨min rA.val rB.val, lt_of_le_of_lt (min_le_left _ _) rA.isLt⟩,
          (st.1, prefixLE (c.samp_prop st tr.1)
            ⟨min rA.val rB.val, lt_of_le_of_lt (min_le_left _ _) rA.isLt⟩)⟩) tr.2.1 &&
        c.acc_ζB (y, ⟨⟨min rA.val rB.val, lt_of_le_of_lt (min_le_left _ _) rA.isLt⟩,
          (st.1, prefixLE (c.samp_prop st tr.1)
            ⟨min rA.val rB.val, lt_of_le_of_lt (min_le_left _ _) rA.isLt⟩)⟩) tr.2.2) = true then
      (⟨⟨min rA.val rB.val, lt_of_le_of_lt (min_le_left _ _) rA.isLt⟩,
          prefixLE (c.samp_prop st tr.1)
            ⟨min rA.val rB.val, lt_of_le_of_lt (min_le_left _ _) rA.isLt⟩⟩,
        ⟨⟨min rA.val rB.val, lt_of_le_of_lt (min_le_left _ _) rA.isLt⟩,
          prefixLE (c.samp_prop st tr.1)
            ⟨min rA.val rB.val, lt_of_le_of_lt (min_le_left _ _) rA.isLt⟩⟩)
      else (st, st)) = _
    rw [hk]
    cases c.acc_ζA _ tr.2.1 <;> cases c.acc_ζB _ tr.2.2 <;> simp
  · simp [hlt]

/-- Run `n` Step-3 trials from index `T_cap - n` up to `T_cap - 1` on `(stA, stB)`. -/
@[expose] noncomputable def extStep3LoopPair (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (ω3 : extStep3Omega c) (x : X) (y : Y) :
    (n : ℕ) → n ≤ c.T_cap → ExtPrefixState C M → ExtPrefixState C M →
      ExtPrefixState C M × ExtPrefixState C M
  | 0, _, stA, stB => (stA, stB)
  | n + 1, hn, stA, stB =>
    let idx : Fin c.T_cap := ⟨c.T_cap - (n + 1), by omega⟩
    let nxt := extStep3Pair c x y (ω3 idx) stA stB
    extStep3LoopPair c ω3 x y n (by omega) nxt.1 nxt.2

/-- Run `n` Step-3 trials from index `T_cap - n` up to `T_cap - 1` on a common state `st`. -/
@[expose] noncomputable def extStep3LoopSingle (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (ω3 : extStep3Omega c) (x : X) (y : Y) :
    (n : ℕ) → n ≤ c.T_cap → ExtPrefixState C M → ExtPrefixState C M
  | 0, _, st => st
  | n + 1, hn, st =>
    let idx : Fin c.T_cap := ⟨c.T_cap - (n + 1), by omega⟩
    extStep3LoopSingle c ω3 x y n (by omega) (extStep3Single c x y (ω3 idx) st)

theorem extStep3LoopPair_diag (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (ω3 : extStep3Omega c) (x : X) (y : Y) :
    ∀ (n : ℕ) (hn : n ≤ c.T_cap) (st : ExtPrefixState C M),
      extStep3LoopPair c ω3 x y n hn st st =
        (extStep3LoopSingle c ω3 x y n hn st, extStep3LoopSingle c ω3 x y n hn st) := by
  intro n; induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro hn st
    dsimp only [extStep3LoopPair, extStep3LoopSingle]
    rw [extStep3Pair_diag]
    exact ih (by omega) _

/-- Communication protocol executing `n` Step-3 trials from index `T_cap - n` to `T_cap - 1`. -/
noncomputable def extStep3Proto {Z : Type} (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (ω3 : extStep3Omega c) :
    (n : ℕ) → n ≤ c.T_cap →
    (X → ExtPrefixState C M) → (Y → ExtPrefixState C M) →
    ((X → ExtPrefixState C M) → (Y → ExtPrefixState C M) → Protocol X Y Z) →
    Protocol X Y Z
  | 0, _, stA, stB, cont => cont stA stB
  | n + 1, hn, stA, stB, cont =>
    let idx : Fin c.T_cap := ⟨c.T_cap - (n + 1), by omega⟩
    let tr := ω3 idx
    aliceSendFin (by omega : 0 < C + 1)
      (fun x =>
        if hA : (stA x).1.val < C then
          ⟨extFrontA p β (stA x).1 x (c.samp_prop (stA x) tr.1), Nat.lt_succ_of_le
            (extScanGt_bounds _ _ (C - ((stA x).1.val + 1)) ((stA x).1.val + 1) (by omega)).2⟩
        else ⟨C, Nat.lt_succ_self C⟩)
      fun rA =>
        bobSendFin (by omega : 0 < C + 1)
          (fun y =>
            if hB : (stB y).1.val < C then
              ⟨extFrontB p β (stB y).1 y (c.samp_prop (stB y) tr.1), Nat.lt_succ_of_le
                (extScanGt_bounds _ _ (C - ((stB y).1.val + 1)) ((stB y).1.val + 1) (by omega)).2⟩
            else ⟨C, Nat.lt_succ_self C⟩)
          fun rB =>
            let k : Fin (C + 1) := ⟨min rA.val rB.val, lt_of_le_of_lt (min_le_left _ _) rA.isLt⟩
            aliceSendFin (by norm_num : 0 < 2)
              (fun x =>
                let mtilA := c.samp_prop (stA x) tr.1
                let b := (stA x).1.val < C && c.acc_ζA (x, ⟨k, (stA x).1, prefixLE mtilA k⟩) tr.2.1
                ⟨if b then 1 else 0, by split_ifs <;> omega⟩)
              fun zACode =>
                bobSendFin (by norm_num : 0 < 2)
                  (fun y =>
                    let mtilB := c.samp_prop (stB y) tr.1
                    let b := (stB y).1.val < C && c.acc_ζB (y, ⟨k, (stB y).1,
                      prefixLE mtilB k⟩) tr.2.2
                    ⟨if b then 1 else 0, by split_ifs <;> omega⟩)
                  fun zBCode =>
                    if zACode.val = 1 ∧ zBCode.val = 1 then
                      extStep3Proto c ω3 n (by omega)
                        (fun x => ⟨k, prefixLE (c.samp_prop (stA x) tr.1) k⟩)
                        (fun y => ⟨k, prefixLE (c.samp_prop (stB y) tr.1) k⟩)
                        cont
                    else
                      extStep3Proto c ω3 n (by omega) stA stB cont

theorem extStep3Proto_run {Z : Type} (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (ω3 : extStep3Omega c) :
    ∀ (n : ℕ) (hn : n ≤ c.T_cap)
      (stA : X → ExtPrefixState C M) (stB : Y → ExtPrefixState C M)
      (cont : (X → ExtPrefixState C M) → (Y → ExtPrefixState C M) → Protocol X Y Z)
      (x : X) (y : Y),
      (∀ a₁ a₂ b₁ b₂, a₁ x = a₂ x → b₁ y = b₂ y →
        (cont a₁ b₁).run x y = (cont a₂ b₂).run x y) →
      (extStep3Proto c ω3 n hn stA stB cont).run x y =
        let fin := extStep3LoopPair c ω3 x y n hn (stA x) (stB y)
        (cont (fun _ => fin.1) (fun _ => fin.2)).run x y := by
  intro n; induction n with
  | zero =>
    intro _ stA stB cont x y hcong
    exact hcong _ _ _ _ rfl rfl
  | succ n ih =>
    intro hn stA stB cont x y hcong
    dsimp only [extStep3Proto, extStep3LoopPair, extStep3Pair]
    rw [run_aliceSendFin, run_bobSendFin, run_aliceSendFin, run_bobSendFin]
    dsimp only
    have hcond_eq : ∀ (bA bB : Bool) (P Q : Protocol X Y Z)
        (a b : ExtPrefixState C M × ExtPrefixState C M),
        (P.run x y =
          let fin := extStep3LoopPair c ω3 x y n (by omega) a.1 a.2
          (cont (fun _ => fin.1) (fun _ => fin.2)).run x y) →
        (Q.run x y =
          let fin := extStep3LoopPair c ω3 x y n (by omega) b.1 b.2
          (cont (fun _ => fin.1) (fun _ => fin.2)).run x y) →
        (if (if bA = true then (1 : ℕ) else 0) = 1 ∧ (if bB = true then (1 : ℕ) else 0) = 1
          then P else Q).run x y =
        (let fin := extStep3LoopPair c ω3 x y n (by omega)
          (if (bA && bB) = true then a else b).1 (if (bA && bB) = true then a else b).2
         (cont (fun _ => fin.1) (fun _ => fin.2)).run x y) := by
      intro bA bB P Q a b hP hQ
      cases bA <;> cases bB <;> first | (simpa using hQ) | (simpa using hP)
    exact hcond_eq _ _ _ _ _ _ (ih (by omega) _ _ _ x y hcong) (ih (by omega) _ _ _ x y hcong)

theorem extStep3Proto_depth {Z : Type} (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (ω3 : extStep3Omega c) :
    ∀ (n d : ℕ) (hn : n ≤ c.T_cap)
      (stA : X → ExtPrefixState C M) (stB : Y → ExtPrefixState C M)
      (cont : (X → ExtPrefixState C M) → (Y → ExtPrefixState C M) → Protocol X Y Z),
      (∀ a b, (cont a b).depth ≤ d) →
      (extStep3Proto c ω3 n hn stA stB cont).depth ≤
        n * (2 * Nat.clog 2 (C + 1) + 2) + d := by
  intro n; induction n with
  | zero => intro d _ stA stB cont hd; dsimp only [extStep3Proto]; simpa using hd stA stB
  | succ n ih =>
    intro d hn stA stB cont hd
    dsimp only [extStep3Proto]
    have hc2 : Nat.clog 2 2 = 1 := by decide
    let d0 := n * (2 * Nat.clog 2 (C + 1) + 2) + d
    refine (depth_aliceSendFin_le _ _ _ fun rA =>
      depth_bobSendFin_le _ _ _ fun rB =>
      depth_aliceSendFin_le (d := Nat.clog 2 2 + d0) _ _ _ fun zACode =>
      depth_bobSendFin_le (d := d0) _ _ _ fun zBCode => ?_).trans ?_
    · split_ifs
      · exact ih d (by omega) _ _ cont hd
      · exact ih d (by omega) _ _ cont hd
    · dsimp only [d0]; rw [hc2, Nat.add_mul, one_mul]; omega

/-- Steps 4–5 verification option on candidate transcripts `(mA, mB)` (`external-info.tex:52-60`).
-/
@[expose] noncomputable def extVerifyOpt (c : SimExtCtx hC p hβ0 hβ1 f α' I) (x : X) (y : Y)
    (ηA : c.Ω_ηA) (ηB : c.Ω_ηB) (h : extHash c) (mA mB : Transcript M) : Option Bool :=
  if 0 < c.g₁ x mA ∧ c.accηA (x, mA) ηA = true then
    let hv := evalHash (extH_pos c) h (Int.ceil (Real.logb 2 (c.g₁ x mA)))
    if 0 < c.g₂ y mB then
      let cands := (candZ (c.g₂ y mB) c.K_ratio).filter fun (z : ℤ) =>
        |(z : ℝ) + Real.logb 2 (c.g₂ y mB)| ≤ c.K_ratio ∧ evalHash (extH_pos c) h z = hv
      if hcard : cands.card = 1 then
        let z0 := cands.min' (Finset.card_pos.mp (by omega))
        if c.accηB ((y, mB), z0) ηB = true then
          some (decide (condAdv c.q f mB < 0))
        else none
      else none
    else none
  else none

/-- Output option of the full Section 7.3 protocol before abort-bit fallback. -/
@[expose] noncomputable def extOutOpt (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (ω : extOmega c) : Option Bool :=
  let m0 := ω.1; let r1 := ω.2.1; let ω3 := ω.2.2.1
  let ηA := ω.2.2.2.1; let ηB := ω.2.2.2.2.1; let h := ω.2.2.2.2.2
  let m1A := c.pkg1.outA (x, m0) r1
  match c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) with
  | none => none
  | some m1B =>
    let fin := extStep3LoopPair c ω3 x y c.T_cap le_rfl
      (extInitState (hC := hC) m0 m1A) (extInitState (hC := hC) m0 m1B)
    if fin.1.1.val = C then
      if fin.2.1.val = C then
        extVerifyOpt c x y ηA ηB h
          (extExtendPrefix fin.1.1 fin.1.2) (extExtendPrefix fin.2.1 fin.2.2)
      else none
    else none

lemma extMsg1_pos (c : SimExtCtx hC p hβ0 hβ1 f α' I) : 0 < Fintype.card c.pkg1.Msg := by
  obtain ⟨⟨x0, _, m⟩, _⟩ := p.support_nonempty
  obtain ⟨r0, _⟩ := c.pkg1.ρ.support_nonempty
  exact Fintype.card_pos_iff.mpr ⟨c.pkg1.sendA (x0, m 0) r0⟩

/-- Bob's Step-5 verification code (`2` = `true`, `1` = `false`, `0` = abort). -/
private noncomputable def extBobAns (c : SimExtCtx hC p hβ0 hβ1 f α' I) (h : extHash c)
    (ηB : c.Ω_ηB) (hv : Fin c.H) (y : Y) (mB : Transcript M) : Fin 3 :=
  if 0 < c.g₂ y mB then
    let cands := (candZ (c.g₂ y mB) c.K_ratio).filter fun (z : ℤ) =>
      |(z : ℝ) + Real.logb 2 (c.g₂ y mB)| ≤ c.K_ratio ∧ evalHash (extH_pos c) h z = hv
    if hcard : cands.card = 1 then
      let z0 := cands.min' (Finset.card_pos.mp (by omega))
      if c.accηB ((y, mB), z0) ηB = true then
        if condAdv c.q f mB < 0 then ⟨2, by omega⟩ else ⟨1, by omega⟩
      else ⟨0, by omega⟩
    else ⟨0, by omega⟩
  else ⟨0, by omega⟩

/-- Full deterministic protocol for `SimExtCtx` on shared randomness `ω` and fallback bit `b_rand`.
-/
noncomputable def extDetProto (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (ω : extOmega c) (b_rand : Bool) : Protocol X Y Bool :=
  let m0 := ω.1; let r1 := ω.2.1; let ω3 := ω.2.2.1
  let ηA := ω.2.2.2.1; let ηB := ω.2.2.2.2.1; let h := ω.2.2.2.2.2
  let eMsg := Fintype.equivFin c.pkg1.Msg
  aliceSendFin (extMsg1_pos c) (fun x => eMsg (c.pkg1.sendA (x, m0) r1)) fun code =>
    let msg1 := eMsg.symm code
    bobSendFin (by norm_num : 0 < 2)
      (fun y => ⟨if (c.pkg1.outB (y, m0) r1 msg1).isSome then 1 else 0, by split_ifs <;> omega⟩)
      fun okCode =>
        if okCode.val = 0 then Protocol.output b_rand
        else
          let m1A : X → M ⟨1, by omega⟩ := fun x => c.pkg1.outA (x, m0) r1
          let m1B : Y → M ⟨1, by omega⟩ := fun y =>
            (c.pkg1.outB (y, m0) r1 msg1).getD (Classical.arbitrary _)
          extStep3Proto c ω3 c.T_cap le_rfl
            (fun x => extInitState (hC := hC) m0 (m1A x))
            (fun y => extInitState (hC := hC) m0 (m1B y))
            fun stA stB =>
              aliceSendFin (by omega : 0 < c.H + 1)
                (fun x =>
                  if (stA x).1.val = C then
                    let mA := extExtendPrefix (stA x).1 (stA x).2
                    if 0 < c.g₁ x mA ∧ c.accηA (x, mA) ηA = true then
                      ⟨(evalHash (extH_pos c) h (Int.ceil (Real.logb 2 (c.g₁ x mA)))).val + 1,
                        by omega⟩
                    else ⟨0, by omega⟩
                  else ⟨0, by omega⟩)
                fun hCode =>
                  if h0 : hCode.val = 0 then Protocol.output b_rand
                  else
                    let hv : Fin c.H := ⟨hCode.val - 1, by omega⟩
                    bobSendFin (by norm_num : 0 < 3)
                      (fun y =>
                        if (stB y).1.val = C then
                          extBobAns c h ηB hv y (extExtendPrefix (stB y).1 (stB y).2)
                        else ⟨0, by omega⟩)
                      fun ans =>
                        if ans.val = 2 then Protocol.output true
                        else if ans.val = 1 then Protocol.output false
                        else Protocol.output b_rand

theorem extDetProto_run (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (ω : extOmega c) (b_rand : Bool) (x : X) (y : Y) :
    (extDetProto c ω b_rand).run x y = (extOutOpt c x y ω).getD b_rand := by
  rcases ω with ⟨m0, r1, ω3, ηA, ηB, h⟩
  dsimp only [extDetProto, extOutOpt]
  rw [run_aliceSendFin]; simp only [Equiv.symm_apply_apply]; rw [run_bobSendFin]
  dsimp only
  rcases Option.eq_none_or_eq_some (c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1)) with
    hB1 | ⟨m1B, hB1⟩
  · simp [hB1]
  · simp only [hB1, Option.isSome_some, ↓reduceIte, one_ne_zero]
    have h_step : ∀ (hCode : Fin (c.H + 1)) (b : Y → ExtPrefixState C M),
        (if h0 : hCode.val = 0 then Protocol.output b_rand
         else
           let hv : Fin c.H := ⟨hCode.val - 1, by omega⟩
           bobSendFin (by norm_num : 0 < 3)
             (fun y =>
               if (b y).1.val = C then
                 extBobAns c h ηB hv y (extExtendPrefix (b y).1 (b y).2)
               else ⟨0, by omega⟩)
             fun ans =>
               if ans.val = 2 then Protocol.output true
               else if ans.val = 1 then Protocol.output false
               else Protocol.output b_rand).run x y =
          if h0 : hCode.val = 0 then b_rand
          else
            let hv : Fin c.H := ⟨hCode.val - 1, by omega⟩
            let ans := if (b y).1.val = C then
              extBobAns c h ηB hv y (extExtendPrefix (b y).1 (b y).2)
            else ⟨0, by omega⟩
            if ans.val = 2 then true else if ans.val = 1 then false else b_rand := by
      intro hCode b
      by_cases h0 : hCode.val = 0
      · simp [h0]
      · simp only [h0, ↓reduceDIte, run_bobSendFin]
        split_ifs <;> rfl
    rw [extStep3Proto_run c ω3 c.T_cap le_rfl _ _ _ x y (fun a₁ a₂ b₁ b₂ ha hb => by
      rw [run_aliceSendFin, run_aliceSendFin]
      rw [h_step, h_step]
      exact congrArg₂ (fun (s t : ExtPrefixState C M) =>
        let hCode : Fin (c.H + 1) :=
          if s.1.val = C then
            let mA := extExtendPrefix s.1 s.2
            if 0 < c.g₁ x mA ∧ c.accηA (x, mA) ηA = true then
              ⟨(evalHash (extH_pos c) h (Int.ceil (Real.logb 2 (c.g₁ x mA)))).val + 1, by omega⟩
            else ⟨0, by omega⟩
          else ⟨0, by omega⟩
        if h0 : hCode.val = 0 then b_rand
        else
          let hv : Fin c.H := ⟨hCode.val - 1, by omega⟩
          let ans := if t.1.val = C then
            extBobAns c h ηB hv y (extExtendPrefix t.1 t.2)
          else ⟨0, by omega⟩
          if ans.val = 2 then true else if ans.val = 1 then false else b_rand) ha hb)]
    dsimp only
    rw [hB1, Option.getD_some]
    set fin := extStep3LoopPair c ω3 x y c.T_cap le_rfl
      (extInitState (hC := hC) m0 (c.pkg1.outA (x, m0) r1)) (extInitState (hC := hC) m0 m1B)
    rw [run_aliceSendFin]
    rw [h_step]
    set mA := extExtendPrefix fin.1.1 fin.1.2
    set hCode : Fin (c.H + 1) :=
      if fin.1.1.val = C then
        if 0 < c.g₁ x mA ∧ c.accηA (x, mA) ηA = true then
          ⟨(evalHash (extH_pos c) h (Int.ceil (Real.logb 2 (c.g₁ x mA)))).val + 1, by omega⟩
        else ⟨0, by omega⟩
      else ⟨0, by omega⟩
    by_cases hCA : fin.1.1.val = C
    · by_cases hA : 0 < c.g₁ x mA ∧ c.accηA (x, mA) ηA = true
      · have hhCode : hCode =
            ⟨(evalHash (extH_pos c) h (Int.ceil (Real.logb 2 (c.g₁ x mA)))).val + 1,
              by omega⟩ := by
          dsimp only [hCode]; simp [hCA, hA]
        rw [hhCode]
        simp only [hCA, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
        by_cases hCB : fin.2.1.val = C
        · simp only [hCB, ↓reduceIte, extVerifyOpt]
          rw [show extExtendPrefix fin.1.1 fin.1.2 = mA from rfl]
          simp only [hA, and_self, ↓reduceIte]
          set mB := extExtendPrefix fin.2.1 fin.2.2
          dsimp only [extBobAns]
          by_cases hg2 : 0 < c.g₂ y mB
          · simp only [hg2, ↓reduceIte]
            by_cases hcard : ((candZ (c.g₂ y mB) c.K_ratio).filter fun (z : ℤ) =>
                |(z : ℝ) + Real.logb 2 (c.g₂ y mB)| ≤ c.K_ratio ∧
                evalHash (extH_pos c) h z =
                  evalHash (extH_pos c) h (Int.ceil (Real.logb 2 (c.g₁ x mA)))).card = 1
            · simp only [hcard, ↓reduceDIte]
              by_cases hηB : c.accηB ((y, mB),
                  ((candZ (c.g₂ y mB) c.K_ratio).filter fun (z : ℤ) =>
                    |(z : ℝ) + Real.logb 2 (c.g₂ y mB)| ≤ c.K_ratio ∧
                    evalHash (extH_pos c) h z = evalHash (extH_pos c) h
                      (Int.ceil (Real.logb 2 (c.g₁ x mA)))).min'
                    (Finset.card_pos.mp (by omega))) ηB = true
              · simp only [hηB, ↓reduceIte]
                by_cases hadv : condAdv c.q f mB < 0 <;> simp [hadv]
              · simp [hηB]
            · simp [hcard]
          · simp [hg2]
        · simp [hCB]
      · have hhCode : hCode = ⟨0, by omega⟩ := by
          dsimp only [hCode]; simp [hCA, hA]
        rw [hhCode]
        simp only [↓reduceDIte, hCA, ↓reduceIte]
        by_cases hCB : fin.2.1.val = C <;> simp [hCB, extVerifyOpt, mA, hA]
    · have hhCode : hCode = ⟨0, by omega⟩ := by
        dsimp only [hCode]; simp [hCA]
      rw [hhCode]
      simp [hCA]

/-- Real communication depth bound for `extDetProto`. -/
theorem extDetProto_depth_nat (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (ω : extOmega c) (b_rand : Bool) :
    (extDetProto c ω b_rand).depth ≤
      Nat.clog 2 (Fintype.card c.pkg1.Msg) + 1 +
        c.T_cap * (2 * Nat.clog 2 (C + 1) + 2) +
        Nat.clog 2 (c.H + 1) + 2 := by
  rcases ω with ⟨m0, r1, ω3, ηA, ηB, h⟩
  dsimp only [extDetProto]
  have hc2 : Nat.clog 2 2 = 1 := by decide
  have hc3 : Nat.clog 2 3 = 2 := by decide
  let d1 := c.T_cap * (2 * Nat.clog 2 (C + 1) + 2) + (Nat.clog 2 (c.H + 1) + 2)
  refine (depth_aliceSendFin_le (d := Nat.clog 2 2 + d1) _ _ _ fun _ =>
    depth_bobSendFin_le (d := d1) _ _ _ fun _ => ?_).trans ?_
  · split_ifs
    · simp [Protocol.depth_output]
    · refine extStep3Proto_depth c ω3 c.T_cap (Nat.clog 2 (c.H + 1) + 2) le_rfl _ _ _
        fun _ _ => (depth_aliceSendFin_le (d := 2) _ _ _ fun _ => ?_).trans (by omega)
      split_ifs
      · simp [Protocol.depth_output]
      · refine (depth_bobSendFin_le (d := 0) _ _ _ fun _ => ?_).trans (by rw [hc3])
        split_ifs <;> simp [Protocol.depth_output]
  · dsimp only [d1]; rw [hc2]; omega

/-! ### Events `extG`, `extQ`, `extZ`, `extGood`, and bad-event bound `extBad_le` -/

/-- Event `G`: protocol reaches a non-abort output. -/
@[expose] noncomputable def extG (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (ω : extOmega c) : Prop :=
  (extOutOpt c x y ω).isSome = true

/-- Step-3 final transcript `some m` when `extStep3LoopSingle` reaches `C`, else `none`. -/
@[expose] noncomputable def extStep3Reached (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (m0 : M 0) (m1 : M ⟨1, by omega⟩) (ω3 : extStep3Omega c) :
    Option (Transcript M) :=
  let fin := extStep3LoopSingle c ω3 x y c.T_cap le_rfl (extInitState (hC := hC) m0 m1)
  if fin.1.val = C then some (extExtendPrefix fin.1 fin.2) else none

/-- Rejection-sampling acceptance event `Q` on `(x, y, m, ηA, ηB)` (`external-info.tex:74`). -/
@[expose] noncomputable def extQ (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (m : Transcript M) (ηA : c.Ω_ηA) (ηB : c.Ω_ηB) : Prop :=
  0 < c.g₁ x m ∧ 0 < c.g₂ y m ∧
  c.accηA (x, m) ηA = true ∧
  c.accηB ((y, m), Int.ceil (Real.logb 2 (c.g₁ x m))) ηB = true

/-- Unique-hash event `Z` on `(x, y, m, h)` (`external-info.tex:75`). -/
@[expose] noncomputable def extZ (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (m : Transcript M) (h : extHash c) : Prop :=
  ∀ z ∈ candZ (c.g₂ y m) c.K_ratio,
    z ≠ Int.ceil (Real.logb 2 (c.g₁ x m)) →
    evalHash (extH_pos c) h z ≠ evalHash (extH_pos c) h (Int.ceil (Real.logb 2 (c.g₁ x m)))

/-- Good event `Z ∧ Q ∧ S` with consistent Round-1 output and Step-3 completion at some `m`. -/
@[expose] noncomputable def extGoodAt (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (ω : extOmega c) (m : Transcript M) : Prop :=
  let m0 := ω.1; let r1 := ω.2.1; let ω3 := ω.2.2.1
  let ηA := ω.2.2.2.1; let ηB := ω.2.2.2.2.1; let h := ω.2.2.2.2.2
  c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) = some (c.pkg1.outA (x, m0) r1) ∧
  extStep3Reached c x y m0 (c.pkg1.outA (x, m0) r1) ω3 = some m ∧
  (x, y, m) ∈ setS c.g₁ c.g₂ I c.Mval 20 ∧
  extQ c x y m ηA ηB ∧
  extZ c x y m h

/-- Existential good event `∃ m, extGoodAt c x y ω m`. -/
@[expose] noncomputable def extGood (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (ω : extOmega c) : Prop :=
  ∃ m : Transcript M, extGoodAt c x y ω m

theorem extGoodAt_unique {c : SimExtCtx hC p hβ0 hβ1 f α' I} {x : X} {y : Y} {ω : extOmega c}
    {m₁ m₂ : Transcript M} (h₁ : extGoodAt c x y ω m₁) (h₂ : extGoodAt c x y ω m₂) :
    m₁ = m₂ := by
  have := h₁.2.1.symm.trans h₂.2.1
  exact Option.some.inj this

theorem extOutOpt_of_round1_ok (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (m0 : M 0) (r1 : c.pkg1.R) (ω3 : extStep3Omega c)
    (ηA : c.Ω_ηA) (ηB : c.Ω_ηB) (h : extHash c)
    (hB1 : c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) = some (c.pkg1.outA (x, m0) r1)) :
    extOutOpt c x y (m0, r1, ω3, ηA, ηB, h) =
      match extStep3Reached c x y m0 (c.pkg1.outA (x, m0) r1) ω3 with
      | none => none
      | some m => extVerifyOpt c x y ηA ηB h m m := by
  dsimp only [extOutOpt, extStep3Reached]
  rw [hB1]; dsimp only
  rw [extStep3LoopPair_diag]
  set fin := extStep3LoopSingle c ω3 x y c.T_cap le_rfl
    (extInitState (hC := hC) m0 (c.pkg1.outA (x, m0) r1))
  by_cases hC_eq : fin.1.val = C <;> simp [hC_eq]

theorem extGoodAt_outOpt (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (ω : extOmega c) (m : Transcript M)
    (hGd : extGoodAt c x y ω m) :
    extOutOpt c x y ω = some (decide (condAdv c.q f m < 0)) := by
  rcases ω with ⟨m0, r1, ω3, ηA, ηB, h⟩
  obtain ⟨hB1, hreach, hS, ⟨hg1, hg2, hηA, hηB⟩, hZ⟩ := hGd
  rw [extOutOpt_of_round1_ok c x y m0 r1 ω3 ηA ηB h hB1, hreach]
  dsimp only [extVerifyOpt]
  simp only [hg1, hηA, and_self, hg2, ↓reduceIte]
  have hS_val : |(Int.ceil (Real.logb 2 (c.g₁ x m)) : ℝ) + Real.logb 2 (c.g₂ y m)| ≤ c.K_ratio := by
    have hKr : c.K_ratio = 3 * (c.Mval + 20 * I) / I := by
      dsimp [SimExtCtx.K_ratio, SimExtCtx.t, SimExtCtx.Mval]; ring
    rw [hKr]; exact hS
  have hcands : ((candZ (c.g₂ y m) c.K_ratio).filter fun (z : ℤ) =>
      |(z : ℝ) + Real.logb 2 (c.g₂ y m)| ≤ c.K_ratio ∧
      evalHash (extH_pos c) h z =
        evalHash (extH_pos c) h (Int.ceil (Real.logb 2 (c.g₁ x m)))) =
      {Int.ceil (Real.logb 2 (c.g₁ x m))} := by
    ext z; simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hz_c, _, hz_h⟩; by_contra hne; exact hZ z hz_c hne hz_h
    · rintro rfl; exact ⟨abs_le_implies_mem_candZ hS_val, hS_val, rfl⟩
  have hcard1 : ((candZ (c.g₂ y m) c.K_ratio).filter fun (z : ℤ) =>
      |(z : ℝ) + Real.logb 2 (c.g₂ y m)| ≤ c.K_ratio ∧
      evalHash (extH_pos c) h z =
        evalHash (extH_pos c) h (Int.ceil (Real.logb 2 (c.g₁ x m)))).card = 1 := by
    rw [hcands, Finset.card_singleton]
  simp only [hcard1, ↓reduceDIte]
  have hmin : ((candZ (c.g₂ y m) c.K_ratio).filter fun (z : ℤ) =>
      |(z : ℝ) + Real.logb 2 (c.g₂ y m)| ≤ c.K_ratio ∧
      evalHash (extH_pos c) h z =
        evalHash (extH_pos c) h (Int.ceil (Real.logb 2 (c.g₁ x m)))).min'
      (Finset.card_pos.mp (by omega)) = Int.ceil (Real.logb 2 (c.g₁ x m)) := by
    simp only [hcands, Finset.min'_singleton]
  rw [hmin]; simp [hηB]

theorem extNu_apply (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (m0 : M 0) (r1 : c.pkg1.R) (ω3 : extStep3Omega c)
    (ηA : c.Ω_ηA) (ηB : c.Ω_ηB) (h : extHash c) :
    (extNu c (m0, r1, ω3, ηA, ηB, h)).toReal =
      (margM0 p m0).toReal * ((c.pkg1.ρ r1).toReal * ((extNuStep3 c ω3).toReal *
        ((c.ν_ηA ηA).toReal * ((c.ν_ηB ηB).toReal * (extNuHash c h).toReal)))) := by
  simp only [extNu, pmfProd_apply, ENNReal.toReal_mul]

theorem sum_extOmega {γ : Type*} [AddCommMonoid γ] (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (F : extOmega c → γ) :
    ∑ ω : extOmega c, F ω =
      ∑ m0 : M 0, ∑ r1 : c.pkg1.R, ∑ ω3 : extStep3Omega c,
        ∑ ηA : c.Ω_ηA, ∑ ηB : c.Ω_ηB, ∑ h : extHash c, F (m0, r1, ω3, ηA, ηB, h) := by
  simp_rw [Fintype.sum_prod_type]

theorem SimExtCtx.Mval_eq (c : SimExtCtx hC p hβ0 hβ1 f α' I) : c.Mval = α' * I + 1 := rfl

theorem SimExtCtx.M_eff_eq (c : SimExtCtx hC p hβ0 hβ1 f α' I) : c.M_eff = c.Mval + 20 * I := rfl

theorem SimExtCtx.t_eq (c : SimExtCtx hC p hβ0 hβ1 f α' I) :
    c.t = ((α' * I + 1) + 20 * I) / I := rfl

theorem SimExtCtx.K_ratio_eq (c : SimExtCtx hC p hβ0 hβ1 f α' I) : c.K_ratio = 3 * c.t := rfl

theorem SimExtCtx.ε_eq (c : SimExtCtx hC p hβ0 hβ1 f α' I) :
    c.ε = 1 / (2 : ℝ) ^ (12 * (((α' * I + 1) + 20 * I) / I) + 20) := rfl

theorem SimExtCtx.H_eq (c : SimExtCtx hC p hβ0 hβ1 f α' I) : c.H = Nat.ceil (1 / c.ε) + 2 := rfl

theorem SimExtCtx.T_cap_eq (c : SimExtCtx hC p hβ0 hβ1 f α' I) :
    c.T_cap = Nat.ceil (c.M_eff * (2 : ℝ) ^ (15 * c.t) / β) + 1 := rfl

omit [∀ j, Fintype (M j)] in
theorem extExtendPrefix_apply (k : Fin (C + 1)) (pre : PrefixLE M k) (j : Fin (C + 1)) :
    extExtendPrefix k pre j =
      if hj : j.val ≤ k.val then pre ⟨j, hj⟩ else Classical.arbitrary (M j) := rfl

omit [∀ j, Fintype (M j)] in
theorem extBaseM0_apply (m0 : M 0) (j : Fin (C + 1)) :
    extBaseM0 m0 j = if hj : j = 0 then hj ▸ m0 else Classical.arbitrary (M j) := rfl

omit [Fintype X] [Fintype Y] [∀ j, Fintype (M j)] in
theorem extProbAccA_eq (u : X × Sigma (fun k : Fin (C + 1) => Fin (C + 1) × PrefixLE M k)) :
    extProbAccA p u =
      let x := u.1; let k := u.2.1; let ℓ := u.2.2.1; let mtil := extExtendPrefix k u.2.2.2
      min 1 ((1 / 2 : ℝ) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin (C + 1) =>
            ℓ.val < i.val ∧ i.val ≤ k.val ∧ i.val % 2 = 1),
          if condMsgGivenPrefix p i mtil = 0 then 0
          else condMsgGivenX p i x mtil / condMsgGivenPrefix p i mtil) := rfl

omit [Fintype X] [Fintype Y] [∀ j, Fintype (M j)] in
theorem extProbAccB_eq (u : Y × Sigma (fun k : Fin (C + 1) => Fin (C + 1) × PrefixLE M k)) :
    extProbAccB p u =
      let y := u.1; let k := u.2.1; let ℓ := u.2.2.1; let mtil := extExtendPrefix k u.2.2.2
      min 1 ((1 / 2 : ℝ) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin (C + 1) =>
            ℓ.val < i.val ∧ i.val ≤ k.val ∧ i.val % 2 = 0),
          if condMsgGivenPrefix p i mtil = 0 then 0
          else condMsgGivenY p i y mtil / condMsgGivenPrefix p i mtil) := rfl

theorem extNuTrial_eq (c : SimExtCtx hC p hβ0 hβ1 f α' I) :
    extNuTrial c = pmfProd c.ν_prop (pmfProd c.ν_ζA c.ν_ζB) := rfl

theorem extNuStep3_eq (c : SimExtCtx hC p hβ0 hβ1 f α' I) :
    extNuStep3 c = PMF.pi fun _ => extNuTrial c := rfl

omit [∀ j, Fintype (M j)] in
theorem extInitState_eq (m0 : M 0) (m1 : M ⟨1, by omega⟩) :
    extInitState (hC := hC) m0 m1 =
      ⟨⟨1, by omega⟩, prefixLE (Function.update (extBaseM0 m0) ⟨1, by omega⟩ m1) ⟨1, by omega⟩⟩ :=
  rfl

theorem extStep3Single_eq (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (tr : extTrialOmega c) (st : ExtPrefixState C M) :
    extStep3Single c x y tr st =
      if hlt : st.1.val < C then
        let mtil := c.samp_prop st tr.1
        let kv := extFront p β st.1 x y mtil
        let k : Fin (C + 1) := ⟨kv, Nat.lt_succ_of_le (extFront_bounds p β hlt x y mtil).2⟩
        let zA := c.acc_ζA (x, ⟨k, st.1, prefixLE mtil k⟩) tr.2.1
        let zB := c.acc_ζB (y, ⟨k, st.1, prefixLE mtil k⟩) tr.2.2
        if zA && zB then ⟨k, prefixLE mtil k⟩ else st
      else st := rfl

@[simp] theorem extStep3LoopSingle_zero (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (ω3 : extStep3Omega c) (x : X) (y : Y) (hn : 0 ≤ c.T_cap) (st : ExtPrefixState C M) :
    extStep3LoopSingle c ω3 x y 0 hn st = st := rfl

@[simp] theorem extStep3LoopSingle_succ (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (ω3 : extStep3Omega c) (x : X) (y : Y) (n : ℕ) (hn : n + 1 ≤ c.T_cap)
    (st : ExtPrefixState C M) :
    extStep3LoopSingle c ω3 x y (n + 1) hn st =
      extStep3LoopSingle c ω3 x y n (by omega)
        (extStep3Single c x y (ω3 ⟨c.T_cap - (n + 1), by omega⟩) st) := rfl

theorem extStep3Reached_eq (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (m0 : M 0) (m1 : M ⟨1, by omega⟩) (ω3 : extStep3Omega c) :
    extStep3Reached c x y m0 m1 ω3 =
      let fin := extStep3LoopSingle c ω3 x y c.T_cap le_rfl (extInitState (hC := hC) m0 m1)
      if fin.1.val = C then some (extExtendPrefix fin.1 fin.2) else none := rfl

theorem extQ_iff (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (m : Transcript M) (ηA : c.Ω_ηA) (ηB : c.Ω_ηB) :
    extQ c x y m ηA ηB ↔
      0 < c.g₁ x m ∧ 0 < c.g₂ y m ∧ c.accηA (x, m) ηA = true ∧
        c.accηB ((y, m), Int.ceil (Real.logb 2 (c.g₁ x m))) ηB = true := Iff.rfl

theorem extZ_iff (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (m : Transcript M) (h : extHash c) :
    extZ c x y m h ↔
      ∀ z ∈ candZ (c.g₂ y m) c.K_ratio, z ≠ Int.ceil (Real.logb 2 (c.g₁ x m)) →
        evalHash (extH_pos c) h z ≠ evalHash (extH_pos c) h (Int.ceil (Real.logb 2 (c.g₁ x m))) :=
  Iff.rfl

theorem extGoodAt_iff (c : SimExtCtx hC p hβ0 hβ1 f α' I)
    (x : X) (y : Y) (ω : extOmega c) (m : Transcript M) :
    extGoodAt c x y ω m ↔
      c.pkg1.outB (y, ω.1) ω.2.1 (c.pkg1.sendA (x, ω.1) ω.2.1) = some (c.pkg1.outA (x, ω.1) ω.2.1) ∧
      extStep3Reached c x y ω.1 (c.pkg1.outA (x, ω.1) ω.2.1) ω.2.2.1 = some m ∧
      (x, y, m) ∈ setS c.g₁ c.g₂ I c.Mval 20 ∧
      extQ c x y m ω.2.2.2.1 ω.2.2.2.2.1 ∧
      extZ c x y m ω.2.2.2.2.2 := Iff.rfl

theorem extG_iff (c : SimExtCtx hC p hβ0 hβ1 f α' I) (x : X) (y : Y) (ω : extOmega c) :
    extG c x y ω ↔ (extOutOpt c x y ω).isSome = true := Iff.rfl

theorem extVerifyOpt_eq (c : SimExtCtx hC p hβ0 hβ1 f α' I) (x : X) (y : Y)
    (ηA : c.Ω_ηA) (ηB : c.Ω_ηB) (h : extHash c) (mA mB : Transcript M) :
    extVerifyOpt c x y ηA ηB h mA mB =
      if 0 < c.g₁ x mA ∧ c.accηA (x, mA) ηA = true then
        let hv := evalHash (extH_pos c) h (Int.ceil (Real.logb 2 (c.g₁ x mA)))
        if 0 < c.g₂ y mB then
          let cands := (candZ (c.g₂ y mB) c.K_ratio).filter fun (z : ℤ) =>
            |(z : ℝ) + Real.logb 2 (c.g₂ y mB)| ≤ c.K_ratio ∧ evalHash (extH_pos c) h z = hv
          if hcard : cands.card = 1 then
            let z0 := cands.min' (Finset.card_pos.mp (by omega))
            if c.accηB ((y, mB), z0) ηB = true then
              some (decide (condAdv c.q f mB < 0))
            else none
          else none
        else none
      else none := rfl

theorem extOutOpt_eq (c : SimExtCtx hC p hβ0 hβ1 f α' I) (x : X) (y : Y) (ω : extOmega c) :
    extOutOpt c x y ω =
      let m0 := ω.1; let r1 := ω.2.1; let ω3 := ω.2.2.1
      let ηA := ω.2.2.2.1; let ηB := ω.2.2.2.2.1; let h := ω.2.2.2.2.2
      let m1A := c.pkg1.outA (x, m0) r1
      match c.pkg1.outB (y, m0) r1 (c.pkg1.sendA (x, m0) r1) with
      | none => none
      | some m1B =>
        let fin := extStep3LoopPair c ω3 x y c.T_cap le_rfl
          (extInitState (hC := hC) m0 m1A) (extInitState (hC := hC) m0 m1B)
        if fin.1.1.val = C then
          if fin.2.1.val = C then
            extVerifyOpt c x y ηA ηB h
              (extExtendPrefix fin.1.1 fin.1.2) (extExtendPrefix fin.2.1 fin.2.2)
          else none
        else none := rfl

end WithCtx

end SimExternalProto

end Papers.arxiv_2312_03076
