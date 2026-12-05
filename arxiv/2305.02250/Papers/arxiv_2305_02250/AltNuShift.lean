module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cesar Ceballos, Clément Chenevière, "On
   linear intervals in the alt $\nu$-Tamari lattices", arXiv:2305.02250v1,
   https://arxiv.org/abs/2305.02250v1, DOI: https://doi.org/10.5070/c64264254. Original paper
   Copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.NuTamari.RightFlushing
public import PaperLib.Order.Interval.LinearInterval
public import Papers.arxiv_2305_02250.AltNuPaths
import Mathlib.Algebra.BigOperators.Fin

/-!
# Extreme Cases, Order Extension, $\check{\nu}$ Shift Reduction, and the Alt $\nu$-Tamari Lattice

Given a fixed lattice path $\nu = (\nu_0, \dots, \nu_n)$ and an increment vector
$\delta = (\delta_1, \dots, \delta_n)$ (`w : Fin n → ℕ` with `hw : IsIncrementVec ν w`), this
module formalizes the structural results on the alt $\nu$-Tamari poset $\mathrm{Tam}_\nu(\delta)$
from `arXiv:2305.02250v1` (`alt-nu-tamari.tex`, Section 4.1, lines
703–784, and Section 6.1, lines 1493–1497):

- **Extreme increment vectors $\delta^{\min}$ and $\delta^{\max}$**: proves that for $\delta = 0$,
  $\mathrm{Tam}_\nu(\delta^{\min})$ is order-isomorphic to the $\nu$-Dyck lattice `NuDyck ν`
  (`WeightTamari.zeroOrderIsoNuDyck`), and that for $\delta = (\nu_1, \dots, \nu_n)$, step
  $\delta$-elevations coincide with $\nu$-elevations (`weightElevation_max_eq_nuElevation`) and
  $\mathrm{Tam}_\nu(\delta^{\max})$ is order-isomorphic to the classical $\nu$-Tamari lattice
  `NuTamari ν` (`WeightTamari.maxOrderIsoNuTamari`).
- **Poset extension under $\delta \le \delta'$**: proves that coordinatewise smaller increment
  vectors induce finer Tamari orders (`WeightTamari.le_of_le`, `WeightTamari.lt_of_lt`).
- **The $\check{\nu}$ shift reduction, covers, and interval realization**: defines the shifted path
  $\check{\nu} = (\check{\nu}_0, \delta_1, \dots, \delta_n)$ (`checkNu`), embeds $\nu$-paths into
  $\check{\nu}$-paths (`NuPath.toCheckNu`), shows that $\delta$-rotations coincide with
  $\check{\nu}$-rotations (`weightRotate_toCheckNu_eq_nuRotate`,
  `weightRotationStep_toCheckNu_iff_nuRotationStep`), identifies $\mathrm{Tam}_\nu(\delta)$ with
  the restriction of $\mathrm{Tam}_{\check{\nu}}$ to paths above $\nu$ and with the interval
  $[\nu, 1^\nu]$ (`weightTamariLE_toCheckNu_iff_nuTamariLE`, `WeightTamari.orderIsoIciCheckNu`,
  `WeightTamari.orderIsoIccCheckNu`), and proves that covering relations in
  $\mathrm{Tam}_\nu(\delta)$ are precisely $\delta$-rotations (`WeightTamari.covBy_iff`).
- **Alt $\nu$-Tamari lattice structure**: transports computable order decidability, local
  finiteness, and the bounded lattice structure from `NuTamari (checkNu ν w)` to
  `WeightTamari ν w hw` (`WeightTamari.instLattice`, `WeightTamari.toCheckNu_rightFlush_inf`,
  `WeightTamari.toCheckNu_rightFlush_sup`).
- **Sharpness of $\check{\nu}_i \le \nu_i$**: proves that for a path $\check{\nu}$ weakly below
  $\nu$ violating $\check{\nu}_i \le \nu_i$ for some $i > 0$ (`ν = ![1, 0, 1]`,
  `ν_bad = ![1, 1, 0]`), the upper subposet of $\nu$-paths in $\mathrm{Tam}_{\check{\nu}}$ has two
  distinct minimal elements, fails to be a lattice, and fails linear-interval invariance
  (`wrongCheckNu_nonLattice_and_linearIntervals_witness`).

## Main declarations

- `Papers.arxiv_2305_02250.excursionEndRow_zero`, `Papers.arxiv_2305_02250.weightRotate_zero`,
  `Papers.arxiv_2305_02250.weightRotationStep_zero_iff`,
  `Papers.arxiv_2305_02250.weightTamariLE_zero_iff_nuDyck_le`,
  `Papers.arxiv_2305_02250.WeightTamari.zeroOrderIsoNuDyck`.
- `Papers.arxiv_2305_02250.weightElevation_max_eq_nuElevation`,
  `Papers.arxiv_2305_02250.excursionEndRow_max`, `Papers.arxiv_2305_02250.weightRotate_max`,
  `Papers.arxiv_2305_02250.weightRotationStep_max_iff`,
  `Papers.arxiv_2305_02250.weightTamariLE_max_iff`,
  `Papers.arxiv_2305_02250.WeightTamari.maxOrderIsoNuTamari`.
- `Papers.arxiv_2305_02250.excursionEndRow_le_of_le`,
  `Papers.arxiv_2305_02250.WeightTamariLE.transferStep_of_le`,
  `Papers.arxiv_2305_02250.WeightTamariLE.of_le`,
  `Papers.arxiv_2305_02250.WeightTamari.le_of_le`,
  `Papers.arxiv_2305_02250.WeightTamari.lt_of_lt`.
- `Papers.arxiv_2305_02250.checkNu`, `Papers.arxiv_2305_02250.NuPath.toCheckNu`,
  `Papers.arxiv_2305_02250.NuPath.ofCheckNu`,
  `Papers.arxiv_2305_02250.excursionEndRow_toCheckNu`,
  `Papers.arxiv_2305_02250.weightRotate_toCheckNu_eq_nuRotate`,
  `Papers.arxiv_2305_02250.weightTamariLE_toCheckNu_iff_nuTamariLE`,
  `Papers.arxiv_2305_02250.WeightTamari.orderIsoIciCheckNu`,
  `Papers.arxiv_2305_02250.WeightTamari.orderIsoIccCheckNu`,
  `Papers.arxiv_2305_02250.WeightTamari.covBy_iff`.
- `Papers.arxiv_2305_02250.WeightTamari.instLattice`,
  `Papers.arxiv_2305_02250.WeightTamari.toCheckNu_rightFlush_inf`,
  `Papers.arxiv_2305_02250.WeightTamari.toCheckNu_rightFlush_sup`,
  `Papers.arxiv_2305_02250.UpperNuTamari`,
  `Papers.arxiv_2305_02250.wrongCheckNu_nonLattice_and_linearIntervals_witness`.

## Source correspondence

Corresponds to `alt-nu-tamari.tex` (`arXiv:2305.02250v1`,
Section 4.1, lines 703–784, and Section 6.1, lines 1493–1497):
- Extreme choices $\delta^{\min}, \delta^{\max}$ and equality of $\delta^{\max}$-elevation with
  $\nu$-elevation (lines 703–708, 717–719): `WeightTamari.zeroOrderIsoNuDyck`,
  `weightElevation_max_eq_nuElevation`, `WeightTamari.maxOrderIsoNuTamari`.
-  items (1)–(4) (lines 723–749): `checkNu`, `eastCount_checkNu`,
  `prefixSum_nu_le_checkNu`, `NuPath.toCheckNu`, `weightRotate_toCheckNu_eq_nuRotate`,
  `weightTamariLE_toCheckNu_iff_nuTamariLE`, `WeightTamari.covBy_iff`,
  `WeightTamari.orderIsoIciCheckNu`, `WeightTamari.orderIsoIccCheckNu`.
-  (lines 751–758): `WeightTamari.instLattice`,
  `WeightTamari.toCheckNu_rightFlush_inf`, `WeightTamari.toCheckNu_rightFlush_sup`.
- Sharpness remarks when $\check{\nu}_i \not\le \nu_i$ (lines 760–762 and ,
  lines 1493–1497): `UpperNuTamari`, `isUpperSet_upperNuTamari`,
  `wrongCheckNu_nonLattice_and_linearIntervals_witness`.
-  (lines 771–784): `excursionEndRow_le_of_le`,
  `WeightTamariLE.transferStep_of_le`, `WeightTamariLE.of_le`, `WeightTamari.le_of_le`,
  `WeightTamari.lt_of_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_02250

open PaperLib PaperLib.Combinatorics Finset

/-! ### Private Helpers -/

section Helpers

private lemma weightEndAlt_sub_le_of_le {n : ℕ} {ν : Fin (n + 1) → ℕ} {w₁ w₂ : Fin n → ℕ}
    (hle : w₁ ≤ w₂) (μ : NuPath ν) {r s : Fin (n + 1)} (hrs : r ≤ s) :
    weightEndAlt w₁ μ s - weightEndAlt w₁ μ r ≤
      weightEndAlt w₂ μ s - weightEndAlt w₂ μ r := by
  rw [weightEndAlt_sub_eq w₁ μ hrs, weightEndAlt_sub_eq w₂ μ hrs]
  exact Finset.sum_le_sum fun k _ ↦ by
    have hk : (w₁ k : ℤ) ≤ (w₂ k : ℤ) := Int.ofNat_le.mpr (hle k)
    omega

private lemma orderIso_covBy_iff {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β)
    {a b : α} : e a ⋖ e b ↔ a ⋖ b := by
  simp only [CovBy, e.lt_iff_lt]
  refine and_congr_right fun _ ↦
    ⟨fun h c hac hcb ↦ h (e.lt_iff_lt.mpr hac) (e.lt_iff_lt.mpr hcb),
      fun h c hac hcb ↦ h (by rwa [← e.lt_iff_lt, e.apply_symm_apply])
        (by rwa [← e.lt_iff_lt, e.apply_symm_apply])⟩

end Helpers

/-! ### Extreme Increment Vectors $\delta^{\min}$ and $\delta^{\max}$ -/

section ExtremeWeights

/-- At increment vector $\delta^{\min} = 0$, every excursion from valley `r` terminates at the very
next row `r.succ`. -/
@[simp, grind =] theorem excursionEndRow_zero {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (μ : NuPath ν) (r : Fin n) :
    excursionEndRow 0 (IsIncrementVec.zero ν) μ r = r.succ := by
  refine (excursionEndRow_eq_iff 0 (IsIncrementVec.zero ν) μ r).mpr ⟨by simp, ?_, ?_⟩
  · have hsub := weightEndAlt_sub_eq 0 μ (show r.castSucc ≤ r.succ by simp [Fin.le_def])
    have hfilt : (Finset.univ.filter fun k : Fin n ↦ r.1 ≤ k.1 ∧ k.1 < r.1 + 1) = {r} := by
      ext k; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
    rw [Fin.val_castSucc, Fin.val_succ, hfilt, Finset.sum_singleton] at hsub
    simp only [Pi.zero_apply, Nat.cast_zero, zero_sub] at hsub; omega
  · intro t hrt hts; rw [Fin.lt_def, Fin.val_succ] at hts; omega

/-- At increment vector $\delta^{\min} = 0$, weighted rotation agrees with `NuDyck.valleyFlip`. -/
@[simp, grind =] theorem weightRotate_zero {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (μ : NuPath ν) (r : Fin n) (hk : 1 ≤ μ.rowSteps r.castSucc) :
    weightRotate 0 (IsIncrementVec.zero ν) μ r hk = NuDyck.valleyFlip μ r hk := by
  ext i; rw [rowSteps_weightRotate, excursionEndRow_zero, NuDyck.rowSteps_valleyFlip]

/-- Single `0`-weighted rotations are precisely covering relations in `NuDyck ν`. -/
@[simp, grind =] theorem weightRotationStep_zero_iff {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {μ μ' : NuPath ν} :
    WeightRotationStep ν 0 (IsIncrementVec.zero ν) μ μ' ↔ (⟨μ⟩ : NuDyck ν) ⋖ ⟨μ'⟩ := by
  constructor
  · intro h
    rcases weightRotationStep_iff.mp h with ⟨r, hk, rfl⟩
    rw [weightRotate_zero]; exact NuDyck.covBy_iff.mpr ⟨r, hk, rfl⟩
  · intro h
    rcases NuDyck.covBy_iff.mp h with ⟨r, hk, hvf⟩
    exact weightRotationStep_iff.mpr ⟨r, hk, by rw [weightRotate_zero]; exact hvf⟩

/-- At increment vector $\delta^{\min} = 0$, `WeightTamariLE` coincides with the $\nu$-Dyck order on
`NuDyck ν`. -/
@[simp, grind =] theorem weightTamariLE_zero_iff_nuDyck_le {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {μ μ' : NuPath ν} :
    WeightTamariLE ν 0 (IsIncrementVec.zero ν) μ μ' ↔ (⟨μ⟩ : NuDyck ν) ≤ ⟨μ'⟩ := by
  constructor
  · exact WeightTamariLE.nuDyck_le
  · intro hle
    have haux : ∀ (d : ℕ) (η : NuPath ν), (⟨η⟩ : NuDyck ν) ≤ ⟨μ'⟩ →
        (∑ j : Fin (n + 1),
          (TauCeti.prefixSum (j.1 + 1) η.rowSteps -
            TauCeti.prefixSum (j.1 + 1) μ'.rowSteps)) = d →
        WeightTamariLE ν 0 (IsIncrementVec.zero ν) η μ' := by
      intro d; induction d with
      | zero =>
        intro η hη hd
        have hall0 := Finset.sum_eq_zero_iff.mp hd
        have heq : η = μ' := NuPath.ext_of_prefixSum fun j ↦ by
          have h1 := NuDyck.le_iff.mp hη j
          have h2 := hall0 j (Finset.mem_univ j)
          dsimp only at h1; omega
        rw [heq]
      | succ d ih =>
        intro η hη hd
        have hlt_ex : ∃ j : ℕ, ∃ _ : j < n + 1,
            TauCeti.prefixSum (j + 1) μ'.rowSteps < TauCeti.prefixSum (j + 1) η.rowSteps := by
          by_contra hnone; push Not at hnone
          have hd0 : (∑ j : Fin (n + 1),
              (TauCeti.prefixSum (j.1 + 1) η.rowSteps -
                TauCeti.prefixSum (j.1 + 1) μ'.rowSteps)) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by have := hnone j.1 j.isLt; omega
          omega
        classical
        let j₀ : ℕ := Nat.find hlt_ex
        obtain ⟨hj₀_lt, hj₀_strict⟩ := Nat.find_spec hlt_ex
        change j₀ < n + 1 at hj₀_lt
        change TauCeti.prefixSum (j₀ + 1) μ'.rowSteps <
          TauCeti.prefixSum (j₀ + 1) η.rowSteps at hj₀_strict
        have hj₀_lt_n : j₀ < n := by
          by_contra hge
          have hj_eq : j₀ + 1 = n + 1 := by omega
          rw [hj_eq, TauCeti.prefixSum_of_le le_rfl, TauCeti.prefixSum_of_le le_rfl,
            μ'.sum_eq, η.sum_eq] at hj₀_strict
          omega
        let k : Fin n := ⟨j₀, hj₀_lt_n⟩
        have hk_val : k.1 = j₀ := rfl
        have hk_pos : 1 ≤ η.rowSteps k.castSucc := by
          by_cases h0 : j₀ = 0
          · have h1 : TauCeti.prefixSum 1 η.rowSteps = η.rowSteps 0 := by
              rw [TauCeti.prefixSum_succ (Nat.zero_lt_succ _), TauCeti.prefixSum_zero, zero_add]
              rfl
            have h2 : TauCeti.prefixSum 1 μ'.rowSteps = μ'.rowSteps 0 := by
              rw [TauCeti.prefixSum_succ (Nat.zero_lt_succ _), TauCeti.prefixSum_zero, zero_add]
              rfl
            rw [show k.castSucc = 0 from Fin.ext h0]; rw [h0, zero_add] at hj₀_strict; omega
          · have hprev_not := Nat.find_min hlt_ex (show j₀ - 1 < j₀ by omega)
            push Not at hprev_not
            have hprev_eq : TauCeti.prefixSum j₀ η.rowSteps = TauCeti.prefixSum j₀ μ'.rowSteps := by
              have h1 := hprev_not (by omega)
              have h2 := NuDyck.le_iff.mp hη ⟨j₀ - 1, by omega⟩
              dsimp only at h2
              rw [show j₀ - 1 + 1 = j₀ by omega] at h1 h2
              exact le_antisymm h1 h2
            have hps_η := TauCeti.prefixSum_succ hj₀_lt η.rowSteps
            have hps_μ' := TauCeti.prefixSum_succ hj₀_lt μ'.rowSteps
            rw [show (⟨j₀, hj₀_lt⟩ : Fin (n + 1)) = k.castSucc from Fin.ext rfl] at hps_η
            omega
        let η₁ := weightRotate 0 (IsIncrementVec.zero ν) η k hk_pos
        have hη₁_le : (⟨η₁⟩ : NuDyck ν) ≤ ⟨μ'⟩ := NuDyck.le_iff.mpr fun j ↦ by
          dsimp only [η₁]; rw [weightRotate_zero, NuDyck.prefixSum_valleyFlip]
          split_ifs with hjk
          · rw [show j.1 + 1 = j₀ + 1 from hjk]; exact Nat.le_pred_of_lt hj₀_strict
          · exact NuDyck.le_iff.mp hη j
        have hd_next : (∑ j : Fin (n + 1),
            (TauCeti.prefixSum (j.1 + 1) η₁.rowSteps -
              TauCeti.prefixSum (j.1 + 1) μ'.rowSteps)) = d := by
          have hterm : ∀ j : Fin (n + 1),
              (TauCeti.prefixSum (j.1 + 1) η₁.rowSteps -
                TauCeti.prefixSum (j.1 + 1) μ'.rowSteps) + (if j = k.castSucc then 1 else 0) =
              TauCeti.prefixSum (j.1 + 1) η.rowSteps -
                TauCeti.prefixSum (j.1 + 1) μ'.rowSteps := fun j ↦ by
            dsimp only [η₁]; rw [weightRotate_zero, NuDyck.prefixSum_valleyFlip]
            by_cases hjk : j = k.castSucc
            · subst hjk
              rw [ite_eq_left rfl, ite_eq_left (by simp [Fin.val_castSucc]), Fin.val_castSucc,
                hk_val]; omega
            · have hne : j.1 + 1 ≠ k.1 + 1 := fun h ↦
                hjk (Fin.ext (by rw [Fin.val_castSucc]; omega))
              rw [ite_eq_right hne, ite_eq_right hjk, add_zero]
          have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin (n + 1))) = univ)
            fun j _ ↦ hterm j
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), hd]
            at hsum
          omega
        exact WeightTamariLE.trans (WeightTamariLE.single ⟨k, hk_pos, rfl⟩)
          (ih η₁ hη₁_le hd_next)
    exact haux _ μ hle rfl

namespace WeightTamari

/-- Canonical order isomorphism identifying `WeightTamari ν 0 (IsIncrementVec.zero ν)` with the
$\nu$-Dyck lattice `NuDyck ν`. -/
def zeroOrderIsoNuDyck {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    WeightTamari ν 0 (IsIncrementVec.zero ν) ≃o NuDyck ν where
  toFun x := ⟨x.path⟩
  invFun y := ⟨y.path⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {_ _} := by
    rw [WeightTamari.le_iff]; exact weightTamariLE_zero_iff_nuDyck_le.symm

/-- Forward evaluation of `WeightTamari.zeroOrderIsoNuDyck`. -/
@[simp, grind =] theorem zeroOrderIsoNuDyck_apply {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (x : WeightTamari ν 0 (IsIncrementVec.zero ν)) :
    zeroOrderIsoNuDyck ν x = ⟨x.path⟩ := rfl

/-- Inverse evaluation of `WeightTamari.zeroOrderIsoNuDyck`. -/
@[simp, grind =] theorem zeroOrderIsoNuDyck_symm_apply {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (y : NuDyck ν) :
    (zeroOrderIsoNuDyck ν).symm y = ⟨y.path⟩ := rfl

end WeightTamari

/-- For $\delta = \delta^{\max}$ (`fun i ↦ ν i.succ`), the $\delta$-elevation of every step word
equals its classical $\nu$-elevation `nuElevation ν`. -/
theorem weightElevation_max_eq_nuElevation {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (r : ℕ) (s : List Bool) :
    weightElevation (fun i ↦ ν i.succ) r s = nuElevation ν r s := by
  induction s generalizing r with
  | nil => rfl
  | cons b s ih => cases b <;> simp [ih]

/-- For $\delta = \delta^{\max}$ (`fun i ↦ ν i.succ`), row-end $\delta$-altitude equals row-end
$\nu$-altitude shifted by `-(ν 0 : ℤ)`. -/
theorem weightEndAlt_max {n : ℕ} {ν : Fin (n + 1) → ℕ} (μ : NuPath ν) (s : Fin (n + 1)) :
    weightEndAlt (fun i ↦ ν i.succ) μ s = nuEndAlt μ s - (ν 0 : ℤ) := by
  rw [weightEndAlt_def, weightAltitude_max, nuEndAlt_def, nuAltitude_def]

/-- For $\delta = \delta^{\max}$ (`fun i ↦ ν i.succ`), the $\delta$-excursion return row agrees
with `nuExcursionEndRow`. -/
@[simp, grind =] theorem excursionEndRow_max {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {hw : IsIncrementVec ν (fun i ↦ ν i.succ)} (μ : NuPath ν) (r : Fin n) :
    excursionEndRow (fun i ↦ ν i.succ) hw μ r = nuExcursionEndRow μ r := by
  refine (excursionEndRow_eq_iff (fun i ↦ ν i.succ) hw μ r).mpr
    ⟨lt_nuExcursionEndRow μ r, ?_, fun t hrt hts ↦ ?_⟩ <;>
    rw [weightEndAlt_max, weightEndAlt_max]
  · have := nuEndAlt_nuExcursionEndRow_le μ r; omega
  · have := lt_nuEndAlt_of_lt_nuExcursionEndRow μ r hrt hts; omega

/-- For $\delta = \delta^{\max}$ (`fun i ↦ ν i.succ`), single $\delta$-rotation agrees with
classical $\nu$-rotation `NuPath.nuRotate`. -/
@[simp, grind =] theorem weightRotate_max {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {hw : IsIncrementVec ν (fun i ↦ ν i.succ)} (μ : NuPath ν) (r : Fin n)
    (hk : 1 ≤ μ.rowSteps r.castSucc) :
    weightRotate (fun i ↦ ν i.succ) hw μ r hk = μ.nuRotate r hk := by
  ext i; rw [rowSteps_weightRotate, excursionEndRow_max, NuPath.rowSteps_nuRotate]

/-- For $\delta = \delta^{\max}$ (`fun i ↦ ν i.succ`), `WeightRotationStep` coincides with
`NuPath.NuRotationStep`. -/
@[simp, grind =] theorem weightRotationStep_max_iff {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {hw : IsIncrementVec ν (fun i ↦ ν i.succ)} {μ μ' : NuPath ν} :
    WeightRotationStep ν (fun i ↦ ν i.succ) hw μ μ' ↔ NuPath.NuRotationStep μ μ' := by
  simp only [weightRotationStep_iff, NuPath.nuRotationStep_iff, weightRotate_max]

/-- For $\delta = \delta^{\max}$ (`fun i ↦ ν i.succ`), `WeightTamariLE` coincides with
`NuPath.NuTamariLE`. -/
@[simp, grind =] theorem weightTamariLE_max_iff {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {hw : IsIncrementVec ν (fun i ↦ ν i.succ)} {μ μ' : NuPath ν} :
    WeightTamariLE ν (fun i ↦ ν i.succ) hw μ μ' ↔ NuPath.NuTamariLE μ μ' := by
  rw [weightTamariLE_def, NuPath.nuTamariLE_def]
  rw [show WeightRotationStep ν (fun i ↦ ν i.succ) hw = NuPath.NuRotationStep by
    ext; exact weightRotationStep_max_iff]

namespace WeightTamari

/-- Canonical order isomorphism identifying `WeightTamari ν (fun i ↦ ν i.succ) (IsIncrementVec.max
ν)` with the classical $\nu$-Tamari lattice `NuTamari ν`. -/
def maxOrderIsoNuTamari {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    WeightTamari ν (fun i ↦ ν i.succ) (IsIncrementVec.max ν) ≃o NuTamari ν where
  toFun x := ⟨x.path⟩
  invFun y := ⟨y.path⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {_ _} := weightTamariLE_max_iff.symm

/-- Forward evaluation of `WeightTamari.maxOrderIsoNuTamari`. -/
@[simp, grind =] theorem maxOrderIsoNuTamari_apply {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (x : WeightTamari ν (fun i ↦ ν i.succ) (IsIncrementVec.max ν)) :
    maxOrderIsoNuTamari ν x = ⟨x.path⟩ := rfl

/-- Inverse evaluation of `WeightTamari.maxOrderIsoNuTamari`. -/
@[simp, grind =] theorem maxOrderIsoNuTamari_symm_apply {n : ℕ} (ν : Fin (n + 1) → ℕ)
    (y : NuTamari ν) :
    (maxOrderIsoNuTamari ν).symm y = ⟨y.path⟩ := rfl

end WeightTamari

end ExtremeWeights

/-! ### Poset Extension Property under $\delta \le \delta'$ -/

section OrderExtension

/-- Excursion return rows are monotone with respect to coordinatewise inequality `w₁ ≤ w₂` of
increment vectors. -/
theorem excursionEndRow_le_of_le {n : ℕ} {ν : Fin (n + 1) → ℕ} {w₁ w₂ : Fin n → ℕ}
    (hw₁ : IsIncrementVec ν w₁) (hw₂ : IsIncrementVec ν w₂) (hle : w₁ ≤ w₂)
    (μ : NuPath ν) (r : Fin n) :
    excursionEndRow w₁ hw₁ μ r ≤ excursionEndRow w₂ hw₂ μ r := by
  let s₂ := excursionEndRow w₂ hw₂ μ r
  have hrs₂ : r.1 < s₂.1 := lt_excursionEndRow w₂ hw₂ μ r
  have hsub := weightEndAlt_sub_le_of_le hle μ (show r.castSucc ≤ s₂ by
    rw [Fin.le_def, Fin.val_castSucc]; exact hrs₂.le)
  have hs₂_le : weightEndAlt w₂ μ s₂ ≤ weightEndAlt w₂ μ r.castSucc :=
    weightEndAlt_excursionEndRow_le w₂ hw₂ μ r
  dsimp only [s₂] at hrs₂ hsub hs₂_le
  exact excursionEndRow_le w₁ hw₁ μ r hrs₂ (by omega)

/-- Any East-step transfer from `r` to `s` satisfying the `w₂`-excursion return conditions factors
into a sequence of `w₁`-rotations whenever `w₁ ≤ w₂`. -/
theorem WeightTamariLE.transferStep_of_le {n : ℕ} {ν : Fin (n + 1) → ℕ} {w₁ w₂ : Fin n → ℕ}
    (hw₁ : IsIncrementVec ν w₁) (hle : w₁ ≤ w₂) (μ : NuPath ν) (r : Fin n) (s : Fin (n + 1))
    (hrs : r.1 < s.1) (hk : 1 ≤ μ.rowSteps r.castSucc)
    (hs_le : weightEndAlt w₂ μ s ≤ weightEndAlt w₂ μ r.castSucc)
    (hmin : ∀ t : Fin (n + 1), r.1 < t.1 → t < s → weightEndAlt w₂ μ s < weightEndAlt w₂ μ t) :
    WeightTamariLE ν w₁ hw₁ μ (transferStep μ r s hrs hk) := by
  have haux : ∀ (d : ℕ) (μ : NuPath ν) (r : Fin n) (s : Fin (n + 1))
      (hrs : r.1 < s.1) (hk : 1 ≤ μ.rowSteps r.castSucc),
      s.1 - r.1 = d →
      weightEndAlt w₂ μ s ≤ weightEndAlt w₂ μ r.castSucc →
      (∀ t : Fin (n + 1), r.1 < t.1 → t < s → weightEndAlt w₂ μ s < weightEndAlt w₂ μ t) →
      WeightTamariLE ν w₁ hw₁ μ (transferStep μ r s hrs hk) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro μ r s hrs hk hd hs_le hmin
      let s₁ := excursionEndRow w₁ hw₁ μ r
      have hs₁_def : excursionEndRow w₁ hw₁ μ r = s₁ := rfl
      have hrs₁ : r.1 < s₁.1 := lt_excursionEndRow w₁ hw₁ μ r
      have hs₁_le_s : s₁ ≤ s := by
        have hsub := weightEndAlt_sub_le_of_le hle μ (show r.castSucc ≤ s by
          rw [Fin.le_def, Fin.val_castSucc]; exact hrs.le)
        exact excursionEndRow_le w₁ hw₁ μ r hrs (by omega)
      let μ₁ := weightRotate w₁ hw₁ μ r hk
      have hμ₁_def : weightRotate w₁ hw₁ μ r hk = μ₁ := rfl
      rcases eq_or_lt_of_le hs₁_le_s with hs₁_eq | hs₁_lt
      · have hrot_eq : μ₁ = transferStep μ r s hrs hk := by
          ext i
          rw [← hμ₁_def, rowSteps_weightRotate, hs₁_def, hs₁_eq, rowSteps_transferStep]
        rw [← hrot_eq]
        exact WeightTamariLE.single ⟨r, hk, rfl⟩
      · have hs₁_lt_val : s₁.1 < s.1 := Fin.lt_def.mp hs₁_lt
        let r₁ : Fin n := ⟨s₁.1, by have := s.isLt; omega⟩
        have hr₁_cast : r₁.castSucc = s₁ := Fin.ext rfl
        have hk₁ : 1 ≤ μ₁.rowSteps r₁.castSucc := by
          have hs₁_ne : s₁ ≠ r.castSucc := Fin.ne_of_val_ne (by rw [Fin.val_castSucc]; omega)
          rw [hr₁_cast, ← hμ₁_def, rowSteps_weightRotate, hs₁_def, ite_eq_right hs₁_ne,
            ite_eq_left rfl]
          omega
        have hcomp : transferStep μ₁ r₁ s hs₁_lt_val hk₁ = transferStep μ r s hrs hk := by
          ext i
          rw [rowSteps_transferStep, rowSteps_transferStep, ← hμ₁_def, rowSteps_weightRotate,
            hs₁_def, hr₁_cast]
          have hr_ne_s₁ : r.castSucc ≠ s₁ := Fin.ne_of_val_ne (by rw [Fin.val_castSucc]; omega)
          have hr_ne_s : r.castSucc ≠ s := Fin.ne_of_val_ne (by rw [Fin.val_castSucc]; omega)
          have hs₁_ne_s : s₁ ≠ s := Fin.ne_of_lt hs₁_lt
          by_cases hir : i = r.castSucc
          · subst hir; simp only [↓reduceIte, hr_ne_s₁, hr_ne_s]
            rw [rowSteps_weightRotate, hs₁_def, ite_eq_left rfl]
          · by_cases his₁ : i = s₁
            · subst his₁; simp only [hr_ne_s₁.symm, ↓reduceIte, hs₁_ne_s]; omega
            · by_cases his : i = s
              · subst his; simp only [hr_ne_s.symm, hs₁_ne_s.symm, ↓reduceIte]
                rw [rowSteps_weightRotate, hs₁_def, ite_eq_right hr_ne_s.symm,
                  ite_eq_right hs₁_ne_s.symm]
              · simp only [hir, his₁, his, ite_false]
                rw [rowSteps_weightRotate, hs₁_def, ite_eq_right hir, ite_eq_right his₁]
        have halt_eq : ∀ t : Fin (n + 1), s₁ ≤ t → weightEndAlt w₂ μ₁ t = weightEndAlt w₂ μ t := by
          intro t hst
          have hnot : ¬ (r.1 + 1 ≤ t.1 + 1 ∧ t.1 + 1 ≤ s₁.1) := by
            have := Fin.le_def.mp hst; omega
          rw [weightEndAlt_def, weightEndAlt_def, ← hμ₁_def, prefixSum_weightRotate, hs₁_def,
            ite_eq_right hnot]
        have hs₁_gt_alt : weightEndAlt w₂ μ s < weightEndAlt w₂ μ s₁ := hmin s₁ hrs₁ hs₁_lt
        have hs_le₁ : weightEndAlt w₂ μ₁ s ≤ weightEndAlt w₂ μ₁ r₁.castSucc := by
          rw [hr₁_cast, halt_eq s hs₁_lt.le, halt_eq s₁ le_rfl]; exact hs₁_gt_alt.le
        have hmin₁ : ∀ t : Fin (n + 1),
            r₁.1 < t.1 → t < s → weightEndAlt w₂ μ₁ s < weightEndAlt w₂ μ₁ t := by
          intro t hrt hts
          have hst : s₁ ≤ t := Fin.le_def.mpr (by dsimp only [r₁] at hrt; exact hrt.le)
          rw [halt_eq s hs₁_lt.le, halt_eq t hst]
          exact hmin t (lt_trans hrs₁ hrt) hts
        have hstep1 : WeightTamariLE ν w₁ hw₁ μ μ₁ := WeightTamariLE.single ⟨r, hk, rfl⟩
        have hstep2 : WeightTamariLE ν w₁ hw₁ μ₁ (transferStep μ₁ r₁ s hs₁_lt_val hk₁) :=
          ih (s.1 - r₁.1) (by dsimp only [r₁]; omega) μ₁ r₁ s hs₁_lt_val hk₁ rfl hs_le₁ hmin₁
        rw [← hcomp]
        exact WeightTamariLE.trans hstep1 hstep2
  exact haux (s.1 - r.1) μ r s hrs hk rfl hs_le hmin

/-- Order extension property: if `w₁ ≤ w₂`, then `WeightTamariLE ν w₂ hw₂` refines
`WeightTamariLE ν w₁ hw₁`. -/
theorem WeightTamariLE.of_le {n : ℕ} {ν : Fin (n + 1) → ℕ} {w₁ w₂ : Fin n → ℕ}
    (hw₁ : IsIncrementVec ν w₁) {hw₂ : IsIncrementVec ν w₂} (hle : w₁ ≤ w₂)
    {μ μ' : NuPath ν} (h : WeightTamariLE ν w₂ hw₂ μ μ') :
    WeightTamariLE ν w₁ hw₁ μ μ' := by
  rw [weightTamariLE_def] at h
  induction h with
  | refl => exact WeightTamariLE.refl μ
  | tail _ hstep ih =>
    rcases weightRotationStep_iff.mp hstep with ⟨r, hk, rfl⟩
    refine WeightTamariLE.trans ih ?_
    rw [weightRotate_def]
    refine WeightTamariLE.transferStep_of_le hw₁ hle _ r _ (lt_excursionEndRow _ _ _ r) hk
      (weightEndAlt_excursionEndRow_le _ _ _ r) fun t hrt hts ↦ ?_
    exact lt_of_le_of_lt (weightEndAlt_excursionEndRow_le _ _ _ r)
      (lt_weightEndAlt_of_lt_excursionEndRow _ _ _ r hrt hts)

/-- Order extension on `WeightTamari`: `x ≤ y` in `WeightTamari ν w₂ hw₂` implies `x ≤ y` in
`WeightTamari ν w₁ hw₁` whenever `w₁ ≤ w₂`. -/
theorem WeightTamari.le_of_le {n : ℕ} {ν : Fin (n + 1) → ℕ} {w₁ w₂ : Fin n → ℕ}
    (hw₁ : IsIncrementVec ν w₁) {hw₂ : IsIncrementVec ν w₂} (hle : w₁ ≤ w₂)
    {x y : WeightTamari ν w₂ hw₂} (hxy : x ≤ y) :
    (⟨x.path⟩ : WeightTamari ν w₁ hw₁) ≤ ⟨y.path⟩ :=
  WeightTamari.le_iff.mpr (WeightTamariLE.of_le hw₁ hle (WeightTamari.le_iff.mp hxy))

/-- Strict order extension on `WeightTamari`: if `w₁ ≤ w₂` and `x < y` in `WeightTamari ν w₂ hw₂`,
then `⟨x.path⟩ < ⟨y.path⟩` in `WeightTamari ν w₁ hw₁`. -/
theorem WeightTamari.lt_of_lt {n : ℕ} {ν : Fin (n + 1) → ℕ} {w₁ w₂ : Fin n → ℕ}
    (hw₁ : IsIncrementVec ν w₁) {hw₂ : IsIncrementVec ν w₂} (hle : w₁ ≤ w₂)
    {x y : WeightTamari ν w₂ hw₂} (hxy : x < y) :
    (⟨x.path⟩ : WeightTamari ν w₁ hw₁) < ⟨y.path⟩ :=
  lt_of_le_of_ne (WeightTamari.le_of_le hw₁ hle hxy.le) fun heq ↦
    hxy.ne (WeightTamari.ext (congrArg (WeightTamari.path (hw := hw₁)) heq))

end OrderExtension

/-! ### The $\check{\nu}$ Shift Reduction, Interval Realization, and Covers -/

section CheckNu

/-- The shifted path $\check{\nu} = (\mathrm{eastCount}\,\nu - \sum_k w_k, w_0, \dots, w_{n-1})$
associated with an increment vector `w : Fin n → ℕ`. -/
def checkNu {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) : Fin (n + 1) → ℕ :=
  Fin.cons (NuPath.eastCount ν - ∑ k : Fin n, w k) w

/-- Definitional expansion of `checkNu`. -/
theorem checkNu_def {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) :
    checkNu ν w = Fin.cons (NuPath.eastCount ν - ∑ k : Fin n, w k) w := rfl

/-- Zero-th entry of `checkNu ν w`. -/
@[simp, grind =] theorem checkNu_zero {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ) :
    checkNu ν w 0 = NuPath.eastCount ν - ∑ k : Fin n, w k := rfl

/-- Successor entries of `checkNu ν w` recover `w`. -/
@[simp, grind =] theorem checkNu_succ {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (i : Fin n) : checkNu ν w i.succ = w i := rfl

/-- At the maximal increment vector `fun i ↦ ν i.succ`, `checkNu` recovers `ν`. -/
@[simp, grind =] theorem checkNu_max {n : ℕ} (ν : Fin (n + 1) → ℕ) :
    checkNu ν (fun i ↦ ν i.succ) = ν := by
  ext i
  refine Fin.cases ?_ (fun k ↦ rfl) i
  rw [checkNu_zero, NuPath.eastCount_def, Fin.sum_univ_succ]; omega

/-- When `hw : IsIncrementVec ν w`, `checkNu ν w` has the same total East count as `ν`. -/
theorem eastCount_checkNu {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) :
    NuPath.eastCount (checkNu ν w) = NuPath.eastCount ν := by
  rw [NuPath.eastCount_def, Fin.sum_univ_succ, checkNu_zero]
  simp_rw [checkNu_succ]
  have hle := hw.sum_le_eastCount
  omega

/-- Prefix sums of `ν` are dominated by prefix sums of `checkNu ν w` whenever
`hw : IsIncrementVec ν w` (i.e. `checkNu ν w` lies weakly below `ν`). -/
theorem prefixSum_nu_le_checkNu {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (j : Fin (n + 1)) :
    TauCeti.prefixSum (j.1 + 1) ν ≤ TauCeti.prefixSum (j.1 + 1) (checkNu ν w) := by
  refine TauCeti.prefixSum_le_of_sum_le ?_ ?_
  · rw [← NuPath.eastCount_def, ← NuPath.eastCount_def, eastCount_checkNu hw]
  · intro i hi
    let k : Fin n := ⟨i.1 - 1, by have := i.isLt; omega⟩
    have hik : i = k.succ := Fin.ext (by dsimp [k]; omega)
    rw [hik, checkNu_succ]; exact hw k

namespace NuPath

/-- Embed any `μ : NuPath ν` as a `NuPath (checkNu ν w)` with identical row steps. -/
def toCheckNu {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} (hw : IsIncrementVec ν w)
    (μ : NuPath ν) : NuPath (checkNu ν w) where
  rowSteps := μ.rowSteps
  prefixSum_le j := (μ.prefixSum_le j).trans (prefixSum_nu_le_checkNu hw j)
  sum_eq := by
    rw [μ.sum_eq, ← NuPath.eastCount_def, ← eastCount_checkNu hw, NuPath.eastCount_def]

/-- Evaluation of `(NuPath.toCheckNu hw μ).rowSteps` at row `i`. -/
@[simp, grind =] theorem rowSteps_toCheckNu {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (μ : NuPath ν) (i : Fin (n + 1)) :
    (NuPath.toCheckNu hw μ).rowSteps i = μ.rowSteps i := rfl

/-- Prefix sums of `NuPath.toCheckNu hw μ` equal those of `μ`. -/
@[simp, grind =] theorem prefixSum_toCheckNu {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (μ : NuPath ν) (k : ℕ) :
    TauCeti.prefixSum k (NuPath.toCheckNu hw μ).rowSteps = TauCeti.prefixSum k μ.rowSteps := rfl

/-- `NuPath.toCheckNu hw` is injective. -/
theorem toCheckNu_injective {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) :
    Function.Injective (NuPath.toCheckNu hw : NuPath ν → NuPath (checkNu ν w)) :=
  fun _ _ h ↦ NuPath.ext (funext fun i ↦ by
    simpa only [rowSteps_toCheckNu] using
      congrArg (fun p : NuPath (checkNu ν w) ↦ p.rowSteps i) h)

/-- `NuPath.toCheckNu hw` sends `NuPath.top ν` to `NuPath.top (checkNu ν w)`. -/
@[simp, grind =] theorem toCheckNu_top {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) :
    NuPath.toCheckNu hw (NuPath.top ν) = NuPath.top (checkNu ν w) := by
  ext i
  rw [rowSteps_toCheckNu, NuPath.rowSteps_top, NuPath.rowSteps_top, eastCount_checkNu hw]

/-- A `NuPath (checkNu ν w)` lies in the image of `NuPath.toCheckNu hw` if and only if it lies
weakly above `NuPath.toCheckNu hw (NuPath.bottom ν)` in `NuDyck (checkNu ν w)`. -/
theorem exists_toCheckNu_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (η : NuPath (checkNu ν w)) :
    (∃ μ : NuPath ν, NuPath.toCheckNu hw μ = η) ↔
      (⟨NuPath.toCheckNu hw (NuPath.bottom ν)⟩ : NuDyck (checkNu ν w)) ≤ ⟨η⟩ := by
  constructor
  · rintro ⟨μ, rfl⟩
    refine NuDyck.le_iff.mpr fun j ↦ ?_
    rw [prefixSum_toCheckNu, prefixSum_toCheckNu, NuPath.prefixSum_bottom]
    exact μ.prefixSum_le j
  · intro hle
    refine ⟨{
      rowSteps := η.rowSteps
      prefixSum_le := fun j ↦ by
        have hj := NuDyck.le_iff.mp hle j
        rwa [prefixSum_toCheckNu, NuPath.prefixSum_bottom] at hj
      sum_eq := by
        rw [η.sum_eq, ← NuPath.eastCount_def, eastCount_checkNu hw, NuPath.eastCount_def]
    }, NuPath.ext rfl⟩

/-- Inverse map recovering a `NuPath ν` from any `η : NuPath (checkNu ν w)` lying weakly above
`NuPath.toCheckNu hw (NuPath.bottom ν)` in `NuDyck (checkNu ν w)`. -/
def ofCheckNu {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} (hw : IsIncrementVec ν w)
    (η : { η : NuPath (checkNu ν w) //
      (⟨NuPath.toCheckNu hw (NuPath.bottom ν)⟩ : NuDyck (checkNu ν w)) ≤ ⟨η⟩ }) :
    NuPath ν where
  rowSteps := η.1.rowSteps
  prefixSum_le j := by
    have hj := NuDyck.le_iff.mp η.2 j
    rwa [prefixSum_toCheckNu, NuPath.prefixSum_bottom] at hj
  sum_eq := by
    rw [η.1.sum_eq, ← NuPath.eastCount_def, eastCount_checkNu hw, NuPath.eastCount_def]

/-- Evaluation of `(NuPath.ofCheckNu hw η).rowSteps` at row `i`. -/
@[simp, grind =] theorem rowSteps_ofCheckNu {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w)
    (η : { η : NuPath (checkNu ν w) //
      (⟨NuPath.toCheckNu hw (NuPath.bottom ν)⟩ : NuDyck (checkNu ν w)) ≤ ⟨η⟩ })
    (i : Fin (n + 1)) :
    (ofCheckNu hw η).rowSteps i = (η : NuPath (checkNu ν w)).rowSteps i := rfl

/-- Prefix sums of `NuPath.ofCheckNu hw η` equal those of `(η : NuPath (checkNu ν w))`. -/
@[simp, grind =] theorem prefixSum_ofCheckNu {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w)
    (η : { η : NuPath (checkNu ν w) //
      (⟨NuPath.toCheckNu hw (NuPath.bottom ν)⟩ : NuDyck (checkNu ν w)) ≤ ⟨η⟩ })
    (k : ℕ) :
    TauCeti.prefixSum k (ofCheckNu hw η).rowSteps =
      TauCeti.prefixSum k (η : NuPath (checkNu ν w)).rowSteps := rfl

/-- `NuPath.toCheckNu hw` is a right inverse to `NuPath.ofCheckNu hw`. -/
@[simp, grind =] theorem toCheckNu_ofCheckNu {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w)
    (η : { η : NuPath (checkNu ν w) //
      (⟨NuPath.toCheckNu hw (NuPath.bottom ν)⟩ : NuDyck (checkNu ν w)) ≤ ⟨η⟩ }) :
    NuPath.toCheckNu hw (ofCheckNu hw η) = (η : NuPath (checkNu ν w)) :=
  NuPath.ext rfl

/-- `NuPath.ofCheckNu hw` is a left inverse to `NuPath.toCheckNu hw`. -/
@[simp, grind =] theorem ofCheckNu_toCheckNu {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (μ : NuPath ν)
    (h : (⟨NuPath.toCheckNu hw (NuPath.bottom ν)⟩ : NuDyck (checkNu ν w)) ≤
      ⟨NuPath.toCheckNu hw μ⟩) :
    ofCheckNu hw ⟨NuPath.toCheckNu hw μ, h⟩ = μ :=
  NuPath.ext rfl

end NuPath

/-- Row-end altitudes of `NuPath.toCheckNu hw μ` relative to `w` agree with those of `μ`. -/
@[simp, grind =] theorem weightEndAlt_toCheckNu {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (μ : NuPath ν) (s : Fin (n + 1)) :
    weightEndAlt w (NuPath.toCheckNu hw μ) s = weightEndAlt w μ s := rfl

/-- The $\delta$-excursion return row of `μ : NuPath ν` coincides with the classical
$\check{\nu}$-excursion return row `nuExcursionEndRow` of `NuPath.toCheckNu hw μ`. -/
@[simp, grind =] theorem excursionEndRow_toCheckNu {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w) (μ : NuPath ν) (r : Fin n) :
    nuExcursionEndRow (NuPath.toCheckNu hw μ) r = excursionEndRow w hw μ r := by
  rw [← excursionEndRow_max (hw := IsIncrementVec.max (checkNu ν w))]
  refine (excursionEndRow_eq_iff (fun i ↦ checkNu ν w i.succ) (IsIncrementVec.max _)
    (NuPath.toCheckNu hw μ) r).mpr ⟨lt_excursionEndRow w hw μ r, ?_, fun t hrt hts ↦ ?_⟩
  · change weightEndAlt w (NuPath.toCheckNu hw μ) _ ≤ weightEndAlt w (NuPath.toCheckNu hw μ) _
    rw [weightEndAlt_toCheckNu, weightEndAlt_toCheckNu]
    exact weightEndAlt_excursionEndRow_le w hw μ r
  · change weightEndAlt w (NuPath.toCheckNu hw μ) _ < weightEndAlt w (NuPath.toCheckNu hw μ) _
    rw [weightEndAlt_toCheckNu, weightEndAlt_toCheckNu]
    exact lt_weightEndAlt_of_lt_excursionEndRow w hw μ r hrt hts

/-- $\delta$-rotations of a $\nu$-path `μ` coincide with classical $\check{\nu}$-rotations
`NuPath.nuRotate` of `NuPath.toCheckNu hw μ`. -/
@[simp, grind =] theorem weightRotate_toCheckNu_eq_nuRotate {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w) (μ : NuPath ν) (r : Fin n)
    (hk : 1 ≤ μ.rowSteps r.castSucc) :
    NuPath.toCheckNu hw (weightRotate w hw μ r hk) = (NuPath.toCheckNu hw μ).nuRotate r hk := by
  ext i
  let hk' : 1 ≤ (NuPath.toCheckNu hw μ).rowSteps r.castSucc := hk
  change (NuPath.toCheckNu hw (weightRotate w hw μ r hk)).rowSteps i =
    ((NuPath.toCheckNu hw μ).nuRotate r hk').rowSteps i
  rw [NuPath.rowSteps_toCheckNu, rowSteps_weightRotate, NuPath.rowSteps_nuRotate,
    excursionEndRow_toCheckNu hw]
  rfl

/-- Single $\delta$-rotation steps on `NuPath ν` coincide with single $\check{\nu}$-rotation steps
`NuPath.NuRotationStep` under `NuPath.toCheckNu hw`. -/
theorem weightRotationStep_toCheckNu_iff_nuRotationStep {n : ℕ}
    {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} (hw : IsIncrementVec ν w) {μ μ' : NuPath ν} :
    WeightRotationStep ν w hw μ μ' ↔
      NuPath.NuRotationStep (NuPath.toCheckNu hw μ) (NuPath.toCheckNu hw μ') := by
  constructor
  · rintro ⟨r, hk, rfl⟩; exact ⟨r, hk, weightRotate_toCheckNu_eq_nuRotate hw μ r hk⟩
  · rintro ⟨r, hk, hrot⟩
    have hk' : 1 ≤ μ.rowSteps r.castSucc := hk
    exact ⟨r, hk', NuPath.toCheckNu_injective hw
      (hrot.trans (weightRotate_toCheckNu_eq_nuRotate hw μ r hk').symm)⟩

/-- Upward-closedness of the `NuPath ν` image inside `NuTamari (checkNu ν w)`: any
$\check{\nu}$-path reachable from `NuPath.toCheckNu hw μ` by $\check{\nu}$-rotations has the form
`NuPath.toCheckNu hw μ'` with `WeightTamariLE ν w hw μ μ'`. -/
theorem NuTamariLE.exists_toCheckNu_of_le {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) {μ : NuPath ν} {η : NuPath (checkNu ν w)}
    (h : NuPath.NuTamariLE (NuPath.toCheckNu hw μ) η) :
    ∃ μ' : NuPath ν, NuPath.toCheckNu hw μ' = η ∧ WeightTamariLE ν w hw μ μ' := by
  rw [NuPath.nuTamariLE_def] at h
  induction h with
  | refl => exact ⟨μ, rfl, WeightTamariLE.refl μ⟩
  | tail _ hstep ih =>
    rcases ih with ⟨μ₁, rfl, hle₁⟩
    rcases NuPath.nuRotationStep_iff.mp hstep with ⟨r, hk, rfl⟩
    have hk' : 1 ≤ μ₁.rowSteps r.castSucc := hk
    exact ⟨weightRotate w hw μ₁ r hk', weightRotate_toCheckNu_eq_nuRotate hw μ₁ r hk',
      hle₁.trans (WeightTamariLE.single ⟨r, hk', rfl⟩)⟩

/-- The alt $\nu$-Tamari order `WeightTamariLE ν w hw` is the restriction of the classical
$\check{\nu}$-Tamari order `NuPath.NuTamariLE` along `NuPath.toCheckNu hw`. -/
theorem weightTamariLE_toCheckNu_iff_nuTamariLE {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w) {μ μ' : NuPath ν} :
    WeightTamariLE ν w hw μ μ' ↔
      NuPath.NuTamariLE (NuPath.toCheckNu hw μ) (NuPath.toCheckNu hw μ') := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [weightTamariLE_def] at h
    induction h with
    | refl => exact NuPath.NuTamariLE.refl _
    | tail _ hstep ih =>
      exact ih.trans (NuPath.NuTamariLE.single
        ((weightRotationStep_toCheckNu_iff_nuRotationStep hw).mp hstep))
  · rcases NuTamariLE.exists_toCheckNu_of_le hw h with ⟨μ₁, heq, hle⟩
    rwa [NuPath.toCheckNu_injective hw heq] at hle

namespace WeightTamari

/-- Elements of `Set.Ici ⟨NuPath.toCheckNu hw (NuPath.bottom ν)⟩` inside `NuTamari (checkNu ν w)`
are precisely the embedded $\nu$-paths `NuPath.toCheckNu hw μ`. -/
theorem mem_Ici_checkNu_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (x : NuTamari (checkNu ν w)) :
    x ∈ Set.Ici (⟨NuPath.toCheckNu hw (NuPath.bottom ν)⟩ : NuTamari (checkNu ν w)) ↔
      ∃ μ : NuPath ν, NuPath.toCheckNu hw μ = x.path := by
  refine ⟨fun hx ↦ ?_, fun ⟨μ, hμ⟩ ↦ ?_⟩
  · rcases NuTamariLE.exists_toCheckNu_of_le hw (NuTamari.le_iff.mp hx) with ⟨μ, heq, -⟩
    exact ⟨μ, heq⟩
  · change NuPath.NuTamariLE (NuPath.toCheckNu hw (NuPath.bottom ν)) x.path
    rw [← hμ, ← weightTamariLE_toCheckNu_iff_nuTamariLE hw]
    exact WeightTamariLE.bottom_le ν w hw μ

/-- Order isomorphism identifying `WeightTamari ν w hw` with the upper set
`Set.Ici ⟨NuPath.toCheckNu hw (NuPath.bottom ν)⟩` inside `NuTamari (checkNu ν w)`. -/
def orderIsoIciCheckNu {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) :
    WeightTamari ν w hw ≃o
      Set.Ici (⟨NuPath.toCheckNu hw (NuPath.bottom ν)⟩ : NuTamari (checkNu ν w)) where
  toFun x := ⟨⟨NuPath.toCheckNu hw x.path⟩,
    (weightTamariLE_toCheckNu_iff_nuTamariLE hw).mp (WeightTamariLE.bottom_le ν w hw x.path)⟩
  invFun y := ⟨NuPath.ofCheckNu hw ⟨y.1.path, NuPath.NuTamariLE.nuDyck_le y.2⟩⟩
  left_inv _ := WeightTamari.ext (NuPath.ext rfl)
  right_inv _ := Subtype.ext (NuTamari.ext (NuPath.ext rfl))
  map_rel_iff' {_ _} := (weightTamariLE_toCheckNu_iff_nuTamariLE hw).symm

/-- Forward evaluation of `WeightTamari.orderIsoIciCheckNu` into `NuTamari (checkNu ν w)`. -/
@[simp, grind =] theorem orderIsoIciCheckNu_apply {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (x : WeightTamari ν w hw) :
    (orderIsoIciCheckNu hw x : NuTamari (checkNu ν w)) = ⟨NuPath.toCheckNu hw x.path⟩ := rfl

/-- Inverse evaluation of `WeightTamari.orderIsoIciCheckNu`. -/
@[simp, grind =] theorem orderIsoIciCheckNu_symm_apply {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w)
    (y : Set.Ici (⟨NuPath.toCheckNu hw (NuPath.bottom ν)⟩ : NuTamari (checkNu ν w))) :
    (orderIsoIciCheckNu hw).symm y =
      ⟨NuPath.ofCheckNu hw ⟨y.1.path, NuPath.NuTamariLE.nuDyck_le y.2⟩⟩ := rfl

/-- Order isomorphism identifying `WeightTamari ν w hw` with the interval
`Set.Icc ⟨NuPath.toCheckNu hw (NuPath.bottom ν)⟩ ⊤` ($[\nu, 1^\nu]$) in `NuTamari (checkNu ν w)`.
-/
def orderIsoIccCheckNu {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) :
    WeightTamari ν w hw ≃o
      Set.Icc (⟨NuPath.toCheckNu hw (NuPath.bottom ν)⟩ : NuTamari (checkNu ν w)) ⊤ where
  toFun x := ⟨⟨NuPath.toCheckNu hw x.path⟩,
    ⟨(weightTamariLE_toCheckNu_iff_nuTamariLE hw).mp (WeightTamariLE.bottom_le ν w hw x.path),
      le_top⟩⟩
  invFun y := ⟨NuPath.ofCheckNu hw ⟨y.1.path, NuPath.NuTamariLE.nuDyck_le y.2.1⟩⟩
  left_inv _ := WeightTamari.ext (NuPath.ext rfl)
  right_inv _ := Subtype.ext (NuTamari.ext (NuPath.ext rfl))
  map_rel_iff' {_ _} := (weightTamariLE_toCheckNu_iff_nuTamariLE hw).symm

/-- Forward evaluation of `WeightTamari.orderIsoIccCheckNu` into `NuTamari (checkNu ν w)`. -/
@[simp, grind =] theorem orderIsoIccCheckNu_apply {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (x : WeightTamari ν w hw) :
    (orderIsoIccCheckNu hw x : NuTamari (checkNu ν w)) = ⟨NuPath.toCheckNu hw x.path⟩ := rfl

/-- Inverse evaluation of `WeightTamari.orderIsoIccCheckNu`. -/
@[simp, grind =] theorem orderIsoIccCheckNu_symm_apply {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w)
    (y : Set.Icc (⟨NuPath.toCheckNu hw (NuPath.bottom ν)⟩ : NuTamari (checkNu ν w)) ⊤) :
    (orderIsoIccCheckNu hw).symm y =
      ⟨NuPath.ofCheckNu hw ⟨y.1.path, NuPath.NuTamariLE.nuDyck_le y.2.1⟩⟩ := rfl

/-- Covering relations `x ⋖ y` in `WeightTamari ν w hw` are precisely single $\delta$-rotations
`WeightRotationStep ν w hw x.path y.path`. -/
theorem covBy_iff {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} {hw : IsIncrementVec ν w}
    {x y : WeightTamari ν w hw} :
    x ⋖ y ↔ WeightRotationStep ν w hw x.path y.path := by
  rw [← orderIso_covBy_iff (orderIsoIciCheckNu hw)]
  have hIci : (orderIsoIciCheckNu hw x ⋖ orderIsoIciCheckNu hw y) ↔
      (orderIsoIciCheckNu hw x : NuTamari (checkNu ν w)) ⋖
        (orderIsoIciCheckNu hw y : NuTamari (checkNu ν w)) := by
    refine ⟨fun ⟨hlt, hcov⟩ ↦ ⟨hlt, fun z hxz hzy ↦
        @hcov ⟨z, (orderIsoIciCheckNu hw x).2.trans hxz.le⟩ hxz hzy⟩,
      fun ⟨hlt, hcov⟩ ↦ ⟨hlt, fun z hxz hzy ↦ hcov hxz hzy⟩⟩
  rw [hIci, orderIsoIciCheckNu_apply, orderIsoIciCheckNu_apply, NuTamari.covBy_iff,
    ← weightRotationStep_toCheckNu_iff_nuRotationStep hw]

/-- Every single $\delta$-rotation is a covering relation in `WeightTamari ν w hw`. -/
theorem covBy_of_weightRotationStep {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    {hw : IsIncrementVec ν w} {x y : WeightTamari ν w hw}
    (hstep : WeightRotationStep ν w hw x.path y.path) : x ⋖ y :=
  covBy_iff.mpr hstep

end WeightTamari

end CheckNu

/-! ### Decidable Order and Bounded Lattice Structure on `WeightTamari` -/

section WeightTamariLattice

namespace WeightTamari

/-- Order comparison on `WeightTamari ν w hw` reduces to height-vector comparison on
`(NuPath.toCheckNu hw x.path).rightFlush`. -/
theorem le_iff_heightVec_rightFlush_toCheckNu {n : ℕ} {ν : Fin (n + 1) → ℕ}
    {w : Fin n → ℕ} (hw : IsIncrementVec ν w) (x y : WeightTamari ν w hw) :
    x ≤ y ↔
      (NuPath.toCheckNu hw x.path).rightFlush.heightVec ≤
        (NuPath.toCheckNu hw y.path).rightFlush.heightVec := by
  rw [WeightTamari.le_iff, weightTamariLE_toCheckNu_iff_nuTamariLE hw,
    ← NuTamari.le_iff (x := ⟨NuPath.toCheckNu hw x.path⟩) (y := ⟨NuPath.toCheckNu hw y.path⟩),
    NuTamari.le_iff_heightVec_rightFlush]

/-- Computable `DecidableLE` on `WeightTamari ν w hw` via `toCheckNu`, `rightFlush`, and
`heightVec`. -/
instance instDecidableLE {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) : DecidableLE (WeightTamari ν w hw) :=
  fun x y ↦ decidable_of_iff
    ((NuPath.toCheckNu hw x.path).rightFlush.heightVec ≤
      (NuPath.toCheckNu hw y.path).rightFlush.heightVec)
    (le_iff_heightVec_rightFlush_toCheckNu hw x y).symm

/-- Computable `DecidableLT` on `WeightTamari ν w hw`. -/
instance instDecidableLT {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) : DecidableLT (WeightTamari ν w hw) :=
  fun x y ↦ decidable_of_iff (x ≤ y ∧ ¬ y ≤ x) lt_iff_le_not_ge.symm

/-- Computable `LocallyFiniteOrder` on `WeightTamari ν w hw`. -/
instance instLocallyFiniteOrder {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) : LocallyFiniteOrder (WeightTamari ν w hw) :=
  LocallyFiniteOrder.ofIcc' (WeightTamari ν w hw)
    (fun a b ↦ Finset.univ.filter fun x ↦ a ≤ x ∧ x ≤ b)
    (fun _ _ _ ↦ by simp only [mem_filter, mem_univ, true_and])

/-- Transport a `Lattice` structure along an order isomorphism `e : α ≃o Set.Ici b` into an upper
set of an ambient lattice `β`. -/
@[instance_reducible]
def transportLatticeOfOrderIsoIci {α β : Type*} [PartialOrder α] [Lattice β] {b : β}
    (e : α ≃o Set.Ici b) : Lattice α where
  __ := ‹PartialOrder α›
  inf x y := e.symm ⟨(e x).1 ⊓ (e y).1, show b ≤ (e x).1 ⊓ (e y).1 from le_inf (e x).2 (e y).2⟩
  inf_le_left _ _ := e.symm_apply_le.mpr (Subtype.mk_le_mk.mpr inf_le_left)
  inf_le_right _ _ := e.symm_apply_le.mpr (Subtype.mk_le_mk.mpr inf_le_right)
  le_inf _ _ _ hxy hxz := e.le_symm_apply.mpr <| Subtype.mk_le_mk.mpr <|
    le_inf (Subtype.mk_le_mk.mp (e.le_iff_le.mpr hxy))
      (Subtype.mk_le_mk.mp (e.le_iff_le.mpr hxz))
  sup x y := e.symm ⟨(e x).1 ⊔ (e y).1,
    show b ≤ (e x).1 ⊔ (e y).1 from le_trans (e x).2 le_sup_left⟩
  le_sup_left _ _ := e.le_symm_apply.mpr (Subtype.mk_le_mk.mpr le_sup_left)
  le_sup_right _ _ := e.le_symm_apply.mpr (Subtype.mk_le_mk.mpr le_sup_right)
  sup_le _ _ _ hxz hyz := e.symm_apply_le.mpr <| Subtype.mk_le_mk.mpr <|
    sup_le (Subtype.mk_le_mk.mp (e.le_iff_le.mpr hxz))
      (Subtype.mk_le_mk.mp (e.le_iff_le.mpr hyz))

private lemma orderIsoIci_val_inf {α β : Type*} [Lattice α] [Lattice β] {b : β}
    (e : α ≃o Set.Ici b) (x y : α) : (e (x ⊓ y)).1 = (e x).1 ⊓ (e y).1 := by
  let z : Set.Ici b := ⟨(e x).1 ⊓ (e y).1, show b ≤ (e x).1 ⊓ (e y).1 from le_inf (e x).2 (e y).2⟩
  have h1 : e (x ⊓ y) ≤ z := Subtype.mk_le_mk.mpr <| le_inf
    (Subtype.mk_le_mk.mp (e.le_iff_le.mpr inf_le_left))
    (Subtype.mk_le_mk.mp (e.le_iff_le.mpr inf_le_right))
  have h2 : z ≤ e (x ⊓ y) := e.symm_apply_le.mp <| le_inf
    (e.symm_apply_le.mpr (Subtype.mk_le_mk.mpr inf_le_left))
    (e.symm_apply_le.mpr (Subtype.mk_le_mk.mpr inf_le_right))
  exact congrArg Subtype.val (le_antisymm h1 h2)

private lemma orderIsoIci_val_sup {α β : Type*} [Lattice α] [Lattice β] {b : β}
    (e : α ≃o Set.Ici b) (x y : α) : (e (x ⊔ y)).1 = (e x).1 ⊔ (e y).1 := by
  let z : Set.Ici b :=
    ⟨(e x).1 ⊔ (e y).1, show b ≤ (e x).1 ⊔ (e y).1 from le_trans (e x).2 le_sup_left⟩
  have h1 : e (x ⊔ y) ≤ z := e.le_symm_apply.mp <| sup_le
    (e.le_symm_apply.mpr (Subtype.mk_le_mk.mpr le_sup_left))
    (e.le_symm_apply.mpr (Subtype.mk_le_mk.mpr le_sup_right))
  have h2 : z ≤ e (x ⊔ y) := Subtype.mk_le_mk.mpr <| sup_le
    (Subtype.mk_le_mk.mp (e.le_iff_le.mpr le_sup_left))
    (Subtype.mk_le_mk.mp (e.le_iff_le.mpr le_sup_right))
  exact congrArg Subtype.val (le_antisymm h1 h2)

/-- Bounded lattice structure on the alt $\nu$-Tamari poset `WeightTamari ν w hw`, transported
from the interval `Set.Ici ⟨NuPath.toCheckNu hw (NuPath.bottom ν)⟩` inside the lattice
`NuTamari (checkNu ν w)` via `WeightTamari.orderIsoIciCheckNu`. -/
instance instLattice {n : ℕ} (ν : Fin (n + 1) → ℕ) (w : Fin n → ℕ)
    (hw : IsIncrementVec ν w) : Lattice (WeightTamari ν w hw) :=
  transportLatticeOfOrderIsoIci (orderIsoIciCheckNu hw)

/-- Meet formula for `WeightTamari ν w hw` inside `NuTamari (checkNu ν w)`. -/
theorem inf_def {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} (hw : IsIncrementVec ν w)
    (x y : WeightTamari ν w hw) :
    NuPath.toCheckNu hw (x ⊓ y).path =
      ((⟨NuPath.toCheckNu hw x.path⟩ ⊓ ⟨NuPath.toCheckNu hw y.path⟩ :
        NuTamari (checkNu ν w))).path :=
  congrArg NuTamari.path (orderIsoIci_val_inf (orderIsoIciCheckNu hw) x y)

/-- Join formula for `WeightTamari ν w hw` inside `NuTamari (checkNu ν w)`. -/
theorem sup_def {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ} (hw : IsIncrementVec ν w)
    (x y : WeightTamari ν w hw) :
    NuPath.toCheckNu hw (x ⊔ y).path =
      ((⟨NuPath.toCheckNu hw x.path⟩ ⊔ ⟨NuPath.toCheckNu hw y.path⟩ :
        NuTamari (checkNu ν w))).path :=
  congrArg NuTamari.path (orderIsoIci_val_sup (orderIsoIciCheckNu hw) x y)

/-- Embedding into `NuTreeTamari (checkNu ν w)` via `toCheckNu` and `rightFlush` preserves meets. -/
theorem toCheckNu_rightFlush_inf {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (x y : WeightTamari ν w hw) :
    (⟨(NuPath.toCheckNu hw (x ⊓ y).path).rightFlush⟩ : NuTreeTamari (checkNu ν w)) =
      ⟨(NuPath.toCheckNu hw x.path).rightFlush⟩ ⊓ ⟨(NuPath.toCheckNu hw y.path).rightFlush⟩ := by
  ext : 1; dsimp only; rw [inf_def hw x y, NuTamari.rightFlush_path_inf]

/-- Embedding into `NuTreeTamari (checkNu ν w)` via `toCheckNu` and `rightFlush` preserves joins. -/
theorem toCheckNu_rightFlush_sup {n : ℕ} {ν : Fin (n + 1) → ℕ} {w : Fin n → ℕ}
    (hw : IsIncrementVec ν w) (x y : WeightTamari ν w hw) :
    (⟨(NuPath.toCheckNu hw (x ⊔ y).path).rightFlush⟩ : NuTreeTamari (checkNu ν w)) =
      ⟨(NuPath.toCheckNu hw x.path).rightFlush⟩ ⊔ ⟨(NuPath.toCheckNu hw y.path).rightFlush⟩ := by
  ext : 1; dsimp only; rw [sup_def hw x y, NuTamari.rightFlush_path_sup]

end WeightTamari

end WeightTamariLattice

/-! ### Sharpness of $\check{\nu}_i \le \nu_i$ and Concrete Benchmarks -/

section SharpnessAndBenchmarks

/-- Induced subposet of `NuTamari ν'` consisting of $\nu'$-paths lying weakly above `ν`
(`prefixSum (j.1 + 1) x.path.rowSteps ≤ prefixSum (j.1 + 1) ν` for every `j`). -/
abbrev UpperNuTamari {n : ℕ} (ν ν' : Fin (n + 1) → ℕ) : Type :=
  { x : NuTamari ν' //
    ∀ j : Fin (n + 1),
      TauCeti.prefixSum (j.1 + 1) x.path.rowSteps ≤ TauCeti.prefixSum (j.1 + 1) ν }

/-- For any `ν` and `ν'`, the subset of `NuTamari ν'` consisting of paths weakly above `ν` is an
upper set (`IsUpperSet`) in `NuTamari ν'`. -/
theorem isUpperSet_upperNuTamari {n : ℕ} (ν ν' : Fin (n + 1) → ℕ) :
    IsUpperSet { x : NuTamari ν' |
      ∀ j : Fin (n + 1),
        TauCeti.prefixSum (j.1 + 1) x.path.rowSteps ≤ TauCeti.prefixSum (j.1 + 1) ν } :=
  fun _ _ hab ha j ↦ (NuDyck.le_iff.mp hab.nuDyck_le j).trans (ha j)

private lemma rowSteps_101_trichotomy {r : Fin 3 → ℕ}
    (h0 : TauCeti.prefixSum 1 r ≤ 1) (h1 : TauCeti.prefixSum 2 r ≤ 1)
    (hsum : ∑ i : Fin 3, r i = 2) :
    r = ![1, 0, 1] ∨ r = ![0, 1, 1] ∨ r = ![0, 0, 2] := by
  have hp1 : TauCeti.prefixSum 1 r = r 0 := by
    rw [TauCeti.prefixSum_succ (by decide), TauCeti.prefixSum_zero, zero_add]; rfl
  have hp2 : TauCeti.prefixSum 2 r = r 0 + r 1 := by
    rw [TauCeti.prefixSum_succ (by decide), hp1]; rfl
  have hs : r 0 + r 1 + r 2 = 2 := by
    rw [Fin.sum_univ_three] at hsum; exact hsum
  rw [hp1] at h0; rw [hp2] at h1
  rcases (by omega :
      (r 0 = 1 ∧ r 1 = 0 ∧ r 2 = 1) ∨ (r 0 = 0 ∧ r 1 = 1 ∧ r 2 = 1) ∨
      (r 0 = 0 ∧ r 1 = 0 ∧ r 2 = 2)) with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩
  · left; ext i; fin_cases i <;> assumption
  · right; left; ext i; fin_cases i <;> assumption
  · right; right; ext i; fin_cases i <;> assumption

/-- Sharpness witness for the increment-vector condition $\check{\nu}_i \le \nu_i$ ($i > 0$):
for `ν = ![1, 0, 1]` and `ν_bad = ![1, 1, 0]`, `ν_bad` has the same endpoints as `ν` and lies
weakly below `ν`, but violates `ν_bad 1 ≤ ν 1`; the restriction `UpperNuTamari ν ν_bad` of
`NuTamari ν_bad` to $\nu$-paths is an upper set with two distinct minimal elements `![1, 0, 1]` and
`![0, 1, 1]` (hence has no greatest lower bound for the pair, no bottom element, and admits no
`Lattice` structure extending its partial order), and has `0` length-`2` linear intervals whereas
`NuTamari ν` is a `3`-element chain with `1` length-`2` linear interval. -/
theorem wrongCheckNu_nonLattice_and_linearIntervals_witness :
    let ν : Fin 3 → ℕ := ![1, 0, 1]
    let ν_bad : Fin 3 → ℕ := ![1, 1, 0]
    NuPath.eastCount ν = 2 ∧ NuPath.eastCount ν_bad = 2 ∧
    (∀ j : Fin 3, TauCeti.prefixSum (j.1 + 1) ν ≤ TauCeti.prefixSum (j.1 + 1) ν_bad) ∧
    ¬ (ν_bad 1 ≤ ν 1) ∧
    (∃ u₀ u₁ : UpperNuTamari ν ν_bad,
      u₀.1.path.rowSteps = ![1, 0, 1] ∧ u₁.1.path.rowSteps = ![0, 1, 1] ∧ u₀ ≠ u₁ ∧
      (∀ z : UpperNuTamari ν ν_bad, z ≤ u₀ → z = u₀) ∧
      (∀ z : UpperNuTamari ν ν_bad, z ≤ u₁ → z = u₁) ∧
      ¬ (∃ z : UpperNuTamari ν ν_bad, z ≤ u₀ ∧ z ≤ u₁) ∧
      ¬ (∃ m : UpperNuTamari ν ν_bad, IsGLB {u₀, u₁} m)) ∧
    ¬ (∃ L : Lattice (UpperNuTamari ν ν_bad),
        L.toPartialOrder = (inferInstance : PartialOrder (UpperNuTamari ν ν_bad))) ∧
    IsChain (· ≤ ·) (Set.univ : Set (NuTamari ν)) ∧ Fintype.card (NuTamari ν) = 3 ∧
    (Order.linearIntervalsFinset (UpperNuTamari ν ν_bad) 2).card = 0 ∧
    (Order.linearIntervalsFinset (NuTamari ν) 2).card = 1 := by
  let ν : Fin 3 → ℕ := ![1, 0, 1]
  let ν_bad : Fin 3 → ℕ := ![1, 1, 0]
  have hec_nu : NuPath.eastCount ν = 2 := by decide
  have hec_bad : NuPath.eastCount ν_bad = 2 := by decide
  have hps_le : ∀ j : Fin 3, TauCeti.prefixSum (j.1 + 1) ν ≤ TauCeti.prefixSum (j.1 + 1) ν_bad :=
    fun j ↦ by fin_cases j <;> (simp only [TauCeti.prefixSum_def]; decide)
  have hviol : ¬ (ν_bad 1 ≤ ν 1) := by decide
  have hps_nu_1 : TauCeti.prefixSum 1 ν = 1 := by rw [TauCeti.prefixSum_def]; decide
  have hps_nu_2 : TauCeti.prefixSum 2 ν = 1 := by rw [TauCeti.prefixSum_def]; decide
  let p₀ : NuPath ν_bad := ⟨![1, 0, 1], fun j ↦ by
    fin_cases j <;> (simp only [TauCeti.prefixSum_def]; decide), by decide⟩
  let p₁ : NuPath ν_bad := ⟨![0, 1, 1], fun j ↦ by
    fin_cases j <;> (simp only [TauCeti.prefixSum_def]; decide), by decide⟩
  let p₂ : NuPath ν_bad := ⟨![0, 0, 2], fun j ↦ by
    fin_cases j <;> (simp only [TauCeti.prefixSum_def]; decide), by decide⟩
  let u₀ : UpperNuTamari ν ν_bad := ⟨⟨p₀⟩, fun j ↦ by
    fin_cases j <;> (simp only [TauCeti.prefixSum_def]; decide)⟩
  let u₁ : UpperNuTamari ν ν_bad := ⟨⟨p₁⟩, fun j ↦ by
    fin_cases j <;> (simp only [TauCeti.prefixSum_def]; decide)⟩
  let u₂ : UpperNuTamari ν ν_bad := ⟨⟨p₂⟩, fun j ↦ by
    fin_cases j <;> (simp only [TauCeti.prefixSum_def]; decide)⟩
  have hu_all : ∀ z : UpperNuTamari ν ν_bad, z = u₀ ∨ z = u₁ ∨ z = u₂ := fun z ↦ by
    have hz0 := z.2 0; have hz1 := z.2 1
    simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd, hps_nu_1, hps_nu_2] at hz0 hz1
    rcases rowSteps_101_trichotomy hz0 hz1 (z.1.path.sum_eq.trans hec_bad) with hr | hr | hr
    · exact Or.inl (Subtype.ext (NuTamari.ext (NuPath.ext hr)))
    · exact Or.inr (Or.inl (Subtype.ext (NuTamari.ext (NuPath.ext hr))))
    · exact Or.inr (Or.inr (Subtype.ext (NuTamari.ext (NuPath.ext hr))))
  have hexc_p0 : nuExcursionEndRow p₀ 0 = 2 :=
    (nuExcursionEndRow_eq_iff p₀ 0).mpr ⟨by decide,
      by simp only [nuEndAlt_def, nuAltitude_def, TauCeti.prefixSum_def, p₀, ν_bad]; decide,
      fun t ht1 ht2 ↦ by
        fin_cases t <;> [exact absurd ht1 (by decide);
          (simp only [nuEndAlt_def, nuAltitude_def, TauCeti.prefixSum_def, p₀, ν_bad]; decide);
          exact absurd ht2 (by decide)]⟩
  have hnot_01 : ¬ (u₀ ≤ u₁) := by
    intro hle; have hrel : NuPath.NuTamariLE p₀ p₁ := hle; rw [NuPath.nuTamariLE_def] at hrel
    rcases Relation.ReflTransGen.cases_head hrel with heq | ⟨η, ⟨r, hk, hrot⟩, hrest⟩
    · have h := congrArg (fun p : NuPath ν_bad ↦ p.rowSteps 0) heq
      dsimp only [p₀, p₁] at h; exact absurd h (by decide)
    · rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
      · have hrot_eq : p₀.nuRotate 0 hk = p₂ := by
          ext i; rw [NuPath.rowSteps_nuRotate, hexc_p0]; fin_cases i <;> decide
        rw [hrot_eq] at hrot; subst hrot
        have hdyck := NuDyck.le_iff.mp (NuPath.NuTamariLE.nuDyck_le hrest) 1
        dsimp only [p₁, p₂] at hdyck
        simp only [Fin.val_one, Nat.reduceAdd, TauCeti.prefixSum_def] at hdyck
        revert hdyck; decide
      · have hr' : r' = 0 := Subsingleton.elim r' 0; subst hr'
        dsimp only [p₀] at hk; exact absurd hk (by decide)
  have hnot_10 : ¬ (u₁ ≤ u₀) := fun hle ↦ by
    have h := NuDyck.le_iff.mp (NuTamari.nuDyck_le hle) 0
    dsimp only [u₀, u₁, p₀, p₁] at h
    simp only [Fin.val_zero, zero_add, TauCeti.prefixSum_def] at h; revert h; decide
  have hnot_20 : ¬ (u₂ ≤ u₀) := fun hle ↦ by
    have h := NuDyck.le_iff.mp (NuTamari.nuDyck_le hle) 0
    dsimp only [u₀, u₂, p₀, p₂] at h
    simp only [Fin.val_zero, zero_add, TauCeti.prefixSum_def] at h; revert h; decide
  have hnot_21 : ¬ (u₂ ≤ u₁) := fun hle ↦ by
    have h := NuDyck.le_iff.mp (NuTamari.nuDyck_le hle) 1
    dsimp only [u₁, u₂, p₁, p₂] at h
    simp only [Fin.val_one, Nat.reduceAdd, TauCeti.prefixSum_def] at h; revert h; decide
  have hmin0 : ∀ z : UpperNuTamari ν ν_bad, z ≤ u₀ → z = u₀ := fun z hz ↦ by
    rcases hu_all z with rfl | rfl | rfl <;>
      [rfl; exact (hnot_10 hz).elim; exact (hnot_20 hz).elim]
  have hmin1 : ∀ z : UpperNuTamari ν ν_bad, z ≤ u₁ → z = u₁ := fun z hz ↦ by
    rcases hu_all z with rfl | rfl | rfl <;>
      [exact (hnot_01 hz).elim; rfl; exact (hnot_21 hz).elim]
  have hu0_ne_u1 : u₀ ≠ u₁ := fun h ↦ hnot_01 (h ▸ le_rfl)
  have hno_lb : ¬ ∃ z : UpperNuTamari ν ν_bad, z ≤ u₀ ∧ z ≤ u₁ := fun ⟨z, hz0, hz1⟩ ↦
    hu0_ne_u1 ((hmin0 z hz0).symm.trans (hmin1 z hz1))
  have hno_glb : ¬ ∃ m : UpperNuTamari ν ν_bad, IsGLB {u₀, u₁} m := fun ⟨m, hm⟩ ↦
    hno_lb ⟨m, hm.1 (by simp), hm.1 (by simp)⟩
  have hno_lat : ¬ ∃ L : Lattice (UpperNuTamari ν ν_bad),
      L.toPartialOrder = (inferInstance : PartialOrder (UpperNuTamari ν ν_bad)) := by
    rintro ⟨L, hL⟩
    have h1 : @LE.le _ L.toPartialOrder.toPreorder.toLE
        (@SemilatticeInf.inf _ L.toSemilatticeInf u₀ u₁) u₀ :=
      @SemilatticeInf.inf_le_left _ L.toSemilatticeInf u₀ u₁
    have h2 : @LE.le _ L.toPartialOrder.toPreorder.toLE
        (@SemilatticeInf.inf _ L.toSemilatticeInf u₀ u₁) u₁ :=
      @SemilatticeInf.inf_le_right _ L.toSemilatticeInf u₀ u₁
    rw [hL] at h1 h2
    exact hno_lb ⟨@SemilatticeInf.inf _ L.toSemilatticeInf u₀ u₁, h1, h2⟩
  have hcard_bad : (Order.linearIntervalsFinset (UpperNuTamari ν ν_bad) 2).card = 0 := by
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun ⟨a, b⟩ hmem ↦ ?_)
    rw [Order.mem_linearIntervalsFinset, Order.isLinearInterval_two_iff] at hmem
    rcases hmem with ⟨c, hac, hcb, _⟩
    have hle_u2 : ∀ z : UpperNuTamari ν ν_bad, z ≤ u₂ := fun z ↦ by
      change z.1 ≤ ⟨p₂⟩
      have hp2_top : (⟨p₂⟩ : NuTamari ν_bad) = ⊤ :=
        NuTamari.ext (NuPath.ext (funext fun i ↦ by
          fin_cases i <;> (rw [NuTamari.path_top, NuPath.rowSteps_top, hec_bad]; decide)))
      rw [hp2_top]; exact le_top
    have ha_ne_2 : a ≠ u₂ := fun h ↦ hac.lt.not_ge (h ▸ hle_u2 c)
    have hc_ne_2 : c ≠ u₂ := fun h ↦ hcb.lt.not_ge (h ▸ hle_u2 b)
    rcases hu_all a with rfl | rfl | ha2
    · rcases hu_all c with rfl | rfl | hc2 <;>
        [exact hac.ne rfl; exact hnot_01 hac.le; exact hc_ne_2 hc2]
    · rcases hu_all c with rfl | rfl | hc2 <;>
        [exact hnot_10 hac.le; exact hac.ne rfl; exact hc_ne_2 hc2]
    · exact ha_ne_2 ha2
  let q₀ : NuTamari ν := ⟨⟨![1, 0, 1],
    fun j ↦ by fin_cases j <;> (simp only [TauCeti.prefixSum_def]; decide), by decide⟩⟩
  let q₁ : NuTamari ν := ⟨⟨![0, 1, 1],
    fun j ↦ by fin_cases j <;> (simp only [TauCeti.prefixSum_def]; decide), by decide⟩⟩
  let q₂ : NuTamari ν := ⟨⟨![0, 0, 2],
    fun j ↦ by fin_cases j <;> (simp only [TauCeti.prefixSum_def]; decide), by decide⟩⟩
  have hq_all : ∀ x : NuTamari ν, x = q₀ ∨ x = q₁ ∨ x = q₂ := fun x ↦ by
    have hx0 := x.path.prefixSum_le 0; have hx1 := x.path.prefixSum_le 1
    simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd, hps_nu_1, hps_nu_2] at hx0 hx1
    rcases rowSteps_101_trichotomy hx0 hx1 (x.path.sum_eq.trans hec_nu) with hr | hr | hr
    · exact Or.inl (NuTamari.ext (NuPath.ext hr))
    · exact Or.inr (Or.inl (NuTamari.ext (NuPath.ext hr)))
    · exact Or.inr (Or.inr (NuTamari.ext (NuPath.ext hr)))
  have hcov01 : q₀ ⋖ q₁ := by
    rw [NuTamari.covBy_iff]
    have hexc : nuExcursionEndRow q₀.path 0 = 1 :=
      (nuExcursionEndRow_eq_iff q₀.path 0).mpr ⟨by decide,
        by simp only [nuEndAlt_def, nuAltitude_def, TauCeti.prefixSum_def, q₀, ν]; decide,
        fun t ht1 ht2 ↦ by have h1 : 0 < t.1 := ht1; have h2 : t.1 < 1 := ht2; omega⟩
    exact ⟨0, by decide, by ext i; rw [NuPath.rowSteps_nuRotate, hexc]; fin_cases i <;> decide⟩
  have hcov12 : q₁ ⋖ q₂ := by
    rw [NuTamari.covBy_iff]
    have hexc : nuExcursionEndRow q₁.path 1 = 2 :=
      (nuExcursionEndRow_eq_iff q₁.path 1).mpr ⟨by decide,
        by simp only [nuEndAlt_def, nuAltitude_def, TauCeti.prefixSum_def, q₁, ν]; decide,
        fun t ht1 ht2 ↦ by have h1 : 1 < t.1 := ht1; have h2 : t.1 < 2 := ht2; omega⟩
    exact ⟨1, by decide, by ext i; rw [NuPath.rowSteps_nuRotate, hexc]; fin_cases i <;> decide⟩
  have hlt02 : q₀ < q₂ := hcov01.lt.trans hcov12.lt
  have hchain_nu : IsChain (· ≤ ·) (Set.univ : Set (NuTamari ν)) := fun a _ b _ _ ↦ by
    rcases hq_all a with rfl | rfl | rfl <;> rcases hq_all b with rfl | rfl | rfl <;>
      first | exact Or.inl le_rfl | exact Or.inl hcov01.le | exact Or.inl hcov12.le
            | exact Or.inl hlt02.le | exact Or.inr hcov01.le | exact Or.inr hcov12.le
            | exact Or.inr hlt02.le
  have hcard_univ : Fintype.card (NuTamari ν) = 3 := by
    have huniv : (Finset.univ : Finset (NuTamari ν)) = {q₀, q₁, q₂} := by
      ext x; simp only [mem_univ, mem_insert, mem_singleton, true_iff]; exact hq_all x
    rw [← Finset.card_univ, huniv,
      Finset.card_insert_of_notMem (by simp [hcov01.ne, hlt02.ne]),
      Finset.card_insert_of_notMem (by simp [hcov12.ne]), Finset.card_singleton]
  have hcard_good : (Order.linearIntervalsFinset (NuTamari ν) 2).card = 1 := by
    have hset : Order.linearIntervalsFinset (NuTamari ν) 2 = {(q₀, q₂)} := by
      ext ⟨a, b⟩
      rw [Order.mem_linearIntervalsFinset, mem_singleton, Prod.mk.injEq,
        Order.isLinearInterval_two_iff]
      refine ⟨fun ⟨c, hac, hcb, _⟩ ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_⟩
      · rcases hq_all a with rfl | rfl | rfl <;> rcases hq_all c with rfl | rfl | rfl <;>
          rcases hq_all b with rfl | rfl | rfl <;>
          first
          | exact ⟨rfl, rfl⟩ | exact (lt_irrefl _ hac.lt).elim | exact (lt_irrefl _ hcb.lt).elim
          | exact (hac.lt.not_ge hcov01.le).elim | exact (hac.lt.not_ge hcov12.le).elim
          | exact (hac.lt.not_ge hlt02.le).elim | exact (hcb.lt.not_ge hcov01.le).elim
          | exact (hcb.lt.not_ge hcov12.le).elim | exact (hcb.lt.not_ge hlt02.le).elim
      · subst ha hb
        refine ⟨q₁, hcov01, hcov12, fun z h0z hz2 ↦ ?_⟩
        rcases hq_all z with rfl | rfl | rfl <;>
          [exact (lt_irrefl _ h0z).elim; rfl; exact (lt_irrefl _ hz2).elim]
    rw [hset, Finset.card_singleton]
  exact ⟨hec_nu, hec_bad, hps_le, hviol,
    ⟨u₀, u₁, rfl, rfl, hu0_ne_u1, hmin0, hmin1, hno_lb, hno_glb⟩,
    hno_lat, hchain_nu, hcard_univ, hcard_bad, hcard_good⟩

private lemma prefixSum_eneen_2 (f : Fin 3 → ℕ) :
    TauCeti.prefixSum 2 f = f 0 + f 1 := by
  rw [TauCeti.prefixSum_succ (by decide), TauCeti.prefixSum_succ (by decide),
    TauCeti.prefixSum_zero, zero_add]; rfl

private lemma excursionEndRow_eneen_w2_0 {hw₂ : IsIncrementVec ![1, 2, 0] ![2, 0]}
    {μ₁ : NuPath ![1, 2, 0]} (h1 : μ₁.rowSteps = ![1, 1, 1]) :
    excursionEndRow ![2, 0] hw₂ μ₁ 0 = 2 := by
  refine (excursionEndRow_eq_iff ![2, 0] hw₂ μ₁ 0).mpr ⟨by decide, ?_, fun t ht1 ht2 ↦ ?_⟩
  · rw [weightEndAlt_def, weightEndAlt_def, weightAltitude_def, weightAltitude_def,
      TauCeti.prefixSum_def, TauCeti.prefixSum_def, h1]; decide
  · fin_cases t <;> [exact absurd ht1 (by decide);
      (rw [weightEndAlt_def, weightEndAlt_def, weightAltitude_def, weightAltitude_def,
        TauCeti.prefixSum_def, TauCeti.prefixSum_def, h1]; decide);
      exact absurd ht2 (by decide)]

private lemma excursionEndRow_eneen_w2_1 {hw₂ : IsIncrementVec ![1, 2, 0] ![2, 0]}
    {μ₁ : NuPath ![1, 2, 0]} (h1 : μ₁.rowSteps = ![1, 1, 1]) :
    excursionEndRow ![2, 0] hw₂ μ₁ 1 = 2 := by
  refine (excursionEndRow_eq_iff ![2, 0] hw₂ μ₁ 1).mpr ⟨by decide, ?_, fun t ht1 ht2 ↦ ?_⟩
  · rw [weightEndAlt_def, weightEndAlt_def, weightAltitude_def, weightAltitude_def,
      TauCeti.prefixSum_def, TauCeti.prefixSum_def, h1]; decide
  · fin_cases t <;> [exact absurd ht1 (by decide); exact absurd ht1 (by decide);
      exact absurd ht2 (by decide)]

private lemma excursionEndRow_eneen_w1_0 {hw₁ : IsIncrementVec ![1, 2, 0] ![1, 0]}
    {μ₁ : NuPath ![1, 2, 0]} (h1 : μ₁.rowSteps = ![1, 1, 1]) :
    excursionEndRow ![1, 0] hw₁ μ₁ 0 = 1 := by
  refine (excursionEndRow_eq_iff ![1, 0] hw₁ μ₁ 0).mpr ⟨by decide, ?_, fun t ht1 ht2 ↦ ?_⟩
  · rw [weightEndAlt_def, weightEndAlt_def, weightAltitude_def, weightAltitude_def,
      TauCeti.prefixSum_def, TauCeti.prefixSum_def, h1]; decide
  · fin_cases t <;> [exact absurd ht1 (by decide); exact absurd ht2 (by decide);
      exact absurd ht2 (by decide)]

private lemma excursionEndRow_eneen_w1_1 {hw₁ : IsIncrementVec ![1, 2, 0] ![1, 0]}
    {μ₁ : NuPath ![1, 2, 0]} (h1 : μ₁.rowSteps = ![1, 1, 1]) :
    excursionEndRow ![1, 0] hw₁ μ₁ 1 = 2 := by
  refine (excursionEndRow_eq_iff ![1, 0] hw₁ μ₁ 1).mpr ⟨by decide, ?_, fun t ht1 ht2 ↦ ?_⟩
  · rw [weightEndAlt_def, weightEndAlt_def, weightAltitude_def, weightAltitude_def,
      TauCeti.prefixSum_def, TauCeti.prefixSum_def, h1]; decide
  · fin_cases t <;> [exact absurd ht1 (by decide); exact absurd ht1 (by decide);
      exact absurd ht2 (by decide)]

/-- Benchmark `checkNu` identity on `ν = ENEEN = (1, 2, 0)` with `w = (1, 0)`:
`checkNu ![1, 2, 0] ![1, 0] = ![2, 1, 0]`. -/
theorem checkNu_eneen_benchmark :
    checkNu ![1, 2, 0] ![1, 0] = ![2, 1, 0] := by
  ext i; fin_cases i
  · change checkNu ![1, 2, 0] ![1, 0] 0 = 2; rw [checkNu_zero, NuPath.eastCount_def]; decide
  · change checkNu ![1, 2, 0] ![1, 0] (0 : Fin 2).succ = 1; rw [checkNu_succ]; decide
  · change checkNu ![1, 2, 0] ![1, 0] (1 : Fin 2).succ = 0; rw [checkNu_succ]; decide

/-- Order extension witness on `ν = ![1, 2, 0]`: for `w₁ = ![1, 0] ≤ ![2, 0] = w₂`, the
`w₂`-rotation `(1, 1, 1) → (0, 1, 2)` refines into `w₁`-Tamari order, while `(1, 1, 1) ≤ (0, 2, 1)`
holds for `w₁` and fails for `w₂`. -/
theorem weightTamari_eneen_extension_witness :
    let ν : Fin 3 → ℕ := ![1, 2, 0]; let w₁ : Fin 2 → ℕ := ![1, 0]; let w₂ : Fin 2 → ℕ := ![2, 0]
    ∃ (hw₁ : IsIncrementVec ν w₁) (hw₂ : IsIncrementVec ν w₂) (μ₁ μ₄ μ₅ : NuPath ν),
      μ₁.rowSteps = ![1, 1, 1] ∧ μ₄.rowSteps = ![0, 2, 1] ∧ μ₅.rowSteps = ![0, 1, 2] ∧
      w₁ ≤ w₂ ∧ WeightTamariLE ν w₂ hw₂ μ₁ μ₅ ∧ WeightTamariLE ν w₁ hw₁ μ₁ μ₅ ∧
      WeightTamariLE ν w₁ hw₁ μ₁ μ₄ ∧ ¬ WeightTamariLE ν w₂ hw₂ μ₁ μ₄ := by
  let ν : Fin 3 → ℕ := ![1, 2, 0]; let w₁ : Fin 2 → ℕ := ![1, 0]; let w₂ : Fin 2 → ℕ := ![2, 0]
  have hw₁ : IsIncrementVec ν w₁ := fun i ↦ by fin_cases i <;> decide
  have hw₂ : IsIncrementVec ν w₂ := fun i ↦ by fin_cases i <;> decide
  have hle : w₁ ≤ w₂ := fun i ↦ by fin_cases i <;> decide
  let μ₁ : NuPath ν := ⟨![1, 1, 1],
    fun j ↦ by fin_cases j <;> (simp only [TauCeti.prefixSum_def]; decide), by decide⟩
  let μ₄ : NuPath ν := ⟨![0, 2, 1],
    fun j ↦ by fin_cases j <;> (simp only [TauCeti.prefixSum_def]; decide), by decide⟩
  let μ₅ : NuPath ν := ⟨![0, 1, 2],
    fun j ↦ by fin_cases j <;> (simp only [TauCeti.prefixSum_def]; decide), by decide⟩
  have hexc₂_0 : excursionEndRow w₂ hw₂ μ₁ 0 = 2 := excursionEndRow_eneen_w2_0 rfl
  have hrot₂_0 : weightRotate w₂ hw₂ μ₁ 0 (by decide) = μ₅ := by
    ext i; rw [rowSteps_weightRotate, hexc₂_0]; fin_cases i <;> decide
  have htam₂_15 : WeightTamariLE ν w₂ hw₂ μ₁ μ₅ :=
    WeightTamariLE.single ⟨0, by decide, hrot₂_0.symm⟩
  have hexc₁_0 : excursionEndRow w₁ hw₁ μ₁ 0 = 1 := excursionEndRow_eneen_w1_0 rfl
  have hrot₁_0 : weightRotate w₁ hw₁ μ₁ 0 (by decide) = μ₄ := by
    ext i; rw [rowSteps_weightRotate, hexc₁_0]; fin_cases i <;> decide
  have hnot_tam₂_14 : ¬ WeightTamariLE ν w₂ hw₂ μ₁ μ₄ := by
    intro h; rw [weightTamariLE_def] at h
    rcases Relation.ReflTransGen.cases_head h with heq | ⟨η, hstep, hrest⟩
    · have h0 := congrArg (fun p : NuPath ν ↦ p.rowSteps 0) heq
      dsimp only [μ₁, μ₄] at h0; exact absurd h0 (by decide)
    · rcases weightRotationStep_iff.mp hstep with ⟨r, hk, rfl⟩
      rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
      · have hps := NuDyck.le_iff.mp (WeightTamariLE.nuDyck_le hrest) 1
        change TauCeti.prefixSum 2 μ₄.rowSteps ≤
          TauCeti.prefixSum 2 (weightRotate w₂ hw₂ μ₁ 0 hk).rowSteps at hps
        rw [hrot₂_0, prefixSum_eneen_2, prefixSum_eneen_2] at hps
        dsimp only [μ₄, μ₅] at hps; revert hps; decide
      · have hr'_eq : r' = 0 := Subsingleton.elim r' 0; subst hr'_eq
        have hexc₂_1 : excursionEndRow w₂ hw₂ μ₁ 1 = 2 := excursionEndRow_eneen_w2_1 rfl
        have hps := NuDyck.le_iff.mp (WeightTamariLE.nuDyck_le hrest) 1
        change TauCeti.prefixSum 2 μ₄.rowSteps ≤
          TauCeti.prefixSum 2 (weightRotate w₂ hw₂ μ₁ 1 hk).rowSteps at hps
        rw [prefixSum_eneen_2, prefixSum_eneen_2, rowSteps_weightRotate, rowSteps_weightRotate,
          hexc₂_1] at hps
        dsimp only [μ₁, μ₄] at hps; revert hps; decide
  exact ⟨hw₁, hw₂, μ₁, μ₄, μ₅, rfl, rfl, rfl, hle, htam₂_15,
    WeightTamariLE.of_le hw₁ hle htam₂_15,
    WeightTamariLE.single ⟨0, by decide, hrot₁_0.symm⟩, hnot_tam₂_14⟩

/-- Positive and negative `WeightTamari.covBy_iff` witnesses on `ν = ![1, 2, 0]`: `(1, 1, 1) ⋖
(0, 1, 2)` holds for `w₂ = ![2, 0]` whereas for `w₁ = ![1, 0]`, `(1, 1, 1) < (0, 1, 2)` is not a
cover. -/
theorem weightTamari_eneen_covBy_witness :
    let ν : Fin 3 → ℕ := ![1, 2, 0]; let w₁ : Fin 2 → ℕ := ![1, 0]; let w₂ : Fin 2 → ℕ := ![2, 0]
    ∃ (hw₁ : IsIncrementVec ν w₁) (hw₂ : IsIncrementVec ν w₂) (μ₁ μ₅ : NuPath ν),
      μ₁.rowSteps = ![1, 1, 1] ∧ μ₅.rowSteps = ![0, 1, 2] ∧
      (⟨μ₁⟩ : WeightTamari ν w₂ hw₂) ⋖ ⟨μ₅⟩ ∧ (⟨μ₁⟩ : WeightTamari ν w₁ hw₁) < ⟨μ₅⟩ ∧
      ¬ ((⟨μ₁⟩ : WeightTamari ν w₁ hw₁) ⋖ ⟨μ₅⟩) := by
  obtain ⟨hw₁, hw₂, μ₁, _, μ₅, h1, _, h5, _, _, h1_15, _, _⟩ :=
    weightTamari_eneen_extension_witness
  have hcov_pos : (⟨μ₁⟩ : WeightTamari ![1, 2, 0] ![2, 0] hw₂) ⋖ ⟨μ₅⟩ := by
    rw [WeightTamari.covBy_iff]; refine ⟨0, by rw [h1]; decide, ?_⟩
    ext i; rw [rowSteps_weightRotate, excursionEndRow_eneen_w2_0 (hw₂ := hw₂) h1, h1, h5]
    fin_cases i <;> decide
  have hlt_neg : (⟨μ₁⟩ : WeightTamari ![1, 2, 0] ![1, 0] hw₁) < ⟨μ₅⟩ :=
    lt_of_le_of_ne h1_15 fun heq ↦ by
      have h0 := congrArg (fun x : WeightTamari ![1, 2, 0] ![1, 0] hw₁ ↦ x.path.rowSteps 0) heq
      dsimp only at h0; rw [h1, h5] at h0; exact absurd h0 (by decide)
  have hnot_cov : ¬ ((⟨μ₁⟩ : WeightTamari ![1, 2, 0] ![1, 0] hw₁) ⋖ ⟨μ₅⟩) := by
    intro hcov; rcases WeightTamari.covBy_iff.mp hcov with ⟨r, _, hrot⟩; dsimp only at hrot
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
    · have h2 := congrArg (fun p : NuPath _ ↦ p.rowSteps 1) hrot
      rw [rowSteps_weightRotate, excursionEndRow_eneen_w1_0 (hw₁ := hw₁) h1, h1, h5] at h2
      exact absurd h2 (by decide)
    · have hr'_eq : r' = 0 := Subsingleton.elim r' 0; subst hr'_eq
      have h0 := congrArg (fun p : NuPath _ ↦ p.rowSteps 0) hrot
      rw [rowSteps_weightRotate] at h0
      change μ₅.rowSteps 0 =
        (if 0 = (1 : Fin 2).castSucc then μ₁.rowSteps (1 : Fin 2).castSucc - 1
         else if 0 = excursionEndRow ![1, 0] hw₁ μ₁ 1 then
           μ₁.rowSteps (excursionEndRow ![1, 0] hw₁ μ₁ 1) + 1
         else μ₁.rowSteps 0) at h0
      rw [excursionEndRow_eneen_w1_1 (hw₁ := hw₁) h1, h1, h5] at h0; exact absurd h0 (by decide)
  exact ⟨hw₁, hw₂, μ₁, μ₅, h1, h5, hcov_pos, hlt_neg, hnot_cov⟩

/-- Lattice meet and join benchmark on `WeightTamari ![1, 2, 0] ![1, 0]`: the incomparable paths
`μ_A = (0, 2, 1)` and `μ_B = (1, 0, 2)` satisfy `⟨μ_A⟩ ⊓ ⟨μ_B⟩ = ⟨(1, 1, 1)⟩` and
`⟨μ_A⟩ ⊔ ⟨μ_B⟩ = ⊤`. -/
theorem weightTamari_lattice_eneen_benchmark :
    let ν : Fin 3 → ℕ := ![1, 2, 0]; let w : Fin 2 → ℕ := ![1, 0]
    ∃ (hw : IsIncrementVec ν w) (μ₁ μA μB : NuPath ν),
      μ₁.rowSteps = ![1, 1, 1] ∧ μA.rowSteps = ![0, 2, 1] ∧ μB.rowSteps = ![1, 0, 2] ∧
      ((⟨μA⟩ : WeightTamari ν w hw) ⊓ ⟨μB⟩) = ⟨μ₁⟩ ∧
      ((⟨μA⟩ : WeightTamari ν w hw) ⊔ ⟨μB⟩) = ⊤ := by
  let ν : Fin 3 → ℕ := ![1, 2, 0]; let w : Fin 2 → ℕ := ![1, 0]
  have hw : IsIncrementVec ν w := fun i ↦ by fin_cases i <;> decide
  let μ₁ : NuPath ν := ⟨![1, 1, 1],
    fun j ↦ by fin_cases j <;> (simp only [TauCeti.prefixSum_def]; decide), by decide⟩
  let μA : NuPath ν := ⟨![0, 2, 1],
    fun j ↦ by fin_cases j <;> (simp only [TauCeti.prefixSum_def]; decide), by decide⟩
  let μB : NuPath ν := ⟨![1, 0, 2],
    fun j ↦ by fin_cases j <;> (simp only [TauCeti.prefixSum_def]; decide), by decide⟩
  let A : WeightTamari ν w hw := ⟨μA⟩; let B : WeightTamari ν w hw := ⟨μB⟩
  have h1r : μ₁.rowSteps = ![1, 1, 1] := rfl
  have hAr : μA.rowSteps = ![0, 2, 1] := rfl; have hBr : μB.rowSteps = ![1, 0, 2] := rfl
  have h1A : (⟨μ₁⟩ : WeightTamari ν w hw) ≤ A := WeightTamari.le_iff.mpr <|
    WeightTamariLE.single ⟨0, by dsimp only; rw [h1r]; decide, by
      ext i; rw [rowSteps_weightRotate, excursionEndRow_eneen_w1_0 h1r, h1r, hAr]
      fin_cases i <;> decide⟩
  have h1B : (⟨μ₁⟩ : WeightTamari ν w hw) ≤ B := WeightTamari.le_iff.mpr <|
    WeightTamariLE.single ⟨1, by dsimp only; rw [h1r]; decide, by
      ext i; rw [rowSteps_weightRotate, excursionEndRow_eneen_w1_1 h1r, h1r, hBr]
      fin_cases i <;> decide⟩
  have hinf : A ⊓ B = ⟨μ₁⟩ := by
    have hlow := WeightTamariLE.nuDyck_le (WeightTamari.le_iff.mp (le_inf h1A h1B))
    have hhiA := WeightTamariLE.nuDyck_le (WeightTamari.le_iff.mp (inf_le_left : A ⊓ B ≤ A))
    have hhiB := WeightTamariLE.nuDyck_le (WeightTamari.le_iff.mp (inf_le_right : A ⊓ B ≤ B))
    refine WeightTamari.ext (NuPath.ext_of_prefixSum fun j ↦ ?_)
    fin_cases j
    · have ha := NuDyck.le_iff.mp hlow 0; have hb := NuDyck.le_iff.mp hhiB 0
      change TauCeti.prefixSum 1 (A ⊓ B).path.rowSteps ≤ TauCeti.prefixSum 1 μ₁.rowSteps at ha
      change TauCeti.prefixSum 1 μB.rowSteps ≤ TauCeti.prefixSum 1 (A ⊓ B).path.rowSteps at hb
      have h1 : TauCeti.prefixSum 1 μ₁.rowSteps = 1 := by rw [TauCeti.prefixSum_def]; decide
      have h2 : TauCeti.prefixSum 1 μB.rowSteps = 1 := by rw [TauCeti.prefixSum_def]; decide
      dsimp only; rw [zero_add]; omega
    · have ha := NuDyck.le_iff.mp hlow 1; have hb := NuDyck.le_iff.mp hhiA 1
      change TauCeti.prefixSum 2 (A ⊓ B).path.rowSteps ≤ TauCeti.prefixSum 2 μ₁.rowSteps at ha
      change TauCeti.prefixSum 2 μA.rowSteps ≤ TauCeti.prefixSum 2 (A ⊓ B).path.rowSteps at hb
      have h1 : TauCeti.prefixSum 2 μ₁.rowSteps = 2 := by rw [TauCeti.prefixSum_def]; decide
      have h2 : TauCeti.prefixSum 2 μA.rowSteps = 2 := by rw [TauCeti.prefixSum_def]; decide
      dsimp only; rw [show (1 : ℕ) + 1 = 2 from rfl]; omega
    · dsimp only; rw [TauCeti.prefixSum_of_le le_rfl, TauCeti.prefixSum_of_le le_rfl,
        (A ⊓ B).path.sum_eq, μ₁.sum_eq]
  have hsup : A ⊔ B = ⊤ := by
    refine le_antisymm le_top ?_
    have hleB : WeightTamariLE ν w hw μB (A ⊔ B).path := WeightTamari.le_iff.mp le_sup_right
    rw [weightTamariLE_def] at hleB
    rcases Relation.ReflTransGen.cases_head hleB with heq | ⟨η, hstep, hrest⟩
    · have h0 := NuDyck.le_iff.mp
        (WeightTamariLE.nuDyck_le (WeightTamari.le_iff.mp (le_sup_left : A ≤ A ⊔ B))) 0
      dsimp only [A] at h0; simp only [Fin.val_zero, zero_add] at h0; rw [← heq] at h0
      have ha1 : TauCeti.prefixSum 1 μA.rowSteps = 0 := by rw [TauCeti.prefixSum_def]; decide
      have hb1 : TauCeti.prefixSum 1 μB.rowSteps = 1 := by rw [TauCeti.prefixSum_def]; decide
      omega
    · rcases weightRotationStep_iff.mp hstep with ⟨r, hk, rfl⟩
      rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r', rfl⟩
      · have hexc : excursionEndRow w hw μB 0 = 2 :=
          (excursionEndRow_eq_iff w hw μB 0).mpr ⟨by decide,
            by rw [weightEndAlt_def, weightEndAlt_def, weightAltitude_def, weightAltitude_def,
                 TauCeti.prefixSum_def, TauCeti.prefixSum_def, hBr]; decide,
            fun t ht1 ht2 ↦ by
              fin_cases t <;> [exact absurd ht1 (by decide);
                (rw [weightEndAlt_def, weightEndAlt_def, weightAltitude_def, weightAltitude_def,
                   TauCeti.prefixSum_def, TauCeti.prefixSum_def, hBr]; decide);
                exact absurd ht2 (by decide)]⟩
        have htop_eq : weightRotate w hw μB 0 hk = NuPath.top ν := by
          ext i; rw [rowSteps_weightRotate, hexc, NuPath.rowSteps_top, hBr]; fin_cases i <;> decide
        rw [htop_eq] at hrest; exact WeightTamari.le_iff.mpr hrest
      · exfalso
        have h1 : μB.rowSteps r'.succ.castSucc = 0 := by
          have : r' = 0 := Subsingleton.elim r' 0; subst this; rfl
        omega
  exact ⟨hw, μ₁, μA, μB, rfl, rfl, rfl, hinf, hsup⟩

end SharpnessAndBenchmarks

end Papers.arxiv_2305_02250
