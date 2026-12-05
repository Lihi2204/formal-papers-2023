module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Dmitry Krachun and Fedor Petrov,
"Tight lower bound on |A+\lambda A| for algebraic integer \lambda",
arXiv:2311.09399 (v1), https://arxiv.org/abs/2311.09399.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2311_09399/README.md.
-/

public import PaperLib.Combinatorics.Additive.GeneralizedProgression.Basic
public import Mathlib.Algebra.Module.LinearMap.End

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Case 2 GAP Geometry: Krylov Dilates and Coordinate Bounds

Formalization of Steps 1 and 2 of Case 2 in the proof of Theorem 1 given Lemma 3.1 of Krachun and
Petrov (`arXiv:2311.09399v1`). All results are proved under standard Lean axioms.

## Main declarations

* `step1Lambda`, `step1K`, `step1MinL`, `one_le_step1Lambda`, `one_le_step1K`, `one_le_step1MinL`,
  `step1_krylov_mem_dilate`: Step 1 — Krylov iterates lie in explicit dilates of `P`.
* `step2_coord_bounds`, `step2_abs_coord_le`: Step 2 — small coordinates and large side lengths
  for vectors whose integer multiples stay inside `k' ⋆ P`.

## Source correspondence

`arXiv:2311.09399v1`: Section 3.3, Case 2, Steps 1–2 (ll. 629–647).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09399

open Finset AddCommGroup
open scoped Pointwise

/-! ### 1. Step 1: Krylov vectors in dilates of `P` -/

section Step1

private def step1RecK (R n : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 =>
    let M := (step1RecK R n j + 1) ^ n * R
    (M + 1) * (2 * M.factorial)

private def step1RecLambda (R n : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 =>
    let M := (step1RecK R n j + 1) ^ n * R
    M.factorial * step1RecLambda R n j

private def step1RecMinL (R n : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 =>
    let M := (step1RecK R n j + 1) ^ n * R
    max (step1RecMinL R n j) (M * M)

private lemma one_le_step1RecK (R n : ℕ) : ∀ j, 1 ≤ step1RecK R n j
  | 0 => le_rfl
  | j + 1 => by
    dsimp only [step1RecK]
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (by omega) (Nat.factorial_pos _))

private lemma one_le_step1RecLambda (R n : ℕ) : ∀ j, 1 ≤ step1RecLambda R n j
  | 0 => le_rfl
  | j + 1 => Nat.mul_pos (Nat.factorial_pos _) (one_le_step1RecLambda R n j)

private lemma one_le_step1RecMinL (R n : ℕ) : ∀ j, 1 ≤ step1RecMinL R n j
  | 0 => le_rfl
  | j + 1 => le_trans (one_le_step1RecMinL R n j) (le_max_left _ _)

private lemma step1RecMinL_mono (R n : ℕ) : ∀ {j₁ j₂}, j₁ ≤ j₂ →
    step1RecMinL R n j₁ ≤ step1RecMinL R n j₂
  | _, _, h => by
    induction h with
    | refl => exact le_rfl
    | @step m _ ih => exact ih.trans (le_max_left _ _)

/-- Explicit Krylov dilation multiplier `λ(d, R, n)` for Step 1. -/
def step1Lambda (d R n : ℕ) : ℕ :=
  ∏ j : Fin d, step1RecLambda R n j.1

/-- Explicit progression dilation factor `k'(d, R, n)` for Step 1. -/
def step1K (d R n : ℕ) : ℕ :=
  step1Lambda d R n * ((Finset.univ.sup fun j : Fin d ↦ step1RecK R n j.1) + 1)

/-- Explicit minimum side-length threshold `L_min(d, R, n)` for Step 1. -/
def step1MinL (d R n : ℕ) : ℕ :=
  step1RecMinL R n d

/-- Positivity of `step1Lambda d R n`. -/
theorem one_le_step1Lambda (d R n : ℕ) : 1 ≤ step1Lambda d R n :=
  Finset.one_le_prod fun j _ ↦ one_le_step1RecLambda R n j.1

/-- Positivity of `step1K d R n`. -/
theorem one_le_step1K (d R n : ℕ) : 1 ≤ step1K d R n :=
  Nat.mul_pos (one_le_step1Lambda d R n) (Nat.succ_pos _)

/-- Positivity of `step1MinL d R n`. -/
theorem one_le_step1MinL (d R n : ℕ) : 1 ≤ step1MinL d R n :=
  one_le_step1RecMinL R n d

private lemma centeredProgression_dilate_volume_le {G : Type*}
    (P : CenteredProgression G) {k : ℕ} (hk : 1 ≤ k) :
    (P.dilate k).volume ≤ k ^ P.dim * P.volume := by
  rw [CenteredProgression.volume_def, CenteredProgression.volume_def]
  calc
    ∏ s : Fin P.dim, (2 * (k * P.length s) + 1)
      ≤ ∏ s : Fin P.dim, (k * (2 * P.length s + 1)) := by
        refine Finset.prod_le_prod fun s _ ↦ ?_
        have hmul : k * (2 * P.length s + 1) = 2 * (k * P.length s) + k := by ring
        omega
    _ = k ^ P.dim * ∏ s : Fin P.dim, (2 * P.length s + 1) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]

private lemma step1_ind {d : ℕ} (T_ℤ : Module.End ℤ (Fin d → ℤ))
    (P : CenteredProgression (Fin d → ℤ)) (hP : P.IsProper)
    (A : Finset (Fin d → ℤ)) (hA : A.Nonempty)
    (R : ℕ) (hR : 1 ≤ R) (hPR : P.toFinset.card ≤ R * A.card)
    (hAP : A ⊆ P.toFinset) (hTAP : A.image T_ℤ ⊆ P.toFinset)
    (j₀ : Fin P.dim) (j : ℕ) (hL : step1RecMinL R P.dim j ≤ P.length j₀) :
    ∀ ℓ : ℕ, ℓ ≤ P.length j₀ →
      ((ℓ * step1RecLambda R P.dim j : ℕ) : ℤ) • (T_ℤ ^ j) (P.step j₀) ∈
        (P.dilate (step1RecK R P.dim j)).toFinset := by
  induction j with
  | zero =>
    intro ℓ hℓ
    simp only [step1RecLambda, step1RecK, mul_one, pow_zero, one_apply_eq_self,
      CenteredProgression.dilate_one, CenteredProgression.mem_toFinset]
    refine ⟨Pi.single j₀ (ℓ : ℤ), fun s ↦ ?_, ?_⟩
    · rw [Pi.single_apply]
      split_ifs with hs
      · subst hs; simpa using Int.ofNat_le.mpr hℓ
      · simp
    · rw [CenteredProgression.eval_def, Finset.sum_eq_single j₀]
      · simp
      · intro s _ hs; simp [Pi.single_eq_of_ne hs]
      · intro h; exact absurd (Finset.mem_univ j₀) h
  | succ j ih =>
    let L := P.length j₀
    let n := P.dim
    let k_j := step1RecK R n j
    let lam_j := step1RecLambda R n j
    let M := (k_j + 1) ^ n * R
    let C := M.factorial
    let w_j := (T_ℤ ^ j) (P.step j₀)
    let w_next := (T_ℤ ^ (j + 1)) (P.step j₀)
    have hLj : step1RecMinL R n j ≤ L := (le_max_left _ _).trans hL
    have hMM : M * M ≤ L := (le_max_right _ _).trans hL
    have hih := ih hLj
    have hM_pos : 1 ≤ M := Nat.mul_pos (pow_pos (Nat.succ_pos _) n) hR
    set S := L / M
    have hMS_le : M * S ≤ L := Nat.mul_div_le L M
    have hM_le_S : M ≤ S := (Nat.le_div_iff_mul_le hM_pos).mpr hMM
    have hS_pos : 1 ≤ S := hM_pos.trans hM_le_S
    have hstep_small : ∀ s : ℕ, s ≤ S →
        ((C * s * lam_j : ℕ) : ℤ) • w_next ∈ (P.dilate (2 * C)).toFinset := by
      intro s hs
      by_cases hs0 : s = 0
      · subst hs0
        simpa using (P.dilate (2 * C)).zero_mem_toFinset
      · let shift : ℕ → Finset (Fin d → ℤ) :=
          fun t ↦ A.image fun a ↦ ((t * s * lam_j : ℕ) : ℤ) • w_j + a
        have hshift_sub : ∀ t ∈ Finset.range (M + 1),
            shift t ⊆ (P.dilate (k_j + 1)).toFinset := by
          intro t ht x hx
          have htM : t ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          have htsL : t * s ≤ L := (Nat.mul_le_mul htM hs).trans hMS_le
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
          have hw_mem : ((t * s * lam_j : ℕ) : ℤ) • w_j ∈ (P.dilate k_j).toFinset :=
            hih (t * s) htsL
          have ha_mem : a ∈ (P.dilate 1).toFinset := by
            simpa using hAP ha
          rw [← P.dilate_toFinset_add_dilate_toFinset k_j 1]
          exact Finset.add_mem_add hw_mem ha_mem
        have hcard_dil : (P.dilate (k_j + 1)).toFinset.card ≤ M * A.card := by
          calc
            (P.dilate (k_j + 1)).toFinset.card
              ≤ (P.dilate (k_j + 1)).volume := (P.dilate (k_j + 1)).card_toFinset_le_volume
            _ ≤ (k_j + 1) ^ n * P.volume :=
                centeredProgression_dilate_volume_le P (Nat.succ_pos _)
            _ = (k_j + 1) ^ n * P.toFinset.card := by rw [hP.card_toFinset_eq_volume]
            _ ≤ (k_j + 1) ^ n * (R * A.card) := Nat.mul_le_mul_left _ hPR
            _ = M * A.card := by ring
        have hnot_disj : ¬ Set.PairwiseDisjoint (Finset.range (M + 1) : Set ℕ) shift := by
          intro hdisj
          have hbi_sub : (Finset.range (M + 1)).biUnion shift ⊆ (P.dilate (k_j + 1)).toFinset :=
            Finset.biUnion_subset.mpr hshift_sub
          have hcard_bi : ((Finset.range (M + 1)).biUnion shift).card = (M + 1) * A.card := by
            rw [Finset.card_biUnion hdisj]
            have hshift_card : ∀ t ∈ Finset.range (M + 1), (shift t).card = A.card := fun t _ ↦
              Finset.card_image_of_injective A (add_right_injective _)
            rw [Finset.sum_congr rfl hshift_card, Finset.sum_const, Finset.card_range, smul_eq_mul]
          have hle : (M + 1) * A.card ≤ M * A.card :=
            hcard_bi ▸ (Finset.card_le_card hbi_sub).trans hcard_dil
          have hApos : 0 < A.card := hA.card_pos
          nlinarith
        simp only [Set.PairwiseDisjoint, Set.Pairwise, Finset.mem_coe, not_forall] at hnot_disj
        obtain ⟨t₁, ht₁, t₂, ht₂, hne, hnd⟩ := hnot_disj
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨z, hz₁, hz₂⟩ := hnd
        obtain ⟨a₁, ha₁, hza₁⟩ := Finset.mem_image.mp hz₁
        obtain ⟨a₂, ha₂, hza₂⟩ := Finset.mem_image.mp hz₂
        have ht₁M : t₁ ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₁)
        have ht₂M : t₂ ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₂)
        have hdiff : ∃ c : ℕ, 1 ≤ c ∧ c ≤ M ∧
            ((c * s * lam_j : ℕ) : ℤ) • w_j ∈ A - A := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · refine ⟨t₂ - t₁, by omega, by omega, Finset.mem_sub.mpr ⟨a₁, ha₁, a₂, ha₂, ?_⟩⟩
            have hcast : (((t₂ - t₁) * s * lam_j : ℕ) : ℤ) =
                ((t₂ * s * lam_j : ℕ) : ℤ) - ((t₁ * s * lam_j : ℕ) : ℤ) := by
              have hsub : (t₂ - t₁) * s * lam_j + t₁ * s * lam_j = t₂ * s * lam_j := by
                rw [← add_mul, ← add_mul, Nat.sub_add_cancel hlt.le]
              omega
            rw [hcast, sub_smul]
            have heq : ((t₁ * s * lam_j : ℕ) : ℤ) • w_j + a₁ =
                ((t₂ * s * lam_j : ℕ) : ℤ) • w_j + a₂ := hza₁.trans hza₂.symm
            exact eq_sub_of_add_eq (by rw [sub_add_eq_add_sub, add_comm a₁, heq,
              add_sub_cancel_right])
          · refine ⟨t₁ - t₂, by omega, by omega, Finset.mem_sub.mpr ⟨a₂, ha₂, a₁, ha₁, ?_⟩⟩
            have hcast : (((t₁ - t₂) * s * lam_j : ℕ) : ℤ) =
                ((t₁ * s * lam_j : ℕ) : ℤ) - ((t₂ * s * lam_j : ℕ) : ℤ) := by
              have hsub : (t₁ - t₂) * s * lam_j + t₂ * s * lam_j = t₁ * s * lam_j := by
                rw [← add_mul, ← add_mul, Nat.sub_add_cancel hgt.le]
              omega
            rw [hcast, sub_smul]
            have heq : ((t₁ * s * lam_j : ℕ) : ℤ) • w_j + a₁ =
                ((t₂ * s * lam_j : ℕ) : ℤ) • w_j + a₂ := hza₁.trans hza₂.symm
            exact eq_sub_of_add_eq (by rw [sub_add_eq_add_sub, add_comm a₂, ← heq,
              add_sub_cancel_right])
        obtain ⟨c, hc1, hcM, hmem_sub⟩ := hdiff
        obtain ⟨u₁, hu₁, u₂, hu₂, hu_eq⟩ := Finset.mem_sub.mp hmem_sub
        have hTw : ((c * s * lam_j : ℕ) : ℤ) • w_next ∈ (P.dilate 2).toFinset := by
          have hmap : ((c * s * lam_j : ℕ) : ℤ) • w_next = T_ℤ u₁ - T_ℤ u₂ := by
            have hw' : w_next = T_ℤ w_j := by
              dsimp only [w_next, w_j]
              rw [pow_succ', mul_apply_eq_comp]
            rw [hw', ← T_ℤ.map_smul, ← hu_eq, map_sub]
          rw [hmap, ← P.toFinset_sub_toFinset]
          exact Finset.sub_mem_sub (hTAP (Finset.mem_image_of_mem T_ℤ hu₁))
            (hTAP (Finset.mem_image_of_mem T_ℤ hu₂))
        have hcdvd : c ∣ C := Nat.dvd_factorial hc1 hcM
        obtain ⟨q, hq⟩ := hcdvd
        have hq_le : q ≤ C := by
          have : 1 * q ≤ c * q := Nat.mul_le_mul_right q hc1
          omega
        have hTw_set : ((c * s * lam_j : ℕ) : ℤ) • w_next ∈ (P.dilate 2).toSet := by
          rwa [← Finset.mem_coe, CenteredProgression.coe_toFinset] at hTw
        have hmem_set : (q : ℤ) • (((c * s * lam_j : ℕ) : ℤ) • w_next) ∈
            (P.dilate (2 * C)).toSet :=
          P.zsmul_mem_dilate_toSet hTw_set (q : ℤ)
            (by rw [Int.natAbs_natCast, mul_comm]; exact Nat.mul_le_mul_left 2 hq_le)
        rw [← CenteredProgression.coe_toFinset, Finset.mem_coe] at hmem_set
        have hsmul_eq : (q : ℤ) • (((c * s * lam_j : ℕ) : ℤ) • w_next) =
            ((C * s * lam_j : ℕ) : ℤ) • w_next := by
          rw [smul_smul]; congr 1
          have : q * (c * s * lam_j) = C * s * lam_j := by rw [hq]; ring
          exact_mod_cast this
        rwa [← hsmul_eq]
    intro ℓ hℓ
    set q := ℓ / S
    set r := ℓ % S
    have hL_lt : L < (M + 1) * S := by
      have hdiv := (Nat.div_add_mod L M).symm
      have hmod : L % M < M := Nat.mod_lt L hM_pos
      have hmod_lt_S : L % M < S := lt_of_lt_of_le hmod hM_le_S
      have hMS_eq : M * S + L % M = L := by simpa [S] using hdiv.symm
      nlinarith
    have hq_le : q ≤ M := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hS_pos).mpr
      (lt_of_le_of_lt hℓ hL_lt))
    have hr_le : r ≤ S := (Nat.mod_lt ℓ hS_pos).le
    have h1 : (q : ℤ) • (((C * S * lam_j : ℕ) : ℤ) • w_next) ∈
        (P.dilate (M * (2 * C))).toFinset := by
      have hS_mem := hstep_small S le_rfl
      rw [← Finset.mem_coe, CenteredProgression.coe_toFinset] at hS_mem ⊢
      exact P.zsmul_mem_dilate_toSet hS_mem (q : ℤ)
        (by simpa [Int.natAbs_natCast] using Nat.mul_le_mul_right (2 * C) hq_le)
    have h2 : ((C * r * lam_j : ℕ) : ℤ) • w_next ∈ (P.dilate (2 * C)).toFinset :=
      hstep_small r hr_le
    have hsum : (q : ℤ) • (((C * S * lam_j : ℕ) : ℤ) • w_next) +
        ((C * r * lam_j : ℕ) : ℤ) • w_next =
        ((ℓ * step1RecLambda R n (j + 1) : ℕ) : ℤ) • w_next := by
      rw [smul_smul, ← add_smul]; congr 1
      have hqr : q * S + r = ℓ := by
        simpa [q, r, mul_comm] using Nat.div_add_mod ℓ S
      have hnat : q * (C * S * lam_j) + C * r * lam_j = ℓ * (C * lam_j) := by
        calc
          q * (C * S * lam_j) + C * r * lam_j = (q * S + r) * (C * lam_j) := by ring
          _ = ℓ * (C * lam_j) := by rw [hqr]
      change (q : ℤ) * ((C * S * lam_j : ℕ) : ℤ) + ((C * r * lam_j : ℕ) : ℤ) =
        ((ℓ * (C * lam_j) : ℕ) : ℤ)
      exact_mod_cast hnat
    have hk_eq : M * (2 * C) + 2 * C = step1RecK R n (j + 1) := by
      dsimp only [step1RecK, M, C, k_j, n]; ring
    rw [← hsum, ← hk_eq, ← P.dilate_toFinset_add_dilate_toFinset]
    exact Finset.add_mem_add h1 h2

/-- Step 1 of Case 2: every bounded multiple `ℓ * step1Lambda d R P.dim` (`ℓ ≤ P.length j₀`) of
the Krylov vectors `T_ℤ ^ j (P.step j₀)` (`j : Fin d`) lies in `P.dilate (step1K d R P.dim)`. -/
theorem step1_krylov_mem_dilate {d : ℕ}
    (T_ℤ : Module.End ℤ (Fin d → ℤ))
    (P : CenteredProgression (Fin d → ℤ)) (hP : P.IsProper)
    (A : Finset (Fin d → ℤ)) (hA : A.Nonempty)
    (R : ℕ) (hR : 1 ≤ R) (hPR : P.toFinset.card ≤ R * A.card)
    (hAP : A ⊆ P.toFinset) (hTAP : A.image T_ℤ ⊆ P.toFinset)
    (j₀ : Fin P.dim) (hL : step1MinL d R P.dim ≤ P.length j₀)
    (j : Fin d) (ℓ : ℕ) (hℓ : ℓ ≤ P.length j₀) :
    ((ℓ * step1Lambda d R P.dim : ℕ) : ℤ) • (T_ℤ ^ (j : ℕ)) (P.step j₀) ∈
      (P.dilate (step1K d R P.dim)).toFinset := by
  have hLj : step1RecMinL R P.dim j.1 ≤ P.length j₀ :=
    (step1RecMinL_mono R P.dim j.isLt.le).trans hL
  have hmem := step1_ind T_ℤ P hP A hA R hR hPR hAP hTAP j₀ j.1 hLj ℓ hℓ
  have hdvd : step1RecLambda R P.dim j.1 ∣ step1Lambda d R P.dim :=
    Finset.dvd_prod_of_mem (fun i : Fin d ↦ step1RecLambda R P.dim i.1) (Finset.mem_univ j)
  obtain ⟨q, hq⟩ := hdvd
  have hq_le : q ≤ step1Lambda d R P.dim := by
    have h1 := one_le_step1RecLambda R P.dim j.1
    have h2 : 1 * q ≤ step1RecLambda R P.dim j.1 * q := Nat.mul_le_mul_right q h1
    omega
  have hk_le : step1RecK R P.dim j.1 ≤
      (Finset.univ.sup fun i : Fin d ↦ step1RecK R P.dim i.1) + 1 :=
    (Finset.le_sup (f := fun i : Fin d ↦ step1RecK R P.dim i.1) (Finset.mem_univ j)).trans
      (Nat.le_succ _)
  have hprod_le : q * step1RecK R P.dim j.1 ≤ step1K d R P.dim :=
    Nat.mul_le_mul hq_le hk_le
  have hmem_toSet : ((ℓ * step1RecLambda R P.dim j.1 : ℕ) : ℤ) • (T_ℤ ^ (j : ℕ)) (P.step j₀) ∈
      (P.dilate (step1RecK R P.dim j.1)).toSet := by
    rwa [← Finset.mem_coe, CenteredProgression.coe_toFinset] at hmem
  have hmem_set : (q : ℤ) • (((ℓ * step1RecLambda R P.dim j.1 : ℕ) : ℤ) •
      (T_ℤ ^ (j : ℕ)) (P.step j₀)) ∈ (P.dilate (step1K d R P.dim)).toSet :=
    P.zsmul_mem_dilate_toSet hmem_toSet (q : ℤ) (by simpa [Int.natAbs_natCast] using hprod_le)
  rw [← CenteredProgression.coe_toFinset, Finset.mem_coe] at hmem_set
  have hsmul : (q : ℤ) • (((ℓ * step1RecLambda R P.dim j.1 : ℕ) : ℤ) •
      (T_ℤ ^ (j : ℕ)) (P.step j₀)) =
      ((ℓ * step1Lambda d R P.dim : ℕ) : ℤ) • (T_ℤ ^ (j : ℕ)) (P.step j₀) := by
    rw [smul_smul]; congr 1
    have : q * (ℓ * step1RecLambda R P.dim j.1) = ℓ * step1Lambda d R P.dim := by
      rw [hq]; ring
    exact_mod_cast this
  rwa [← hsmul]

end Step1

/-! ### 2. Step 2: Small coordinates and large side lengths -/

section Step2

/-- Step 2 of Case 2: if all multiples `ℓ • v` (`1 ≤ ℓ ≤ L`) lie in `k' ⋆ P` for a
`(2 * k')`-proper centered progression `P` with all side lengths at most `L`, then every nonzero
coordinate `P.coord k' v s` satisfies `|P.coord k' v s| ≤ k'` and `L ≤ k' * P.length s`. -/
theorem step2_coord_bounds {G : Type*} [AddCommGroup G]
    (P : CenteredProgression G) {k' L : ℕ} (hk' : 1 ≤ k')
    (hP : P.IsKProper (2 * k')) (hL1 : 1 ≤ L) (hL : ∀ s, P.length s ≤ L)
    (v : G) (hv : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ L → (ℓ : ℤ) • v ∈ (P.dilate k').toFinset)
    (s : Fin P.dim) (hs : P.coord k' v s ≠ 0) :
    |P.coord k' v s| ≤ (k' : ℤ) ∧ L ≤ k' * P.length s := by
  classical
  set x := P.coord k' v
  have hv1 : v ∈ (P.dilate k').toSet := by
    have h1 := hv 1 le_rfl hL1
    rw [Nat.cast_one, one_smul, ← Finset.mem_coe, CenteredProgression.coe_toFinset] at h1
    exact h1
  have heval_x : P.eval x = v := P.eval_coord hv1
  have hx_le : ∀ r : Fin P.dim, (x r).natAbs ≤ k' * P.length r := fun r ↦ by
    have h := P.abs_coord_le k' v r
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast h
  let S : Finset (Fin P.dim) := Finset.univ.filter fun r ↦ x r ≠ 0
  have hs_mem : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩
  have hS_ne : S.Nonempty := ⟨s, hs_mem⟩
  let q : Fin P.dim → ℕ := fun r ↦ (k' * P.length r) / (x r).natAbs
  set q_min := S.inf' hS_ne q
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := Finset.exists_mem_eq_inf' hS_ne q
  change q_min = q r₀ at hr₀_eq
  have hr₀_ne : x r₀ ≠ 0 := (Finset.mem_filter.mp hr₀_mem).2
  have hr₀_pos : 0 < (x r₀).natAbs := Int.natAbs_pos.mpr hr₀_ne
  have hqmin_pos : 1 ≤ q_min := by
    rw [hr₀_eq]
    exact (Nat.le_div_iff_mul_le hr₀_pos).mpr (by simpa using hx_le r₀)
  set t := q_min + 1
  have hL_lt_t : L < t := by
    by_contra hnot
    have ht_le_L : t ≤ L := not_lt.mp hnot
    have ht_ge_1 : 1 ≤ t := by omega
    have htv_mem : (t : ℤ) • v ∈ (P.dilate k').toSet := by
      have h := hv t ht_ge_1 ht_le_L
      rwa [← Finset.mem_coe, CenteredProgression.coe_toFinset] at h
    set y := P.coord k' ((t : ℤ) • v)
    have htx_bound :
        ∀ r : Fin P.dim, |((t : ℤ) • x) r| ≤ ((2 * k' : ℕ) : ℤ) * (P.length r : ℤ) := by
      intro r
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, Int.abs_eq_natAbs, Int.abs_eq_natAbs,
        Int.natAbs_natCast]
      have hnat : t * (x r).natAbs ≤ (2 * k') * P.length r := by
        by_cases hxr : x r = 0
        · simp [hxr]
        · have hr_mem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hxr⟩
          have hq_le : q_min ≤ q r := Finset.inf'_le q hr_mem
          have hq_mul : q_min * (x r).natAbs ≤ k' * P.length r :=
            (Nat.mul_le_mul_right _ hq_le).trans (Nat.div_mul_le_self _ _)
          have hx_r := hx_le r
          calc
            (q_min + 1) * (x r).natAbs = q_min * (x r).natAbs + (x r).natAbs := by ring
            _ ≤ k' * P.length r + k' * P.length r := Nat.add_le_add hq_mul hx_r
            _ = (2 * k') * P.length r := by ring
      exact_mod_cast hnat
    have hy_eq : y = (t : ℤ) • x := by
      have h1 : P.coord (2 * k') ((t : ℤ) • v) = y :=
        P.coord_eq_coord_of_le htv_mem (by omega) hP
      have h2 : P.coord (2 * k') ((t : ℤ) • v) = (t : ℤ) • x :=
        P.coord_eq_of_eval_eq htx_bound (by rw [P.eval_zsmul, heval_x]) hP
      exact h1.symm.trans h2
    have hy_r₀ : |((t : ℤ) • x) r₀| ≤ (k' : ℤ) * (P.length r₀ : ℤ) := by
      rw [← hy_eq]; exact P.abs_coord_le k' ((t : ℤ) • v) r₀
    have hnat_le : t * (x r₀).natAbs ≤ k' * P.length r₀ := by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, Int.abs_eq_natAbs, Int.abs_eq_natAbs,
        Int.natAbs_natCast] at hy_r₀
      exact_mod_cast hy_r₀
    have hlt_r₀ : k' * P.length r₀ < t * (x r₀).natAbs := by
      have hdiv := Nat.lt_mul_div_succ (k' * P.length r₀) hr₀_pos
      simpa [t, hr₀_eq, q, mul_comm] using hdiv
    omega
  have hL_le_q : L ≤ q s := (Nat.lt_succ_iff.mp hL_lt_t).trans (Finset.inf'_le q hs_mem)
  have hs_pos : 0 < (x s).natAbs := Int.natAbs_pos.mpr hs
  have hmul : L * (x s).natAbs ≤ k' * P.length s :=
    (Nat.le_div_iff_mul_le hs_pos).mp hL_le_q
  refine ⟨?_, ?_⟩
  · have h1 : L * (x s).natAbs ≤ L * k' :=
      hmul.trans (by rw [mul_comm L k']; exact Nat.mul_le_mul_left k' (hL s))
    have h2 : (x s).natAbs ≤ k' := Nat.le_of_mul_le_mul_left h1 hL1
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h2
  · exact (Nat.le_mul_of_pos_right L hs_pos).trans hmul

/-- Uniform coordinate upper bound `|P.coord k' v s| ≤ k'` for every coordinate `s : Fin P.dim`. -/
theorem step2_abs_coord_le {G : Type*} [AddCommGroup G]
    (P : CenteredProgression G) {k' L : ℕ} (hk' : 1 ≤ k')
    (hP : P.IsKProper (2 * k')) (hL1 : 1 ≤ L) (hL : ∀ s, P.length s ≤ L)
    (v : G) (hv : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ L → (ℓ : ℤ) • v ∈ (P.dilate k').toFinset)
    (s : Fin P.dim) :
    |P.coord k' v s| ≤ (k' : ℤ) := by
  by_cases hs : P.coord k' v s = 0
  · simp [hs]
  · exact (step2_coord_bounds P hk' hP hL1 hL v hv s hs).1

end Step2

end Papers.arxiv_2311_09399
