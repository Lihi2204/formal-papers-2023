module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filipp D. Denissov, "Finite normal
   subgroups of strongly verbally closed groups", arXiv:2301.02752,
   https://arxiv.org/abs/2301.02752, DOI: https://doi.org/10.1515/jgth-2023-0015. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Equations.VerballyClosed.Basic
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import PaperLib.GroupTheory.Equations.VerballyClosed.Abelian
import PaperLib.GroupTheory.SpecificGroups.MatrixHeisenberg.Basic
import PaperLib.GroupTheory.SpecificGroups.MatrixHeisenberg.Words
import Papers.arxiv_2301_02752.HeisenbergExamples

/-!
# Strongly Verbally Closed Quotients of the Discrete Heisenberg Group

This module formalizes Section 4, Proposition 5 of Filipp D. Denissov, *Finite normal subgroups of
strongly verbally closed groups* (`arXiv:2301.02752`, submitted 2023-01-06; explicit `vN` version
suffix absent in `NOTICE`; `main.tex`, lines 518–572) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* For $\alpha, n \in \mathbb{N}$ and the normal closure `heisenbergRelatorSubgroup α n` of
  $\{a^\alpha, [a, b]^n\}$ in the discrete Heisenberg group `TauCeti.HeisenbergGroup ℤ`
  (equivalently in the free two-step nilpotent group
  `FreeGroup (Fin 2) ⧸ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2`), the quotient
  $H / N$ is strongly verbally closed if and only if $\gcd(\alpha, n) = 1$.

## Main declarations

All declarations live inside `namespace Papers.arxiv_2301_02752`:

* `heisenbergRelatorSubgroup`, `heisenbergRelatorSubgroup_def`,
  `instNormalHeisenbergRelatorSubgroup`, `mem_heisenbergRelatorSubgroup_iff`: the normal subgroup
  $\langle\!\langle a^\alpha, [a, b]^n \rangle\!\rangle \trianglelefteq \mathbb{H}(\mathbb{Z})$ and
  its exact coordinate characterization `(α : ℤ) ∣ h.x ∧ h.y = 0 ∧ (Nat.gcd α n : ℤ) ∣ h.z`.
* `isStronglyVerballyClosed_quotient_heisenbergRelatorSubgroup_iff`:
  `TauCeti.HeisenbergGroup ℤ ⧸ heisenbergRelatorSubgroup α n` is strongly verbally closed if and
  only if `Nat.gcd α n = 1`.
* `isStronglyVerballyClosed_freeNilpotentClassTwo_quotient_iff`: the verbatim free two-step
  nilpotent group formulation on
  `FreeGroup (Fin 2) ⧸ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2`.
* `prop5_proof_step_counterexample`: compiling counterexample showing that the deduction
  `h₁' ∈ H'` from `w(h₁', ...) = c w₁ ∈ H' N` in `main.tex` line 559 can fail when `m > 0` and
  `α > 0`.
* `not_isStronglyVerballyClosed_heisenbergQuotient_four_six`,
  `isStronglyVerballyClosed_heisenbergQuotient_three_five`: concrete intended-domain witnesses.

## Source correspondence

* `main.tex`, Section 4, Proposition 5 (lines 518–572):
  - `heisenbergRelatorSubgroup`, `heisenbergRelatorSubgroup_def`,
    `instNormalHeisenbergRelatorSubgroup`, `mem_heisenbergRelatorSubgroup_iff`.
  - `isStronglyVerballyClosed_quotient_heisenbergRelatorSubgroup_iff`.
  - `isStronglyVerballyClosed_freeNilpotentClassTwo_quotient_iff`.
  - `prop5_proof_step_counterexample`.

## Formalization Notes

* In the proof of Proposition 5 (`main.tex` line 559, `arXiv:2301.02752`), the intermediate step
  deducing $h_1' \in H'$ from $w(h_1', \dots, h_s') = c w_1 \in H' N$ holds for $m = 0$ or
  $\alpha = 0$ but can fail when $m > 0$ and $\alpha > 0$ (`prop5_proof_step_counterexample`). The
  statement of Proposition 5 itself holds verbatim and is proved unconditionally via a prime-power
  Chinese remainder construction.
-/

@[expose] public section

namespace Papers.arxiv_2301_02752

open Subgroup TauCeti TauCeti.GroupAlgGeom
open Group (MatrixHeisenbergGroup)
open scoped commutatorElement

universe u

/-! ### 1. The Relator Subgroup `⟨⟨a^α, [a, b]^n⟩⟩` in `TauCeti.HeisenbergGroup ℤ` -/

section RelatorSubgroup

/-- The normal closure of `{a ^ α, ⁅a, b⁆ ^ n}` in `TauCeti.HeisenbergGroup ℤ`, where
`a = ⟨1, 0, 0⟩` and `b = ⟨0, 1, 0⟩` are the free generators of the discrete Heisenberg group. -/
def heisenbergRelatorSubgroup (α n : ℕ) : Subgroup (HeisenbergGroup ℤ) :=
  Subgroup.normalClosure
    {(⟨1, 0, 0⟩ : HeisenbergGroup ℤ) ^ α,
      ⁅(⟨1, 0, 0⟩ : HeisenbergGroup ℤ), ⟨0, 1, 0⟩⁆ ^ n}

/-- Definitional unfolding of `heisenbergRelatorSubgroup`. -/
theorem heisenbergRelatorSubgroup_def (α n : ℕ) :
    heisenbergRelatorSubgroup α n =
      Subgroup.normalClosure
        {(⟨1, 0, 0⟩ : HeisenbergGroup ℤ) ^ α,
          ⁅(⟨1, 0, 0⟩ : HeisenbergGroup ℤ), ⟨0, 1, 0⟩⁆ ^ n} :=
  rfl

/-- `heisenbergRelatorSubgroup α n` is normal in `HeisenbergGroup ℤ`. -/
instance instNormalHeisenbergRelatorSubgroup (α n : ℕ) :
    (heisenbergRelatorSubgroup α n).Normal :=
  Subgroup.normalClosure_normal

private lemma pow_genA (α : ℕ) :
    (⟨1, 0, 0⟩ : HeisenbergGroup ℤ) ^ α = ⟨(α : ℤ), 0, 0⟩ := by
  rw [HeisenbergGroup.pow_eq]
  ext <;> simp

private lemma zpow_genA (k : ℤ) :
    (⟨1, 0, 0⟩ : HeisenbergGroup ℤ) ^ k = ⟨k, 0, 0⟩ := by
  have h := congrArg MatrixHeisenbergGroup.mulEquivHeisenbergGroup
    (MatrixHeisenbergGroup.zpow_eq (⟨fun _ ↦ 1, 0, 0⟩ : MatrixHeisenbergGroup 1 ℤ) k)
  rw [map_zpow] at h
  simpa [zsmul_eq_mul] using h

private lemma zpow_genC (k : ℤ) :
    (⟨0, 0, 1⟩ : HeisenbergGroup ℤ) ^ k = ⟨0, 0, k⟩ := by
  have h := congrArg MatrixHeisenbergGroup.mulEquivHeisenbergGroup
    (MatrixHeisenbergGroup.zpow_eq (⟨0, 0, 1⟩ : MatrixHeisenbergGroup 1 ℤ) k)
  rw [map_zpow] at h
  simpa [zsmul_eq_mul] using h

private lemma comm_genA_genB :
    ⁅(⟨1, 0, 0⟩ : HeisenbergGroup ℤ), (⟨0, 1, 0⟩ : HeisenbergGroup ℤ)⁆ =
      (⟨0, 0, 1⟩ : HeisenbergGroup ℤ) := by
  rw [HeisenbergGroup.commutatorElement_eq]
  ext <;> simp

private lemma pow_comm_genA_genB (n : ℕ) :
    ⁅(⟨1, 0, 0⟩ : HeisenbergGroup ℤ), (⟨0, 1, 0⟩ : HeisenbergGroup ℤ)⁆ ^ n =
      (⟨0, 0, (n : ℤ)⟩ : HeisenbergGroup ℤ) := by
  rw [comm_genA_genB, HeisenbergGroup.pow_eq]
  ext <;> simp

/-- Exact coordinate membership characterization for `heisenbergRelatorSubgroup α n`:
`h ∈ heisenbergRelatorSubgroup α n` if and only if `(α : ℤ) ∣ h.x`, `h.y = 0`, and
`(Nat.gcd α n : ℤ) ∣ h.z`. -/
@[simp, grind =]
theorem mem_heisenbergRelatorSubgroup_iff (α n : ℕ) (h : HeisenbergGroup ℤ) :
    h ∈ heisenbergRelatorSubgroup α n ↔
      ((α : ℤ) ∣ h.x) ∧ h.y = 0 ∧ ((Nat.gcd α n : ℤ) ∣ h.z) := by
  let S : Subgroup (HeisenbergGroup ℤ) :=
    { carrier := {g | ((α : ℤ) ∣ g.x) ∧ g.y = 0 ∧ ((Nat.gcd α n : ℤ) ∣ g.z)}
      one_mem' := ⟨dvd_zero _, rfl, dvd_zero _⟩
      mul_mem' := by
        rintro g₁ g₂ ⟨hx₁, hy₁, hz₁⟩ ⟨hx₂, hy₂, hz₂⟩
        refine ⟨dvd_add hx₁ hx₂, by simp [hy₁, hy₂], ?_⟩
        simp only [HeisenbergGroup.mul_z, hy₂, mul_zero, add_zero]
        exact dvd_add hz₁ hz₂
      inv_mem' := by
        rintro g ⟨hx, hy, hz⟩
        refine ⟨dvd_neg.mpr hx, by simp [hy], ?_⟩
        simp only [HeisenbergGroup.inv_z, hy, mul_zero, add_zero]
        exact dvd_neg.mpr hz }
  have hSnorm : S.Normal := by
    refine ⟨fun g hg k ↦ ?_⟩
    obtain ⟨hx, hy, hz⟩ := hg
    have hconj : k * g * k⁻¹ = ⟨g.x, g.y, g.z + k.x * g.y - g.x * k.y⟩ := by
      ext <;> simp
      ring
    rw [hconj]
    refine ⟨hx, hy, ?_⟩
    simp only [hy, mul_zero, add_zero]
    exact dvd_sub hz (dvd_mul_of_dvd_left
      (dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left α n)) hx) k.y)
  constructor
  · intro hh
    have hle : heisenbergRelatorSubgroup α n ≤ S := by
      rw [heisenbergRelatorSubgroup_def]
      refine Subgroup.normalClosure_le_normal ?_
      rintro g (rfl | rfl)
      · rw [pow_genA]
        exact ⟨dvd_refl _, rfl, dvd_zero _⟩
      · rw [pow_comm_genA_genB]
        exact ⟨dvd_zero _, rfl, Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right α n)⟩
    exact hle hh
  · rintro ⟨⟨qx, hqx⟩, hy, ⟨qz, hqz⟩⟩
    have haα : (⟨(α : ℤ), 0, 0⟩ : HeisenbergGroup ℤ) ∈ heisenbergRelatorSubgroup α n := by
      rw [← pow_genA]
      exact Subgroup.subset_normalClosure (by simp)
    have hcn : (⟨0, 0, (n : ℤ)⟩ : HeisenbergGroup ℤ) ∈ heisenbergRelatorSubgroup α n := by
      rw [← pow_comm_genA_genB]
      exact Subgroup.subset_normalClosure (by simp)
    have hcα : (⟨0, 0, (α : ℤ)⟩ : HeisenbergGroup ℤ) ∈ heisenbergRelatorSubgroup α n := by
      have hcomm_eq :
          (⟨(α : ℤ), 0, 0⟩ : HeisenbergGroup ℤ) *
            ((⟨0, 1, 0⟩ : HeisenbergGroup ℤ) * (⟨(α : ℤ), 0, 0⟩ : HeisenbergGroup ℤ)⁻¹ *
              (⟨0, 1, 0⟩ : HeisenbergGroup ℤ)⁻¹) = ⟨0, 0, (α : ℤ)⟩ := by
        ext <;> simp
      rw [← hcomm_eq]
      refine (heisenbergRelatorSubgroup α n).mul_mem haα ?_
      exact (instNormalHeisenbergRelatorSubgroup α n).conj_mem _
        ((heisenbergRelatorSubgroup α n).inv_mem haα) ⟨0, 1, 0⟩
    have hcd : (⟨0, 0, (Nat.gcd α n : ℤ)⟩ : HeisenbergGroup ℤ) ∈
        heisenbergRelatorSubgroup α n := by
      have hbez : ((Nat.gcd α n : ℕ) : ℤ) = (α : ℤ) * Nat.gcdA α n + (n : ℤ) * Nat.gcdB α n :=
        Nat.gcd_eq_gcd_ab α n
      have hmul : (⟨0, 0, (α : ℤ)⟩ : HeisenbergGroup ℤ) ^ Nat.gcdA α n *
          (⟨0, 0, (n : ℤ)⟩ : HeisenbergGroup ℤ) ^ Nat.gcdB α n =
          ⟨0, 0, (Nat.gcd α n : ℤ)⟩ := by
        have h1 : (⟨0, 0, (α : ℤ)⟩ : HeisenbergGroup ℤ) =
            (⟨0, 0, 1⟩ : HeisenbergGroup ℤ) ^ (α : ℤ) := (zpow_genC _).symm
        have h2 : (⟨0, 0, (n : ℤ)⟩ : HeisenbergGroup ℤ) =
            (⟨0, 0, 1⟩ : HeisenbergGroup ℤ) ^ (n : ℤ) := (zpow_genC _).symm
        rw [h1, h2, ← zpow_mul, ← zpow_mul, ← zpow_add, ← hbez, zpow_genC]
      rw [← hmul]
      exact (heisenbergRelatorSubgroup α n).mul_mem
        ((heisenbergRelatorSubgroup α n).zpow_mem hcα _)
        ((heisenbergRelatorSubgroup α n).zpow_mem hcn _)
    have hprod : (⟨(α : ℤ), 0, 0⟩ : HeisenbergGroup ℤ) ^ qx *
        (⟨0, 0, (Nat.gcd α n : ℤ)⟩ : HeisenbergGroup ℤ) ^ qz = h := by
      have h1 : (⟨(α : ℤ), 0, 0⟩ : HeisenbergGroup ℤ) =
          (⟨1, 0, 0⟩ : HeisenbergGroup ℤ) ^ (α : ℤ) := (zpow_genA _).symm
      have h2 : (⟨0, 0, (Nat.gcd α n : ℤ)⟩ : HeisenbergGroup ℤ) =
          (⟨0, 0, 1⟩ : HeisenbergGroup ℤ) ^ (Nat.gcd α n : ℤ) := (zpow_genC _).symm
      rw [h1, h2, ← zpow_mul, ← zpow_mul, zpow_genA, zpow_genC]
      ext <;> simp [hqx, hy, hqz]
    rw [← hprod]
    exact (heisenbergRelatorSubgroup α n).mul_mem
      ((heisenbergRelatorSubgroup α n).zpow_mem haα qx)
      ((heisenbergRelatorSubgroup α n).zpow_mem hcd qz)

end RelatorSubgroup

/-! ### 2. Prime-Power CRT Helpers for Verbal Commutator Closure in `H / N` -/

section QuotientVerbalClosure

private lemma choose_t_prime (x₀ y₀ a₀ : ℤ) (p : ℕ) (hp : p.Prime) :
    ∃ t : ℤ,
      (p = 2 → ¬ (2 : ℤ) ∣ a₀ * y₀ → (2 : ℤ) ∣ t) ∧
      ∀ e : ℕ, ((p ^ e : ℕ) : ℤ) ∣ (x₀ + t * a₀) →
        ((p ^ e : ℕ) : ℤ) ∣ y₀ → ((p ^ e : ℕ) : ℤ) ∣ a₀ := by
  by_cases ha0 : a₀ = 0
  · refine ⟨0, fun _ _ ↦ dvd_zero _, fun _ _ _ ↦ ?_⟩
    subst ha0
    exact dvd_zero _
  · let k : ℕ := a₀.natAbs.factorization p
    have hpk_dvd : ((p ^ k : ℕ) : ℤ) ∣ a₀ :=
      Int.natCast_dvd.mpr (Nat.ordProj_dvd a₀.natAbs p)
    have hpk1_ndvd : ¬ ((p ^ (k + 1) : ℕ) : ℤ) ∣ a₀ := by
      intro hd
      have hnat : p ^ (k + 1) ∣ a₀.natAbs := Int.natCast_dvd.mp hd
      have hle := (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr ha0)).mp hnat
      omega
    have hgood : ∀ t : ℤ, ¬ ((p ^ (k + 1) : ℕ) : ℤ) ∣ (x₀ + t * a₀) →
        ∀ e : ℕ, ((p ^ e : ℕ) : ℤ) ∣ (x₀ + t * a₀) →
          ((p ^ e : ℕ) : ℤ) ∣ y₀ → ((p ^ e : ℕ) : ℤ) ∣ a₀ := by
      intro t hnd e he _
      have hek : e ≤ k := by
        by_contra hlt
        push Not at hlt
        exact hnd (dvd_trans (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hlt)) he)
      exact dvd_trans (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hek)) hpk_dvd
    by_cases hp2 : p = 2
    · subst hp2
      by_cases h2ay : ¬ (2 : ℤ) ∣ a₀ * y₀
      · refine ⟨0, fun _ _ ↦ dvd_zero _, fun e _ hy ↦ ?_⟩
        have h2y : ¬ (2 : ℤ) ∣ y₀ := fun h ↦ h2ay (dvd_mul_of_dvd_right h a₀)
        cases e with
        | zero => simp
        | succ e' =>
          have h2div : (2 : ℤ) ∣ y₀ :=
            dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_pow_self 2 (Nat.succ_ne_zero e'))) hy
          exact absurd h2div h2y
      · push Not at h2ay
        by_cases hx : ((2 ^ (k + 1) : ℕ) : ℤ) ∣ x₀
        · refine ⟨1, fun _ hne ↦ absurd h2ay hne, hgood 1 fun h1 ↦ ?_⟩
          have ha_dvd : ((2 ^ (k + 1) : ℕ) : ℤ) ∣ a₀ := by
            have hsub := dvd_sub h1 hx
            simpa using hsub
          exact hpk1_ndvd ha_dvd
        · exact ⟨0, fun _ _ ↦ dvd_zero _, hgood 0 (by simpa using hx)⟩
    · by_cases hx : ((p ^ (k + 1) : ℕ) : ℤ) ∣ x₀
      · refine ⟨1, fun h2 _ ↦ absurd h2 hp2, hgood 1 fun h1 ↦ ?_⟩
        have ha_dvd : ((p ^ (k + 1) : ℕ) : ℤ) ∣ a₀ := by
          have hsub := dvd_sub h1 hx
          simpa using hsub
        exact hpk1_ndvd ha_dvd
      · exact ⟨0, fun h2 _ ↦ absurd h2 hp2, hgood 0 (by simpa using hx)⟩

private lemma choose_t_nat (x₀ y₀ a₀ : ℤ) :
    ∀ m : ℕ, 0 < m →
      ∃ t : ℤ,
        (Even m → (2 : ℤ) ∣ t * a₀ * y₀) ∧
        ∀ p : ℕ, p.Prime → p ∣ m →
          ∀ e : ℕ, ((p ^ e : ℕ) : ℤ) ∣ (x₀ + t * a₀) →
            ((p ^ e : ℕ) : ℤ) ∣ y₀ → ((p ^ e : ℕ) : ℤ) ∣ a₀ := by
  intro m hm
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      exact ⟨0, fun _ ↦ by simp,
        fun p hp hpm ↦ absurd (Nat.le_of_dvd Nat.one_pos hpm) hp.one_lt.not_ge⟩
    · let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      let d := m.factorization p
      have hd : 0 < d := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        ((Nat.mem_primeFactors_of_ne_zero hm.ne').mpr ⟨hp, Nat.minFac_dvd m⟩))
      let a := p ^ d
      let b := m / a
      have hab : a * b = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
      have hcop : a.Coprime b := (Nat.coprime_ordCompl hp hm.ne').pow_left d
      have hb_pos : 0 < b := Nat.pos_of_ne_zero fun hb0 ↦ hm.ne' (by rw [← hab, hb0, mul_zero])
      obtain ⟨t₁, ht₁_even, ht₁_val⟩ := choose_t_prime x₀ y₀ a₀ p hp
      have hval_transfer : ∀ (q : ℕ), q.Prime → ∀ (t t' : ℤ),
          ((q ^ (a₀.natAbs.factorization q + 1) : ℕ) : ℤ) ∣ t - t' →
          (∀ e : ℕ, ((q ^ e : ℕ) : ℤ) ∣ (x₀ + t' * a₀) → ((q ^ e : ℕ) : ℤ) ∣ y₀ →
            ((q ^ e : ℕ) : ℤ) ∣ a₀) →
          (∀ e : ℕ, ((q ^ e : ℕ) : ℤ) ∣ (x₀ + t * a₀) → ((q ^ e : ℕ) : ℤ) ∣ y₀ →
            ((q ^ e : ℕ) : ℤ) ∣ a₀) := by
        intro q hq t t' hmod hcond e he hy
        by_cases ha0 : a₀ = 0
        · rw [ha0]; exact dvd_zero _
        · let k := a₀.natAbs.factorization q
          by_cases hek : e ≤ k
          · exact dvd_trans (Int.natCast_dvd_natCast.mpr (pow_dvd_pow q hek))
              (Int.natCast_dvd.mpr (Nat.ordProj_dvd a₀.natAbs q))
          · have hlt : k + 1 ≤ e := by omega
            have h1 : ((q ^ (k + 1) : ℕ) : ℤ) ∣ (x₀ + t * a₀) :=
              dvd_trans (Int.natCast_dvd_natCast.mpr (pow_dvd_pow q hlt)) he
            have h2 : ((q ^ (k + 1) : ℕ) : ℤ) ∣ (x₀ + t' * a₀) := by
              have hd' : ((q ^ (k + 1) : ℕ) : ℤ) ∣ (t - t') * a₀ := dvd_mul_of_dvd_left hmod a₀
              have hsub := dvd_sub h1 hd'
              rw [show (x₀ + t * a₀) - (t - t') * a₀ = x₀ + t' * a₀ by ring] at hsub
              exact hsub
            have hy' : ((q ^ (k + 1) : ℕ) : ℤ) ∣ y₀ :=
              dvd_trans (Int.natCast_dvd_natCast.mpr (pow_dvd_pow q hlt)) hy
            exact absurd (hcond (k + 1) h2 hy') (by
              intro hdiv
              have hnat := Int.natCast_dvd.mp hdiv
              have hle := (hq.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr ha0)).mp hnat
              omega)
      by_cases hb1 : b = 1
      · have hmp : m = p ^ d := by rw [← hab, hb1, mul_one]
        refine ⟨t₁, fun hev ↦ ?_, fun q hq hqm ↦ ?_⟩
        · have hp2 : p = 2 := by
            have h2m : 2 ∣ p ^ d := by rw [← hmp]; exact even_iff_two_dvd.mp hev
            exact (hp.dvd_iff_eq (by decide)).mp (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2m)
          by_cases h2ay : (2 : ℤ) ∣ a₀ * y₀
          · rw [mul_assoc]; exact dvd_mul_of_dvd_right h2ay t₁
          · rw [mul_assoc]; exact dvd_mul_of_dvd_left (ht₁_even hp2 h2ay) (a₀ * y₀)
        · have hqp : q = p :=
            ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow (hmp ▸ hqm))).symm
          subst hqp
          exact ht₁_val
      · have hblt : b < m := by
          have := lt_mul_of_one_lt_left hb_pos (one_lt_pow₀ hp.one_lt hd.ne')
          rwa [hab] at this
        obtain ⟨t₂, ht₂_even, ht₂_val⟩ := ih b hblt hb_pos
        let K : ℕ := a₀.natAbs.factorization p + 1
        let A : ℕ := p ^ K
        let B : ℕ := ∏ q ∈ b.primeFactors, q ^ (a₀.natAbs.factorization q + 1)
        have hcopAB : A.Coprime B := by
          refine Nat.Coprime.prod_right fun q hq ↦ ?_
          have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
          have hqb : q ∣ b := Nat.dvd_of_mem_primeFactors hq
          have hqp : p ≠ q := by
            intro heq
            subst heq
            have hpdvd : p ∣ Nat.gcd a b :=
              Nat.dvd_gcd (dvd_pow_self p hd.ne') hqb
            rw [hcop.gcd_eq_one] at hpdvd
            exact hp.ne_one (Nat.dvd_one.mp hpdvd)
          exact ((hp.coprime_iff_not_dvd.mpr fun h ↦
            hqp ((hqprime.dvd_iff_eq hp.ne_one).mp h).symm).pow_left K).pow_right _
        obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcopAB
        let t : ℤ := t₁ * (v * (B : ℤ)) + t₂ * (u * (A : ℤ))
        have ht_modA : (A : ℤ) ∣ t - t₁ := ⟨u * (t₂ - t₁), by
          have h1 : v * (B : ℤ) - 1 = -(u * (A : ℤ)) := by linarith
          calc t - t₁ = t₁ * (v * (B : ℤ) - 1) + t₂ * (u * (A : ℤ)) := by simp only [t]; ring
            _ = (A : ℤ) * (u * (t₂ - t₁)) := by rw [h1]; ring⟩
        have ht_modB : (B : ℤ) ∣ t - t₂ := ⟨v * (t₁ - t₂), by
          have h1 : u * (A : ℤ) - 1 = -(v * (B : ℤ)) := by linarith
          calc t - t₂ = t₁ * (v * (B : ℤ)) + t₂ * (u * (A : ℤ) - 1) := by simp only [t]; ring
            _ = (B : ℤ) * (v * (t₁ - t₂)) := by rw [h1]; ring⟩
        refine ⟨t, fun hev ↦ ?_, fun q hq hqm ↦ ?_⟩
        · have h2m : 2 ∣ a * b := by rw [hab]; exact even_iff_two_dvd.mp hev
          rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2m with h2a | h2b
          · have hp2 : p = 2 :=
              (hp.dvd_iff_eq (by decide)).mp (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2a)
            by_cases h2ay : (2 : ℤ) ∣ a₀ * y₀
            · rw [mul_assoc]; exact dvd_mul_of_dvd_right h2ay t
            · have h2t₁ : (2 : ℤ) ∣ t₁ := ht₁_even hp2 h2ay
              have h2A : (2 : ℤ) ∣ (A : ℤ) := by
                rw [show A = 2 ^ K by rw [← hp2]]
                exact Int.natCast_dvd_natCast.mpr (dvd_pow_self 2 (Nat.succ_ne_zero _))
              have h2t : (2 : ℤ) ∣ t := by
                have hsum := dvd_add (dvd_trans h2A ht_modA) h2t₁
                simpa using hsum
              rw [mul_assoc]; exact dvd_mul_of_dvd_left h2t (a₀ * y₀)
          · have hb_even : Even b := even_iff_two_dvd.mpr h2b
            have h2t₂ : (2 : ℤ) ∣ t₂ * a₀ * y₀ := ht₂_even hb_even
            have h2mem : 2 ∈ b.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2b, hb_pos.ne'⟩
            have h2B : (2 : ℤ) ∣ (B : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_trans
              (dvd_pow_self 2 (Nat.succ_ne_zero _))
              (Finset.dvd_prod_of_mem (fun q ↦ q ^ (a₀.natAbs.factorization q + 1)) h2mem))
            have h2sub : (2 : ℤ) ∣ (t - t₂) * a₀ * y₀ :=
              dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans h2B ht_modB) a₀) y₀
            have hsum := dvd_add h2sub h2t₂
            simpa [sub_mul] using hsum
        · rcases hq.dvd_mul.mp (hab.symm ▸ hqm) with hqa | hqb
          · have hqp : q = p := ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hqa)).symm
            subst hqp
            exact hval_transfer p hp t t₁ ht_modA ht₁_val
          · have hqmem : q ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqb, hb_pos.ne'⟩
            have hqB : ((q ^ (a₀.natAbs.factorization q + 1) : ℕ) : ℤ) ∣ (B : ℤ) :=
              Int.natCast_dvd_natCast.mpr
                (Finset.dvd_prod_of_mem (fun r ↦ r ^ (a₀.natAbs.factorization r + 1)) hqmem)
            exact hval_transfer q hq t t₂ (dvd_trans hqB ht_modB) (ht₂_val q hq hqb)

private lemma solve_congr_target_prime_pow {t : ℕ} (α β : Fin t → ℤ) (γ : Fin t → Fin t → ℤ)
    (T : ℤ) (p k : ℕ) (hp : p.Prime)
    (hT : ∀ e : ℕ, e ≤ k →
      (∀ j, ((p ^ e : ℕ) : ℤ) ∣ α j) → (∀ j, ((p ^ e : ℕ) : ℤ) ∣ β j) →
      (∀ i j, i < j → ((p ^ e : ℕ) : ℤ) ∣ γ i j) → ((p ^ e : ℕ) : ℤ) ∣ T) :
    let L (u v : Fin t → ℤ) : ℤ := ∑ j, (α j * v j - β j * u j)
    let Q (u v : Fin t → ℤ) : ℤ :=
      ∑ i, ∑ j, if i < j then γ i j * (u i * v j - u j * v i) else 0
    ∃ u v : Fin t → ℤ, ((p ^ k : ℕ) : ℤ) ∣ L u v + Q u v - T := by
  intro L Q
  classical
  let ok (e : ℕ) : Prop :=
    (∀ j, ((p ^ e : ℕ) : ℤ) ∣ α j) ∧ (∀ j, ((p ^ e : ℕ) : ℤ) ∣ β j) ∧
    (∀ i j, i < j → ((p ^ e : ℕ) : ℤ) ∣ γ i j)
  let S : Finset ℕ := (Finset.range (k + 1)).filter ok
  let e : ℕ := S.max' ⟨0, by simp [S, ok]⟩
  have he_mem : e ∈ S := Finset.max'_mem S ⟨0, by simp [S, ok]⟩
  have he_le : e ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp he_mem).1)
  have he_ok : ok e := (Finset.mem_filter.mp he_mem).2
  obtain ⟨T', hT'⟩ := hT e he_le he_ok.1 he_ok.2.1 he_ok.2.2
  by_cases hek : e = k
  · refine ⟨0, 0, ?_⟩
    have hL0 : L 0 0 = 0 := by simp [L]
    have hQ0 : Q 0 0 = 0 := by simp [Q]
    rw [hL0, hQ0, zero_add, zero_sub, ← hek]
    exact dvd_neg.mpr ⟨T', hT'⟩
  · have hnot : ¬ ok (e + 1) := fun hok ↦ by
      have hle' := Finset.le_max' S (e + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hok⟩)
      omega
    have cop_of_not_dvd : ∀ z : ℤ, ¬ (p : ℤ) ∣ z → IsCoprime z ((p ^ k : ℕ) : ℤ) := fun z hz ↦ by
      have hcop : z.natAbs.Coprime (p ^ k) :=
        (hp.coprime_iff_not_dvd.mpr fun h ↦ hz (Int.natCast_dvd.mpr h)).symm.pow_right k
      exact Int.isCoprime_iff_gcd_eq_one.mpr hcop.gcd_eq_one
    have ndvd_quot : ∀ {z a₀ : ℤ}, z = ((p ^ e : ℕ) : ℤ) * a₀ →
        ¬ ((p ^ (e + 1) : ℕ) : ℤ) ∣ z → ¬ (p : ℤ) ∣ a₀ := by
      rintro z a₀ hz hndvd ⟨q, hq⟩
      exact hndvd ⟨q, by rw [hz, hq, pow_succ]; push_cast; ring⟩
    by_cases hα : ∃ j₀, ¬ ((p ^ (e + 1) : ℕ) : ℤ) ∣ α j₀
    · obtain ⟨j₀, hj₀⟩ := hα
      obtain ⟨a₀, ha₀⟩ := he_ok.1 j₀
      obtain ⟨s, r, hsr⟩ := cop_of_not_dvd a₀ (ndvd_quot ha₀ hj₀)
      refine ⟨0, Pi.single j₀ (s * T'), -((p ^ e : ℕ) : ℤ) * r * T', ?_⟩
      have hQ0 : Q 0 (Pi.single j₀ (s * T')) = 0 := by simp [Q]
      have hL0 : L 0 (Pi.single j₀ (s * T')) = α j₀ * (s * T') := by simp [L, Pi.single_apply]
      rw [hL0, hQ0, add_zero, ha₀, hT']
      have h1 : s * a₀ = 1 - r * ((p ^ k : ℕ) : ℤ) := by linarith
      calc ((p ^ e : ℕ) : ℤ) * a₀ * (s * T') - ((p ^ e : ℕ) : ℤ) * T'
          = ((p ^ e : ℕ) : ℤ) * ((1 - r * ((p ^ k : ℕ) : ℤ)) * T' - T') := by
              rw [← h1]; ring
        _ = ((p ^ k : ℕ) : ℤ) * (-((p ^ e : ℕ) : ℤ) * r * T') := by ring
    · push Not at hα
      by_cases hβ : ∃ j₀, ¬ ((p ^ (e + 1) : ℕ) : ℤ) ∣ β j₀
      · obtain ⟨j₀, hj₀⟩ := hβ
        obtain ⟨b₀, hb₀⟩ := he_ok.2.1 j₀
        obtain ⟨s, r, hsr⟩ := cop_of_not_dvd b₀ (ndvd_quot hb₀ hj₀)
        refine ⟨Pi.single j₀ (-(s * T')), 0, -((p ^ e : ℕ) : ℤ) * r * T', ?_⟩
        have hQ0 : Q (Pi.single j₀ (-(s * T'))) 0 = 0 := by simp [Q]
        have hL0 : L (Pi.single j₀ (-(s * T'))) 0 = β j₀ * (s * T') := by simp [L, Pi.single_apply]
        rw [hL0, hQ0, add_zero, hb₀, hT']
        have h1 : s * b₀ = 1 - r * ((p ^ k : ℕ) : ℤ) := by linarith
        calc ((p ^ e : ℕ) : ℤ) * b₀ * (s * T') - ((p ^ e : ℕ) : ℤ) * T'
            = ((p ^ e : ℕ) : ℤ) * ((1 - r * ((p ^ k : ℕ) : ℤ)) * T' - T') := by
                rw [← h1]; ring
          _ = ((p ^ k : ℕ) : ℤ) * (-((p ^ e : ℕ) : ℤ) * r * T') := by ring
      · push Not at hβ
        have hγ : ∃ i₀ j₀, i₀ < j₀ ∧ ¬ ((p ^ (e + 1) : ℕ) : ℤ) ∣ γ i₀ j₀ := by
          by_contra hno; push Not at hno; exact hnot ⟨hα, hβ, hno⟩
        obtain ⟨i₀, j₀, hij, hγij⟩ := hγ
        obtain ⟨a₀, ha₀⟩ := he_ok.1 j₀
        obtain ⟨b₀, hb₀⟩ := he_ok.2.1 i₀
        obtain ⟨c₀, hc₀⟩ := he_ok.2.2 i₀ j₀ hij
        have hpe_pos : (0 : ℤ) < ((p ^ e : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos e
        have ha₀_dvd : (p : ℤ) ∣ a₀ := by
          obtain ⟨q, hq⟩ := hα j₀
          exact ⟨q, mul_left_cancel₀ hpe_pos.ne' (by rw [← ha₀, hq, pow_succ]; push_cast; ring)⟩
        have hac_ndvd : ¬ (p : ℤ) ∣ a₀ + c₀ := fun h ↦
          ndvd_quot hc₀ hγij ((Int.dvd_add_right ha₀_dvd).mp h)
        obtain ⟨s, r, hsr⟩ := cop_of_not_dvd (a₀ + c₀) hac_ndvd
        let w : ℤ := s * (T' + b₀)
        refine ⟨Pi.single i₀ 1, Pi.single j₀ w, -((p ^ e : ℕ) : ℤ) * r * (T' + b₀), ?_⟩
        have hL_val : L (Pi.single i₀ 1) (Pi.single j₀ w) = α j₀ * w - β i₀ := by
          simp [L, Pi.single_apply]
        have hQ_val : Q (Pi.single i₀ 1) (Pi.single j₀ w) = γ i₀ j₀ * w := by
          dsimp [Q]
          rw [Finset.sum_eq_single i₀]
          · rw [Finset.sum_eq_single j₀]
            · simp [hij, hij.ne]
            · intro j _ hjj₀; simp [Pi.single_apply, hjj₀, hij.ne]
            · intro h; exact absurd (Finset.mem_univ j₀) h
          · intro i _ hii₀
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            by_cases hij₀ : i = j₀
            · subst hij₀; by_cases hji₀ : j = i₀ <;>
                [subst hji₀; skip] <;> simp [hij.asymm, Pi.single_eq_of_ne, *]
            · simp [Pi.single_eq_of_ne hii₀, Pi.single_eq_of_ne hij₀]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        rw [hL_val, hQ_val, ha₀, hb₀, hc₀, hT']
        have h1 : s * (a₀ + c₀) = 1 - r * ((p ^ k : ℕ) : ℤ) := by linarith
        calc ((p ^ e : ℕ) : ℤ) * a₀ * w - ((p ^ e : ℕ) : ℤ) * b₀ +
              ((p ^ e : ℕ) : ℤ) * c₀ * w - ((p ^ e : ℕ) : ℤ) * T'
            = ((p ^ e : ℕ) : ℤ) * ((1 - r * ((p ^ k : ℕ) : ℤ)) * (T' + b₀) - (T' + b₀)) := by
                simp only [w, ← h1]; ring
          _ = ((p ^ k : ℕ) : ℤ) * (-((p ^ e : ℕ) : ℤ) * r * (T' + b₀)) := by ring

private lemma solve_congr_target_nat {t : ℕ} (α β : Fin t → ℤ) (γ : Fin t → Fin t → ℤ) (T : ℤ) :
    ∀ m : ℕ, 0 < m →
      (∀ (p e : ℕ), p.Prime → p ^ e ∣ m →
        (∀ j, ((p ^ e : ℕ) : ℤ) ∣ α j) → (∀ j, ((p ^ e : ℕ) : ℤ) ∣ β j) →
        (∀ i j, i < j → ((p ^ e : ℕ) : ℤ) ∣ γ i j) → ((p ^ e : ℕ) : ℤ) ∣ T) →
      let L (u v : Fin t → ℤ) : ℤ := ∑ j, (α j * v j - β j * u j)
      let Q (u v : Fin t → ℤ) : ℤ :=
        ∑ i, ∑ j, if i < j then γ i j * (u i * v j - u j * v i) else 0
      ∃ u v : Fin t → ℤ, (m : ℤ) ∣ L u v + Q u v - T := by
  intro m hm hT
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro L Q
    by_cases hm1 : m = 1
    · subst hm1; exact ⟨0, 0, one_dvd _⟩
    · let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      let d := m.factorization p
      have hd : 0 < d := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        ((Nat.mem_primeFactors_of_ne_zero hm.ne').mpr ⟨hp, Nat.minFac_dvd m⟩))
      let a := p ^ d
      let b := m / a
      have hab : a * b = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
      have hcop : a.Coprime b := (Nat.coprime_ordCompl hp hm.ne').pow_left d
      have hb_pos : 0 < b := Nat.pos_of_ne_zero fun hb0 ↦ hm.ne' (by rw [← hab, hb0, mul_zero])
      have hTa : ∀ e ≤ d,
          (∀ j, ((p ^ e : ℕ) : ℤ) ∣ α j) → (∀ j, ((p ^ e : ℕ) : ℤ) ∣ β j) →
          (∀ i j, i < j → ((p ^ e : ℕ) : ℤ) ∣ γ i j) → ((p ^ e : ℕ) : ℤ) ∣ T :=
        fun e he ↦ hT p e hp (dvd_trans (pow_dvd_pow p he) (Nat.ordProj_dvd m p))
      by_cases hb1 : b = 1
      · rw [show m = p ^ d by rw [← hab, hb1, mul_one]]
        exact solve_congr_target_prime_pow α β γ T p d hp hTa
      · have hblt : b < m := by
          have := lt_mul_of_one_lt_left hb_pos (one_lt_pow₀ hp.one_lt hd.ne')
          rwa [hab] at this
        have hTb : ∀ (q e : ℕ), q.Prime → q ^ e ∣ b →
            (∀ j, ((q ^ e : ℕ) : ℤ) ∣ α j) → (∀ j, ((q ^ e : ℕ) : ℤ) ∣ β j) →
            (∀ i j, i < j → ((q ^ e : ℕ) : ℤ) ∣ γ i j) → ((q ^ e : ℕ) : ℤ) ∣ T :=
          fun q e hq hqe ↦ hT q e hq (hab ▸ dvd_mul_of_dvd_right hqe a)
        obtain ⟨ua, va, hua⟩ := solve_congr_target_prime_pow α β γ T p d hp hTa
        obtain ⟨ub, vb, hub⟩ := ih b hblt hb_pos hTb
        obtain ⟨x, y, hxy⟩ := Nat.isCoprime_iff_coprime.mpr hcop
        let u : Fin t → ℤ := fun i ↦ ua i * (y * (b : ℤ)) + ub i * (x * (a : ℤ))
        let v : Fin t → ℤ := fun i ↦ va i * (y * (b : ℤ)) + vb i * (x * (a : ℤ))
        have hcrt_left : ∀ r₁ r₂ : ℤ, (a : ℤ) ∣ r₁ * (y * (b : ℤ)) + r₂ * (x * (a : ℤ)) - r₁ :=
          fun r₁ r₂ ↦ ⟨x * (r₂ - r₁), by
            have h1 : y * (b : ℤ) - 1 = -(x * (a : ℤ)) := by linarith
            calc r₁ * (y * (b : ℤ)) + r₂ * (x * (a : ℤ)) - r₁
                = r₁ * (y * (b : ℤ) - 1) + r₂ * (x * (a : ℤ)) := by ring
              _ = (a : ℤ) * (x * (r₂ - r₁)) := by rw [h1]; ring⟩
        have hcrt_right : ∀ r₁ r₂ : ℤ, (b : ℤ) ∣ r₁ * (y * (b : ℤ)) + r₂ * (x * (a : ℤ)) - r₂ :=
          fun r₁ r₂ ↦ ⟨y * (r₁ - r₂), by
            have h1 : x * (a : ℤ) - 1 = -(y * (b : ℤ)) := by linarith
            calc r₁ * (y * (b : ℤ)) + r₂ * (x * (a : ℤ)) - r₂
                = r₁ * (y * (b : ℤ)) + r₂ * (x * (a : ℤ) - 1) := by ring
              _ = (b : ℤ) * (y * (r₁ - r₂)) := by rw [h1]; ring⟩
        have hF_mod : ∀ (M : ℤ) (u' v' : Fin t → ℤ),
            (∀ i, M ∣ u i - u' i) → (∀ i, M ∣ v i - v' i) →
            M ∣ (L u v + Q u v) - (L u' v' + Q u' v') := by
          intro M u' v' hu' hv'
          have hL : M ∣ L u v - L u' v' := by
            rw [show L u v - L u' v' = ∑ j, (α j * (v j - v' j) - β j * (u j - u' j)) by
              simp only [L, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring]
            exact Finset.dvd_sum fun j _ ↦
              dvd_sub (dvd_mul_of_dvd_right (hv' j) _) (dvd_mul_of_dvd_right (hu' j) _)
          have hQ : M ∣ Q u v - Q u' v' := by
            rw [show Q u v - Q u' v' = ∑ i, ∑ j, if i < j then γ i j *
                ((u i - u' i) * v j + u' i * (v j - v' j) -
                  ((u j - u' j) * v i + u' j * (v i - v' i))) else 0 by
              simp only [Q, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦
                Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring]
            refine Finset.dvd_sum fun i _ ↦ Finset.dvd_sum fun j _ ↦ ?_
            split_ifs
            · exact dvd_mul_of_dvd_right (dvd_sub
                (dvd_add (dvd_mul_of_dvd_left (hu' i) _) (dvd_mul_of_dvd_right (hv' j) _))
                (dvd_add (dvd_mul_of_dvd_left (hu' j) _) (dvd_mul_of_dvd_right (hv' i) _))) _
            · exact dvd_zero _
          rw [show (L u v + Q u v) - (L u' v' + Q u' v') =
              (L u v - L u' v') + (Q u v - Q u' v') by ring]
          exact dvd_add hL hQ
        obtain ⟨ka, hka⟩ : (a : ℤ) ∣ L u v + Q u v - T := by
          have h1 := hF_mod a ua va
            (fun i ↦ hcrt_left (ua i) (ub i)) (fun i ↦ hcrt_left (va i) (vb i))
          rw [show L u v + Q u v - T =
              ((L u v + Q u v) - (L ua va + Q ua va)) + (L ua va + Q ua va - T) by ring]
          exact dvd_add h1 hua
        obtain ⟨kb, hkb⟩ : (b : ℤ) ∣ L u v + Q u v - T := by
          have h1 := hF_mod b ub vb
            (fun i ↦ hcrt_right (ua i) (ub i)) (fun i ↦ hcrt_right (va i) (vb i))
          rw [show L u v + Q u v - T =
              ((L u v + Q u v) - (L ub vb + Q ub vb)) + (L ub vb + Q ub vb - T) by ring]
          exact dvd_add h1 hub
        refine ⟨u, v, x * kb + y * ka, ?_⟩
        rw [← hab]; push_cast
        have hz : L u v + Q u v - T = (L u v + Q u v - T) * (x * (a : ℤ) + y * (b : ℤ)) := by
          rw [hxy, mul_one]
        conv_lhs => rw [hz]
        calc (L u v + Q u v - T) * (x * (a : ℤ) + y * (b : ℤ))
            = (L u v + Q u v - T) * (x * (a : ℤ)) + (L u v + Q u v - T) * (y * (b : ℤ)) := by ring
          _ = ((b : ℤ) * kb) * (x * (a : ℤ)) + ((a : ℤ) * ka) * (y * (b : ℤ)) :=
                congr_arg₂ (· + ·) (congr_arg (· * (x * (a : ℤ))) hkb)
                  (congr_arg (· * (y * (b : ℤ))) hka)
          _ = (a : ℤ) * (b : ℤ) * (x * kb + y * ka) := by ring

private lemma prime_pow_dvd_right_of_mul_dvd {p r e' : ℕ} {c x : ℤ} (hp : p.Prime)
    (hc0 : c ≠ 0) (hr : r = c.natAbs.factorization p)
    (hdiv : ((p ^ (r + e') : ℕ) : ℤ) ∣ c * x) :
    ((p ^ e' : ℕ) : ℤ) ∣ x := by
  have hnat : p ^ (r + e') ∣ c.natAbs * x.natAbs := by
    simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hdiv
  have hcop : (p ^ e').Coprime (c.natAbs / p ^ r) :=
    hr ▸ (Nat.coprime_ordCompl hp (Int.natAbs_ne_zero.mpr hc0)).pow_left e'
  have hord : p ^ r ∣ c.natAbs := hr ▸ Nat.ordProj_dvd _ p
  have hmul : p ^ r * p ^ e' ∣ p ^ r * (c.natAbs / p ^ r * x.natAbs) := by
    rw [← pow_add, ← mul_assoc, Nat.mul_div_cancel' hord]
    exact hnat
  have hdiv' : p ^ e' ∣ c.natAbs / p ^ r * x.natAbs :=
    (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos r)).mp hmul
  exact Int.natCast_dvd.mpr (hcop.dvd_of_dvd_mul_left hdiv')

private lemma choose_two_shift_dvd {m : ℕ} {x y d : ℤ}
    (hev : Even m → (2 : ℤ) ∣ d * y) :
    (m : ℤ) ∣ (m.choose 2 : ℤ) * (x * y) - (m.choose 2 : ℤ) * ((x + d) * y) := by
  have hdiff : (m.choose 2 : ℤ) * (x * y) - (m.choose 2 : ℤ) * ((x + d) * y) =
      -(m.choose 2 : ℤ) * (d * y) := by ring
  rw [hdiff, neg_mul, dvd_neg]
  rcases Nat.even_or_odd m with hm_ev | hm_odd
  · obtain ⟨q, hq⟩ := hev hm_ev
    rw [hq]
    have h2ch : 2 * m.choose 2 = m * (m - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    have h2chZ : (2 : ℤ) * (m.choose 2 : ℤ) = (m : ℤ) * ((m - 1 : ℕ) : ℤ) := by
      exact_mod_cast h2ch
    refine ⟨((m - 1 : ℕ) : ℤ) * q, ?_⟩
    calc (m.choose 2 : ℤ) * (2 * q) = (2 * (m.choose 2 : ℤ)) * q := by ring
      _ = ((m : ℤ) * ((m - 1 : ℕ) : ℤ)) * q := by rw [h2chZ]
      _ = (m : ℤ) * (((m - 1 : ℕ) : ℤ) * q) := by ring
  · have h2m1 : 2 ∣ m - 1 := by
      obtain ⟨k, rfl⟩ := hm_odd
      exact ⟨k, by omega⟩
    have hch_eq : (m.choose 2 : ℤ) = (m : ℤ) * (((m - 1) / 2 : ℕ) : ℤ) := by
      exact_mod_cast (by rw [Nat.choose_two_right, Nat.mul_div_assoc m h2m1] :
        m.choose 2 = m * ((m - 1) / 2))
    rw [hch_eq]
    exact ⟨(((m - 1) / 2 : ℕ) : ℤ) * (d * y), by ring⟩

private lemma div_gcd_dvd_of_mul_dvd {α m : ℕ} {x : ℤ} (hα0 : α ≠ 0)
    (hN : (α : ℤ) ∣ (m : ℤ) * x) :
    ((α / Nat.gcd α m : ℕ) : ℤ) ∣ x := by
  let a₀ : ℕ := α / Nat.gcd α m
  have hgcd_pos : 0 < Nat.gcd α m := Nat.gcd_pos_of_pos_left m (Nat.pos_of_ne_zero hα0)
  have hcop_int : IsCoprime (a₀ : ℤ) ((m / Nat.gcd α m : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (Nat.coprime_div_gcd_div_gcd hgcd_pos)
  have hdiv_prod : (a₀ : ℤ) ∣ ((m / Nat.gcd α m : ℕ) : ℤ) * x := by
    obtain ⟨k, hk⟩ := hN
    have h1 : (α : ℤ) = (Nat.gcd α m : ℤ) * (a₀ : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left α m)).symm
    have h2 : (m : ℤ) = (Nat.gcd α m : ℤ) * ((m / Nat.gcd α m : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right α m)).symm
    have hgcd_ne : (Nat.gcd α m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hgcd_pos.ne'
    refine ⟨k, mul_left_cancel₀ hgcd_ne ?_⟩
    calc (Nat.gcd α m : ℤ) * (((m / Nat.gcd α m : ℕ) : ℤ) * x)
        = (m : ℤ) * x := by rw [h2]; ring
      _ = (α : ℤ) * k := hk
      _ = (Nat.gcd α m : ℤ) * ((a₀ : ℤ) * k) := by rw [h1]; ring
  exact hcop_int.dvd_of_dvd_mul_left hdiv_prod

private lemma dvd_mul_div_gcd (α m : ℕ) : α ∣ m * (α / Nat.gcd α m) := by
  refine ⟨m / Nat.gcd α m, ?_⟩
  have h1 : Nat.gcd α m * (α / Nat.gcd α m) = α := Nat.mul_div_cancel' (Nat.gcd_dvd_left α m)
  have h2 : Nat.gcd α m * (m / Nat.gcd α m) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right α m)
  calc m * (α / Nat.gcd α m)
      = (Nat.gcd α m * (m / Nat.gcd α m)) * (α / Nat.gcd α m) := by rw [h2]
    _ = (Nat.gcd α m * (α / Nat.gcd α m)) * (m / Nat.gcd α m) := by ring
    _ = α * (m / Nat.gcd α m) := by rw [h1]

private lemma quotient_commutator_closed_pos {α n t m : ℕ} (hm0 : m ≠ 0) (hα0 : α ≠ 0)
    (coef : Fin (t + 1) → Fin (t + 1) → ℤ) (w₀ : FreeGroup (Fin (t + 1)))
    (heval : ∀ f : Fin (t + 1) → HeisenbergGroup ℤ,
      FreeGroup.evalWord w₀ f =
        ⟨(m : ℤ) * (f 0).x, (m : ℤ) * (f 0).y,
          (m : ℤ) * (f 0).z + (m.choose 2 : ℤ) * ((f 0).x * (f 0).y) +
            ∑ i, ∑ j, if i < j then coef i j * ((f i).x * (f j).y - (f j).x * (f i).y) else 0⟩)
    (f₁ f₂ : Fin (t + 1) → HeisenbergGroup ℤ) (c₀ : HeisenbergGroup ℤ)
    (hc₀x : c₀.x = 0) (hc₀y : c₀.y = 0)
    (hN_x : (α : ℤ) ∣ (m : ℤ) * (f₂ 0).x) (hN_y : (m : ℤ) * (f₂ 0).y = 0)
    (hN_z : (Nat.gcd α n : ℤ) ∣ (FreeGroup.evalWord w₀ f₂).z - c₀.z) :
    ∃ f : Fin (t + 1) → HeisenbergGroup ℤ,
      (FreeGroup.evalWord w₀ f₁ * c₀)⁻¹ * FreeGroup.evalWord w₀ f ∈
        heisenbergRelatorSubgroup α n := by
  let B (x y : Fin (t + 1) → ℤ) : ℤ :=
    ∑ i, ∑ j, if i < j then coef i j * (x i * y j - x j * y i) else 0
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hmZ : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm0
  have hy₂0 : (f₂ 0).y = 0 := (mul_eq_zero.mp hN_y).resolve_left hmZ
  let a₀ : ℕ := α / Nat.gcd α m
  have ha₀_dvd_x₂ : (a₀ : ℤ) ∣ (f₂ 0).x := div_gcd_dvd_of_mul_dvd hα0 hN_x
  obtain ⟨r₀, hr₀⟩ := hN_z
  obtain ⟨tShift, ht_even, ht_val⟩ := choose_t_nat (f₁ 0).x (f₁ 0).y (a₀ : ℤ) m hm_pos
  let x₀' : ℤ := (f₁ 0).x + tShift * (a₀ : ℤ)
  obtain ⟨qch, hqch⟩ := choose_two_shift_dvd (m := m) (x := (f₁ 0).x) (y := (f₁ 0).y)
    (d := tShift * (a₀ : ℤ)) ht_even
  let α' : Fin t → ℤ := fun j ↦ coef 0 j.succ * x₀'
  let β' : Fin t → ℤ := fun j ↦ coef 0 j.succ * (f₁ 0).y
  let γ' : Fin t → Fin t → ℤ := fun i j ↦ coef i.succ j.succ
  let L' (u v : Fin t → ℤ) : ℤ := ∑ j, (α' j * v j - β' j * u j)
  let Q' (u v : Fin t → ℤ) : ℤ :=
    ∑ i, ∑ j, if i < j then γ' i j * (u i * v j - u j * v i) else 0
  have hB_split : ∀ (x y : Fin (t + 1) → ℤ),
      B x y = ∑ j : Fin t, coef 0 j.succ * (x 0 * y j.succ - x j.succ * y 0) +
        Q' (fun i ↦ x i.succ) (fun i ↦ y i.succ) := fun x y ↦ by
    simp only [B, Fin.sum_univ_succ, lt_self_iff_false, ↓reduceIte, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.not_lt_zero, ↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [Fin.succ_lt_succ_iff, γ']
  let Target : ℤ := B (fun i ↦ (f₁ i).x) (fun i ↦ (f₁ i).y) +
    B (fun i ↦ (f₂ i).x) (fun i ↦ (f₂ i).y)
  have hTarget_dvd : ∀ (p e : ℕ), p.Prime → p ^ e ∣ m →
      (∀ j, ((p ^ e : ℕ) : ℤ) ∣ α' j) → (∀ j, ((p ^ e : ℕ) : ℤ) ∣ β' j) →
      (∀ i j, i < j → ((p ^ e : ℕ) : ℤ) ∣ γ' i j) → ((p ^ e : ℕ) : ℤ) ∣ Target := by
    intro p e hp hpe hα' hβ' hγ'
    have hpe_a₀ : ∀ j : Fin t, ((p ^ e : ℕ) : ℤ) ∣ coef 0 j.succ * (a₀ : ℤ) := by
      intro j
      by_cases he0 : e = 0
      · subst he0; simp
      · have hpm : p ∣ m := dvd_trans (dvd_pow_self p he0) hpe
        by_cases hcj0 : coef 0 j.succ = 0
        · rw [hcj0, zero_mul]; exact dvd_zero _
        · let r := (coef 0 j.succ).natAbs.factorization p
          have hpr_c : ((p ^ r : ℕ) : ℤ) ∣ coef 0 j.succ :=
            Int.natCast_dvd.mpr (Nat.ordProj_dvd _ p)
          by_cases her : e ≤ r
          · exact dvd_mul_of_dvd_left
              (dvd_trans (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p her)) hpr_c) _
          · let e' := e - r
            have hsplit : e = r + e' := by omega
            have hpe'_x : ((p ^ e' : ℕ) : ℤ) ∣ x₀' :=
              prime_pow_dvd_right_of_mul_dvd hp hcj0 rfl (hsplit ▸ hα' j)
            have hpe'_y : ((p ^ e' : ℕ) : ℤ) ∣ (f₁ 0).y :=
              prime_pow_dvd_right_of_mul_dvd hp hcj0 rfl (hsplit ▸ hβ' j)
            rw [hsplit, pow_add, Nat.cast_mul]
            exact mul_dvd_mul hpr_c (ht_val p hp hpm e' hpe'_x hpe'_y)
    have hB1 : ((p ^ e : ℕ) : ℤ) ∣ B (fun i ↦ (f₁ i).x) (fun i ↦ (f₁ i).y) := by
      rw [hB_split]
      refine dvd_add (Finset.dvd_sum fun j _ ↦ ?_) ?_
      · have hfx : ((p ^ e : ℕ) : ℤ) ∣ coef 0 j.succ * (f₁ 0).x := by
          have h1 : coef 0 j.succ * (f₁ 0).x =
              coef 0 j.succ * x₀' - tShift * (coef 0 j.succ * (a₀ : ℤ)) := by
            simp only [x₀']; ring
          rw [h1]
          exact dvd_sub (hα' j) (dvd_mul_of_dvd_right (hpe_a₀ j) tShift)
        rw [show coef 0 j.succ * ((f₁ 0).x * (f₁ j.succ).y - (f₁ j.succ).x * (f₁ 0).y) =
            (coef 0 j.succ * (f₁ 0).x) * (f₁ j.succ).y -
              (coef 0 j.succ * (f₁ 0).y) * (f₁ j.succ).x by ring]
        exact dvd_sub (dvd_mul_of_dvd_left hfx _) (dvd_mul_of_dvd_left (hβ' j) _)
      · refine Finset.dvd_sum fun i _ ↦ Finset.dvd_sum fun j _ ↦ ?_
        split_ifs with hij
        · exact dvd_mul_of_dvd_left (hγ' i j hij) _
        · exact dvd_zero _
    have hB2 : ((p ^ e : ℕ) : ℤ) ∣ B (fun i ↦ (f₂ i).x) (fun i ↦ (f₂ i).y) := by
      rw [hB_split]
      refine dvd_add (Finset.dvd_sum fun j _ ↦ ?_) ?_
      · rw [hy₂0, mul_zero, sub_zero]
        obtain ⟨kx, hkx⟩ := ha₀_dvd_x₂
        rw [hkx, show coef 0 j.succ * ((a₀ : ℤ) * kx * (f₂ j.succ).y) =
            (coef 0 j.succ * (a₀ : ℤ)) * (kx * (f₂ j.succ).y) by ring]
        exact dvd_mul_of_dvd_left (hpe_a₀ j) _
      · refine Finset.dvd_sum fun i _ ↦ Finset.dvd_sum fun j _ ↦ ?_
        split_ifs with hij
        · exact dvd_mul_of_dvd_left (hγ' i j hij) _
        · exact dvd_zero _
    exact dvd_add hB1 hB2
  obtain ⟨u, v, q, hq⟩ := solve_congr_target_nat α' β' γ' Target m hm_pos hTarget_dvd
  let f : Fin (t + 1) → HeisenbergGroup ℤ :=
    Fin.cons ⟨x₀', (f₁ 0).y, (f₁ 0).z + (f₂ 0).z + qch - q⟩ (fun i ↦ ⟨u i, v i, 0⟩)
  have hB_f : B (fun i ↦ (f i).x) (fun i ↦ (f i).y) = L' u v + Q' u v := by
    rw [hB_split]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [f, Fin.cons_zero, Fin.cons_succ, α', β']; ring
  refine ⟨f, ?_⟩
  rw [mem_heisenbergRelatorSubgroup_iff]
  have h1x : (FreeGroup.evalWord w₀ f₁ * c₀).x = (m : ℤ) * (f₁ 0).x := by
    rw [HeisenbergGroup.mul_x, heval, hc₀x, add_zero]
  have h1y : (FreeGroup.evalWord w₀ f₁ * c₀).y = (m : ℤ) * (f₁ 0).y := by
    rw [HeisenbergGroup.mul_y, heval, hc₀y, add_zero]
  have h1z : (FreeGroup.evalWord w₀ f₁ * c₀).z = (FreeGroup.evalWord w₀ f₁).z + c₀.z := by
    rw [HeisenbergGroup.mul_z, hc₀y, mul_zero, add_zero]
  have hfx : (FreeGroup.evalWord w₀ f).x = (m : ℤ) * x₀' := by rw [heval]; simp [f]
  have hfy : (FreeGroup.evalWord w₀ f).y = (m : ℤ) * (f₁ 0).y := by rw [heval]; simp [f]
  refine ⟨?_, ?_, ?_⟩
  · rw [HeisenbergGroup.mul_x, HeisenbergGroup.inv_x, h1x, hfx]
    have hsub : -((m : ℤ) * (f₁ 0).x) + (m : ℤ) * x₀' = ((m * a₀ : ℕ) : ℤ) * tShift := by
      simp only [x₀', Nat.cast_mul]; ring
    rw [hsub]
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (dvd_mul_div_gcd α m)) tShift
  · rw [HeisenbergGroup.mul_y, HeisenbergGroup.inv_y, h1y, hfy, neg_add_cancel]
  · rw [HeisenbergGroup.mul_z, HeisenbergGroup.inv_z, HeisenbergGroup.inv_x, h1x, h1y, h1z, hfy]
    have hstep : -((FreeGroup.evalWord w₀ f₁).z + c₀.z) +
        (m : ℤ) * (f₁ 0).x * ((m : ℤ) * (f₁ 0).y) + (FreeGroup.evalWord w₀ f).z +
        -((m : ℤ) * (f₁ 0).x) * ((m : ℤ) * (f₁ 0).y) =
        (FreeGroup.evalWord w₀ f).z - (FreeGroup.evalWord w₀ f₁).z - c₀.z := by ring
    rw [hstep]
    have hfz : (FreeGroup.evalWord w₀ f).z =
        (m : ℤ) * ((f₁ 0).z + (f₂ 0).z + qch - q) +
        (m.choose 2 : ℤ) * (x₀' * (f₁ 0).y) + (L' u v + Q' u v) := by
      rw [heval, ← hB_f]; simp [f, B]
    have hf1z : (FreeGroup.evalWord w₀ f₁).z =
        (m : ℤ) * (f₁ 0).z + (m.choose 2 : ℤ) * ((f₁ 0).x * (f₁ 0).y) +
        B (fun i ↦ (f₁ i).x) (fun i ↦ (f₁ i).y) := by rw [heval]
    have hf2z : (FreeGroup.evalWord w₀ f₂).z =
        (m : ℤ) * (f₂ 0).z + B (fun i ↦ (f₂ i).x) (fun i ↦ (f₂ i).y) := by
      rw [heval, hy₂0]; simp [B]
    have hz_eq : (FreeGroup.evalWord w₀ f).z - (FreeGroup.evalWord w₀ f₁).z - c₀.z =
        (Nat.gcd α n : ℤ) * r₀ := by
      have hlin : (FreeGroup.evalWord w₀ f).z - (FreeGroup.evalWord w₀ f₁).z - c₀.z =
          (FreeGroup.evalWord w₀ f₂).z - c₀.z := by
        rw [hfz, hf1z, hf2z]
        dsimp only [Target] at hq
        dsimp only [x₀'] at hqch ⊢
        linarith
      rw [hlin, hr₀]
    rw [hz_eq]
    exact dvd_mul_right _ _

private lemma quotient_commutator_closed (α n : ℕ) :
    let G := HeisenbergGroup ℤ ⧸ heisenbergRelatorSubgroup α n
    ∀ (s : ℕ) (w : FreeGroup (Fin s)) (g c : G),
      g ∈ Set.range (FreeGroup.evalWord w : (Fin s → G) → G) →
      c ∈ Set.range (FreeGroup.evalWord w : (Fin s → G) → G) ∩
        (_root_.commutator G : Set G) →
      g * c ∈ Set.range (FreeGroup.evalWord w : (Fin s → G) → G) := by
  intro G s w g c hg hc
  let N := heisenbergRelatorSubgroup α n
  let π : HeisenbergGroup ℤ →* G := QuotientGroup.mk' N
  have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective N
  cases s with
  | zero =>
    have hw : w = 1 := Subsingleton.elim w 1
    subst hw
    obtain ⟨_, rfl⟩ := hg
    obtain ⟨⟨_, rfl⟩, _⟩ := hc
    exact ⟨1, by simp⟩
  | succ t =>
    obtain ⟨e, m, w', hw', hew⟩ := FreeGroup.nielsen_normalForm_first_gen w
    rw [← FreeGroup.range_evalWord_eq_of_mulEquiv e w, hew] at hg hc ⊢
    let w₀ : FreeGroup (Fin (t + 1)) := FreeGroup.of 0 ^ m * w'
    change g ∈ Set.range (FreeGroup.evalWord w₀ : (Fin (t + 1) → G) → G) at hg
    change c ∈ Set.range (FreeGroup.evalWord w₀ : (Fin (t + 1) → G) → G) ∩
      (_root_.commutator G : Set G) at hc
    change g * c ∈ Set.range (FreeGroup.evalWord w₀ : (Fin (t + 1) → G) → G)
    obtain ⟨q₁, hq₁⟩ := hg
    obtain ⟨⟨q₂, hq₂⟩, hc_comm⟩ := hc
    choose f₁ hf₁ using fun i ↦ hπ_surj (q₁ i)
    choose f₂ hf₂ using fun i ↦ hπ_surj (q₂ i)
    have hf₁_eval : π (FreeGroup.evalWord w₀ f₁) = g := by
      rw [FreeGroup.map_evalWord, show π ∘ f₁ = q₁ from funext hf₁, hq₁]
    have hf₂_eval : π (FreeGroup.evalWord w₀ f₂) = c := by
      rw [FreeGroup.map_evalWord, show π ∘ f₂ = q₂ from funext hf₂, hq₂]
    have hcomm_map : (_root_.commutator (HeisenbergGroup ℤ)).map π = _root_.commutator G := by
      rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
        Subgroup.map_top_of_surjective π hπ_surj]
    have hc_in_map : c ∈ (_root_.commutator (HeisenbergGroup ℤ)).map π := hcomm_map.symm ▸ hc_comm
    obtain ⟨c₀, hc₀_comm, hc₀_eq⟩ := Subgroup.mem_map.mp hc_in_map
    obtain ⟨hc₀x, hc₀y⟩ :=
      HeisenbergGroup.mem_zAxis_iff.mp (HeisenbergGroup.commutator_eq_zAxis (R := ℤ) ▸ hc₀_comm)
    have hmemN : c₀⁻¹ * FreeGroup.evalWord w₀ f₂ ∈ N := by
      have heq : π (c₀⁻¹ * FreeGroup.evalWord w₀ f₂) = 1 := by
        rw [map_mul, map_inv, hc₀_eq, hf₂_eval, inv_mul_cancel]
      exact (QuotientGroup.eq_one_iff _).mp heq
    obtain ⟨hN_x, hN_y, hN_z⟩ := (mem_heisenbergRelatorSubgroup_iff α n _).mp hmemN
    obtain ⟨coef, hcoef⟩ := FreeGroup.evalWord_commutator_heisenberg_eq_bilinear (R := ℤ) hw'
    have heval : ∀ f : Fin (t + 1) → HeisenbergGroup ℤ,
        FreeGroup.evalWord w₀ f =
          ⟨(m : ℤ) * (f 0).x, (m : ℤ) * (f 0).y,
            (m : ℤ) * (f 0).z + (m.choose 2 : ℤ) * ((f 0).x * (f 0).y) +
              ∑ i, ∑ j, if i < j then coef i j * ((f i).x * (f j).y - (f j).x * (f i).y)
                else 0⟩ := fun f ↦ by
      dsimp only [w₀]
      rw [FreeGroup.evalWord_mul, FreeGroup.evalWord_pow, FreeGroup.evalWord_of,
        HeisenbergGroup.pow_eq, hcoef f]
      ext <;> simp
    have hmul_x : (c₀⁻¹ * FreeGroup.evalWord w₀ f₂).x = (m : ℤ) * (f₂ 0).x := by
      rw [HeisenbergGroup.mul_x, HeisenbergGroup.inv_x, hc₀x, neg_zero, zero_add, heval]
    have hmul_y : (c₀⁻¹ * FreeGroup.evalWord w₀ f₂).y = (m : ℤ) * (f₂ 0).y := by
      rw [HeisenbergGroup.mul_y, HeisenbergGroup.inv_y, hc₀y, neg_zero, zero_add, heval]
    have hmul_z : (c₀⁻¹ * FreeGroup.evalWord w₀ f₂).z = (FreeGroup.evalWord w₀ f₂).z - c₀.z := by
      rw [HeisenbergGroup.mul_z, HeisenbergGroup.inv_z, HeisenbergGroup.inv_x, hc₀x, hc₀y]
      ring
    rw [hmul_x] at hN_x
    rw [hmul_y] at hN_y
    rw [hmul_z] at hN_z
    by_cases htriv : m = 0 ∨ α = 0
    · have hlift_comm : FreeGroup.evalWord w₀ f₂ ∈ _root_.commutator (HeisenbergGroup ℤ) := by
        rw [HeisenbergGroup.commutator_eq_zAxis, HeisenbergGroup.mem_zAxis_iff, heval]
        rcases htriv with rfl | rfl
        · simp
        · exact ⟨by simpa using hN_x, hN_y⟩
      obtain ⟨f, hf⟩ := FreeGroup.mul_mem_range_evalWord_heisenberg_of_mem_commutator w₀
        ⟨f₁, rfl⟩ ⟨⟨f₂, rfl⟩, hlift_comm⟩
      refine ⟨π ∘ f, ?_⟩
      rw [← FreeGroup.map_evalWord, hf, map_mul, hf₁_eval, hf₂_eval]
    · push Not at htriv
      obtain ⟨f, hdiff_N⟩ := quotient_commutator_closed_pos htriv.1 htriv.2 coef w₀ heval f₁ f₂ c₀
        hc₀x hc₀y hN_x hN_y hN_z
      refine ⟨π ∘ f, ?_⟩
      rw [← FreeGroup.map_evalWord]
      have hπ_eq : π (FreeGroup.evalWord w₀ f) = π (FreeGroup.evalWord w₀ f₁ * c₀) := by
        have h1 : π ((FreeGroup.evalWord w₀ f₁ * c₀)⁻¹ * FreeGroup.evalWord w₀ f) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr hdiff_N
        rw [map_mul, map_inv] at h1
        exact (inv_mul_eq_one.mp h1).symm
      rw [hπ_eq, map_mul, hf₁_eval, hc₀_eq]

end QuotientVerbalClosure

/-! ### 3. Proposition 5 on `TauCeti.HeisenbergGroup ℤ` and `FreeGroup (Fin 2) ⧸ γ₂` -/

section Proposition5

private lemma not_isRelAlgebraicallyClosed_selfCentralProduct_of_two_gen
    {G : Type u} [Group G] (a b : G)
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤)
    (hcomm_le : _root_.commutator G ≤ Subgroup.center G)
    (hcomm_ne : ⁅a, b⁆ ≠ 1) :
    ¬ (Group.SelfCentralProduct.inl
        (Z := _root_.commutator G) (hZ := hcomm_le)).IsRelAlgebraicallyClosed := by
  let Z := _root_.commutator G
  let K := Group.SelfCentralProduct Z hcomm_le
  let ι : G →* K := Group.SelfCentralProduct.inl (Z := Z) (hZ := hcomm_le)
  let j : G →* K := Group.SelfCentralProduct.inr (Z := Z) (hZ := hcomm_le)
  intro hrac
  let x₀ : GX G (Fin 2) := Monoid.Coprod.inr (FreeGroup.of 0)
  let x₁ : GX G (Fin 2) := Monoid.Coprod.inr (FreeGroup.of 1)
  let eq1 : GX G (Fin 2) := ⁅x₀, Monoid.Coprod.inl a⁆
  let eq2 : GX G (Fin 2) := ⁅x₀, Monoid.Coprod.inl b⁆
  let eq3 : GX G (Fin 2) := ⁅x₁, Monoid.Coprod.inl a⁆
  let eq4 : GX G (Fin 2) := ⁅x₁, Monoid.Coprod.inl b⁆
  let eq5 : GX G (Fin 2) := ⁅x₀, x₁⁆ * (Monoid.Coprod.inl ⁅a, b⁆)⁻¹
  let S : Set (GX G (Fin 2)) := {eq1, eq2, eq3, eq4, eq5}
  have hS_fin : S.Finite := by
    simp only [S]
    exact (((Set.finite_singleton eq5).insert eq4).insert eq3).insert eq2 |>.insert eq1
  let v : Fin 2 → K := ![j a, j b]
  have hv_mem : v ∈ V ι S := by
    rw [mem_V]
    rintro s (rfl | rfl | rfl | rfl | rfl)
    · simp only [eq1, x₀, map_commutatorElement, eval_inr, eval_inl, FreeGroup.lift_apply_of,
        v, Matrix.cons_val_zero]
      exact commutatorElement_eq_one_iff_mul_comm.mpr
        (Group.SelfCentralProduct.commute_inl_inr (Z := Z) (hZ := hcomm_le) a a).symm.eq
    · simp only [eq2, x₀, map_commutatorElement, eval_inr, eval_inl, FreeGroup.lift_apply_of,
        v, Matrix.cons_val_zero]
      exact commutatorElement_eq_one_iff_mul_comm.mpr
        (Group.SelfCentralProduct.commute_inl_inr (Z := Z) (hZ := hcomm_le) b a).symm.eq
    · simp only [eq3, x₁, map_commutatorElement, eval_inr, eval_inl, FreeGroup.lift_apply_of,
        v, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact commutatorElement_eq_one_iff_mul_comm.mpr
        (Group.SelfCentralProduct.commute_inl_inr (Z := Z) (hZ := hcomm_le) a b).symm.eq
    · simp only [eq4, x₁, map_commutatorElement, eval_inr, eval_inl, FreeGroup.lift_apply_of,
        v, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact commutatorElement_eq_one_iff_mul_comm.mpr
        (Group.SelfCentralProduct.commute_inl_inr (Z := Z) (hZ := hcomm_le) b b).symm.eq
    · simp only [eq5, x₀, x₁, map_mul, map_inv, map_commutatorElement, eval_inr, eval_inl,
        FreeGroup.lift_apply_of, v, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcomm_ab : ⁅a, b⁆ ∈ Z :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
      rw [← map_commutatorElement j, ← map_commutatorElement ι,
        ← Group.SelfCentralProduct.inl_eq_inr_of_mem (Z := Z) (hZ := hcomm_le) hcomm_ab]
      exact mul_inv_cancel _
  obtain ⟨u, hu⟩ := hrac 2 S hS_fin ⟨v, hv_mem⟩
  have hcomm_u0a : u 0 * a = a * u 0 := by
    have h1 := mem_V.mp hu eq1 (by simp [S])
    simp only [eq1, x₀, map_commutatorElement, eval_inr, eval_inl, FreeGroup.lift_apply_of,
      MonoidHom.id_apply] at h1
    exact commutatorElement_eq_one_iff_mul_comm.mp h1
  have hcomm_u0b : u 0 * b = b * u 0 := by
    have h1 := mem_V.mp hu eq2 (by simp [S])
    simp only [eq2, x₀, map_commutatorElement, eval_inr, eval_inl, FreeGroup.lift_apply_of,
      MonoidHom.id_apply] at h1
    exact commutatorElement_eq_one_iff_mul_comm.mp h1
  have hu0_center : u 0 ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    have hg : g ∈ Subgroup.closure ({a, b} : Set G) := hgen.symm ▸ Subgroup.mem_top g
    refine Subgroup.closure_induction (p := fun y _ ↦ y * u 0 = u 0 * y) ?_ ?_ ?_ ?_ hg
    · rintro y (rfl | rfl)
      · exact hcomm_u0a.symm
      · exact hcomm_u0b.symm
    · simp
    · intro y₁ y₂ _ _ ih₁ ih₂
      calc (y₁ * y₂) * u 0 = y₁ * (y₂ * u 0) := mul_assoc _ _ _
        _ = y₁ * (u 0 * y₂) := by rw [ih₂]
        _ = (y₁ * u 0) * y₂ := (mul_assoc _ _ _).symm
        _ = (u 0 * y₁) * y₂ := by rw [ih₁]
        _ = u 0 * (y₁ * y₂) := mul_assoc _ _ _
    · intro y _ ih
      calc y⁻¹ * u 0 = y⁻¹ * (u 0 * y) * y⁻¹ := by simp [mul_assoc]
        _ = y⁻¹ * (y * u 0) * y⁻¹ := by rw [ih]
        _ = u 0 * y⁻¹ := by simp
  have hu_comm : ⁅u 0, u 1⁆ = ⁅a, b⁆ := by
    have h5 := mem_V.mp hu eq5 (by simp [S])
    simp only [eq5, x₀, x₁, map_mul, map_inv, map_commutatorElement, eval_inr, eval_inl,
      FreeGroup.lift_apply_of, MonoidHom.id_apply] at h5
    exact mul_inv_eq_one.mp h5
  have htriv : ⁅u 0, u 1⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hu0_center (u 1)).symm
  exact hcomm_ne (hu_comm.symm.trans htriv)

/-- **Discrete Heisenberg quotients**: for any $\alpha, n \in \mathbb{N}$, the quotient
`TauCeti.HeisenbergGroup ℤ ⧸ heisenbergRelatorSubgroup α n` is strongly verbally closed if and only
if `Nat.gcd α n = 1`. -/
theorem isStronglyVerballyClosed_quotient_heisenbergRelatorSubgroup_iff (α n : ℕ) :
    Group.IsStronglyVerballyClosed (HeisenbergGroup ℤ ⧸ heisenbergRelatorSubgroup α n) ↔
      Nat.gcd α n = 1 := by
  let N := heisenbergRelatorSubgroup α n
  let G := HeisenbergGroup ℤ ⧸ N
  let π : HeisenbergGroup ℤ →* G := QuotientGroup.mk' N
  have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective N
  constructor
  · intro hsvc
    by_contra hgcd_ne
    have hcomm_le : _root_.commutator G ≤ Subgroup.center G := by
      have hcomm_map : (_root_.commutator (HeisenbergGroup ℤ)).map π = _root_.commutator G := by
        rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
          Subgroup.map_top_of_surjective π hπ_surj]
      rw [← hcomm_map]
      rintro _ ⟨h, hh, rfl⟩
      rw [Subgroup.mem_center_iff]
      intro q
      obtain ⟨k, rfl⟩ := hπ_surj q
      rw [← map_mul, ← map_mul]
      have hz : h ∈ Subgroup.center (HeisenbergGroup ℤ) :=
        HeisenbergGroup.zAxis_le_center (HeisenbergGroup.commutator_eq_zAxis (R := ℤ) ▸ hh)
      rw [Subgroup.mem_center_iff.mp hz k]
    let aG : G := π ⟨1, 0, 0⟩
    let bG : G := π ⟨0, 1, 0⟩
    have hgen : Subgroup.closure ({aG, bG} : Set G) = ⊤ := by
      rw [eq_top_iff]
      intro q _
      obtain ⟨h, rfl⟩ := hπ_surj q
      have hHgen : (⟨0, 1, 0⟩ : HeisenbergGroup ℤ) ^ h.y *
          (⟨1, 0, 0⟩ : HeisenbergGroup ℤ) ^ h.x *
          ⁅(⟨1, 0, 0⟩ : HeisenbergGroup ℤ), (⟨0, 1, 0⟩ : HeisenbergGroup ℤ)⁆ ^ h.z = h := by
        have h1 := FreeGroup.freeNilpotentClassTwoHeisenbergEquiv.apply_symm_apply h
        rw [FreeGroup.freeNilpotentClassTwoHeisenbergEquiv_symm_apply, map_mul, map_mul, map_zpow,
          map_zpow, map_zpow, map_commutatorElement,
          FreeGroup.freeNilpotentClassTwoHeisenbergEquiv_mk_zero,
          FreeGroup.freeNilpotentClassTwoHeisenbergEquiv_mk_one] at h1
        exact h1
      rw [← hHgen, map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_commutatorElement]
      have ha_mem : aG ∈ Subgroup.closure ({aG, bG} : Set G) :=
        Subgroup.subset_closure (by simp)
      have hb_mem : bG ∈ Subgroup.closure ({aG, bG} : Set G) :=
        Subgroup.subset_closure (by simp)
      refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.zpow_mem _ hb_mem _)
        (Subgroup.zpow_mem _ ha_mem _)) ?_
      refine Subgroup.zpow_mem _ ?_ _
      rw [commutatorElement_def]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ha_mem hb_mem)
        (Subgroup.inv_mem _ ha_mem)) (Subgroup.inv_mem _ hb_mem)
    have hcomm_ne : ⁅aG, bG⁆ ≠ 1 := by
      intro h1
      have hmem : ⁅(⟨1, 0, 0⟩ : HeisenbergGroup ℤ), (⟨0, 1, 0⟩ : HeisenbergGroup ℤ)⁆ ∈ N := by
        rw [← map_commutatorElement π] at h1
        exact (QuotientGroup.eq_one_iff _).mp h1
      rw [comm_genA_genB, mem_heisenbergRelatorSubgroup_iff] at hmem
      have hdvd1 : Nat.gcd α n ∣ 1 := Int.natCast_dvd_natCast.mp hmem.2.2
      exact hgcd_ne (Nat.dvd_one.mp hdvd1)
    have hvc : (Group.SelfCentralProduct.inl
        (Z := _root_.commutator G) (hZ := hcomm_le)).IsVerballyClosed :=
      Group.SelfCentralProduct.isVerballyClosed_inl_of_commutator_closed rfl
        (quotient_commutator_closed α n)
    have hrac := hsvc (Group.SelfCentralProduct (_root_.commutator G) hcomm_le)
      (Group.SelfCentralProduct.inl (Z := _root_.commutator G) (hZ := hcomm_le))
      Group.SelfCentralProduct.inl_injective hvc
    exact not_isRelAlgebraicallyClosed_selfCentralProduct_of_two_gen
      aG bG hgen hcomm_le hcomm_ne hrac
  · intro hgcd
    have hcomm_bot : _root_.commutator (HeisenbergGroup ℤ) ≤ N := by
      rw [HeisenbergGroup.commutator_eq_zAxis]
      intro h hh
      obtain ⟨hx, hy⟩ := HeisenbergGroup.mem_zAxis_iff.mp hh
      rw [mem_heisenbergRelatorSubgroup_iff, hx, hy, hgcd]
      exact ⟨dvd_zero _, rfl, by simp⟩
    have hGcomm : ∀ x y : G, x * y = y * x := by
      intro x y
      obtain ⟨u, rfl⟩ := hπ_surj x
      obtain ⟨v, rfl⟩ := hπ_surj y
      have hcomm1 : π ⁅u, v⁆ = 1 :=
        (QuotientGroup.eq_one_iff _).mpr
          (hcomm_bot (Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v)))
      rw [map_commutatorElement] at hcomm1
      exact commutatorElement_eq_one_iff_mul_comm.mp hcomm1
    let gG : Group G := inferInstance
    let instCG : CommGroup G := { gG with mul_comm := hGcomm }
    exact @CommGroup.isStronglyVerballyClosed G instCG

/-- **Discrete Heisenberg quotients (free two-step nilpotent formulation)**: let
`H := FreeGroup (Fin 2) ⧸ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2`,
`a := QuotientGroup.mk (FreeGroup.of 0)`, `b := QuotientGroup.mk (FreeGroup.of 1)`, and
`N := Subgroup.normalClosure {a ^ α, ⁅a, b⁆ ^ n}`. Then `H ⧸ N` is strongly verbally closed if
and only if `Nat.gcd α n = 1`. -/
theorem isStronglyVerballyClosed_freeNilpotentClassTwo_quotient_iff (α n : ℕ) :
    let H := FreeGroup (Fin 2) ⧸ (⊤ : Subgroup (FreeGroup (Fin 2))).lowerCentralSeries 2
    let a : H := QuotientGroup.mk (FreeGroup.of 0)
    let b : H := QuotientGroup.mk (FreeGroup.of 1)
    let N : Subgroup H := Subgroup.normalClosure {a ^ α, ⁅a, b⁆ ^ n}
    Group.IsStronglyVerballyClosed (H ⧸ N) ↔ Nat.gcd α n = 1 := by
  intro H a b N
  let e : H ≃* HeisenbergGroup ℤ := FreeGroup.freeNilpotentClassTwoHeisenbergEquiv
  have hea : e (a ^ α) = (⟨1, 0, 0⟩ : HeisenbergGroup ℤ) ^ α := by
    rw [map_pow]; exact congrArg (· ^ α) FreeGroup.freeNilpotentClassTwoHeisenbergEquiv_mk_zero
  have hec : e (⁅a, b⁆ ^ n) = ⁅(⟨1, 0, 0⟩ : HeisenbergGroup ℤ), ⟨0, 1, 0⟩⁆ ^ n := by
    rw [map_pow, map_commutatorElement, FreeGroup.freeNilpotentClassTwoHeisenbergEquiv_mk_zero,
      FreeGroup.freeNilpotentClassTwoHeisenbergEquiv_mk_one]
  have hmap : N.map e.toMonoidHom = heisenbergRelatorSubgroup α n := by
    rw [show N = Subgroup.normalClosure {a ^ α, ⁅a, b⁆ ^ n} from rfl,
      heisenbergRelatorSubgroup_def]
    refine le_antisymm ?_ ?_
    · rw [Subgroup.map_le_iff_le_comap]
      refine Subgroup.normalClosure_le_normal ?_
      rintro g (rfl | rfl)
      · rw [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, hea]
        exact Subgroup.subset_normalClosure (by simp)
      · rw [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, hec]
        exact Subgroup.subset_normalClosure (by simp)
    · have _ : (N.map e.toMonoidHom).Normal :=
        Subgroup.Normal.map Subgroup.normalClosure_normal e.toMonoidHom e.surjective
      refine Subgroup.normalClosure_le_normal ?_
      rintro g (rfl | rfl)
      · exact ⟨a ^ α, Subgroup.subset_normalClosure (by simp), hea⟩
      · exact ⟨⁅a, b⁆ ^ n, Subgroup.subset_normalClosure (by simp), hec⟩
  let φ : H →* (HeisenbergGroup ℤ ⧸ heisenbergRelatorSubgroup α n) :=
    (QuotientGroup.mk' (heisenbergRelatorSubgroup α n)).comp e.toMonoidHom
  have hφ_surj : Function.Surjective φ := (QuotientGroup.mk'_surjective _).comp e.surjective
  have hφ_ker : φ.ker = N := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, ← hmap, Subgroup.mem_map_equiv]
    simp
  let qEquiv : (H ⧸ N) ≃* (HeisenbergGroup ℤ ⧸ heisenbergRelatorSubgroup α n) :=
    (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
  rw [← isStronglyVerballyClosed_quotient_heisenbergRelatorSubgroup_iff α n]
  exact ⟨fun h ↦ h.of_mulEquiv qEquiv, fun h ↦ h.of_mulEquiv qEquiv.symm⟩

/-- Concrete counterexample showing that in `TauCeti.HeisenbergGroup ℤ` with
`N = heisenbergRelatorSubgroup 2 2` (minimal exponents `α = 2, n = 2`, `Nat.gcd 2 2 = 2 ≠ 1`) and
normal-form word `w = (FreeGroup.of 0) ^ 2 : FreeGroup (Fin 1)` (`m = 2`, `w' = 1`), the tuple
`h' = ![⟨1, 0, 0⟩]` satisfies `evalWord w h' = c * w₁` with `c = 1 ∈ H'` and `w₁ = ⟨2, 0, 0⟩ ∈ N`,
yet `h' 0 ∉ H'` and `c * w₁ ∉ H'`. -/
theorem prop5_proof_step_counterexample :
    let α : ℕ := 2
    let n : ℕ := 2
    let N := heisenbergRelatorSubgroup α n
    let a : HeisenbergGroup ℤ := ⟨1, 0, 0⟩
    let b : HeisenbergGroup ℤ := ⟨0, 1, 0⟩
    let w : FreeGroup (Fin 1) := FreeGroup.of 0 ^ 2
    let h₁' : HeisenbergGroup ℤ := a
    let c : HeisenbergGroup ℤ := 1
    let w₁ : HeisenbergGroup ℤ := ⟨2, 0, 0⟩
    Nat.gcd α n ≠ 1 ∧
      (∀ k : ℕ, 0 < k → k < α → a ^ k ∉ N) ∧
      (∀ k : ℕ, 0 < k → k < n → ⁅a, b⁆ ^ k ∉ N) ∧
      c ∈ _root_.commutator (HeisenbergGroup ℤ) ∧
      w₁ ∈ N ∧
      FreeGroup.evalWord w (fun _ ↦ h₁') = c * w₁ ∧
      h₁' ∉ _root_.commutator (HeisenbergGroup ℤ) ∧
      c * w₁ ∉ _root_.commutator (HeisenbergGroup ℤ) := by
  intro α n N a b w h₁' c w₁
  have hminA : ∀ k : ℕ, 0 < k → k < α → a ^ k ∉ N := by
    intro k hk0 hka hkN
    rw [mem_heisenbergRelatorSubgroup_iff, pow_genA] at hkN
    have hdvd : 2 ∣ k := Int.natCast_dvd_natCast.mp hkN.1
    have h2le : 2 ≤ k := Nat.le_of_dvd hk0 hdvd
    omega
  have hminC : ∀ k : ℕ, 0 < k → k < n → ⁅a, b⁆ ^ k ∉ N := by
    intro k hk0 hkn hkN
    rw [mem_heisenbergRelatorSubgroup_iff, pow_comm_genA_genB] at hkN
    have hdvd : 2 ∣ k := by
      have h' : Nat.gcd α n ∣ k := Int.natCast_dvd_natCast.mp hkN.2.2
      exact (show Nat.gcd α n = 2 by dsimp only [α, n]; exact Nat.gcd_self 2) ▸ h'
    have h2le : 2 ≤ k := Nat.le_of_dvd hk0 hdvd
    omega
  refine ⟨by decide, hminA, hminC, one_mem _, ?_, ?_, ?_, ?_⟩
  · rw [mem_heisenbergRelatorSubgroup_iff]; decide
  · rw [show w = FreeGroup.of 0 ^ 2 from rfl, FreeGroup.evalWord_pow, FreeGroup.evalWord_of,
      pow_genA]
    ext <;> simp [c, w₁]
  · rw [HeisenbergGroup.commutator_eq_zAxis, HeisenbergGroup.mem_zAxis_iff]
    intro hx
    have h10 : (1 : ℤ) = 0 := hx.1
    omega
  · rw [HeisenbergGroup.commutator_eq_zAxis, HeisenbergGroup.mem_zAxis_iff, one_mul]
    intro hx
    have h20 : (2 : ℤ) = 0 := hx.1
    omega

end Proposition5

/-! ### 4. Concrete Intended-Domain Witnesses -/

section Witnesses

/-- Concrete negative witness: `TauCeti.HeisenbergGroup ℤ ⧸ heisenbergRelatorSubgroup 4 6` is not
strongly verbally closed (since `Nat.gcd 4 6 = 2 ≠ 1`). -/
theorem not_isStronglyVerballyClosed_heisenbergQuotient_four_six :
    ¬ Group.IsStronglyVerballyClosed (HeisenbergGroup ℤ ⧸ heisenbergRelatorSubgroup 4 6) := by
  rw [isStronglyVerballyClosed_quotient_heisenbergRelatorSubgroup_iff]
  decide

/-- Concrete positive witness: `TauCeti.HeisenbergGroup ℤ ⧸ heisenbergRelatorSubgroup 3 5` is
strongly verbally closed (since `Nat.gcd 3 5 = 1`). -/
theorem isStronglyVerballyClosed_heisenbergQuotient_three_five :
    Group.IsStronglyVerballyClosed (HeisenbergGroup ℤ ⧸ heisenbergRelatorSubgroup 3 5) := by
  rw [isStronglyVerballyClosed_quotient_heisenbergRelatorSubgroup_iff]
  decide

end Witnesses

end Papers.arxiv_2301_02752
