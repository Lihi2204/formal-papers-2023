module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Xie, "On rank two theories with eight
   supercharges part II: Lefschetz pencils", arXiv:2311.15986 (v1),
   https://arxiv.org/abs/2311.15986. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Conj
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Logic.Relation
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

/-!
# Birman–Hilden Presentation of the Genus-2 Mapping Class Group

This module constructs the mapping class group `GenusTwoMCG` (denoted `M_2`) of a closed oriented
surface of genus `2` via its Birman–Hilden presentation as a quotient of the six-strand Artin
braid group `TauCeti.BraidGroup 6`, and formalizes the algebraic relations, equivalence moves on
positive Dehn twist factorizations, and conjugation identities used in rank-two Lefschetz pencils.

## Main definitions

* `Papers.arxiv_2311_15986.braidHyperellipticInv`, `braidZeta`, `birmanHildenRelators`,
  `birmanHildenSubgroup`: Birman–Hilden relators and their normal closure in `TauCeti.BraidGroup 6`.
* `Papers.arxiv_2311_15986.GenusTwoMCG`: quotient `TauCeti.BraidGroup 6 ⧸ birmanHildenSubgroup`
  with projection `ofBraid`, Dehn twists `tau (i : Fin 5)` (`tau1`–`tau5`), universal property
  `GenusTwoMCG.lift`, and Weierstrass-point permutation homomorphism `GenusTwoMCG.toPerm`.
* `hyperellipticInv`, `hyperellipticInvAlt`, `zeta`, `eta`, `eps`, `phi4`, `sepTwist`,
  `zetaRange`, `halfTwist`: named periodic elements, separating twist, and parabolic words.
* `HurwitzStep`, `HurwitzEquiv`, `globalConj`: Hurwitz equivalence and global conjugacy on
  factorizations in an arbitrary group.

## Main results

* Birman–Hilden relations (`tau_comm`, `tau_braid`, `tau_inv_braid`, `hyperellipticInv_mul_tau`,
  `hyperellipticInv_mem_center`, `hyperellipticInv_sq`, `zeta_pow_six`) and non-degeneracy
  (`tau_ne_one`, `not_commute_tau_succ`).
* Preservation of product, length, and generator conjugacy classes under `HurwitzEquiv` and
  `globalConj`.
* Fundamental shift relation `tau_mul_zetaRange`, power relations `tau_mul_zeta_pow`,
  `tau_mul_zeta_pow_self`, `eta_eq_zeta_tau`, `tau_eq_zeta_eta`, and two-generation
  `closure_zeta_eta_eq_top`.
* Periodic monodromy identities `hyperellipticInvAlt_eq_hyperellipticInv`,
  `eta_pow_five_eq_hyperellipticInvAlt`, `eta_pow_ten_eq_one`, `eps_pow_four_eq_eta_pow_five`,
  `eps_pow_four_eq_hyperellipticInv`, and `eps_pow_eight_eq_one`.
* Conjugation identities `conj_zetaRange_tau_disjoint`, `conj_zetaRange_tau`,
  `conj_halfTwist_tau_disjoint`, `conj_halfTwist_tau`, `conj_halfTwist_full_tau`,
  `conj_zetaRange_sq_tau_right`, and `isConj_prod_perm_of_linear_comm` /
  `isConj_prod_tau_zpow_perm`.

## Source correspondence

Formalizes Section 3.3 of Dan Xie, *On rank two theories with eight supercharges part II:
Lefschetz pencils*, `arXiv:2311.15986v1` (`lefchetz.tex`,
lines 2456, 2541–2725, and 2892; equation labels `fundamental`, `eta`, `basic`, and `conju`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_15986

open TauCeti

/-! ### Birman–Hilden Presentation of `GenusTwoMCG` -/

/-- The braid-group lift of the hyperelliptic involution `I` in `TauCeti.BraidGroup 6`. -/
def braidHyperellipticInv : BraidGroup 6 :=
  BraidGroup.sigma 0 * BraidGroup.sigma 1 * BraidGroup.sigma 2 * BraidGroup.sigma 3 *
    BraidGroup.sigma 4 ^ 2 * BraidGroup.sigma 3 * BraidGroup.sigma 2 * BraidGroup.sigma 1 *
    BraidGroup.sigma 0

/-- Defining formula for `braidHyperellipticInv`. -/
theorem braidHyperellipticInv_def :
    braidHyperellipticInv =
      BraidGroup.sigma 0 * BraidGroup.sigma 1 * BraidGroup.sigma 2 * BraidGroup.sigma 3 *
        BraidGroup.sigma 4 ^ 2 * BraidGroup.sigma 3 * BraidGroup.sigma 2 * BraidGroup.sigma 1 *
        BraidGroup.sigma 0 :=
  (rfl)

/-- The braid-group lift `σ₀ σ₁ σ₂ σ₃ σ₄` of the order-6 periodic element `ζ`. -/
def braidZeta : BraidGroup 6 :=
  BraidGroup.sigma 0 * BraidGroup.sigma 1 * BraidGroup.sigma 2 * BraidGroup.sigma 3 *
    BraidGroup.sigma 4

/-- Defining formula for `braidZeta`. -/
theorem braidZeta_def :
    braidZeta =
      BraidGroup.sigma 0 * BraidGroup.sigma 1 * BraidGroup.sigma 2 * BraidGroup.sigma 3 *
        BraidGroup.sigma 4 :=
  (rfl)

/-- The Birman–Hilden relator set in `TauCeti.BraidGroup 6`: `I²`, `ζ⁶`, and `[I, σⱼ]`. -/
def birmanHildenRelators : Set (BraidGroup 6) :=
  {braidHyperellipticInv ^ 2, braidZeta ^ 6} ∪
    Set.range fun j : Fin 5 ↦
      braidHyperellipticInv * BraidGroup.sigma j * braidHyperellipticInv⁻¹ *
        (BraidGroup.sigma j)⁻¹

/-- Defining formula for `birmanHildenRelators`. -/
theorem birmanHildenRelators_def :
    birmanHildenRelators =
      {braidHyperellipticInv ^ 2, braidZeta ^ 6} ∪
        Set.range fun j : Fin 5 ↦
          braidHyperellipticInv * BraidGroup.sigma j * braidHyperellipticInv⁻¹ *
            (BraidGroup.sigma j)⁻¹ :=
  (rfl)

/-- Membership characterization for `birmanHildenRelators`. -/
@[simp]
theorem mem_birmanHildenRelators {r : BraidGroup 6} :
    r ∈ birmanHildenRelators ↔
      r = braidHyperellipticInv ^ 2 ∨ r = braidZeta ^ 6 ∨
        ∃ j : Fin 5,
          braidHyperellipticInv * BraidGroup.sigma j * braidHyperellipticInv⁻¹ *
            (BraidGroup.sigma j)⁻¹ = r := by
  simp [birmanHildenRelators_def, or_assoc]

/-- The normal closure of the Birman–Hilden relators in `TauCeti.BraidGroup 6`. -/
def birmanHildenSubgroup : Subgroup (BraidGroup 6) :=
  Subgroup.normalClosure birmanHildenRelators

/-- Defining formula for `birmanHildenSubgroup`. -/
theorem birmanHildenSubgroup_def :
    birmanHildenSubgroup = Subgroup.normalClosure birmanHildenRelators :=
  (rfl)

/-- `birmanHildenSubgroup` is a normal subgroup of `TauCeti.BraidGroup 6`. -/
instance instNormalBirmanHildenSubgroup : birmanHildenSubgroup.Normal :=
  Subgroup.normalClosure_normal

/-- The genus-2 mapping class group `M_2` presented via Birman–Hilden as the quotient
`TauCeti.BraidGroup 6 ⧸ birmanHildenSubgroup`. -/
abbrev GenusTwoMCG : Type := BraidGroup 6 ⧸ birmanHildenSubgroup

/-- The canonical quotient homomorphism from `TauCeti.BraidGroup 6` onto `GenusTwoMCG`. -/
def ofBraid : BraidGroup 6 →* GenusTwoMCG :=
  QuotientGroup.mk' birmanHildenSubgroup

/-- Defining formula for `ofBraid`. -/
theorem ofBraid_def : ofBraid = QuotientGroup.mk' birmanHildenSubgroup := (rfl)

/-- The canonical projection `ofBraid` is surjective. -/
theorem ofBraid_surjective : Function.Surjective ofBraid :=
  QuotientGroup.mk'_surjective birmanHildenSubgroup

/-- The five Lickorish–Birman–Hilden Dehn twist generators `τ₁, …, τ₅` of `GenusTwoMCG`. -/
def tau (i : Fin 5) : GenusTwoMCG := ofBraid (BraidGroup.sigma i)

/-- Defining formula for `tau`. -/
theorem tau_def (i : Fin 5) : tau i = ofBraid (BraidGroup.sigma i) := (rfl)

/-- The projection `ofBraid` maps elementary braids to the Dehn twist generators `tau`. -/
@[simp]
theorem ofBraid_sigma (i : Fin 5) : ofBraid (BraidGroup.sigma i) = tau i := (rfl)

/-- First Dehn twist generator `τ₁ = tau 0`. -/
def tau1 : GenusTwoMCG := tau 0
/-- Second Dehn twist generator `τ₂ = tau 1`. -/
def tau2 : GenusTwoMCG := tau 1
/-- Third Dehn twist generator `τ₃ = tau 2`. -/
def tau3 : GenusTwoMCG := tau 2
/-- Fourth Dehn twist generator `τ₄ = tau 3`. -/
def tau4 : GenusTwoMCG := tau 3
/-- Fifth Dehn twist generator `τ₅ = tau 4`. -/
def tau5 : GenusTwoMCG := tau 4

/-- Defining formula for `tau1`. -/
theorem tau1_def : tau1 = tau 0 := (rfl)
/-- Defining formula for `tau2`. -/
theorem tau2_def : tau2 = tau 1 := (rfl)
/-- Defining formula for `tau3`. -/
theorem tau3_def : tau3 = tau 2 := (rfl)
/-- Defining formula for `tau4`. -/
theorem tau4_def : tau4 = tau 3 := (rfl)
/-- Defining formula for `tau5`. -/
theorem tau5_def : tau5 = tau 4 := (rfl)

/-- The five Dehn twists `tau i` generate `GenusTwoMCG`. -/
@[simp]
theorem closure_range_tau : Subgroup.closure (Set.range tau) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨b, rfl⟩ := ofBraid_surjective g
  refine BraidGroup.sigma_induction_on (p := fun b ↦ ofBraid b ∈ Subgroup.closure (Set.range tau))
    b (fun i ↦ Subgroup.subset_closure ⟨i, (rfl)⟩)
    (by rw [map_one]; exact one_mem _)
    (fun _ _ hx hy ↦ by rw [map_mul]; exact mul_mem hx hy)
    (fun _ hx ↦ by rw [map_inv]; exact inv_mem hx)

/-- Induction principle for `GenusTwoMCG` on the five Dehn twist generators. -/
theorem tau_induction_on {p : GenusTwoMCG → Prop} (g : GenusTwoMCG)
    (htau : ∀ i : Fin 5, p (tau i)) (hone : p 1)
    (hmul : ∀ x y : GenusTwoMCG, p x → p y → p (x * y))
    (hinv : ∀ x : GenusTwoMCG, p x → p x⁻¹) : p g := by
  have hg : g ∈ Subgroup.closure (Set.range tau) := by
    rw [closure_range_tau]; exact Subgroup.mem_top g
  exact Subgroup.closure_induction (fun _ ⟨i, hi⟩ ↦ hi ▸ htau i) hone
    (fun x y _ _ hx hy ↦ hmul x y hx hy) (fun x _ hx ↦ hinv x hx) hg

/-- Distant Dehn twists commute (`|i - j| ≥ 2`). -/
theorem tau_comm {i j : Fin 5} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    tau i * tau j = tau j * tau i := by
  rw [tau_def, tau_def, ← map_mul, ← map_mul, BraidGroup.sigma_mul_sigma_comm h]

/-- Adjacent Dehn twists satisfy the braid relation (`|i - j| = 1`). -/
theorem tau_braid {i j : Fin 5} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    tau i * tau j * tau i = tau j * tau i * tau j := by
  rw [tau_def, tau_def, ← map_mul, ← map_mul, ← map_mul, ← map_mul, BraidGroup.sigma_braid h]

/-- Braid relation between `tau1` and `tau2`. -/
theorem tau1_tau2_braid : tau1 * tau2 * tau1 = tau2 * tau1 * tau2 :=
  tau_braid (i := 0) (j := 1) (Or.inl rfl)

/-- Braid relation between `tau2` and `tau3`. -/
theorem tau2_tau3_braid : tau2 * tau3 * tau2 = tau3 * tau2 * tau3 :=
  tau_braid (i := 1) (j := 2) (Or.inl rfl)

/-- Braid relation between `tau3` and `tau4`. -/
theorem tau3_tau4_braid : tau3 * tau4 * tau3 = tau4 * tau3 * tau4 :=
  tau_braid (i := 2) (j := 3) (Or.inl rfl)

/-- Braid relation between `tau4` and `tau5`. -/
theorem tau4_tau5_braid : tau4 * tau5 * tau4 = tau5 * tau4 * tau5 :=
  tau_braid (i := 3) (j := 4) (Or.inl rfl)

/-- Inverse braid relation `τⱼ⁻¹ τᵢ τⱼ = τᵢ τⱼ τᵢ⁻¹` for adjacent generators `|i - j| = 1`. -/
theorem tau_inv_braid {i j : Fin 5} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    (tau j)⁻¹ * tau i * tau j = tau i * tau j * (tau i)⁻¹ := by
  calc (tau j)⁻¹ * tau i * tau j
      = (tau j)⁻¹ * (tau i * tau j * tau i) * (tau i)⁻¹ := by group
    _ = (tau j)⁻¹ * (tau j * tau i * tau j) * (tau i)⁻¹ := by rw [tau_braid h]
    _ = tau i * tau j * (tau i)⁻¹ := by group

/-- The hyperelliptic involution `I = τ₁ τ₂ τ₃ τ₄ τ₅² τ₄ τ₃ τ₂ τ₁` in `GenusTwoMCG`. -/
def hyperellipticInv : GenusTwoMCG :=
  tau1 * tau2 * tau3 * tau4 * tau5 ^ 2 * tau4 * tau3 * tau2 * tau1

/-- Defining formula for `hyperellipticInv`. -/
theorem hyperellipticInv_def :
    hyperellipticInv = tau1 * tau2 * tau3 * tau4 * tau5 ^ 2 * tau4 * tau3 * tau2 * tau1 :=
  (rfl)

/-- The projection `ofBraid` maps `braidHyperellipticInv` to `hyperellipticInv`. -/
@[simp]
theorem ofBraid_braidHyperellipticInv : ofBraid braidHyperellipticInv = hyperellipticInv := by
  rw [braidHyperellipticInv_def, hyperellipticInv_def, tau1_def, tau2_def, tau3_def, tau4_def,
    tau5_def]
  simp only [map_mul, map_pow, ofBraid_sigma]

/-- The order-6 periodic mapping class `ζ = τ₁ τ₂ τ₃ τ₄ τ₅` in `GenusTwoMCG`. -/
def zeta : GenusTwoMCG := tau1 * tau2 * tau3 * tau4 * tau5

/-- Defining formula for `zeta`. -/
theorem zeta_def : zeta = tau1 * tau2 * tau3 * tau4 * tau5 := (rfl)

/-- The projection `ofBraid` maps `braidZeta` to `zeta`. -/
@[simp]
theorem ofBraid_braidZeta : ofBraid braidZeta = zeta := by
  rw [braidZeta_def, zeta_def, tau1_def, tau2_def, tau3_def, tau4_def, tau5_def]
  simp only [map_mul, ofBraid_sigma]

private theorem ofBraid_eq_one_of_mem_relators {r : BraidGroup 6}
    (hr : r ∈ birmanHildenRelators) : ofBraid r = 1 := by
  rw [ofBraid_def, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, birmanHildenSubgroup_def]
  exact Subgroup.subset_normalClosure hr

/-- The hyperelliptic involution commutes with each Dehn twist generator. -/
theorem hyperellipticInv_mul_tau (j : Fin 5) :
    hyperellipticInv * tau j = tau j * hyperellipticInv := by
  have h1 := ofBraid_eq_one_of_mem_relators
    (mem_birmanHildenRelators.mpr (Or.inr (Or.inr ⟨j, rfl⟩)))
  simp only [map_mul, map_inv, ofBraid_braidHyperellipticInv, ofBraid_sigma] at h1
  calc hyperellipticInv * tau j
      = (hyperellipticInv * tau j * hyperellipticInv⁻¹ * (tau j)⁻¹) *
          (tau j * hyperellipticInv) := by group
    _ = tau j * hyperellipticInv := by rw [h1, one_mul]

/-- The hyperelliptic involution belongs to the center of `GenusTwoMCG`. -/
theorem hyperellipticInv_mem_center : hyperellipticInv ∈ Subgroup.center GenusTwoMCG := by
  rw [Subgroup.mem_center_iff]
  intro g
  refine tau_induction_on (p := fun g ↦ g * hyperellipticInv = hyperellipticInv * g) g
    (fun j ↦ (hyperellipticInv_mul_tau j).symm) (by simp)
    (fun x y hx hy ↦ by rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc])
    (fun x hx ↦ by
      calc x⁻¹ * hyperellipticInv = x⁻¹ * (hyperellipticInv * x) * x⁻¹ := by group
        _ = x⁻¹ * (x * hyperellipticInv) * x⁻¹ := by rw [← hx]
        _ = hyperellipticInv * x⁻¹ := by group)

/-- The hyperelliptic involution commutes with every element of `GenusTwoMCG`. -/
theorem hyperellipticInv_mul_comm (g : GenusTwoMCG) :
    hyperellipticInv * g = g * hyperellipticInv :=
  (Subgroup.mem_center_iff.mp hyperellipticInv_mem_center g).symm

/-- The hyperelliptic involution satisfies `I² = 1`. -/
@[simp]
theorem hyperellipticInv_sq : hyperellipticInv ^ 2 = 1 := by
  have h := ofBraid_eq_one_of_mem_relators (mem_birmanHildenRelators.mpr (Or.inl rfl))
  rwa [map_pow, ofBraid_braidHyperellipticInv] at h

/-- The hyperelliptic involution is self-inverse. -/
@[simp]
theorem hyperellipticInv_inv : hyperellipticInv⁻¹ = hyperellipticInv := by
  rw [inv_eq_iff_mul_eq_one, ← sq, hyperellipticInv_sq]

/-- The periodic element `ζ = τ₁ τ₂ τ₃ τ₄ τ₅` satisfies `ζ⁶ = 1`. -/
@[simp]
theorem zeta_pow_six : zeta ^ 6 = 1 := by
  have h := ofBraid_eq_one_of_mem_relators (mem_birmanHildenRelators.mpr (Or.inr (Or.inl rfl)))
  rwa [map_pow, ofBraid_braidZeta] at h

namespace GenusTwoMCG

/-- Universal property of the Birman–Hilden presentation of `GenusTwoMCG`. -/
def lift {G : Type*} [Group G] (f : Fin 5 → G)
    (hcomm : ∀ {i j : Fin 5}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → f i * f j = f j * f i)
    (hbraid : ∀ {i j : Fin 5},
      (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i → f i * f j * f i = f j * f i * f j)
    (hIcomm : ∀ j : Fin 5,
      (f 0 * f 1 * f 2 * f 3 * f 4 ^ 2 * f 3 * f 2 * f 1 * f 0) * f j =
        f j * (f 0 * f 1 * f 2 * f 3 * f 4 ^ 2 * f 3 * f 2 * f 1 * f 0))
    (hIsq : (f 0 * f 1 * f 2 * f 3 * f 4 ^ 2 * f 3 * f 2 * f 1 * f 0) ^ 2 = 1)
    (hzeta : (f 0 * f 1 * f 2 * f 3 * f 4) ^ 6 = 1) :
    GenusTwoMCG →* G :=
  QuotientGroup.lift birmanHildenSubgroup (BraidGroup.lift f hcomm hbraid) <| by
    rw [birmanHildenSubgroup_def]
    refine Subgroup.normalClosure_le_normal fun r hr ↦ ?_
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    rcases mem_birmanHildenRelators.mp hr with rfl | rfl | ⟨j, rfl⟩
    · simp only [braidHyperellipticInv_def, map_pow, map_mul, BraidGroup.lift_sigma]
      exact hIsq
    · simp only [braidZeta_def, map_pow, map_mul, BraidGroup.lift_sigma]
      exact hzeta
    · simp only [braidHyperellipticInv_def, map_mul, map_inv, map_pow, BraidGroup.lift_sigma]
      rw [hIcomm j]
      group

/-- Evaluation of `GenusTwoMCG.lift` on the five Dehn twist generators. -/
@[simp]
theorem lift_tau {G : Type*} [Group G] (f : Fin 5 → G) (hcomm) (hbraid) (hIcomm) (hIsq) (hzeta)
    (i : Fin 5) :
    lift f hcomm hbraid hIcomm hIsq hzeta (tau i) = f i := by
  rw [tau_def, ofBraid_def, lift, QuotientGroup.mk'_apply, QuotientGroup.lift_mk',
    BraidGroup.lift_sigma]

/-- Two homomorphisms out of `GenusTwoMCG` are equal if they agree on all five Dehn twists. -/
theorem hom_ext {G : Type*} [Group G] {φ ψ : GenusTwoMCG →* G}
    (h : ∀ i : Fin 5, φ (tau i) = ψ (tau i)) : φ = ψ :=
  DFunLike.ext φ ψ fun g ↦
    tau_induction_on (p := fun g ↦ φ g = ψ g) g h (by rw [map_one, map_one])
      (fun _ _ hx hy ↦ by rw [map_mul, map_mul, hx, hy])
      (fun _ hx ↦ by rw [map_inv, map_inv, hx])

private theorem transposition_I_eq_one :
    BraidGroup.transposition (n := 6) 0 * BraidGroup.transposition (n := 6) 1 *
      BraidGroup.transposition (n := 6) 2 * BraidGroup.transposition (n := 6) 3 *
      BraidGroup.transposition (n := 6) 4 ^ 2 * BraidGroup.transposition (n := 6) 3 *
      BraidGroup.transposition (n := 6) 2 * BraidGroup.transposition (n := 6) 1 *
      BraidGroup.transposition (n := 6) 0 = 1 := by
  simp only [sq, BraidGroup.transposition_mul_self, mul_one]
  simp only [BraidGroup.mul_transposition_mul_self, BraidGroup.transposition_mul_self]

private theorem transposition_zeta_pow_six :
    (BraidGroup.transposition (n := 6) 0 * BraidGroup.transposition (n := 6) 1 *
      BraidGroup.transposition (n := 6) 2 * BraidGroup.transposition (n := 6) 3 *
      BraidGroup.transposition (n := 6) 4) ^ 6 = 1 := by
  let c : Equiv.Perm (Fin 6) :=
    BraidGroup.transposition (n := 6) 0 * BraidGroup.transposition (n := 6) 1 *
      BraidGroup.transposition (n := 6) 2 * BraidGroup.transposition (n := 6) 3 *
      BraidGroup.transposition (n := 6) 4
  have hc : ∀ k : Fin 6, c k = k + 1 := by
    intro k
    simp only [c, BraidGroup.transposition_eq_swap_castSucc_succ, Equiv.Perm.mul_apply]
    fin_cases k <;> decide
  have hc6 : c ^ 6 = c * c * c * c * c * c := by
    rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_succ, pow_one]
  change c ^ 6 = 1
  rw [hc6]
  ext k
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hc]
  fin_cases k <;> decide

/-- The Birman–Hilden homomorphism `M_2 →* S_6` recording the permutation action on the six
Weierstrass points of a genus-2 curve, witnessing non-degeneracy of `GenusTwoMCG`. -/
def toPerm : GenusTwoMCG →* Equiv.Perm (Fin 6) :=
  lift (BraidGroup.transposition (n := 6))
    (fun h ↦ BraidGroup.transposition_mul_transposition_comm (n := 6) h)
    (fun h ↦ BraidGroup.transposition_braid (n := 6) h)
    (fun _ ↦ by rw [transposition_I_eq_one, one_mul, mul_one])
    (by rw [transposition_I_eq_one, one_pow])
    transposition_zeta_pow_six

/-- `toPerm` sends each Dehn twist `tau i` to the adjacent transposition of Weierstrass points. -/
@[simp]
theorem toPerm_tau (i : Fin 5) : toPerm (tau i) = BraidGroup.transposition (n := 6) i := by
  simp only [toPerm, lift_tau]

/-- Every Dehn twist generator `tau i` is nontrivial in `GenusTwoMCG`. -/
theorem tau_ne_one (i : Fin 5) : tau i ≠ 1 := by
  intro h
  have hperm := congrArg (fun g ↦ toPerm g (BraidGroup.strand (n := 6) i)) h
  rw [toPerm_tau, map_one, Equiv.Perm.coe_one, id_eq, BraidGroup.transposition_apply_strand]
    at hperm
  exact BraidGroup.strand_ne_strandSucc (n := 6) i hperm.symm

/-- Adjacent Dehn twists do not commute, so `GenusTwoMCG` is nonabelian. -/
theorem not_commute_tau_succ {i j : Fin 5} (h : (i : ℕ) + 1 = j) :
    tau i * tau j ≠ tau j * tau i := by
  intro hcomm
  have hperm := congrArg (fun g ↦ toPerm g (BraidGroup.strand (n := 6) i)) hcomm
  simp only [map_mul, toPerm_tau, Equiv.Perm.coe_mul, Function.comp_apply] at hperm
  have hji := BraidGroup.strand_eq_strandSucc_of_succ (n := 6) h
  have hlt : BraidGroup.strand (n := 6) i ≠ BraidGroup.strand (n := 6) j := by
    rw [hji]; exact BraidGroup.strand_ne_strandSucc (n := 6) i
  have hlt2 := BraidGroup.strand_ne_strandSucc_of_succ (n := 6) h
  rw [BraidGroup.transposition_eq_swap, BraidGroup.transposition_eq_swap,
    Equiv.swap_apply_of_ne_of_ne hlt hlt2, Equiv.swap_apply_left,
    ← hji, Equiv.swap_apply_left] at hperm
  exact BraidGroup.strand_ne_strandSucc (n := 6) j hperm

end GenusTwoMCG

/-! ### Named Special Elements and Parabolic Range Words -/

/-- The order-10 periodic mapping class `η = τ₁ τ₂ τ₃ τ₄`. -/
def eta : GenusTwoMCG := tau1 * tau2 * tau3 * tau4
/-- Defining formula for `eta`. -/
theorem eta_def : eta = tau1 * tau2 * tau3 * tau4 := (rfl)
/-- Relation `ζ = η τ₅`. -/
theorem zeta_eq_eta_mul_tau5 : zeta = eta * tau5 := (rfl)

/-- The order-8 periodic mapping class `ε = τ₁² τ₂ τ₃ τ₄`. -/
def eps : GenusTwoMCG := tau1 ^ 2 * tau2 * tau3 * tau4
/-- Defining formula for `eps`. -/
theorem eps_def : eps = tau1 ^ 2 * tau2 * tau3 * tau4 := (rfl)
/-- Relation `ε = τ₁ η`. -/
theorem eps_eq_tau1_mul_eta : eps = tau1 * eta := by rw [eps_def, eta_def, sq]; group

/-- The order-6 periodic mapping class `φ₄ = τ₁ τ₂ τ₄⁻¹ τ₅⁻¹`. -/
def phi4 : GenusTwoMCG := tau1 * tau2 * tau4⁻¹ * tau5⁻¹
/-- Defining formula for `phi4`. -/
theorem phi4_def : phi4 = tau1 * tau2 * tau4⁻¹ * tau5⁻¹ := (rfl)

/-- The separating Dehn twist `σ = (τ₁ τ₂)⁶`. -/
def sepTwist : GenusTwoMCG := (tau1 * tau2) ^ 6
/-- Defining formula for `sepTwist`. -/
theorem sepTwist_def : sepTwist = (tau1 * tau2) ^ 6 := (rfl)

/-- The reversed hyperelliptic involution word `Ĩ = τ₅ τ₄ τ₃ τ₂ τ₁² τ₂ τ₃ τ₄ τ₅`. -/
def hyperellipticInvAlt : GenusTwoMCG :=
  tau5 * tau4 * tau3 * tau2 * tau1 ^ 2 * tau2 * tau3 * tau4 * tau5
/-- Defining formula for `hyperellipticInvAlt`. -/
theorem hyperellipticInvAlt_def :
    hyperellipticInvAlt = tau5 * tau4 * tau3 * tau2 * tau1 ^ 2 * tau2 * tau3 * tau4 * tau5 :=
  (rfl)

/-- The increasing parabolic product `ζ_{a,b} = ∏_{k=a}^b τ_k` (`1` when `b < a`). -/
def zetaRange (a b : ℕ) : GenusTwoMCG :=
  (((List.finRange 5).filter fun k : Fin 5 ↦ a ≤ k.val ∧ k.val ≤ b).map tau).prod

/-- Defining formula for `zetaRange`. -/
theorem zetaRange_def (a b : ℕ) :
    zetaRange a b =
      (((List.finRange 5).filter fun k : Fin 5 ↦ a ≤ k.val ∧ k.val ≤ b).map tau).prod :=
  (rfl)

private theorem filter_finRange_succ_right (n a b : ℕ) (hab : a ≤ b + 1) (hb : b + 1 < n) :
    ((List.finRange n).filter fun k : Fin n ↦ a ≤ k.val ∧ k.val ≤ b + 1) =
      ((List.finRange n).filter fun k : Fin n ↦ a ≤ k.val ∧ k.val ≤ b) ++ [⟨b + 1, hb⟩] := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.finRange_succ_last, List.filter_append, List.filter_append, List.filter_map,
      List.filter_map]
    by_cases hbm : b + 1 = m
    · subst hbm
      have heq :
          ((fun k : Fin (b + 1 + 1) ↦ decide (a ≤ k.val ∧ k.val ≤ b + 1)) ∘ Fin.castSucc) =
          ((fun k : Fin (b + 1 + 1) ↦ decide (a ≤ k.val ∧ k.val ≤ b)) ∘ Fin.castSucc) := by
        funext k; have := k.isLt; simp only [Function.comp_apply, Fin.val_castSucc]
        congr 1; apply propext; omega
      have hfin : (⟨b + 1, hb⟩ : Fin (b + 1 + 1)) = Fin.last (b + 1) := Fin.ext rfl
      rw [heq, hfin]
      simp [hab]
    · have h1 := ih (by omega)
      have hlast1 : ¬ (a ≤ m ∧ m ≤ b + 1) := by omega
      have hlast2 : ¬ (a ≤ m ∧ m ≤ b) := by omega
      have hcast : (⟨b + 1, hb⟩ : Fin (m + 1)) = (⟨b + 1, by omega⟩ : Fin m).castSucc :=
        Fin.ext rfl
      have hcomp : ∀ c : ℕ,
          ((fun k : Fin (m + 1) ↦ decide (a ≤ k.val ∧ k.val ≤ c)) ∘ Fin.castSucc) =
          (fun k : Fin m ↦ decide (a ≤ k.val ∧ k.val ≤ c)) := fun _ ↦ rfl
      rw [hcomp (b + 1), hcomp b, h1, List.map_append, List.map_singleton, ← hcast]
      simp [hlast1, hlast2]

/-- `zetaRange a b = 1` whenever `b < a`. -/
theorem zetaRange_eq_one_of_lt {a b : ℕ} (h : b < a) : zetaRange a b = 1 := by
  rw [zetaRange_def]
  have hf : ((List.finRange 5).filter fun k : Fin 5 ↦ a ≤ k.val ∧ k.val ≤ b) = [] := by
    rw [List.filter_eq_nil_iff]
    intro k _; simp only [decide_eq_true_eq, not_and, not_le]; omega
  rw [hf, List.map_nil, List.prod_nil]

/-- Right extension of a range product: `ζ_{a, b + 1} = ζ_{a, b} * τ_{b + 1}`. -/
theorem zetaRange_succ_right {a b : ℕ} (hab : a ≤ b + 1) (hb : b + 1 < 5) :
    zetaRange a (b + 1) = zetaRange a b * tau ⟨b + 1, hb⟩ := by
  rw [zetaRange_def, zetaRange_def, filter_finRange_succ_right 5 a b hab hb,
    List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]

/-- `zetaRange a a = tau ⟨a, ha⟩` for `a < 5`. -/
theorem zetaRange_self {a : ℕ} (ha : a < 5) : zetaRange a a = tau ⟨a, ha⟩ := by
  cases a with
  | zero =>
    rw [zetaRange_def]
    have hf : ((List.finRange 5).filter fun k : Fin 5 ↦ 0 ≤ k.val ∧ k.val ≤ 0) = [0] := by decide
    rw [hf, List.map_singleton, List.prod_singleton]
    rfl
  | succ m =>
    rw [zetaRange_succ_right le_rfl ha, zetaRange_eq_one_of_lt (Nat.lt_succ_self m), one_mul]

/-- Splitting a range product at an interior point `c`: `ζ_{a, b} = ζ_{a, c} * ζ_{c + 1, b}`. -/
theorem zetaRange_split {a b c : ℕ} (hac : a ≤ c + 1) (hcb : c ≤ b) (hb : b < 5) :
    zetaRange a b = zetaRange a c * zetaRange (c + 1) b := by
  induction b with
  | zero =>
    have hc : c = 0 := by omega
    subst hc
    rw [zetaRange_eq_one_of_lt (a := 1) (b := 0) (by omega), mul_one]
  | succ b ih =>
    by_cases hcb' : c ≤ b
    · rw [zetaRange_succ_right (by omega) hb,
        zetaRange_succ_right (by omega) hb, ih hcb' (by omega), mul_assoc]
    · have hc : c = b + 1 := by omega
      subst hc
      rw [zetaRange_eq_one_of_lt (a := b + 1 + 1) (b := b + 1) (by omega), mul_one]

/-- `zetaRange 0 4 = zeta`. -/
@[simp]
theorem zetaRange_zero_four : zetaRange 0 4 = zeta := by
  rw [zetaRange_succ_right (by omega) (by omega), zetaRange_succ_right (by omega) (by omega),
    zetaRange_succ_right (by omega) (by omega), zetaRange_succ_right (by omega) (by omega),
    zetaRange_self (by omega), zeta_def, tau1_def, tau2_def, tau3_def, tau4_def, tau5_def]
  rfl

/-- `zetaRange 0 3 = eta`. -/
@[simp]
theorem zetaRange_zero_three : zetaRange 0 3 = eta := by
  rw [zetaRange_succ_right (by omega) (by omega), zetaRange_succ_right (by omega) (by omega),
    zetaRange_succ_right (by omega) (by omega), zetaRange_self (by omega), eta_def, tau1_def,
    tau2_def, tau3_def, tau4_def]
  rfl

/-- The Garside half-twist `η_{a,b} = ∏_{c=0}^{b-a} ζ_{a, b-c}` (`1` when `b < a`). -/
def halfTwist (a b : ℕ) : GenusTwoMCG :=
  if a ≤ b then ((List.range (b - a + 1)).map fun c ↦ zetaRange a (b - c)).prod else 1

/-- Defining formula for `halfTwist`. -/
theorem halfTwist_def (a b : ℕ) :
    halfTwist a b =
      if a ≤ b then ((List.range (b - a + 1)).map fun c ↦ zetaRange a (b - c)).prod else 1 :=
  (rfl)

/-- `halfTwist a a = zetaRange a a`. -/
theorem halfTwist_self (a : ℕ) : halfTwist a a = zetaRange a a := by
  rw [halfTwist_def]; simp

/-- Inductive recurrence `η_{a, b + 1} = ζ_{a, b + 1} * η_{a, b}` for `a ≤ b`. -/
theorem halfTwist_succ {a b : ℕ} (hab : a ≤ b) :
    halfTwist a (b + 1) = zetaRange a (b + 1) * halfTwist a b := by
  have hab' : a ≤ b + 1 := by omega
  rw [halfTwist_def, halfTwist_def, ite_eq_left_iff.mpr (fun h ↦ absurd hab' h),
    ite_eq_left_iff.mpr (fun h ↦ absurd hab h)]
  have hlen : b + 1 - a + 1 = (b - a + 1) + 1 := by omega
  rw [hlen, List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map, Nat.sub_zero]
  congr 2
  refine List.map_congr_left fun c _ ↦ ?_
  simp only [Function.comp_apply, Nat.succ_sub_succ]

/-! ### Hurwitz Equivalence and Global Conjugacy -/

/-- A single elementary Hurwitz move (forward or inverse) on a factorization list in a group `G`,
replacing adjacent entries `a, b` by `(a * b * a⁻¹), a` or `b, (b⁻¹ * a * b)`. -/
inductive HurwitzStep {G : Type*} [Group G] : List G → List G → Prop
  /-- Forward Hurwitz move `pre ++ a :: b :: suf ↦ pre ++ (a * b * a⁻¹) :: a :: suf`. -/
  | left (pre suf : List G) (a b : G) :
      HurwitzStep (pre ++ a :: b :: suf) (pre ++ (a * b * a⁻¹) :: a :: suf)
  /-- Inverse Hurwitz move `pre ++ a :: b :: suf ↦ pre ++ b :: (b⁻¹ * a * b) :: suf`. -/
  | right (pre suf : List G) (a b : G) :
      HurwitzStep (pre ++ a :: b :: suf) (pre ++ b :: (b⁻¹ * a * b) :: suf)

/-- Symmetry of single Hurwitz steps. -/
theorem HurwitzStep.symm {G : Type*} [Group G] {l₁ l₂ : List G} (h : HurwitzStep l₁ l₂) :
    HurwitzStep l₂ l₁ := by
  cases h with
  | left pre suf a b =>
    have heq : a⁻¹ * (a * b * a⁻¹) * a = b := by group
    simpa only [heq] using HurwitzStep.right pre suf (a * b * a⁻¹) a
  | right pre suf a b =>
    have heq : b * (b⁻¹ * a * b) * b⁻¹ = a := by group
    simpa only [heq] using HurwitzStep.left pre suf b (b⁻¹ * a * b)

/-- A single Hurwitz step preserves the ordered product of a factorization. -/
theorem HurwitzStep.prod_eq {G : Type*} [Group G] {l₁ l₂ : List G} (h : HurwitzStep l₁ l₂) :
    l₁.prod = l₂.prod := by
  cases h <;> simp only [List.prod_append, List.prod_cons] <;> group

/-- A single Hurwitz step preserves the length of a factorization. -/
theorem HurwitzStep.length_eq {G : Type*} [Group G] {l₁ l₂ : List G} (h : HurwitzStep l₁ l₂) :
    l₁.length = l₂.length := by
  cases h <;> simp

/-- A single Hurwitz step preserves membership of every entry in the conjugacy classes of `S`. -/
theorem HurwitzStep.preserves_conjugacyClass {G : Type*} [Group G] {S : Set G}
    {l₁ l₂ : List G} (h : HurwitzStep l₁ l₂) (hS : ∀ x ∈ l₁, ∃ s ∈ S, IsConj s x) :
    ∀ y ∈ l₂, ∃ s ∈ S, IsConj s y := by
  cases h with
  | left pre suf a b =>
    intro y hy
    simp only [List.mem_append, List.mem_cons] at hy
    rcases hy with hpre | rfl | rfl | hsuf
    · exact hS y (by simp [hpre])
    · obtain ⟨s, hs, hconj⟩ := hS b (by simp)
      exact ⟨s, hs, hconj.trans (isConj_iff.mpr ⟨a, rfl⟩)⟩
    · exact hS y (by simp)
    · exact hS y (by simp [hsuf])
  | right pre suf a b =>
    intro y hy
    simp only [List.mem_append, List.mem_cons] at hy
    rcases hy with hpre | rfl | rfl | hsuf
    · exact hS y (by simp [hpre])
    · exact hS y (by simp)
    · obtain ⟨s, hs, hconj⟩ := hS a (by simp)
      exact ⟨s, hs, hconj.trans (isConj_iff.mpr ⟨b⁻¹, by simp⟩)⟩
    · exact hS y (by simp [hsuf])

/-- Hurwitz equivalence on factorizations in a group `G`, generated by elementary Hurwitz moves. -/
def HurwitzEquiv {G : Type*} [Group G] : List G → List G → Prop :=
  Relation.EqvGen HurwitzStep

/-- Defining formula for `HurwitzEquiv`. -/
theorem hurwitzEquiv_def {G : Type*} [Group G] :
    (HurwitzEquiv : List G → List G → Prop) = Relation.EqvGen HurwitzStep := (rfl)

/-- Reflexivity of `HurwitzEquiv`. -/
theorem HurwitzEquiv.refl {G : Type*} [Group G] (l : List G) : HurwitzEquiv l l :=
  Relation.EqvGen.refl l

/-- Symmetry of `HurwitzEquiv`. -/
theorem HurwitzEquiv.symm {G : Type*} [Group G] {l₁ l₂ : List G} (h : HurwitzEquiv l₁ l₂) :
    HurwitzEquiv l₂ l₁ :=
  Relation.EqvGen.symm _ _ h

/-- Transitivity of `HurwitzEquiv`. -/
theorem HurwitzEquiv.trans {G : Type*} [Group G] {l₁ l₂ l₃ : List G}
    (h₁ : HurwitzEquiv l₁ l₂) (h₂ : HurwitzEquiv l₂ l₃) : HurwitzEquiv l₁ l₃ :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

/-- A single `HurwitzStep` induces a `HurwitzEquiv`. -/
theorem HurwitzEquiv.of_step {G : Type*} [Group G] {l₁ l₂ : List G} (h : HurwitzStep l₁ l₂) :
    HurwitzEquiv l₁ l₂ :=
  Relation.EqvGen.rel _ _ h

/-- Hurwitz equivalence preserves the ordered product. -/
theorem HurwitzEquiv.prod_eq {G : Type*} [Group G] {l₁ l₂ : List G} (h : HurwitzEquiv l₁ l₂) :
    l₁.prod = l₂.prod := by
  induction h with
  | rel _ _ hstep => exact hstep.prod_eq
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Hurwitz equivalence preserves the length of a factorization. -/
theorem HurwitzEquiv.length_eq {G : Type*} [Group G] {l₁ l₂ : List G} (h : HurwitzEquiv l₁ l₂) :
    l₁.length = l₂.length := by
  induction h with
  | rel _ _ hstep => exact hstep.length_eq
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Hurwitz equivalence preserves membership of every entry in the conjugacy classes of `S`. -/
theorem HurwitzEquiv.preserves_conjugacyClass {G : Type*} [Group G] {S : Set G}
    {l₁ l₂ : List G} (h : HurwitzEquiv l₁ l₂) :
    (∀ x ∈ l₁, ∃ s ∈ S, IsConj s x) ↔ (∀ y ∈ l₂, ∃ s ∈ S, IsConj s y) := by
  induction h with
  | rel _ _ hstep => exact ⟨hstep.preserves_conjugacyClass, hstep.symm.preserves_conjugacyClass⟩
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Global conjugation of every entry of a factorization list by `φ`. -/
def globalConj {G : Type*} [Group G] (φ : G) (l : List G) : List G :=
  l.map fun x ↦ φ * x * φ⁻¹

/-- Defining formula for `globalConj`. -/
theorem globalConj_def {G : Type*} [Group G] (φ : G) (l : List G) :
    globalConj φ l = l.map fun x ↦ φ * x * φ⁻¹ := (rfl)

/-- Global conjugation preserves the length of a factorization. -/
@[simp]
theorem globalConj_length {G : Type*} [Group G] (φ : G) (l : List G) :
    (globalConj φ l).length = l.length := by
  rw [globalConj_def, List.length_map]

/-- The product of a globally conjugated factorization is the conjugate of the product. -/
theorem globalConj_prod {G : Type*} [Group G] (φ : G) (l : List G) :
    (globalConj φ l).prod = φ * l.prod * φ⁻¹ := by
  rw [globalConj_def]
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.prod_cons, ih]; group

/-- Global conjugation preserves generator conjugacy classes. -/
theorem globalConj_preserves_conjugacyClass {G : Type*} [Group G] {S : Set G} (φ : G)
    {l : List G} (hS : ∀ x ∈ l, ∃ s ∈ S, IsConj s x) :
    ∀ y ∈ globalConj φ l, ∃ s ∈ S, IsConj s y := by
  rw [globalConj_def]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  obtain ⟨s, hs, hconj⟩ := hS x hx
  exact ⟨s, hs, hconj.trans (isConj_iff.mpr ⟨φ, rfl⟩)⟩

/-! ### Fundamental Shift Relation and Conjugation Transformations (Section 3.3) -/

private theorem tau_comm_zetaRange {a b : ℕ} {i : Fin 5}
    (h : (i : ℕ) + 1 < a ∨ b + 1 < (i : ℕ)) :
    Commute (tau i) (zetaRange a b) := by
  rw [zetaRange_def]
  refine Commute.list_prod_right _ _ fun g hg ↦ ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
  have hk' := (List.mem_filter.mp hk).2
  simp only [decide_eq_true_eq] at hk'
  exact tau_comm (by omega)

private theorem zetaRange_split_pair {a b k : ℕ} (hak : a ≤ k) (hkb : k + 1 ≤ b) (hb : b < 5) :
    ∃ L R : GenusTwoMCG,
      zetaRange a b = L * tau ⟨k, by omega⟩ * tau ⟨k + 1, by omega⟩ * R ∧
        Commute (tau ⟨k + 1, by omega⟩) L ∧ Commute (tau ⟨k, by omega⟩) R := by
  have h1 := zetaRange_split (a := a) (b := b) (c := k + 1) (by omega) hkb hb
  have h2 := zetaRange_succ_right (a := a) (b := k) (by omega) (by omega)
  have hR : Commute (tau ⟨k, by omega⟩) (zetaRange (k + 2) b) :=
    tau_comm_zetaRange (Or.inl (by simp))
  cases k with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    refine ⟨1, zetaRange 2 b, ?_, Commute.one_right _, hR⟩
    rw [h1, h2, zetaRange_self (by omega), one_mul]
  | succ m =>
    have h3 := zetaRange_succ_right (a := a) (b := m) (by omega) (by omega)
    refine ⟨zetaRange a m, zetaRange (m + 3) b, ?_, tau_comm_zetaRange (Or.inr (by simp)), hR⟩
    rw [h1, h2, h3]

/-- Fundamental shift relation (Eq. `fundamental`): for `a < i ≤ b < 5`,
`τ_i ζ_{a,b} = ζ_{a,b} τ_{i - 1}`. -/
theorem tau_mul_zetaRange {a b i : ℕ} (hai : a < i) (hib : i ≤ b) (hb : b < 5) :
    tau ⟨i, by omega⟩ * zetaRange a b = zetaRange a b * tau ⟨i - 1, by omega⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  obtain ⟨L, R, hsplit, hL, hR⟩ := zetaRange_split_pair (a := a) (b := b) (k := k)
    (by omega) hib hb
  simp only [Nat.add_sub_cancel]
  rw [hsplit]
  calc tau ⟨k + 1, by omega⟩ * (L * tau ⟨k, by omega⟩ * tau ⟨k + 1, by omega⟩ * R)
      = (tau ⟨k + 1, by omega⟩ * L) * (tau ⟨k, by omega⟩ * tau ⟨k + 1, by omega⟩ * R) := by group
    _ = L * (tau ⟨k + 1, by omega⟩ * tau ⟨k, by omega⟩ * tau ⟨k + 1, by omega⟩) * R := by
        rw [hL.eq]; group
    _ = L * tau ⟨k, by omega⟩ * tau ⟨k + 1, by omega⟩ * (tau ⟨k, by omega⟩ * R) := by
        rw [tau_braid (Or.inr rfl)]; group
    _ = L * tau ⟨k, by omega⟩ * tau ⟨k + 1, by omega⟩ * R * tau ⟨k, by omega⟩ := by
        rw [hR.eq]; group

/-- Conjugation 1 (disjoint case): `ζ_{a,b}` fixes `τ_i` when `i < a - 1` or `i > b + 1`. -/
theorem conj_zetaRange_tau_disjoint {a b : ℕ} {i : Fin 5}
    (h : (i : ℕ) + 1 < a ∨ b + 1 < (i : ℕ)) :
    zetaRange a b * tau i * (zetaRange a b)⁻¹ = tau i := by
  rw [(tau_comm_zetaRange h).symm.eq]; group

/-- Conjugation 1 (shift case): for `a ≤ i < b < 5`, `C(ζ_{a,b})(τ_i) = τ_{i + 1}`. -/
theorem conj_zetaRange_tau {a b : ℕ} {i : Fin 5} (ha : a ≤ i) (hi : (i : ℕ) < b) (hb : b < 5) :
    zetaRange a b * tau i * (zetaRange a b)⁻¹ = tau ⟨(i : ℕ) + 1, by omega⟩ := by
  have hshift := tau_mul_zetaRange (a := a) (b := b) (i := (i : ℕ) + 1) (by omega) (by omega) hb
  have hfin : (⟨(i : ℕ) + 1 - 1, by omega⟩ : Fin 5) = i := Fin.ext (by simp)
  rw [hfin] at hshift
  rw [← hshift]; group

private theorem zetaRange_sq_aux (a : ℕ) : ∀ d : ℕ, (hd : a + d + 1 < 5) →
    zetaRange a (a + d + 1) ^ 2 =
      tau ⟨a, by omega⟩ * zetaRange a (a + d + 1) * zetaRange a (a + d)
  | 0, hd => by
    simp only [Nat.add_zero]
    rw [zetaRange_succ_right (by omega) hd, zetaRange_self (by omega)]
    calc (tau ⟨a, by omega⟩ * tau ⟨a + 1, hd⟩) ^ 2
        = tau ⟨a, by omega⟩ * (tau ⟨a + 1, hd⟩ * tau ⟨a, by omega⟩ * tau ⟨a + 1, hd⟩) := by
          rw [sq]; group
      _ = tau ⟨a, by omega⟩ * (tau ⟨a, by omega⟩ * tau ⟨a + 1, hd⟩) * tau ⟨a, by omega⟩ := by
          rw [tau_braid (Or.inr rfl)]; group
  | d + 1, hd => by
    have hih := zetaRange_sq_aux a d (by omega)
    have hcomm : Commute (tau ⟨a + d + 2, hd⟩) (zetaRange a (a + d)) :=
      tau_comm_zetaRange (Or.inr (by simp))
    have hz2 : zetaRange a (a + d + 2) = zetaRange a (a + d + 1) * tau ⟨a + d + 2, hd⟩ :=
      zetaRange_succ_right (by omega) hd
    have hz1 : zetaRange a (a + d + 1) = zetaRange a (a + d) * tau ⟨a + d + 1, by omega⟩ :=
      zetaRange_succ_right (by omega) (by omega)
    have hidx : a + (d + 1) + 1 = a + d + 2 := by omega
    have hidx' : a + (d + 1) = a + d + 1 := by omega
    rw [hidx, hidx']
    calc zetaRange a (a + d + 2) ^ 2
        = zetaRange a (a + d + 1) * (tau ⟨a + d + 2, hd⟩ * zetaRange a (a + d)) *
            tau ⟨a + d + 1, by omega⟩ * tau ⟨a + d + 2, hd⟩ := by
          rw [sq, hz2]; nth_rw 2 [hz1]; group
      _ = zetaRange a (a + d + 1) * zetaRange a (a + d) *
            (tau ⟨a + d + 2, hd⟩ * tau ⟨a + d + 1, by omega⟩ * tau ⟨a + d + 2, hd⟩) := by
          rw [hcomm.eq]; group
      _ = zetaRange a (a + d + 1) ^ 2 * tau ⟨a + d + 2, hd⟩ * tau ⟨a + d + 1, by omega⟩ := by
          rw [tau_braid (Or.inr rfl), sq, hz1]; group
      _ = tau ⟨a, by omega⟩ * zetaRange a (a + d + 1) *
            (zetaRange a (a + d) * tau ⟨a + d + 2, hd⟩) * tau ⟨a + d + 1, by omega⟩ := by
          rw [hih]; group
      _ = tau ⟨a, by omega⟩ * zetaRange a (a + d + 2) * zetaRange a (a + d + 1) := by
          rw [← hcomm.eq, hz2, hz1]; group

/-- Parabolic square identity: for `a < b < 5`, `ζ_{a,b}² = τ_a ζ_{a,b} ζ_{a, b - 1}`. -/
theorem zetaRange_sq {a b : ℕ} (hab : a < b) (hb : b < 5) :
    zetaRange a b ^ 2 = tau ⟨a, by omega⟩ * zetaRange a b * zetaRange a (b - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d + 1 := ⟨b - a - 1, by omega⟩
  simpa only [Nat.add_sub_cancel] using zetaRange_sq_aux a d hb

/-- Conjugation 3: for `a ≤ b < 5`, `C(ζ_{a,b}²)(τ_b) = τ_a`. -/
theorem conj_zetaRange_sq_tau_right {a b : ℕ} (hab : a ≤ b) (hb : b < 5) :
    zetaRange a b ^ 2 * tau ⟨b, hb⟩ * (zetaRange a b ^ 2)⁻¹ = tau ⟨a, by omega⟩ := by
  by_cases hlt : a < b
  · have hsucc : zetaRange a (b - 1) * tau ⟨b, hb⟩ = zetaRange a b := by
      have h := zetaRange_succ_right (a := a) (b := b - 1) (by omega) (by omega)
      have hb1 : b - 1 + 1 = b := by omega
      simpa only [hb1] using h.symm
    have hmul : zetaRange a b ^ 2 * tau ⟨b, hb⟩ = tau ⟨a, by omega⟩ * zetaRange a b ^ 2 := by
      calc zetaRange a b ^ 2 * tau ⟨b, hb⟩
          = tau ⟨a, by omega⟩ * zetaRange a b * (zetaRange a (b - 1) * tau ⟨b, hb⟩) := by
            rw [zetaRange_sq hlt hb]; group
        _ = tau ⟨a, by omega⟩ * zetaRange a b ^ 2 := by rw [hsucc, sq]; group
    rw [hmul]; group
  · have heq : a = b := by omega
    subst heq
    rw [zetaRange_self hb]; group

private theorem tau_comm_halfTwist {a b : ℕ} {i : Fin 5}
    (h : (i : ℕ) + 1 < a ∨ b + 1 < (i : ℕ)) :
    Commute (tau i) (halfTwist a b) := by
  rw [halfTwist_def]
  split_ifs with hab
  · refine Commute.list_prod_right _ _ fun g hg ↦ ?_
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hg
    exact tau_comm_zetaRange (by rcases h with h | h <;> [left; right] <;> omega)
  · exact Commute.one_right _

/-- Conjugation 2 (disjoint case): `η_{a,b}` fixes `τ_i` when `i < a - 1` or `i > b + 1`. -/
theorem conj_halfTwist_tau_disjoint {a b : ℕ} {i : Fin 5}
    (h : (i : ℕ) + 1 < a ∨ b + 1 < (i : ℕ)) :
    halfTwist a b * tau i * (halfTwist a b)⁻¹ = tau i := by
  rw [(tau_comm_halfTwist h).symm.eq]; group

private theorem halfTwist_mul_tau_right {a b : ℕ} (hab : a ≤ b) (hb : b < 5) :
    halfTwist a b * tau ⟨b, hb⟩ = tau ⟨a, by omega⟩ * halfTwist a b := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  match d with
  | 0 =>
    simp only [Nat.add_zero]
    rw [halfTwist_self, zetaRange_self (by omega)]
  | 1 =>
    rw [halfTwist_succ le_rfl, halfTwist_self, zetaRange_succ_right (by omega) hb,
      zetaRange_self (by omega)]
    calc tau ⟨a, by omega⟩ * tau ⟨a + 1, hb⟩ * tau ⟨a, by omega⟩ * tau ⟨a + 1, hb⟩
        = tau ⟨a, by omega⟩ * (tau ⟨a + 1, hb⟩ * tau ⟨a, by omega⟩ * tau ⟨a + 1, hb⟩) := by group
      _ = tau ⟨a, by omega⟩ * (tau ⟨a, by omega⟩ * tau ⟨a + 1, hb⟩ * tau ⟨a, by omega⟩) := by
          rw [tau_braid (Or.inr rfl)]
  | c + 2 =>
    have hcomm : Commute (tau ⟨a + c + 2, hb⟩) (halfTwist a (a + c)) :=
      tau_comm_halfTwist (Or.inr (by simp))
    have hht : halfTwist a (a + c + 2) =
        zetaRange a (a + c + 2) * zetaRange a (a + c + 1) * halfTwist a (a + c) := by
      rw [halfTwist_succ (by omega), halfTwist_succ (by omega), mul_assoc]
    have hz : zetaRange a (a + c + 1) * tau ⟨a + c + 2, hb⟩ = zetaRange a (a + c + 2) :=
      (zetaRange_succ_right (by omega) hb).symm
    have hsq := zetaRange_sq (a := a) (b := a + c + 2) (by omega) hb
    have hsub : a + c + 2 - 1 = a + c + 1 := by omega
    rw [hsub] at hsq
    calc halfTwist a (a + c + 2) * tau ⟨a + c + 2, hb⟩
        = zetaRange a (a + c + 2) * zetaRange a (a + c + 1) *
            (halfTwist a (a + c) * tau ⟨a + c + 2, hb⟩) := by rw [hht]; group
      _ = zetaRange a (a + c + 2) ^ 2 * halfTwist a (a + c) := by
          rw [← hcomm.eq, ← mul_assoc, mul_assoc (zetaRange a (a + c + 2)), hz, sq]
      _ = tau ⟨a, by omega⟩ * halfTwist a (a + c + 2) := by rw [hsq, hht]; group

/-- Conjugation 2 (Eq. `conju`): for `a ≤ i ≤ b < 5`, `C(η_{a,b})(τ_i) = τ_{a + b - i}`. -/
theorem conj_halfTwist_tau {a b : ℕ} {i : Fin 5}
    (ha : a ≤ i) (hi : (i : ℕ) ≤ b) (hb : b < 5) :
    halfTwist a b * tau i * (halfTwist a b)⁻¹ = tau ⟨a + b - i, by omega⟩ := by
  induction b generalizing i with
  | zero =>
    have ha0 : a = 0 := by omega
    have hfin : i = ⟨0, hb⟩ := Fin.ext (by dsimp; omega)
    have hres : (⟨a + 0 - (i : ℕ), by omega⟩ : Fin 5) = ⟨0, hb⟩ := Fin.ext (by dsimp; omega)
    rw [hres, congrArg tau hfin, ha0, halfTwist_self, zetaRange_self hb]; group
  | succ b ih =>
    by_cases hlt : (i : ℕ) ≤ b
    · rw [halfTwist_succ (by omega)]
      have h1 := ih ha hlt (by omega)
      have h2 := conj_zetaRange_tau (a := a) (b := b + 1)
        (i := ⟨a + b - i, by omega⟩) (by simp; omega) (by simp; omega) hb
      calc zetaRange a (b + 1) * halfTwist a b * tau i * (zetaRange a (b + 1) * halfTwist a b)⁻¹
          = zetaRange a (b + 1) * (halfTwist a b * tau i * (halfTwist a b)⁻¹) *
              (zetaRange a (b + 1))⁻¹ := by group
        _ = tau ⟨a + b - i + 1, by omega⟩ := by rw [h1, h2]
        _ = tau ⟨a + (b + 1) - i, by omega⟩ := by congr 1; ext; dsimp; omega
    · have hab : a ≤ b + 1 := by omega
      have hfin : i = ⟨b + 1, hb⟩ := Fin.ext (by dsimp; omega)
      have hres : (⟨a + (b + 1) - (i : ℕ), by omega⟩ : Fin 5) = ⟨a, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hres, congrArg tau hfin, halfTwist_mul_tau_right hab hb]
      group

/-- Full Garside half-twist `η_{0,4}` reverses all five Dehn twists `τ_i ↦ τ_{4 - i}`. -/
theorem conj_halfTwist_full_tau (i : Fin 5) :
    halfTwist 0 4 * tau i * (halfTwist 0 4)⁻¹ = tau i.rev := by
  have h := conj_halfTwist_tau (a := 0) (b := 4) (i := i) (Nat.zero_le _) (by omega) (by omega)
  convert h using 2
  ext; simp only [Fin.val_rev, zero_add]; omega

/-- In `GenusTwoMCG`, the reversed word `Ĩ` equals the hyperelliptic involution `I`. -/
theorem hyperellipticInvAlt_eq_hyperellipticInv : hyperellipticInvAlt = hyperellipticInv := by
  have hconj :
      halfTwist 0 4 * hyperellipticInv * (halfTwist 0 4)⁻¹ = hyperellipticInvAlt := by
    have hconj_mul : ∀ x y : GenusTwoMCG,
        halfTwist 0 4 * (x * y) * (halfTwist 0 4)⁻¹ =
          (halfTwist 0 4 * x * (halfTwist 0 4)⁻¹) * (halfTwist 0 4 * y * (halfTwist 0 4)⁻¹) :=
      fun _ _ ↦ by group
    have hconj_sq : ∀ x : GenusTwoMCG,
        halfTwist 0 4 * x ^ 2 * (halfTwist 0 4)⁻¹ =
          (halfTwist 0 4 * x * (halfTwist 0 4)⁻¹) ^ 2 :=
      fun _ ↦ by rw [sq, sq]; group
    rw [hyperellipticInv_def, hyperellipticInvAlt_def, tau1_def, tau2_def, tau3_def, tau4_def,
      tau5_def]
    simp only [hconj_mul, hconj_sq, conj_halfTwist_full_tau]
    rfl
  rw [← hconj, ← hyperellipticInv_mul_comm]
  group

/-! ### Relations Involving `ζ`, `η`, and `ε` (Section 3.3, Items 2–3) -/

/-- Single-step shift along `ζ`: for `1 ≤ i < 5`, `τ_i ζ = ζ τ_{i - 1}`. -/
theorem tau_mul_zeta_of_gt {i : ℕ} (hi0 : 1 ≤ i) (hi5 : i < 5) :
    tau ⟨i, hi5⟩ * zeta = zeta * tau ⟨i - 1, by omega⟩ := by
  simpa only [zetaRange_zero_four] using
    tau_mul_zetaRange (a := 0) (b := 4) (i := i) (by omega) (by omega) (by omega)

/-- Wrap-around shift `τ₁ ζ² = ζ² τ₅`. -/
theorem tau1_mul_zeta_sq : tau1 * zeta ^ 2 = zeta ^ 2 * tau5 := by
  have s4 : tau 4 * zeta = zeta * tau 3 := tau_mul_zeta_of_gt (i := 4) (by omega) (by omega)
  have s3 : tau 3 * zeta = zeta * tau 2 := tau_mul_zeta_of_gt (i := 3) (by omega) (by omega)
  have s2 : tau 2 * zeta = zeta * tau 1 := tau_mul_zeta_of_gt (i := 2) (by omega) (by omega)
  have s1 : tau 1 * zeta = zeta * tau 0 := tau_mul_zeta_of_gt (i := 1) (by omega) (by omega)
  have h4 : tau5 * zeta ^ 4 = zeta ^ 4 * tau1 := by
    rw [tau5_def, tau1_def]
    calc tau 4 * zeta ^ 4
        = (tau 4 * zeta) * zeta * zeta * zeta := by
          rw [pow_succ, pow_succ, pow_succ, pow_one]; group
      _ = zeta * (tau 3 * zeta) * zeta * zeta := by rw [s4]; group
      _ = zeta * zeta * (tau 2 * zeta) * zeta := by rw [s3]; group
      _ = zeta * zeta * zeta * (tau 1 * zeta) := by rw [s2]; group
      _ = zeta ^ 4 * tau 0 := by rw [s1, pow_succ, pow_succ, pow_succ, pow_one]; group
  have h6l : zeta ^ 6 = zeta ^ 2 * zeta ^ 4 := by rw [← pow_add]
  have h6r : zeta ^ 6 = zeta ^ 4 * zeta ^ 2 := by rw [← pow_add]
  calc tau1 * zeta ^ 2
      = zeta ^ 6 * tau1 * zeta ^ 2 := by rw [zeta_pow_six, one_mul]
    _ = zeta ^ 2 * (zeta ^ 4 * tau1) * zeta ^ 2 := by rw [h6l]; group
    _ = zeta ^ 2 * (tau5 * zeta ^ 4) * zeta ^ 2 := by rw [← h4]
    _ = zeta ^ 2 * tau5 := by rw [mul_assoc (zeta ^ 2), mul_assoc, ← h6r, zeta_pow_six, mul_one]

private theorem tau_mul_zeta_pow_le {i : Fin 5} {k : ℕ} (hk : k ≤ i) :
    tau i * zeta ^ k = zeta ^ k * tau ⟨(i : ℕ) - k, by omega⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := tau_mul_zeta_of_gt (i := (i : ℕ) - k) (by omega) (by omega)
    have hfin : (⟨(i : ℕ) - k - 1, by omega⟩ : Fin 5) = ⟨(i : ℕ) - (k + 1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hfin] at hs
    calc tau i * zeta ^ (k + 1)
        = (tau i * zeta ^ k) * zeta := by rw [pow_succ, mul_assoc]
      _ = zeta ^ k * (tau ⟨(i : ℕ) - k, by omega⟩ * zeta) := by rw [ih (by omega), mul_assoc]
      _ = zeta ^ (k + 1) * tau ⟨(i : ℕ) - (k + 1), by omega⟩ := by
          rw [hs, pow_succ, mul_assoc]

private theorem zeta_pow_mod_six (j : ℕ) : zeta ^ j = zeta ^ (j % 6) := by
  conv_lhs => rw [← Nat.div_add_mod j 6]
  rw [pow_add, pow_mul, zeta_pow_six, one_pow, one_mul]

private theorem tau_mul_zeta_pow_lt6 (i : Fin 5) (k : ℕ) (hk6 : k < 6) (h : (i : ℕ) + 1 ≠ k) :
    tau i * zeta ^ k = zeta ^ k * tau ⟨((i : ℕ) + 1 + 6 - k) % 6 - 1, by omega⟩ := by
  by_cases hki : k ≤ i
  · have hidx : (⟨((i : ℕ) + 1 + 6 - k) % 6 - 1, by omega⟩ : Fin 5) =
        ⟨(i : ℕ) - k, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]
    exact tau_mul_zeta_pow_le hki
  · have h1 := tau_mul_zeta_pow_le (i := i) (k := (i : ℕ)) le_rfl
    have h0 : (⟨(i : ℕ) - (i : ℕ), by omega⟩ : Fin 5) = 0 := Fin.ext (by simp)
    rw [h0, ← tau1_def] at h1
    have h2 : tau5 * zeta ^ (k - ((i : ℕ) + 2)) =
        zeta ^ (k - ((i : ℕ) + 2)) * tau ⟨4 - (k - ((i : ℕ) + 2)), by omega⟩ := by
      have h := tau_mul_zeta_pow_le (i := 4) (k := k - ((i : ℕ) + 2)) (by omega)
      rw [← tau5_def] at h
      exact h
    have hsplit : k = (i : ℕ) + 2 + (k - ((i : ℕ) + 2)) := by omega
    have hzk : zeta ^ (i : ℕ) * zeta ^ 2 * zeta ^ (k - ((i : ℕ) + 2)) = zeta ^ k := by
      conv_rhs => rw [hsplit]
      rw [pow_add, pow_add]
    have hidx : (⟨((i : ℕ) + 1 + 6 - k) % 6 - 1, by omega⟩ : Fin 5) =
        ⟨4 - (k - ((i : ℕ) + 2)), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]
    calc tau i * zeta ^ k
        = (tau i * zeta ^ (i : ℕ)) * zeta ^ 2 * zeta ^ (k - ((i : ℕ) + 2)) := by
          rw [← hzk]; group
      _ = zeta ^ (i : ℕ) * (tau1 * zeta ^ 2) * zeta ^ (k - ((i : ℕ) + 2)) := by rw [h1]; group
      _ = zeta ^ (i : ℕ) * zeta ^ 2 * (tau5 * zeta ^ (k - ((i : ℕ) + 2))) := by
          rw [tau1_mul_zeta_sq]; group
      _ = zeta ^ k * tau ⟨4 - (k - ((i : ℕ) + 2)), by omega⟩ := by
          rw [h2, ← mul_assoc, hzk]

/-- General shift relation (Eq. `eta`, first line): for `i : Fin 5` and `j : ℕ` with
`i + 1 ≠ j % 6`, `τ_i ζ^j = ζ^j τ_{i - j (mod 6)}`. -/
theorem tau_mul_zeta_pow (i : Fin 5) (j : ℕ) (h : (i : ℕ) + 1 ≠ j % 6) :
    tau i * zeta ^ j = zeta ^ j * tau ⟨((i : ℕ) + 1 + 6 - j % 6) % 6 - 1, by omega⟩ := by
  rw [zeta_pow_mod_six j]
  exact tau_mul_zeta_pow_lt6 i (j % 6) (Nat.mod_lt j (by decide)) h

/-- Critical shift relation (Eq. `eta`, second line): `τ_i ζ^{i + 1} = ζ^{i + 2} η⁻¹`. -/
theorem tau_mul_zeta_pow_self (i : Fin 5) :
    tau i * zeta ^ ((i : ℕ) + 1) = zeta ^ ((i : ℕ) + 2) * eta⁻¹ := by
  have hbase : tau1 * zeta = zeta ^ 2 * eta⁻¹ := by
    apply mul_right_cancel (b := zeta)
    calc tau1 * zeta * zeta = tau1 * zeta ^ 2 := by rw [sq, mul_assoc]
      _ = zeta ^ 2 * tau5 := tau1_mul_zeta_sq
      _ = zeta ^ 2 * (eta⁻¹ * (eta * tau5)) := by group
      _ = zeta ^ 2 * eta⁻¹ * zeta := by rw [← zeta_eq_eta_mul_tau5]; group
  have hshift := tau_mul_zeta_pow_le (i := i) (k := (i : ℕ)) le_rfl
  have h0 : (⟨(i : ℕ) - (i : ℕ), by omega⟩ : Fin 5) = 0 := Fin.ext (by simp)
  rw [h0, ← tau1_def] at hshift
  calc tau i * zeta ^ ((i : ℕ) + 1)
      = (tau i * zeta ^ (i : ℕ)) * zeta := by rw [pow_succ, mul_assoc]
    _ = zeta ^ (i : ℕ) * (tau1 * zeta) := by rw [hshift, mul_assoc]
    _ = zeta ^ ((i : ℕ) + 2) * eta⁻¹ := by rw [hbase, pow_add]; group

/-- Expression for `η` in terms of `ζ` and any single generator `τ_i` (Eq. `eta`). -/
theorem eta_eq_zeta_tau (i : Fin 5) :
    eta = (zeta ^ ((i : ℕ) + 1))⁻¹ * (tau i)⁻¹ * zeta ^ ((i : ℕ) + 2) := by
  calc eta = (zeta ^ ((i : ℕ) + 1))⁻¹ * (tau i)⁻¹ * (tau i * zeta ^ ((i : ℕ) + 1)) * eta := by
        group
    _ = (zeta ^ ((i : ℕ) + 1))⁻¹ * (tau i)⁻¹ * zeta ^ ((i : ℕ) + 2) := by
        rw [tau_mul_zeta_pow_self i]; group

/-- Expression for each Dehn twist `τ_i` in terms of `ζ` and `η` (Eq. `basic`). -/
theorem tau_eq_zeta_eta (i : Fin 5) :
    tau i = zeta ^ ((i : ℕ) + 2) * eta⁻¹ * (zeta ^ ((i : ℕ) + 1))⁻¹ := by
  calc tau i = (tau i * zeta ^ ((i : ℕ) + 1)) * (zeta ^ ((i : ℕ) + 1))⁻¹ := by group
    _ = zeta ^ ((i : ℕ) + 2) * eta⁻¹ * (zeta ^ ((i : ℕ) + 1))⁻¹ := by rw [tau_mul_zeta_pow_self i]

/-- `GenusTwoMCG` is generated by the two periodic elements `ζ` and `η`. -/
theorem closure_zeta_eta_eq_top : Subgroup.closure ({zeta, eta} : Set GenusTwoMCG) = ⊤ := by
  rw [eq_top_iff, ← closure_range_tau, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  rw [tau_eq_zeta_eta i]
  have hzeta : zeta ∈ Subgroup.closure ({zeta, eta} : Set GenusTwoMCG) :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have heta : eta ∈ Subgroup.closure ({zeta, eta} : Set GenusTwoMCG) :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  exact mul_mem (mul_mem (pow_mem hzeta _) (inv_mem heta)) (inv_mem (pow_mem hzeta _))

/-- Fifth power relation `η⁵ = Ĩ` (Section 3.3, Item 3). -/
theorem eta_pow_five_eq_hyperellipticInvAlt : eta ^ 5 = hyperellipticInvAlt := by
  have hinv : hyperellipticInvAlt⁻¹ = hyperellipticInvAlt := by
    rw [hyperellipticInvAlt_eq_hyperellipticInv, hyperellipticInv_inv]
  rw [← hinv]
  have e0 : eta = (zeta ^ 1)⁻¹ * (tau 0)⁻¹ * zeta ^ 2 := eta_eq_zeta_tau 0
  have e1 : eta = (zeta ^ 2)⁻¹ * (tau 1)⁻¹ * zeta ^ 3 := eta_eq_zeta_tau 1
  have e2 : eta = (zeta ^ 3)⁻¹ * (tau 2)⁻¹ * zeta ^ 4 := eta_eq_zeta_tau 2
  have e3 : eta = (zeta ^ 4)⁻¹ * (tau 3)⁻¹ * zeta ^ 5 := eta_eq_zeta_tau 3
  have e4 : eta = (zeta ^ 5)⁻¹ * (tau 4)⁻¹ * zeta ^ 6 := eta_eq_zeta_tau 4
  calc eta ^ 5 = eta * eta * eta * eta * eta := by
          rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_one]
    _ = ((zeta ^ 1)⁻¹ * (tau 0)⁻¹ * zeta ^ 2) * ((zeta ^ 2)⁻¹ * (tau 1)⁻¹ * zeta ^ 3) *
        ((zeta ^ 3)⁻¹ * (tau 2)⁻¹ * zeta ^ 4) * ((zeta ^ 4)⁻¹ * (tau 3)⁻¹ * zeta ^ 5) *
        ((zeta ^ 5)⁻¹ * (tau 4)⁻¹ * zeta ^ 6) := by
        nth_rw 1 [e0]; nth_rw 1 [e1]; nth_rw 1 [e2]; nth_rw 1 [e3]; nth_rw 1 [e4]
    _ = zeta⁻¹ * (tau 0)⁻¹ * (tau 1)⁻¹ * (tau 2)⁻¹ * (tau 3)⁻¹ * (tau 4)⁻¹ * zeta ^ 6 := by
        rw [pow_one]; group
    _ = hyperellipticInvAlt⁻¹ := by
        rw [zeta_pow_six, mul_one, zeta_def, hyperellipticInvAlt_def, tau1_def, tau2_def,
          tau3_def, tau4_def, tau5_def, sq]
        group

/-- Fifth power relation `η⁵ = I`. -/
theorem eta_pow_five_eq_hyperellipticInv : eta ^ 5 = hyperellipticInv := by
  rw [eta_pow_five_eq_hyperellipticInvAlt, hyperellipticInvAlt_eq_hyperellipticInv]

/-- The periodic element `η` satisfies `η¹⁰ = 1`. -/
@[simp]
theorem eta_pow_ten_eq_one : eta ^ 10 = 1 := by
  calc eta ^ 10 = (eta ^ 5) ^ 2 := by rw [← pow_mul]
    _ = 1 := by rw [eta_pow_five_eq_hyperellipticInv, hyperellipticInv_sq]

/-- Fourth power relation `ε⁴ = η⁵` (Section 3.3, Item 3). -/
theorem eps_pow_four_eq_eta_pow_five : eps ^ 4 = eta ^ 5 := by
  have h1 : eta * tau1 = tau2 * eta := by
    rw [tau1_def, tau2_def, ← zetaRange_zero_three]
    exact (tau_mul_zetaRange (a := 0) (b := 3) (i := 1) (by omega) (by omega) (by omega)).symm
  have h2 : eta * tau2 = tau3 * eta := by
    rw [tau2_def, tau3_def, ← zetaRange_zero_three]
    exact (tau_mul_zetaRange (a := 0) (b := 3) (i := 2) (by omega) (by omega) (by omega)).symm
  have h3 : eta * tau3 = tau4 * eta := by
    rw [tau3_def, tau4_def, ← zetaRange_zero_three]
    exact (tau_mul_zetaRange (a := 0) (b := 3) (i := 3) (by omega) (by omega) (by omega)).symm
  calc eps ^ 4
      = (tau1 * eta) * (tau1 * eta) * (tau1 * eta) * (tau1 * eta) := by
        rw [eps_eq_tau1_mul_eta, pow_succ, pow_succ, pow_succ, pow_one]
    _ = tau1 * (eta * tau1) * eta * tau1 * eta * tau1 * eta := by group
    _ = tau1 * tau2 * eta * (eta * tau1) * eta * tau1 * eta := by nth_rw 1 [h1]; group
    _ = tau1 * tau2 * (eta * tau2) * eta * eta * tau1 * eta := by nth_rw 1 [h1]; group
    _ = tau1 * tau2 * tau3 * eta * eta * (eta * tau1) * eta := by nth_rw 1 [h2]; group
    _ = tau1 * tau2 * tau3 * eta * (eta * tau2) * eta * eta := by nth_rw 1 [h1]; group
    _ = tau1 * tau2 * tau3 * (eta * tau3) * eta * eta * eta := by nth_rw 1 [h2]; group
    _ = (tau1 * tau2 * tau3 * tau4) * (eta * eta * eta * eta) := by nth_rw 1 [h3]; group
    _ = eta ^ 5 := by rw [← eta_def, pow_succ, pow_succ, pow_succ, pow_succ, pow_one]; group

/-- Fourth power relation `ε⁴ = I`. -/
theorem eps_pow_four_eq_hyperellipticInv : eps ^ 4 = hyperellipticInv := by
  rw [eps_pow_four_eq_eta_pow_five, eta_pow_five_eq_hyperellipticInv]

/-- The periodic element `ε` satisfies `ε⁸ = 1`. -/
@[simp]
theorem eps_pow_eight_eq_one : eps ^ 8 = 1 := by
  calc eps ^ 8 = (eps ^ 4) ^ 2 := by rw [← pow_mul]
    _ = 1 := by rw [eps_pow_four_eq_hyperellipticInv, hyperellipticInv_sq]

/-! ### Conjugation 4: Permutation Conjugacy for Linearly Commuting Products -/

private theorem isConj_prod_perm_aux {G : Type*} [Group G] :
    ∀ {n : ℕ} (x : Fin n → G)
      (_hcomm : ∀ {i j : Fin n}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → Commute (x i) (x j))
      {L : List (Fin n)} (_hL : L.Perm (List.finRange n)),
      IsConj ((List.finRange n).map x).prod (L.map x).prod
  | 0, _, _, L, hL => by
    rw [List.finRange_zero] at hL ⊢
    rw [List.Perm.nil_eq hL.symm]
  | 1, x, _, L, hL => by
    have hlen : L.length = 1 := hL.length_eq
    match L with
    | [a] => rw [Subsingleton.elim a 0]; exact IsConj.refl _
    | [] => simp at hlen
    | _ :: _ :: _ => simp at hlen
  | m + 2, x, hcomm, L, hL => by
    classical
    let y : Fin (m + 1) → G := fun i ↦
      if i = Fin.last m then x (Fin.last m).castSucc * x (Fin.last (m + 1)) else x i.castSucc
    have hy_comm : ∀ {i j : Fin (m + 1)},
        (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → Commute (y i) (y j) := by
      intro i j hij; dsimp only [y]
      split_ifs with hi hj hj
      · subst hi; subst hj; omega
      · subst hi
        exact (hcomm (Or.inr (by simp at hij ⊢; omega))).mul_left
          (hcomm (Or.inr (by simp at hij ⊢; omega)))
      · subst hj
        exact (hcomm (Or.inl (by simp at hij ⊢; omega))).mul_right
          (hcomm (Or.inl (by simp at hij ⊢; omega)))
      · exact hcomm (by simpa using hij)
    have hstd : ((List.finRange (m + 2)).map x).prod = ((List.finRange (m + 1)).map y).prod := by
      rw [List.finRange_succ_last, List.finRange_succ_last (n := m)]
      simp only [List.map_append, List.map_singleton, List.map_map, List.prod_append,
        List.prod_singleton, mul_assoc]
      congr 1
      · congr 1
        refine List.map_congr_left fun k _ ↦ by simp [y, Fin.castSucc_ne_last k]
      · simp [y]
    obtain ⟨u, v, rfl⟩ := List.append_of_mem (hL.mem_iff.mpr (List.mem_finRange (Fin.last (m + 1))))
    have hcyc :
        IsConj (((v ++ u).map x).prod * x (Fin.last (m + 1)))
          ((u ++ Fin.last (m + 1) :: v).map x).prod := by
      rw [isConj_iff]
      refine ⟨(u.map x).prod * x (Fin.last (m + 1)), ?_⟩
      simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]; group
    have hperm_vu : (v ++ u).Perm ((List.finRange (m + 1)).map Fin.castSucc) := by
      have h1 : (Fin.last (m + 1) :: (v ++ u)).Perm (u ++ Fin.last (m + 1) :: v) :=
        List.perm_append_comm (l₁ := Fin.last (m + 1) :: v) (l₂ := u)
      have h2 : (Fin.last (m + 1) :: (v ++ u)).Perm
          (Fin.last (m + 1) :: (List.finRange (m + 1)).map Fin.castSucc) :=
        (h1.trans hL).trans (by rw [List.finRange_succ_last]; exact List.perm_append_comm)
      exact h2.cons_inv
    have hnotlast : ∀ z ∈ v ++ u, z ≠ Fin.last (m + 1) := by
      intro z hz
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp (hperm_vu.mem_iff.mp hz)
      exact Fin.castSucc_ne_last k
    let M : List (Fin (m + 1)) := (v ++ u).pmap (fun z hz ↦ z.castPred hz) hnotlast
    have hM_map : M.map Fin.castSucc = v ++ u := by
      dsimp only [M]; rw [List.map_pmap]
      simpa only [Fin.castSucc_castPred, List.map_id'] using
        List.pmap_eq_map (p := fun z ↦ z ≠ Fin.last (m + 1)) (f := fun z ↦ z) (l := v ++ u) hnotlast
    have hM_nodup : M.Nodup := by
      have hnod : (M.map Fin.castSucc).Nodup := by
        rw [hM_map]
        exact hperm_vu.nodup_iff.mpr ((List.nodup_finRange _).map (Fin.castSucc_injective _))
      exact hnod.of_map
    have hM_perm : M.Perm (List.finRange (m + 1)) := by
      refine (List.perm_ext_iff_of_nodup hM_nodup (List.nodup_finRange _)).mpr fun k ↦ ?_
      simp only [List.mem_finRange, iff_true]
      have hk : k.castSucc ∈ M.map Fin.castSucc := by
        rw [hM_map, hperm_vu.mem_iff]
        exact List.mem_map_of_mem (List.mem_finRange k)
      obtain ⟨k', hk', heq⟩ := List.mem_map.mp hk
      exact Fin.castSucc_injective _ heq ▸ hk'
    obtain ⟨a, b, hM_eq⟩ :=
      List.append_of_mem (hM_perm.mem_iff.mpr (List.mem_finRange (Fin.last m)))
    have hab_nodup : (a ++ Fin.last m :: b).Nodup := hM_eq ▸ hM_nodup
    have ha_ne : ∀ k ∈ a, k ≠ Fin.last m := fun k hk heq ↦ by
      subst heq
      exact (List.nodup_append.mp hab_nodup).2.2 (Fin.last m) hk (Fin.last m)
        (List.mem_cons_self ..) rfl
    have hb_ne : ∀ k ∈ b, k ≠ Fin.last m := fun k hk heq ↦ by
      subst heq
      exact (List.nodup_cons.mp (List.nodup_append.mp hab_nodup).2.1).1 hk
    have hb_comm : Commute ((b.map (x ∘ Fin.castSucc)).prod) (x (Fin.last (m + 1))) := by
      refine Commute.list_prod_left _ _ fun g hg ↦ ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg
      have hkne : (k : ℕ) ≠ m := fun h ↦ hb_ne k hk (Fin.ext h)
      have := k.isLt
      exact hcomm (Or.inl (by simp; omega))
    have hM_prod : ((v ++ u).map x).prod * x (Fin.last (m + 1)) = (M.map y).prod := by
      rw [← hM_map, List.map_map, hM_eq]
      simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons,
        Function.comp_apply]
      have ha_eq : a.map (x ∘ Fin.castSucc) = a.map y :=
        List.map_congr_left fun k hk ↦ by simp [y, ha_ne k hk]
      have hb_eq : b.map (x ∘ Fin.castSucc) = b.map y :=
        List.map_congr_left fun k hk ↦ by simp [y, hb_ne k hk]
      rw [← ha_eq, ← hb_eq]
      calc (a.map (x ∘ Fin.castSucc)).prod *
              (x (Fin.last m).castSucc * (b.map (x ∘ Fin.castSucc)).prod) *
              x (Fin.last (m + 1))
          = (a.map (x ∘ Fin.castSucc)).prod * x (Fin.last m).castSucc *
              ((b.map (x ∘ Fin.castSucc)).prod * x (Fin.last (m + 1))) := by group
        _ = (a.map (x ∘ Fin.castSucc)).prod *
              (y (Fin.last m) * (b.map (x ∘ Fin.castSucc)).prod) := by
            rw [hb_comm.eq]; simp [y, mul_assoc]
    rw [hstd]
    exact (isConj_prod_perm_aux y hy_comm hM_perm).trans (hM_prod ▸ hcyc)

/-- Conjugation 4 (general form): if `x : Fin n → G` satisfies `Commute (x i) (x j)` whenever
`|i - j| ≥ 2`, then for any permutation `s : Equiv.Perm (Fin n)`, the standard ordered product
`x 0 * ⋯ * x (n - 1)` is conjugate to the permuted product `x (s 0) * ⋯ * x (s (n - 1))`. -/
theorem isConj_prod_perm_of_linear_comm {G : Type*} [Group G] {n : ℕ} (x : Fin n → G)
    (hcomm : ∀ {i j : Fin n}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → Commute (x i) (x j))
    (s : Equiv.Perm (Fin n)) :
    IsConj ((List.finRange n).map x).prod ((List.finRange n).map (x ∘ s)).prod := by
  have hL : ((List.finRange n).map s).Perm (List.finRange n) := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map s.injective)
      (List.nodup_finRange n)).mpr fun i ↦ ?_
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨s.symm i, s.apply_symm_apply i⟩
  simpa only [List.map_map] using isConj_prod_perm_aux x hcomm hL

/-- Conjugation 4 in `GenusTwoMCG`: for any integer exponents `t : Fin 5 → ℤ` and any permutation
`s : Equiv.Perm (Fin 5)`, `∏ i, τ_i^{t_i}` is conjugate to `∏ i, τ_{s i}^{t_{s i}}`. -/
theorem isConj_prod_tau_zpow_perm (t : Fin 5 → ℤ) (s : Equiv.Perm (Fin 5)) :
    IsConj ((List.finRange 5).map fun i ↦ tau i ^ t i).prod
      ((List.finRange 5).map fun i ↦ tau (s i) ^ t (s i)).prod :=
  isConj_prod_perm_of_linear_comm (fun i ↦ tau i ^ t i)
    (fun h ↦ Commute.zpow_zpow (tau_comm h) _ _) s

end Papers.arxiv_2311_15986
