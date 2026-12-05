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
public import Papers.arxiv_2301_02752.HeisenbergExamples
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Sign

import PaperLib.GroupTheory.Torsion.Homocyclic
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Group

/-!
# Counterexample to the Unguarded Finite-Normal-Subgroup Theorem (`FinTh`)

This module supplies a formal counterexample under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) for the unguarded finite-normal-subgroup theorem (`FinTh`) in
Section 3 of Filipp D. Denissov, *Finite normal subgroups of strongly verbally closed groups*
(`arXiv:2301.02752`, submitted 2023-01-06; explicit `vN` version suffix absent in `NOTICE`;
`main.tex`, lines 396–398):

1. **Strong retractness and strong verbal closedness of `C₄ × S₃`**:
   `Multiplicative (ZMod 4) × Equiv.Perm (Fin 3)` is a strong retract
   (`isStrongRetract_zmodFourProdPermFinThree`) and hence strongly verbally closed
   (`isStronglyVerballyClosed_zmodFourProdPermFinThree`).
2. **Counterexample to unguarded `FinTh`**:
   Inside `H = Multiplicative (ZMod 4) × Equiv.Perm (Fin 3)`, the index-2 normal subgroup
   `finThCounterexampleT` (isomorphic to the dicyclic group of order 12) and the trivial normal
   abelian subgroup `A = ⊥` yield `L = T ⊓ C_H(A) = T` whose center `Subgroup.center L` has order 2
   and admits no complement (in particular, no normal complement) in `L`
   (`finTh_unguarded_counterexample`).

## Main declarations

All declarations live inside `namespace Papers.arxiv_2301_02752`:

* `isStrongRetract_zmodFourProdPermFinThree`, `isStronglyVerballyClosed_zmodFourProdPermFinThree`
* `finThCounterexampleT`, `finThCounterexampleT_def`, `mem_finThCounterexampleT_iff`,
  `instNormalFinThCounterexampleT`, `finTh_unguarded_counterexample`

## Source correspondence

* `main.tex` (`arXiv:2301.02752`), Section 3:
  - Main finite-normal-subgroup theorem `FinTh` (lines 396–398): `finThCounterexampleT`,
    `finTh_unguarded_counterexample`.

## Formalization Notes

Documents the formal counterexample showing that `FinTh` in Section 3 of `arXiv:2301.02752`
requires `T` to contain all finite-order elements of `H` (repaired in
`Papers/arxiv_2301_02752/FiniteNormalSubgroups.lean`; see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2301_02752

open scoped DirectSum Pointwise commutatorElement

/-! ### 1. Strong Retractness and Strong Verbal Closedness of `C₄ × S₃` -/

section StrongRetractC4S3

private abbrev C4S3 : Type := Multiplicative (ZMod 4) × Equiv.Perm (Fin 3)
private abbrev genA₀ : C4S3 := (Multiplicative.ofAdd (1 : ZMod 4), 1)
private abbrev genB₀ : C4S3 := (1, Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)
private abbrev genS₀ : C4S3 := (1, Equiv.swap (0 : Fin 3) 1)

private lemma permFinThree_decomp (σ : Equiv.Perm (Fin 3)) :
    ∃ (i : Fin 2) (j : Fin 3),
      σ = (Equiv.swap (0 : Fin 3) 1) ^ i.val *
        (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ^ j.val := by
  revert σ; decide

private lemma permFinThree_center_eq_one (σ : Equiv.Perm (Fin 3))
    (hσ : ∀ τ : Equiv.Perm (Fin 3), σ * τ = τ * σ) : σ = 1 := by
  revert σ hσ; decide

private lemma zmodFour_pow_twelve (x : Multiplicative (ZMod 4)) : x ^ 12 = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one]
  have h : ∀ a : ZMod 4, (12 : ℕ) • a = 0 := by intro a; fin_cases a <;> decide
  exact h (Multiplicative.toAdd x)

private lemma permFinThree_eq_pow_of_sign_eq_one (σ : Equiv.Perm (Fin 3))
    (hσ : Equiv.Perm.sign σ = 1) :
    ∃ j : Fin 3, σ = (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ^ j.val := by
  obtain ⟨i, j, rfl⟩ := permFinThree_decomp σ
  fin_cases i
  · exact ⟨j, by simp⟩
  · exfalso
    have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := by decide
    have hb : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 1 := by decide
    simp only [pow_one, map_mul, map_pow, hs, hb, one_pow, mul_one] at hσ
    exact (by decide : (-1 : ℤˣ) ≠ 1) hσ

private lemma permFinThree_pow_twelve (σ : Equiv.Perm (Fin 3)) : σ ^ 12 = 1 := by
  have h6 : σ ^ 6 = 1 := by
    have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
    rw [← hcard]
    exact pow_card_eq_one
  rw [show (12 : ℕ) = 6 * 2 from rfl, pow_mul, h6, one_pow]

private lemma permFinThree_commutator_pow_three (σ τ : Equiv.Perm (Fin 3)) :
    ⁅σ, τ⁆ ^ 3 = 1 := by
  have hsign : Equiv.Perm.sign ⁅σ, τ⁆ = 1 := by
    rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
    rw [mul_comm (Equiv.Perm.sign σ), mul_inv_cancel_right, mul_inv_cancel]
  obtain ⟨j, hj⟩ := permFinThree_eq_pow_of_sign_eq_one ⁅σ, τ⁆ hsign
  have hb3 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ^ 3 = 1 := by decide
  rw [hj, ← pow_mul, mul_comm, pow_mul, hb3, one_pow]

private lemma permFinThree_commute_sq (σ τ : Equiv.Perm (Fin 3)) :
    ⁅σ ^ 2, τ ^ 2⁆ = 1 := by
  have hsq_sign : ∀ ρ : Equiv.Perm (Fin 3), Equiv.Perm.sign (ρ ^ 2) = 1 := fun ρ ↦ by
    rw [map_pow]
    rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h | h <;> simp [h]
  obtain ⟨j₁, hj₁⟩ := permFinThree_eq_pow_of_sign_eq_one (σ ^ 2) (hsq_sign σ)
  obtain ⟨j₂, hj₂⟩ := permFinThree_eq_pow_of_sign_eq_one (τ ^ 2) (hsq_sign τ)
  rw [commutatorElement_eq_one_iff_mul_comm, hj₁, hj₂]
  exact ((Commute.refl _).pow_pow j₁.val j₂.val).eq

private lemma zpow_eq_one_or_self_of_sq_eq_one {G : Type*} [Group G] {s : G}
    (hs : s ^ 2 = 1) (k : ℤ) : s ^ k = 1 ∨ s ^ k = s := by
  have hk : k = ((2 : ℕ) : ℤ) * (k / 2) + k % 2 := by omega
  rw [hk, zpow_add, zpow_mul, zpow_natCast, hs, one_zpow, one_mul]
  have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hmod with h | h <;> simp [h]

private lemma zpow_eq_one_or_self_or_inv_of_cube_eq_one {G : Type*} [Group G] {u : G}
    (hu : u ^ 3 = 1) (k : ℤ) : u ^ k = 1 ∨ u ^ k = u ∨ u ^ k = u⁻¹ := by
  have hk : k = ((3 : ℕ) : ℤ) * (k / 3) + k % 3 := by omega
  rw [hk, zpow_add, zpow_mul, zpow_natCast, hu, one_zpow, one_mul]
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod with h | h | h
  · left; simp [h]
  · right; left; simp [h]
  · right; right
    rw [h, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    exact mul_eq_one_iff_eq_inv.mp (by simpa [pow_succ] using hu)

private lemma variety_laws_of_mem_generated_C4S3 {G : Type} [Group G]
    (hG : (Group.Variety.generated C4S3).Mem G) :
    (∀ g : G, g ^ 12 = 1) ∧
      (∀ x y : G, ⁅x, y⁆ ^ 3 = 1) ∧
      (∀ x y : G, Commute (x ^ 2) (y ^ 2)) := by
  have h12 : ∀ g : G, g ^ 12 = 1 := by
    let w : FreeGroup (Fin 1) := FreeGroup.of (0 : Fin 1) ^ 12
    have hsat : Group.SatisfiesIdentity C4S3 w :=
      Group.SatisfiesIdentity.prod
        (fun f ↦ by simpa [w] using zmodFour_pow_twelve (f 0))
        (fun f ↦ by simpa [w] using permFinThree_pow_twelve (f 0))
    intro g
    simpa [w] using Group.Variety.mem_generated_iff.mp hG 1 w hsat (fun _ ↦ g)
  have hcomm3 : ∀ x y : G, ⁅x, y⁆ ^ 3 = 1 := by
    let w : FreeGroup (Fin 2) := ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆ ^ 3
    have hsat : Group.SatisfiesIdentity C4S3 w :=
      Group.SatisfiesIdentity.prod
        (fun f ↦ by
          simp [w, commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm (f 0) (f 1))])
        (fun f ↦ by simpa [w] using permFinThree_commutator_pow_three (f 0) (f 1))
    intro x y
    simpa [w] using Group.Variety.mem_generated_iff.mp hG 2 w hsat (fun i ↦ if i = 0 then x else y)
  have hsq : ∀ x y : G, Commute (x ^ 2) (y ^ 2) := by
    let w : FreeGroup (Fin 2) := ⁅FreeGroup.of (0 : Fin 2) ^ 2, FreeGroup.of (1 : Fin 2) ^ 2⁆
    have hsat : Group.SatisfiesIdentity C4S3 w :=
      Group.SatisfiesIdentity.prod
        (fun f ↦ by
          simp [w, commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm (f 0 ^ 2) (f 1 ^ 2))])
        (fun f ↦ by simpa [w] using permFinThree_commute_sq (f 0) (f 1))
    intro x y
    have h1 : ⁅x ^ 2, y ^ 2⁆ = 1 := by
      simpa [w] using
        Group.Variety.mem_generated_iff.mp hG 2 w hsat (fun i ↦ if i = 0 then x else y)
    exact commutatorElement_eq_one_iff_mul_comm.mp h1
  exact ⟨h12, hcomm3, hsq⟩

private def fourthPowerSubgroup (G : Type*) [Group G] : Subgroup G :=
  Subgroup.closure {u : G | ∃ g : G, g ^ 4 = u}

private lemma fourthPowerSubgroup_normal {G : Type*} [Group G] :
    (fourthPowerSubgroup G).Normal where
  conj_mem u hu g := by
    refine Subgroup.closure_induction (p := fun v _ ↦ g * v * g⁻¹ ∈ fourthPowerSubgroup G)
      ?_ (by simp) ?_ ?_ hu
    · rintro _ ⟨x, rfl⟩
      exact Subgroup.subset_closure ⟨g * x * g⁻¹, conj_pow⟩
    · intro x y _ _ hx hy
      rw [show g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) by group]
      exact Subgroup.mul_mem _ hx hy
    · intro x _ hx
      rw [show g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ by group]
      exact Subgroup.inv_mem _ hx

private lemma fourthPowerSubgroup_properties {G : Type*} [Group G]
    (h12 : ∀ g : G, g ^ 12 = 1) (hcomm3 : ∀ x y : G, ⁅x, y⁆ ^ 3 = 1)
    (hsq : ∀ x y : G, Commute (x ^ 2) (y ^ 2)) :
    (∀ g : G, ∀ u ∈ fourthPowerSubgroup G, Commute (g ^ 2) u) ∧
      (∀ u ∈ fourthPowerSubgroup G, ∀ v ∈ fourthPowerSubgroup G, Commute u v) ∧
      (∀ u ∈ fourthPowerSubgroup G, u ^ 3 = 1) ∧
      _root_.commutator G ≤ fourthPowerSubgroup G := by
  have hsqP : ∀ g : G, ∀ u ∈ fourthPowerSubgroup G, Commute (g ^ 2) u := fun g u hu ↦
    Subgroup.closure_induction (p := fun v _ ↦ Commute (g ^ 2) v)
      (by rintro _ ⟨x, rfl⟩; rw [show x ^ 4 = (x ^ 2) ^ 2 by group]; exact (hsq g x).pow_right 2)
      (Commute.one_right _) (fun _ _ _ _ hx hy ↦ hx.mul_right hy)
      (fun _ _ hx ↦ hx.inv_right) hu
  have hcommP : ∀ u ∈ fourthPowerSubgroup G, ∀ v ∈ fourthPowerSubgroup G, Commute u v :=
    fun u hu v hv ↦ Subgroup.closure_induction (p := fun w _ ↦ Commute w v)
      (by rintro _ ⟨x, rfl⟩; rw [show x ^ 4 = (x ^ 2) ^ 2 by group]
          exact (hsqP x v hv).pow_left 2)
      (Commute.one_left _) (fun _ _ _ _ hx hy ↦ hx.mul_left hy)
      (fun _ _ hx ↦ hx.inv_left) hu
  have hpow3 : ∀ u ∈ fourthPowerSubgroup G, u ^ 3 = 1 := fun u hu ↦
    Subgroup.closure_induction (p := fun w _ ↦ w ^ 3 = 1)
      (by rintro _ ⟨x, rfl⟩; rw [show (x ^ 4) ^ 3 = x ^ 12 by group, h12 x])
      (one_pow 3)
      (fun x y hx hy hx3 hy3 ↦ by rw [(hcommP x hx y hy).mul_pow, hx3, hy3, mul_one])
      (fun x _ hx3 ↦ by rw [inv_pow, hx3, inv_one]) hu
  have hcommLe : _root_.commutator G ≤ fourthPowerSubgroup G := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    exact Subgroup.subset_closure ⟨⁅x, y⁆, by rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ,
      hcomm3 x y, one_mul]⟩
  exact ⟨hsqP, hcommP, hpow3, hcommLe⟩

private lemma zmodFour_baer_retract {Q₂ : Type} [CommGroup Q₂]
    (hQ₂_pow4 : ∀ q : Q₂, q ^ 4 = 1) (x : Q₂) (hx2 : x ^ 2 ≠ 1) :
    ∃ ρ : Q₂ →* Multiplicative (ZMod 4), ρ x = Multiplicative.ofAdd (1 : ZMod 4) := by
  have hA₂_4 : ∀ y : Additive Q₂, (4 : ℕ) • y = 0 := fun y ↦
    Additive.toMul.injective (by rw [toMul_nsmul]; exact hQ₂_pow4 (Additive.toMul y))
  let _ : Module (ZMod 4) (Additive Q₂) := AddCommGroup.zmodModule hA₂_4
  let φ : ZMod 4 →+ Additive Q₂ := AddCommGroup.zmodEvalHom hA₂_4 (Additive.ofMul x)
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h2ne : φ 2 ≠ 0 := fun h2 ↦ by
      have h2' : (2 : ℕ) • Additive.ofMul x = 0 :=
        (AddCommGroup.zmodEvalHom_natCast hA₂_4 (Additive.ofMul x) 2).symm.trans h2
      have hpow : x ^ 2 = 1 := by rw [← toMul_ofMul x, ← toMul_nsmul, h2']; rfl
      exact hx2 hpow
    fin_cases c
    · rfl
    · change φ 1 = 0 at hc
      exact absurd (by rw [show (2 : ZMod 4) = 1 + 1 by decide, map_add, hc, add_zero]) h2ne
    · exact absurd hc h2ne
    · change φ 3 = 0 at hc
      exact absurd (by rw [show (2 : ZMod 4) = 3 + 3 by decide, map_add, hc, add_zero]) h2ne
  let eUnit : (⨁ _ : Unit, ZMod 4) ≃ₗ[ZMod 4] ZMod 4 :=
    { toFun := fun v ↦ v ()
      invFun := fun c ↦ DirectSum.of (fun _ : Unit ↦ ZMod 4) () c
      left_inv := fun v ↦ DFinsupp.ext fun ⟨⟩ ↦
        DirectSum.of_eq_same (β := fun _ : Unit ↦ ZMod 4) () (v ())
      right_inv := fun c ↦ DirectSum.of_eq_same (β := fun _ : Unit ↦ ZMod 4) () c
      map_add' := fun u v ↦ DFinsupp.add_apply u v ()
      map_smul' := fun r v ↦ DFinsupp.smul_apply r v () }
  let ψ : (⨁ _ : Unit, ZMod 4) →ₗ[ZMod 4] Additive Q₂ :=
    (φ.toZModLinearMap 4).comp eUnit.toLinearMap
  obtain ⟨ρ_lin, hρ_lin⟩ := (Module.Baer.directSum_zmod Unit 4).extension_property ψ
    (hφ_inj.comp eUnit.injective) LinearMap.id
  refine ⟨(eUnit.toLinearMap.comp ρ_lin).toAddMonoidHom.toMultiplicative, ?_⟩
  have h1 : ρ_lin (ψ (eUnit.symm 1)) = eUnit.symm 1 := LinearMap.congr_fun hρ_lin (eUnit.symm 1)
  have hψ1 : ψ (eUnit.symm 1) = Additive.ofMul x := by
    change φ (eUnit (eUnit.symm 1)) = Additive.ofMul x
    rw [eUnit.apply_symm_apply]
    exact AddCommGroup.zmodEvalHom_one hA₂_4 _
  rw [hψ1] at h1
  apply Multiplicative.toAdd.injective
  change eUnit (ρ_lin (Additive.ofMul x)) = (1 : ZMod 4)
  rw [h1, eUnit.apply_symm_apply]

private lemma exists_retract_zmodFour {G : Type} [Group G]
    (h12 : ∀ g : G, g ^ 12 = 1) (hcomm3 : ∀ x y : G, ⁅x, y⁆ ^ 3 = 1)
    (hsq : ∀ x y : G, Commute (x ^ 2) (y ^ 2))
    (ι : C4S3 →* G) (hι : Function.Injective ι) :
    ∃ r₁ : G →* Multiplicative (ZMod 4),
      ∀ (x : Multiplicative (ZMod 4)) (σ : Equiv.Perm (Fin 3)), r₁ (ι (x, σ)) = x := by
  let P₃ : Subgroup G := fourthPowerSubgroup G
  let _ : P₃.Normal := fourthPowerSubgroup_normal
  obtain ⟨_, hP3_comm, hP3_pow3, hcomm_le⟩ := fourthPowerSubgroup_properties h12 hcomm3 hsq
  let a : G := ι genA₀
  let b : G := ι genB₀
  let s : G := ι genS₀
  have ha4 : a ^ 4 = 1 := by rw [← map_pow, show genA₀ ^ 4 = 1 from by decide, map_one]
  have ha2_ne : a ^ 2 ≠ 1 := fun h ↦
    (by decide : genA₀ ^ 2 ≠ 1) (hι (by rwa [map_pow, map_one]))
  have hb3 : b ^ 3 = 1 := by rw [← map_pow, show genB₀ ^ 3 = 1 from by decide, map_one]
  have hb_ne_inv : b ≠ b⁻¹ := fun h ↦
    (by decide : genB₀ ≠ genB₀⁻¹) (hι (by rwa [map_inv]))
  have hb_mem : b ∈ P₃ :=
    Subgroup.subset_closure ⟨b, by rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ, hb3, one_mul]⟩
  have hs2 : s ^ 2 = 1 := by rw [← map_pow, show genS₀ ^ 2 = 1 from by decide, map_one]
  have hcomm_ab : Commute a b := by
    change ι genA₀ * ι genB₀ = ι genB₀ * ι genA₀
    rw [← map_mul, ← map_mul, show genA₀ * genB₀ = genB₀ * genA₀ from by decide]
  have hsbs : s * b * s⁻¹ = b⁻¹ := by
    change ι genS₀ * ι genB₀ * (ι genS₀)⁻¹ = (ι genB₀)⁻¹
    rw [← map_inv, ← map_mul, ← map_mul, show genS₀ * genB₀ * genS₀⁻¹ = genB₀⁻¹ from by decide,
      map_inv]
  -- Quotient `Q := G ⧸ P₃` and `Q₂ := Q ⧸ ⟨π₁ s⟩` are abelian of exponent dividing 4
  let Q := G ⧸ P₃
  let π₁ : G →* Q := QuotientGroup.mk' P₃
  have hQ_comm : ∀ q₁ q₂ : Q, q₁ * q₂ = q₂ * q₁ := by
    intro q₁ q₂
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk'_surjective P₃ q₁
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk'_surjective P₃ q₂
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    exact hcomm_le (Subgroup.commutator_mem_commutator (Subgroup.mem_top g₁) (Subgroup.mem_top g₂))
  let gQ : Group Q := inferInstance
  let _ : CommGroup Q := { gQ with mul_comm := hQ_comm }
  let Ss : Subgroup Q := Subgroup.zpowers (π₁ s)
  let Q₂ := Q ⧸ Ss
  let π₂ : G →* Q₂ := (QuotientGroup.mk' Ss).comp π₁
  have hQ₂_comm : ∀ q₁ q₂ : Q₂, q₁ * q₂ = q₂ * q₁ := by
    intro q₁ q₂
    obtain ⟨x₁, rfl⟩ := QuotientGroup.mk'_surjective Ss q₁
    obtain ⟨x₂, rfl⟩ := QuotientGroup.mk'_surjective Ss q₂
    change QuotientGroup.mk' Ss (x₁ * x₂) = QuotientGroup.mk' Ss (x₂ * x₁)
    rw [hQ_comm]
  let gQ₂ : Group Q₂ := inferInstance
  let _ : CommGroup Q₂ := { gQ₂ with mul_comm := hQ₂_comm }
  have hQ₂_pow4 : ∀ q : Q₂, q ^ 4 = 1 := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Ss q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective P₃ x
    change π₂ g ^ 4 = 1
    rw [← map_pow, MonoidHom.comp_apply]
    have hg4 : π₁ (g ^ 4) = 1 := by
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact Subgroup.subset_closure ⟨g, rfl⟩
    rw [hg4, map_one]
  -- Verify `π₂ (a ^ 2) ≠ 1` so `ZMod 4 →+ Additive Q₂` is injective
  have hπ₂_a2 : π₂ (a ^ 2) ≠ 1 := by
    intro h
    have hmem : π₁ (a ^ 2) ∈ Ss :=
      (QuotientGroup.eq_one_iff _).mp (by simpa [π₂, QuotientGroup.mk'_apply] using h)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hπs2 : (π₁ s) ^ 2 = 1 := by rw [← map_pow, hs2, map_one]
    rcases zpow_eq_one_or_self_of_sq_eq_one hπs2 k with h1 | h1
    · have ha2P : a ^ 2 ∈ P₃ := (QuotientGroup.eq_one_iff (a ^ 2)).mp (by
        rw [← QuotientGroup.mk'_apply]; exact hk.symm.trans h1)
      have ha2_eq : (a ^ 2) ^ 3 = a ^ 2 := by
        rw [show (a ^ 2) ^ 3 = a ^ 4 * a ^ 2 by group, ha4, one_mul]
      exact ha2_ne (ha2_eq.symm.trans (hP3_pow3 (a ^ 2) ha2P))
    · have hπeq : π₁ s = π₁ (a ^ 2) := h1.symm.trans hk
      have hu_mem : s⁻¹ * a ^ 2 ∈ P₃ := by
        rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_mul, map_inv, hπeq,
          inv_mul_cancel]
      let u : G := s⁻¹ * a ^ 2
      have hcomm_a2b : a ^ 2 * b * (a ^ 2)⁻¹ = b := by
        rw [(hcomm_ab.pow_left 2).eq, mul_inv_cancel_right]
      have hcomm_ub : u * b * u⁻¹ = b := by
        rw [(hP3_comm u hu_mem b hb_mem).eq, mul_inv_cancel_right]
      have hconj : a ^ 2 * b * (a ^ 2)⁻¹ = b⁻¹ := by
        rw [show a ^ 2 = s * u by simp [u],
          show s * u * b * (s * u)⁻¹ = s * (u * b * u⁻¹) * s⁻¹ by group, hcomm_ub, hsbs]
      exact hb_ne_inv (hcomm_a2b.symm.trans hconj)
  obtain ⟨ρ, hρ_a⟩ := zmodFour_baer_retract hQ₂_pow4 (π₂ a) (by rwa [← map_pow])
  let r₁ : G →* Multiplicative (ZMod 4) := ρ.comp π₂
  have hr₁_a : r₁ a = Multiplicative.ofAdd (1 : ZMod 4) := hρ_a
  have hr₁_b : r₁ b = 1 := by
    have hπ₁b : π₁ b = 1 := by rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hb_mem
    change ρ (QuotientGroup.mk' Ss (π₁ b)) = 1
    rw [hπ₁b, map_one, map_one]
  have hr₁_s : r₁ s = 1 := by
    have hπs : π₂ s = 1 := by
      change QuotientGroup.mk' Ss (π₁ s) = 1
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact Subgroup.mem_zpowers _
    change ρ (π₂ s) = 1
    rw [hπs, map_one]
  refine ⟨r₁, fun x σ ↦ ?_⟩
  obtain ⟨i, j, hσ⟩ := permFinThree_decomp σ
  have hdecomp :
      (x, σ) = genA₀ ^ (Multiplicative.toAdd x).val * genS₀ ^ i.val * genB₀ ^ j.val := by
    refine Prod.ext ?_ ?_
    · change x = (Multiplicative.ofAdd (1 : ZMod 4)) ^ (Multiplicative.toAdd x).val *
        (1 : Multiplicative (ZMod 4)) ^ i.val * (1 : Multiplicative (ZMod 4)) ^ j.val
      simp only [one_pow, mul_one]
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    · change σ = (1 : Equiv.Perm (Fin 3)) ^ (Multiplicative.toAdd x).val *
        (Equiv.swap (0 : Fin 3) 1) ^ i.val *
        (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ^ j.val
      simp only [one_pow, one_mul, hσ]
  simp only [hdecomp, map_mul, map_pow]
  change r₁ a ^ (Multiplicative.toAdd x).val * r₁ s ^ i.val * r₁ b ^ j.val = x
  rw [hr₁_a, hr₁_s, hr₁_b, one_pow, one_pow, mul_one, mul_one]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

private lemma exists_maximal_normal_le_avoiding {G : Type} [Group G]
    (P₃ : Subgroup G) (b : G) (hb_ne : b ≠ 1) :
    ∃ W : Subgroup G, W ≤ P₃ ∧ W.Normal ∧ b ∉ W ∧
      ∀ K : Subgroup G, K ≤ P₃ → K.Normal → b ∉ K → W ≤ K → K = W := by
  classical
  let S_norm : Set (Subgroup G) := {K : Subgroup G | K ≤ P₃ ∧ K.Normal ∧ b ∉ K}
  obtain ⟨W, _, hW_max⟩ := zorn_le_nonempty₀ S_norm (fun c hc hcc y hy ↦ by
    refine ⟨sSup c, ⟨sSup_le fun K hK ↦ (hc hK).1, ⟨fun u hu g ↦ ?_⟩, fun hbSup ↦ ?_⟩,
      fun K hK ↦ le_sSup hK⟩
    · obtain ⟨K, hKc, huK⟩ := (Subgroup.mem_sSup_of_directedOn ⟨y, hy⟩ hcc.directedOn).mp hu
      exact le_sSup hKc ((hc hKc).2.1.conj_mem u huK g)
    · obtain ⟨K, hKc, hbK⟩ := (Subgroup.mem_sSup_of_directedOn ⟨y, hy⟩ hcc.directedOn).mp hbSup
      exact (hc hKc).2.2 hbK) ⊥ ⟨bot_le, inferInstance, fun hb1 ↦ hb_ne (Subgroup.mem_bot.mp hb1)⟩
  exact ⟨W, hW_max.prop.1, hW_max.prop.2.1, hW_max.prop.2.2,
    fun K hKP hKn hbK hWK ↦ le_antisymm (hW_max.le_of_ge ⟨hKP, hKn, hbK⟩ hWK) hWK⟩

private lemma conj_action_trivial_or_inv_of_maximal {Qbar : Type} [Group Qbar]
    (Pbar : Subgroup Qbar) (hPbar_norm : Pbar.Normal)
    (hPbar_comm : ∀ u ∈ Pbar, ∀ v ∈ Pbar, Commute u v)
    (hPbar_pow3 : ∀ u ∈ Pbar, u ^ 3 = 1)
    (hsq_Pbar : ∀ q : Qbar, ∀ u ∈ Pbar, Commute (q ^ 2) u)
    (hcomm_Pbar : _root_.commutator Qbar ≤ Pbar)
    (bbar : Qbar) (hbbar_mem : bbar ∈ Pbar) (hbbar_ne : bbar ≠ 1)
    (hQbar_max : ∀ N : Subgroup Qbar, N ≤ Pbar → N.Normal → bbar ∉ N → N = ⊥) :
    (∀ q : Qbar, (∀ u ∈ Pbar, q * u * q⁻¹ = u) ∨ (∀ u ∈ Pbar, q * u * q⁻¹ = u⁻¹)) ∧
      (∀ u ∈ Pbar, u = 1 ∨ u = bbar ∨ u = bbar⁻¹) := by
  classical
  have hbbar3 : bbar ^ 3 = 1 := hPbar_pow3 bbar hbbar_mem
  have hbbar2_ne : bbar ^ 2 ≠ 1 := fun h ↦
    hbbar_ne (by rw [show bbar = bbar ^ 3 * (bbar ^ 2)⁻¹ by group, hbbar3, h, inv_one, mul_one])
  have hconj_comm : ∀ (q g : Qbar), ∀ u ∈ Pbar,
      q * (g * u * g⁻¹) * q⁻¹ = g * (q * u * q⁻¹) * g⁻¹ := by
    intro q g u hu
    let c : Qbar := ⁅g⁻¹, q⁆
    have hcP : c ∈ Pbar := hcomm_Pbar (Subgroup.commutator_mem_commutator
      (Subgroup.mem_top g⁻¹) (Subgroup.mem_top q))
    have hquP : q * u * q⁻¹ ∈ Pbar := hPbar_norm.conj_mem u hu q
    have hqg : q * g = g * c * q := by simp only [c, commutatorElement_def]; group
    calc
      q * (g * u * g⁻¹) * q⁻¹ = (q * g) * u * (q * g)⁻¹ := by group
      _ = g * (c * (q * u * q⁻¹) * c⁻¹) * g⁻¹ := by rw [hqg]; group
      _ = g * (q * u * q⁻¹) * g⁻¹ := by
        rw [(hPbar_comm c hcP (q * u * q⁻¹) hquP).eq, mul_inv_cancel_right]
  have hact : ∀ q : Qbar, (∀ u ∈ Pbar, q * u * q⁻¹ = u) ∨ (∀ u ∈ Pbar, q * u * q⁻¹ = u⁻¹) := by
    intro q
    let Ppos : Subgroup Qbar :=
      { carrier := {u | u ∈ Pbar ∧ q * u * q⁻¹ = u}
        one_mem' := ⟨Pbar.one_mem, by simp⟩
        mul_mem' := fun {u v} hu hv ↦ ⟨Pbar.mul_mem hu.1 hv.1, by
          rw [show q * (u * v) * q⁻¹ = (q * u * q⁻¹) * (q * v * q⁻¹) by group, hu.2, hv.2]⟩
        inv_mem' := fun {u} hu ↦ ⟨Pbar.inv_mem hu.1, by
          rw [show q * u⁻¹ * q⁻¹ = (q * u * q⁻¹)⁻¹ by group, hu.2]⟩ }
    let Pneg : Subgroup Qbar :=
      { carrier := {u | u ∈ Pbar ∧ q * u * q⁻¹ = u⁻¹}
        one_mem' := ⟨Pbar.one_mem, by simp⟩
        mul_mem' := fun {u v} hu hv ↦ ⟨Pbar.mul_mem hu.1 hv.1, by
          rw [show q * (u * v) * q⁻¹ = (q * u * q⁻¹) * (q * v * q⁻¹) by group, hu.2, hv.2,
            ← mul_inv_rev, (hPbar_comm u hu.1 v hv.1).eq]⟩
        inv_mem' := fun {u} hu ↦ ⟨Pbar.inv_mem hu.1, by
          rw [show q * u⁻¹ * q⁻¹ = (q * u * q⁻¹)⁻¹ by group, hu.2]⟩ }
    have hPpos_norm : Ppos.Normal := ⟨fun u hu g ↦
      ⟨hPbar_norm.conj_mem u hu.1 g, by rw [hconj_comm q g u hu.1, hu.2]⟩⟩
    have hPneg_norm : Pneg.Normal := ⟨fun u hu g ↦
      ⟨hPbar_norm.conj_mem u hu.1 g, by rw [hconj_comm q g u hu.1, hu.2]; group⟩⟩
    have hqv : ∀ u ∈ Pbar, q * (q * u * q⁻¹) * q⁻¹ = u := fun u hu ↦ by
      rw [show q * (q * u * q⁻¹) * q⁻¹ = q ^ 2 * u * (q ^ 2)⁻¹ by rw [sq]; group,
        (hsq_Pbar q u hu).eq, mul_inv_cancel_right]
    by_cases hbPos : bbar ∈ Ppos
    · left
      have hbNotNeg : bbar ∉ Pneg := fun hbNeg ↦
        hbbar2_ne (by rw [sq, ← eq_inv_iff_mul_eq_one]; exact hbPos.2.symm.trans hbNeg.2)
      have hbot : Pneg = ⊥ := hQbar_max Pneg (fun _ hu ↦ hu.1) hPneg_norm hbNotNeg
      intro u hu
      let v : Qbar := q * u * q⁻¹
      have hvP : v ∈ Pbar := hPbar_norm.conj_mem u hu q
      have huv_mem : u * v⁻¹ ∈ Pneg := ⟨Pbar.mul_mem hu (Pbar.inv_mem hvP), by
        have h1 : q * (u * v⁻¹) * q⁻¹ = v * (q * v * q⁻¹)⁻¹ := by dsimp only [v]; group
        rw [h1, hqv u hu, mul_inv_rev, inv_inv]⟩
      exact (mul_inv_eq_one.mp (Subgroup.mem_bot.mp (hbot ▸ huv_mem))).symm
    · right
      have hbot : Ppos = ⊥ := hQbar_max Ppos (fun _ hu ↦ hu.1) hPpos_norm hbPos
      intro u hu
      let v : Qbar := q * u * q⁻¹
      have hvP : v ∈ Pbar := hPbar_norm.conj_mem u hu q
      have huv_mem : u * v ∈ Ppos := ⟨Pbar.mul_mem hu hvP, by
        have h1 : q * (u * v) * q⁻¹ = v * (q * v * q⁻¹) := by dsimp only [v]; group
        rw [h1, hqv u hu, (hPbar_comm v hvP u hu).eq]⟩
      exact eq_inv_of_mul_eq_one_right (Subgroup.mem_bot.mp (hbot ▸ huv_mem))
  have hPbar_eq : ∀ u ∈ Pbar, u = 1 ∨ u = bbar ∨ u = bbar⁻¹ := by
    intro u hu
    have hz_norm : (Subgroup.zpowers u).Normal := ⟨fun x hx g ↦ by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      rw [show g * u ^ k * g⁻¹ = (g * u * g⁻¹) ^ k from conj_zpow.symm]
      rcases hact g with hpos | hneg
      · rw [hpos u hu]; exact ⟨k, rfl⟩
      · rw [hneg u hu, inv_zpow']; exact ⟨-k, rfl⟩⟩
    by_cases hbu : bbar ∈ Subgroup.zpowers u
    · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hbu
      rcases zpow_eq_one_or_self_or_inv_of_cube_eq_one (hPbar_pow3 u hu) k with h1 | h1 | h1
      · exact absurd (hk.symm.trans h1) hbbar_ne
      · right; left; exact h1.symm.trans hk
      · right; right; rw [show bbar = u⁻¹ from hk.symm.trans h1, inv_inv]
    · have hbot : Subgroup.zpowers u = ⊥ :=
        hQbar_max (Subgroup.zpowers u) (Subgroup.zpowers_le.mpr hu) hz_norm hbu
      exact Or.inl (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers u))
  exact ⟨hact, hPbar_eq⟩

private lemma centralizer_comm_and_split {Qbar : Type} [Group Qbar]
    (Pbar : Subgroup Qbar)
    (hPbar_comm : ∀ u ∈ Pbar, ∀ v ∈ Pbar, Commute u v)
    (hPbar_pow3 : ∀ u ∈ Pbar, u ^ 3 = 1)
    (hsq_Qbar : ∀ x y : Qbar, Commute (x ^ 2) (y ^ 2))
    (hcomm_Pbar : _root_.commutator Qbar ≤ Pbar)
    (bbar sbar : Qbar) (hbbar_mem : bbar ∈ Pbar)
    (hsbar2 : sbar ^ 2 = 1) (hsbar_bbar : sbar * bbar * sbar⁻¹ = bbar⁻¹)
    (hact : ∀ q : Qbar, (∀ u ∈ Pbar, q * u * q⁻¹ = u) ∨ (∀ u ∈ Pbar, q * u * q⁻¹ = u⁻¹))
    (hPbar_eq : ∀ u ∈ Pbar, u = 1 ∨ u = bbar ∨ u = bbar⁻¹) :
    let C := Subgroup.centralizer ({bbar} : Set Qbar)
    (∀ q : Qbar, q ∈ C ∨ sbar * q ∈ C) ∧
      (∀ x ∈ C, ∀ y ∈ C, Commute x y) ∧
      (∀ x ∈ C, ∃ z ∈ Subgroup.center Qbar, ∃ d ∈ Pbar, x = z * d) := by
  intro C
  have hsbar_mul : ∀ q : Qbar, sbar * (sbar * q) = q := fun q ↦ by
    rw [← mul_assoc, ← sq, hsbar2, one_mul]
  have hPbar_le_C : Pbar ≤ C := fun u hu ↦ Subgroup.mem_centralizer_iff.mpr fun m hm ↦ by
    rw [Set.mem_singleton_iff.mp hm]; exact (hPbar_comm bbar hbbar_mem u hu).eq
  have hC_index2 : ∀ q : Qbar, q ∈ C ∨ sbar * q ∈ C := fun q ↦ by
    rcases hact q with hpos | hneg
    · exact Or.inl (Subgroup.mem_centralizer_iff.mpr fun m hm ↦ by
        rw [Set.mem_singleton_iff.mp hm]
        exact (mul_inv_eq_iff_eq_mul.mp (hpos bbar hbbar_mem)).symm)
    · refine Or.inr (Subgroup.mem_centralizer_iff.mpr fun m hm ↦ ?_)
      rw [Set.mem_singleton_iff.mp hm]
      have h : (sbar * q) * bbar * (sbar * q)⁻¹ = bbar := by
        rw [show (sbar * q) * bbar * (sbar * q)⁻¹ = sbar * (q * bbar * q⁻¹) * sbar⁻¹ by group,
          hneg bbar hbbar_mem, show sbar * bbar⁻¹ * sbar⁻¹ = (sbar * bbar * sbar⁻¹)⁻¹ by group,
          hsbar_bbar, inv_inv]
      exact (mul_inv_eq_iff_eq_mul.mp h).symm
  have hC_comm_Pbar : ∀ x ∈ C, ∀ u ∈ Pbar, Commute x u := fun x hx u hu ↦ by
    have hxb : Commute x bbar := (Subgroup.mem_centralizer_iff.mp hx bbar rfl).symm
    rcases hPbar_eq u hu with rfl | rfl | rfl
    · exact Commute.one_right x
    · exact hxb
    · exact hxb.inv_right
  have hC_comm : ∀ x ∈ C, ∀ y ∈ C, Commute x y := fun x hx y hy ↦ by
    let c : Qbar := ⁅x, y⁆
    have hcP : c ∈ Pbar := hcomm_Pbar (Subgroup.commutator_mem_commutator
      (Subgroup.mem_top x) (Subgroup.mem_top y))
    have hcx : c * x = x * c := (hC_comm_Pbar x hx c hcP).symm.eq
    have hcy : c * y = y * c := (hC_comm_Pbar y hy c hcP).symm.eq
    have hxy : x * y = y * x * c := by
      have h1 : x * y = c * y * x := by simp only [c, commutatorElement_def]; group
      rw [h1, hcy, mul_assoc, hcx, ← mul_assoc]
    have hx2y : x ^ 2 * y = y * x ^ 2 * c ^ 2 := by
      calc
        x ^ 2 * y = x * (x * y) := by rw [sq, mul_assoc]
        _ = x * (y * x * c) := by rw [hxy]
        _ = (x * y) * x * c := by group
        _ = (y * x * c) * x * c := by rw [hxy]
        _ = y * x * (c * x) * c := by group
        _ = y * x * (x * c) * c := by rw [hcx]
        _ = y * x ^ 2 * c ^ 2 := by rw [sq, sq]; group
    have hx2y2 : x ^ 2 * y ^ 2 = y ^ 2 * x ^ 2 * c ^ 4 := by
      calc
        x ^ 2 * y ^ 2 = (x ^ 2 * y) * y := by rw [sq y, ← mul_assoc]
        _ = y * x ^ 2 * (c * (c * y)) := by rw [hx2y, sq c]; group
        _ = y * x ^ 2 * (c * (y * c)) := by rw [hcy]
        _ = y * x ^ 2 * ((c * y) * c) := by group
        _ = y * x ^ 2 * ((y * c) * c) := by rw [hcy]
        _ = y * (x ^ 2 * y) * c ^ 2 := by rw [sq c]; group
        _ = y * (y * x ^ 2 * c ^ 2) * c ^ 2 := by rw [hx2y]
        _ = y * y * x ^ 2 * (c ^ 2 * c ^ 2) := by group
        _ = y ^ 2 * x ^ 2 * c ^ 4 := by rw [← sq y, ← pow_add]
    have hc4 : c ^ 4 = 1 := mul_left_cancel (by rw [← hx2y2, (hsq_Qbar x y).eq, mul_one])
    have hc1 : c = 1 := by
      rw [show c = c ^ 4 * (c ^ 3)⁻¹ by group, hc4, hPbar_pow3 c hcP, inv_one, mul_one]
    exact commutatorElement_eq_one_iff_mul_comm.mp hc1
  have hsbar_inv_Pbar : ∀ u ∈ Pbar, sbar * u * sbar⁻¹ = u⁻¹ := fun u hu ↦ by
    rcases hPbar_eq u hu with rfl | rfl | rfl
    · simp
    · exact hsbar_bbar
    · rw [show sbar * bbar⁻¹ * sbar⁻¹ = (sbar * bbar * sbar⁻¹)⁻¹ by group, hsbar_bbar]
  have hC_split : ∀ x ∈ C, ∃ z ∈ Subgroup.center Qbar, ∃ d ∈ Pbar, x = z * d := fun x hx ↦ by
    let d : Qbar := ⁅sbar, x⁆
    have hdP : d ∈ Pbar := hcomm_Pbar (Subgroup.commutator_mem_commutator
      (Subgroup.mem_top sbar) (Subgroup.mem_top x))
    let z : Qbar := d⁻¹ * x
    have hzC : z ∈ C := C.mul_mem (C.inv_mem (hPbar_le_C hdP)) hx
    have hsx : sbar * x * sbar⁻¹ = d * x := by simp only [d, commutatorElement_def]; group
    have hsd_inv : sbar * d⁻¹ * sbar⁻¹ = d := by
      rw [show sbar * d⁻¹ * sbar⁻¹ = (sbar * d * sbar⁻¹)⁻¹ by group, hsbar_inv_Pbar d hdP, inv_inv]
    have hd2 : d * d = d⁻¹ :=
      mul_eq_one_iff_eq_inv.mp (by simpa [pow_succ, sq] using hPbar_pow3 d hdP)
    have hsz : Commute sbar z := mul_inv_eq_iff_eq_mul.mp (by
      change sbar * (d⁻¹ * x) * sbar⁻¹ = d⁻¹ * x
      rw [show sbar * (d⁻¹ * x) * sbar⁻¹ = (sbar * d⁻¹ * sbar⁻¹) * (sbar * x * sbar⁻¹) by group,
        hsd_inv, hsx, ← mul_assoc, hd2])
    have hzZ : z ∈ Subgroup.center Qbar := Subgroup.mem_center_iff.mpr fun q ↦ by
      rcases hC_index2 q with hqC | hsqC
      · exact (hC_comm q hqC z hzC).eq
      · rw [← hsbar_mul q]
        exact (hsz.mul_left (hC_comm (sbar * q) hsqC z hzC)).eq
    refine ⟨z, hzZ, d, hdP, ?_⟩
    have hdx : d * x = x * d := (hC_comm_Pbar x hx d hdP).symm.eq
    calc
      x = d⁻¹ * (d * x) := by group
      _ = d⁻¹ * (x * d) := by rw [hdx]
      _ = z * d := by simp only [z, mul_assoc]
  exact ⟨hC_index2, hC_comm, hC_split⟩

private lemma permFinThree_complement_retract {Qbar : Type} [Group Qbar]
    (Pbar : Subgroup Qbar)
    (hPbar_comm : ∀ u ∈ Pbar, ∀ v ∈ Pbar, Commute u v)
    (bbar sbar : Qbar) (hbbar_mem : bbar ∈ Pbar) (hbbar_ne : bbar ≠ 1) (hbbar2_ne : bbar ^ 2 ≠ 1)
    (hsbar2 : sbar ^ 2 = 1) (hsbar_bbar : sbar * bbar * sbar⁻¹ = bbar⁻¹)
    (hPbar_eq : ∀ u ∈ Pbar, u = 1 ∨ u = bbar ∨ u = bbar⁻¹)
    (hC_index2 : ∀ q : Qbar, q ∈ Subgroup.centralizer ({bbar} : Set Qbar) ∨
      sbar * q ∈ Subgroup.centralizer ({bbar} : Set Qbar))
    (hC_split : ∀ x ∈ Subgroup.centralizer ({bbar} : Set Qbar),
      ∃ z ∈ Subgroup.center Qbar, ∃ d ∈ Pbar, x = z * d)
    (φS3 : Equiv.Perm (Fin 3) →* Qbar)
    (hφS3_s : φS3 (Equiv.swap (0 : Fin 3) 1) = sbar)
    (hφS3_b : φS3 (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = bbar) :
    ∃ rQ : Qbar →* Equiv.Perm (Fin 3),
      (∀ σ : Equiv.Perm (Fin 3), rQ (φS3 σ) = σ) ∧
      (∀ z ∈ Subgroup.center Qbar, rQ z = 1) := by
  have hsbar_mul : ∀ q : Qbar, sbar * (sbar * q) = q := fun q ↦ by
    rw [← mul_assoc, ← sq, hsbar2, one_mul]
  have hφS3_inj : Function.Injective φS3 := by
    rw [injective_iff_map_eq_one]
    intro σ hσ
    obtain ⟨i, j, hdecomp⟩ := permFinThree_decomp σ
    have h1 : sbar ^ i.val * bbar ^ j.val = 1 := by
      simpa [hdecomp, map_mul, map_pow, hφS3_s, hφS3_b] using hσ
    fin_cases i
    · simp only [pow_zero, one_mul] at h1 hdecomp
      fin_cases j
      · simpa using hdecomp
      · exact absurd (by simpa using h1) hbbar_ne
      · exact absurd (by simpa using h1) hbbar2_ne
    · exfalso
      simp only [pow_one] at h1
      have hsP : sbar ∈ Pbar :=
        (eq_inv_of_mul_eq_one_left h1) ▸ Pbar.inv_mem (Pbar.pow_mem hbbar_mem j.val)
      have hbeq : bbar = bbar⁻¹ := by
        rw [← hsbar_bbar, (hPbar_comm sbar hsP bbar hbbar_mem).eq, mul_inv_cancel_right]
      exact hbbar2_ne (by rw [sq, ← eq_inv_iff_mul_eq_one]; exact hbeq)
  let K : Subgroup Qbar := φS3.range
  let Z : Subgroup Qbar := Subgroup.center Qbar
  have hPbar_le_K : Pbar ≤ K := fun u hu ↦ by
    rcases hPbar_eq u hu with rfl | rfl | rfl
    · exact K.one_mem
    · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, hφS3_b⟩
    · exact K.inv_mem ⟨Equiv.swap 0 1 * Equiv.swap 1 2, hφS3_b⟩
  have hKZ : IsCompl K Z := by
    refine ⟨disjoint_iff_inf_le.mpr ?_, codisjoint_iff_le_sup.mpr ?_⟩
    · rintro x ⟨⟨σ, rfl⟩, hxZ⟩
      have hσ_center : ∀ τ : Equiv.Perm (Fin 3), σ * τ = τ * σ := fun τ ↦
        hφS3_inj (by rw [map_mul, map_mul]; exact (Subgroup.mem_center_iff.mp hxZ (φS3 τ)).symm)
      rw [permFinThree_center_eq_one σ hσ_center, map_one]
      exact Subgroup.mem_bot.mpr rfl
    · intro q _
      rcases hC_index2 q with hqC | hsqC
      · obtain ⟨z, hzZ, d, hdP, rfl⟩ := hC_split q hqC
        rw [← Subgroup.mem_center_iff.mp hzZ d]
        exact Subgroup.mul_mem_sup (hPbar_le_K hdP) hzZ
      · obtain ⟨z, hzZ, d, hdP, hsq_eq⟩ := hC_split (sbar * q) hsqC
        have hq_eq : q = (sbar * d) * z := by
          rw [← hsbar_mul q, hsq_eq, ← Subgroup.mem_center_iff.mp hzZ d, mul_assoc]
        rw [hq_eq]
        exact Subgroup.mul_mem_sup (K.mul_mem ⟨Equiv.swap 0 1, hφS3_s⟩ (hPbar_le_K hdP)) hzZ
  have hZK : Z.IsComplement' K := Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    hKZ.disjoint.symm (by rw [← Subgroup.normal_mul Z K, hKZ.symm.sup_eq_top, Subgroup.coe_top])
  have hKZ' : K.IsComplement' Z := hZK.symm
  let ρK : Qbar →* K := hKZ'.QuotientMulEquiv.toMonoidHom.comp (QuotientGroup.mk' Z)
  let eK : Equiv.Perm (Fin 3) ≃* K := MonoidHom.ofInjective hφS3_inj
  have hρK_K : ∀ k : K, ρK k = k := fun k ↦ hKZ'.QuotientMulEquiv.apply_symm_apply k
  refine ⟨eK.symm.toMonoidHom.comp ρK, fun σ ↦ ?_, fun z hz ↦ ?_⟩
  · change eK.symm (ρK (eK σ : Qbar)) = σ
    rw [hρK_K (eK σ), eK.symm_apply_apply]
  · change eK.symm (hKZ'.QuotientMulEquiv (QuotientGroup.mk' Z z)) = 1
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff z).mpr hz, map_one, map_one]

private lemma exists_retract_permFinThree {G : Type} [Group G]
    (h12 : ∀ g : G, g ^ 12 = 1) (hcomm3 : ∀ x y : G, ⁅x, y⁆ ^ 3 = 1)
    (hsq : ∀ x y : G, Commute (x ^ 2) (y ^ 2))
    (ι : C4S3 →* G) (hι : Function.Injective ι) :
    ∃ r₂ : G →* Equiv.Perm (Fin 3),
      ∀ (x : Multiplicative (ZMod 4)) (σ : Equiv.Perm (Fin 3)), r₂ (ι (x, σ)) = σ := by
  classical
  let P₃ : Subgroup G := fourthPowerSubgroup G
  let _ : P₃.Normal := fourthPowerSubgroup_normal
  obtain ⟨hsqP3, hP3_comm, hP3_pow3, hcomm_le⟩ := fourthPowerSubgroup_properties h12 hcomm3 hsq
  let a : G := ι genA₀
  let b : G := ι genB₀
  let s : G := ι genS₀
  have hb3 : b ^ 3 = 1 := by rw [← map_pow, show genB₀ ^ 3 = 1 from by decide, map_one]
  have hb_ne : b ≠ 1 := fun h ↦ (by decide : genB₀ ≠ 1) (hι (h.trans (map_one ι).symm))
  have hb_mem : b ∈ P₃ :=
    Subgroup.subset_closure ⟨b, by rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ, hb3, one_mul]⟩
  have hs2 : s ^ 2 = 1 := by rw [← map_pow, show genS₀ ^ 2 = 1 from by decide, map_one]
  have hcomm_ab : Commute a b := by
    change ι genA₀ * ι genB₀ = ι genB₀ * ι genA₀
    rw [← map_mul, ← map_mul, show genA₀ * genB₀ = genB₀ * genA₀ from by decide]
  have hcomm_as : Commute a s := by
    change ι genA₀ * ι genS₀ = ι genS₀ * ι genA₀
    rw [← map_mul, ← map_mul, show genA₀ * genS₀ = genS₀ * genA₀ from by decide]
  have hsbs : s * b * s⁻¹ = b⁻¹ := by
    change ι genS₀ * ι genB₀ * (ι genS₀)⁻¹ = (ι genB₀)⁻¹
    rw [← map_inv, ← map_mul, ← map_mul, show genS₀ * genB₀ * genS₀⁻¹ = genB₀⁻¹ from by decide,
      map_inv]
  obtain ⟨W, hW_le, hW_norm, hb_notMem_W, hW_max⟩ :=
    exists_maximal_normal_le_avoiding P₃ b hb_ne
  let _ : W.Normal := hW_norm
  let Qbar := G ⧸ W
  let πW : G →* Qbar := QuotientGroup.mk' W
  let Pbar : Subgroup Qbar := P₃.map πW
  let bbar : Qbar := πW b
  let sbar : Qbar := πW s
  let abar : Qbar := πW a
  have hPbar_norm : Pbar.Normal := ⟨fun u hu q ↦ by
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective W q
    exact ⟨g * x * g⁻¹, fourthPowerSubgroup_normal.conj_mem x hx g, by
      rw [map_mul, map_mul, map_inv]⟩⟩
  have hPbar_comm : ∀ u ∈ Pbar, ∀ v ∈ Pbar, Commute u v := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact (hP3_comm x hx y hy).map πW
  have hPbar_pow3 : ∀ u ∈ Pbar, u ^ 3 = 1 := by
    rintro _ ⟨x, hx, rfl⟩; rw [← map_pow, hP3_pow3 x hx, map_one]
  have hsq_Qbar : ∀ x y : Qbar, Commute (x ^ 2) (y ^ 2) := fun x y ↦ by
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk'_surjective W x
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk'_surjective W y
    rw [← map_pow, ← map_pow]; exact (hsq g₁ g₂).map πW
  have hsq_Pbar : ∀ q : Qbar, ∀ u ∈ Pbar, Commute (q ^ 2) u := by
    rintro q _ ⟨x, hx, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective W q
    rw [← map_pow]; exact (hsqP3 g x hx).map πW
  have hcomm_Pbar : _root_.commutator Qbar ≤ Pbar := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨x, y, rfl⟩
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk'_surjective W x
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk'_surjective W y
    exact ⟨⁅g₁, g₂⁆, hcomm_le (Subgroup.commutator_mem_commutator (Subgroup.mem_top g₁)
      (Subgroup.mem_top g₂)), map_commutatorElement πW g₁ g₂⟩
  have hbbar_mem : bbar ∈ Pbar := ⟨b, hb_mem, rfl⟩
  have hbbar_ne : bbar ≠ 1 := fun h ↦
    hb_notMem_W ((QuotientGroup.eq_one_iff b).mp (by rw [← QuotientGroup.mk'_apply]; exact h))
  have hbbar2_ne : bbar ^ 2 ≠ 1 := fun h ↦
    hbbar_ne (by
      rw [show bbar = bbar ^ 3 * (bbar ^ 2)⁻¹ by group, hPbar_pow3 bbar hbbar_mem, h,
        inv_one, mul_one])
  have hsbar2 : sbar ^ 2 = 1 := by rw [← map_pow, hs2, map_one]
  have hsbar_mul : ∀ q : Qbar, sbar * (sbar * q) = q := fun q ↦ by
    rw [← mul_assoc, ← sq, hsbar2, one_mul]
  have hsbar_bbar : sbar * bbar * sbar⁻¹ = bbar⁻¹ := by
    simpa [sbar, bbar, map_mul, map_inv] using congrArg πW hsbs
  have hQbar_max : ∀ N : Subgroup Qbar, N ≤ Pbar → N.Normal → bbar ∉ N → N = ⊥ := by
    intro N hNP hNnorm hbN
    let K : Subgroup G := N.comap πW
    have hWK : W ≤ K := fun w hw ↦ by
      change πW w ∈ N
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff w).mpr hw]
      exact N.one_mem
    have hKP₃ : K ≤ P₃ := fun g hg ↦ by
      obtain ⟨p, hpP, hpg⟩ := hNP hg
      have hdiff : p⁻¹ * g ∈ W := by
        rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_mul, map_inv, hpg,
          inv_mul_cancel]
      rw [show g = p * (p⁻¹ * g) by group]
      exact P₃.mul_mem hpP (hW_le hdiff)
    have hKeq : K = W := hW_max K hKP₃ (hNnorm.comap πW) hbN hWK
    rw [eq_bot_iff]
    intro q hq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective W q
    exact Subgroup.mem_bot.mpr (by
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hKeq ▸ hq)
  obtain ⟨hact, hPbar_eq⟩ := conj_action_trivial_or_inv_of_maximal Pbar hPbar_norm hPbar_comm
    hPbar_pow3 hsq_Pbar hcomm_Pbar bbar hbbar_mem hbbar_ne hQbar_max
  obtain ⟨hC_index2, hC_comm, hC_split⟩ := centralizer_comm_and_split Pbar hPbar_comm hPbar_pow3
    hsq_Qbar hcomm_Pbar bbar sbar hbbar_mem hsbar2 hsbar_bbar hact hPbar_eq
  let C : Subgroup Qbar := Subgroup.centralizer ({bbar} : Set Qbar)
  let φS3 : Equiv.Perm (Fin 3) →* Qbar :=
    πW.comp (ι.comp (MonoidHom.inr (Multiplicative (ZMod 4)) (Equiv.Perm (Fin 3))))
  obtain ⟨rQ, hrQ_S3, hrQ_Z⟩ := permFinThree_complement_retract Pbar hPbar_comm bbar sbar
    hbbar_mem hbbar_ne hbbar2_ne hsbar2 hsbar_bbar hPbar_eq hC_index2 hC_split φS3 rfl rfl
  have habar_Z : abar ∈ Subgroup.center Qbar := by
    have hab : Commute abar bbar := hcomm_ab.map πW
    have has : Commute abar sbar := hcomm_as.map πW
    have habar_C : abar ∈ C := Subgroup.mem_centralizer_iff.mpr fun m hm ↦ by
      rw [Set.mem_singleton_iff.mp hm]; exact hab.symm.eq
    refine Subgroup.mem_center_iff.mpr fun q ↦ ?_
    rcases hC_index2 q with hqC | hsqC
    · exact (hC_comm q hqC abar habar_C).eq
    · rw [← hsbar_mul q]
      exact (has.symm.mul_left (hC_comm (sbar * q) hsqC abar habar_C)).eq
  let r₂ : G →* Equiv.Perm (Fin 3) := rQ.comp πW
  refine ⟨r₂, fun x σ ↦ ?_⟩
  have hsplit : (x, σ) = (x, (1 : Equiv.Perm (Fin 3))) * ((1 : Multiplicative (ZMod 4)), σ) := by
    ext <;> simp
  have hxpow : (x, (1 : Equiv.Perm (Fin 3))) = genA₀ ^ (Multiplicative.toAdd x).val := by
    refine Prod.ext ?_ ?_
    · change x = (Multiplicative.ofAdd (1 : ZMod 4)) ^ (Multiplicative.toAdd x).val
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    · change (1 : Equiv.Perm (Fin 3)) = (1 : Equiv.Perm (Fin 3)) ^ (Multiplicative.toAdd x).val
      rw [one_pow]
  have hr₂_a : r₂ a = 1 := hrQ_Z abar habar_Z
  have hr₂_σ : r₂ (ι (1, σ)) = σ := hrQ_S3 σ
  rw [hsplit, map_mul, map_mul, hxpow, map_pow, map_pow, hr₂_a, one_pow, one_mul, hr₂_σ]

/-- The direct product `Multiplicative (ZMod 4) × Equiv.Perm (Fin 3)` (isomorphic to `C₄ × S₃`) is
a strong retract: every injective homomorphism into a group in the variety it generates admits a
retraction. -/
theorem isStrongRetract_zmodFourProdPermFinThree :
    Group.IsStrongRetract (Multiplicative (ZMod 4) × Equiv.Perm (Fin 3)) := by
  intro G _ hG ι hι
  obtain ⟨h12, hcomm3, hsq⟩ := variety_laws_of_mem_generated_C4S3 hG
  obtain ⟨r₁, hr₁⟩ := exists_retract_zmodFour h12 hcomm3 hsq ι hι
  obtain ⟨r₂, hr₂⟩ := exists_retract_permFinThree h12 hcomm3 hsq ι hι
  refine ⟨MonoidHom.prod r₁ r₂, MonoidHom.ext fun ⟨x, σ⟩ ↦ Prod.ext (hr₁ x σ) (hr₂ x σ)⟩

/-- The direct product `Multiplicative (ZMod 4) × Equiv.Perm (Fin 3)` (isomorphic to `C₄ × S₃`) is
strongly verbally closed. -/
theorem isStronglyVerballyClosed_zmodFourProdPermFinThree :
    Group.IsStronglyVerballyClosed (Multiplicative (ZMod 4) × Equiv.Perm (Fin 3)) :=
  isStrongRetract_zmodFourProdPermFinThree.isStronglyVerballyClosed

end StrongRetractC4S3

/-! ### 2. Counterexample to the Unguarded Finite-Normal-Subgroup Theorem (`FinTh`) -/

section FinThCounterexample

/-- The index-2 subgroup `T = {(a, σ) ∈ C₄ × S₃ | (-1)^a = sign(σ)}` of
`Multiplicative (ZMod 4) × Equiv.Perm (Fin 3)`, isomorphic to the dicyclic group of order 12. -/
def finThCounterexampleT : Subgroup (Multiplicative (ZMod 4) × Equiv.Perm (Fin 3)) where
  carrier := {p | (-1 : ℤˣ) ^ (Multiplicative.toAdd p.1).val = Equiv.Perm.sign p.2}
  one_mem' := by simp
  mul_mem' {p q} hp hq := by
    change (-1 : ℤˣ) ^ (Multiplicative.toAdd (p.1 * q.1)).val = Equiv.Perm.sign (p.2 * q.2)
    have hmul : ∀ a b : ZMod 4,
        (-1 : ℤˣ) ^ (a + b).val = (-1 : ℤˣ) ^ a.val * (-1 : ℤˣ) ^ b.val := by
      intro a b; fin_cases a <;> fin_cases b <;> decide
    rw [toAdd_mul, hmul, map_mul, hp, hq]
  inv_mem' {p} hp := by
    change (-1 : ℤˣ) ^ (Multiplicative.toAdd p.1⁻¹).val = Equiv.Perm.sign p.2⁻¹
    have hinv : ∀ a : ZMod 4, (-1 : ℤˣ) ^ (-a).val = ((-1 : ℤˣ) ^ a.val)⁻¹ := by
      intro a; fin_cases a <;> decide
    rw [toAdd_inv, hinv, map_inv, hp]

/-- Definitional unfolding of `finThCounterexampleT`. -/
theorem finThCounterexampleT_def :
    (finThCounterexampleT : Set (Multiplicative (ZMod 4) × Equiv.Perm (Fin 3))) =
      {p | (-1 : ℤˣ) ^ (Multiplicative.toAdd p.1).val = Equiv.Perm.sign p.2} :=
  rfl

/-- Membership characterization for `finThCounterexampleT`. -/
@[simp, grind =]
theorem mem_finThCounterexampleT_iff {p : Multiplicative (ZMod 4) × Equiv.Perm (Fin 3)} :
    p ∈ finThCounterexampleT ↔
      (-1 : ℤˣ) ^ (Multiplicative.toAdd p.1).val = Equiv.Perm.sign p.2 :=
  Iff.rfl

/-- `finThCounterexampleT` is a normal subgroup of
`Multiplicative (ZMod 4) × Equiv.Perm (Fin 3)`. -/
instance instNormalFinThCounterexampleT : finThCounterexampleT.Normal where
  conj_mem p hp g := by
    rw [mem_finThCounterexampleT_iff] at hp ⊢
    change (-1 : ℤˣ) ^ (Multiplicative.toAdd (g.1 * p.1 * g.1⁻¹)).val =
      Equiv.Perm.sign (g.2 * p.2 * g.2⁻¹)
    rw [mul_comm g.1 p.1, mul_inv_cancel_right, map_mul, map_mul, map_inv,
      mul_comm (Equiv.Perm.sign g.2), mul_inv_cancel_right, hp]

/-- In the strongly verbally closed group `H = Multiplicative (ZMod 4) × Equiv.Perm (Fin 3)`,
taking the finite normal subgroup `T = finThCounterexampleT` (isomorphic to the dicyclic group of
order 12) and the trivial normal abelian subgroup `A = ⊥ ≤ T`, the subgroup
`L = T ⊓ Subgroup.centralizer (A : Set H)` has center of order 2 admitting no complement (and in
particular no normal complement) in `L`. -/
theorem finTh_unguarded_counterexample :
    let H := Multiplicative (ZMod 4) × Equiv.Perm (Fin 3)
    let T : Subgroup H := finThCounterexampleT
    let A : Subgroup H := ⊥
    let L : Subgroup H := T ⊓ Subgroup.centralizer (A : Set H)
    Group.IsStronglyVerballyClosed H ∧
      T.Normal ∧ Finite T ∧
      A ≤ T ∧ A.Normal ∧ IsMulCommutative A ∧
      (¬ ∃ D : Subgroup L, IsCompl (Subgroup.center L) D) ∧
      (¬ ∃ D : Subgroup L, D.Normal ∧ IsCompl (Subgroup.center L) D) := by
  intro H T A L
  have hA_cent : Subgroup.centralizer (A : Set H) = ⊤ := eq_top_iff.mpr fun g _ ↦
    Subgroup.mem_centralizer_iff.mpr fun m hm ↦ by
      rw [SetLike.mem_coe, Subgroup.mem_bot] at hm; rw [hm, one_mul, mul_one]
  have hL_eq : L = T := by simp [L, hA_cent]
  have hmem_L : ∀ p : H, p ∈ L ↔ p ∈ T := fun p ↦ by rw [hL_eq]
  have hx_mem : (Multiplicative.ofAdd (1 : ZMod 4), Equiv.swap (0 : Fin 3) 1) ∈ L := by
    rw [hmem_L, mem_finThCounterexampleT_iff]; decide
  have hcycle_mem : (1, Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ∈ L := by
    rw [hmem_L, mem_finThCounterexampleT_iff]; decide
  let x : L := ⟨(Multiplicative.ofAdd (1 : ZMod 4), Equiv.swap (0 : Fin 3) 1), hx_mem⟩
  let c : L := ⟨(1, Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2), hcycle_mem⟩
  have hZ_sq : ∀ z ∈ Subgroup.center L, z ^ 2 = 1 := by
    intro z hz
    have hσx : z.1.2 * Equiv.swap (0 : Fin 3) 1 = Equiv.swap (0 : Fin 3) 1 * z.1.2 :=
      congrArg (fun u : L ↦ u.1.2) (Subgroup.mem_center_iff.mp hz x).symm
    have hσc : z.1.2 * (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) =
        (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) * z.1.2 :=
      congrArg (fun u : L ↦ u.1.2) (Subgroup.mem_center_iff.mp hz c).symm
    have hσ1 : z.1.2 = 1 :=
      (by decide : ∀ σ : Equiv.Perm (Fin 3),
        σ * Equiv.swap (0 : Fin 3) 1 = Equiv.swap (0 : Fin 3) 1 * σ →
        σ * (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) =
          (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) * σ → σ = 1) z.1.2 hσx hσc
    have hzT : (-1 : ℤˣ) ^ (Multiplicative.toAdd z.1.1).val = 1 := by
      have h1 := mem_finThCounterexampleT_iff.mp ((hmem_L z.1).mp z.2)
      rwa [hσ1, map_one] at h1
    have ha2 : z.1.1 ^ 2 = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_one]
      exact (by intro a; fin_cases a <;> decide :
        ∀ a : ZMod 4, (-1 : ℤˣ) ^ a.val = 1 → (2 : ℕ) • a = 0) (Multiplicative.toAdd z.1.1) hzT
    exact Subtype.ext (Prod.ext ha2 (by change z.1.2 ^ 2 = 1; rw [hσ1, one_pow]))
  have hx2_val : (x ^ 2 : L).1 = (Multiplicative.ofAdd (2 : ZMod 4), 1) := by
    refine Prod.ext ?_ ?_
    · change (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 = Multiplicative.ofAdd (2 : ZMod 4)
      apply Multiplicative.toAdd.injective; decide
    · change (Equiv.swap (0 : Fin 3) 1) ^ 2 = 1; decide
  have hx2_Z : x ^ 2 ∈ Subgroup.center L := Subgroup.mem_center_iff.mpr fun y ↦
    Subtype.ext (Prod.ext (mul_comm _ _) (by
      change y.1.2 * (x ^ 2 : L).1.2 = (x ^ 2 : L).1.2 * y.1.2
      rw [hx2_val, mul_one, one_mul]))
  have hx2_ne : x ^ 2 ≠ 1 := fun h ↦
    (by decide : (2 : ZMod 4) ≠ 0) (by
      have h1 := congrArg (fun u : L ↦ Multiplicative.toAdd u.1.1) h
      rwa [hx2_val] at h1)
  have hno_compl : ¬ ∃ D : Subgroup L, IsCompl (Subgroup.center L) D := by
    rintro ⟨D, hcompl⟩
    have hmul : (Subgroup.center L : Set L) * (D : Set L) = Set.univ := by
      rw [← Subgroup.normal_mul (Subgroup.center L) D, hcompl.sup_eq_top, Subgroup.coe_top]
    obtain ⟨z, hzZ, d, hdD, hzd⟩ := Set.mem_mul.mp (hmul ▸ Set.mem_univ x)
    have hx2_D : x ^ 2 ∈ D := by
      have hcomm_zd : z * d = d * z := (Subgroup.mem_center_iff.mp hzZ d).symm
      have heq : x ^ 2 = d ^ 2 := by
        rw [← hzd, sq, sq]
        calc
          z * d * (z * d) = z * (d * z) * d := by group
          _ = z * (z * d) * d := by rw [← hcomm_zd]
          _ = z ^ 2 * (d * d) := by rw [sq]; group
          _ = d * d := by rw [hZ_sq z hzZ, one_mul]
      exact heq ▸ D.pow_mem hdD 2
    exact hx2_ne (Subgroup.mem_bot.mp (hcompl.inf_eq_bot ▸ ⟨hx2_Z, hx2_D⟩))
  exact ⟨isStronglyVerballyClosed_zmodFourProdPermFinThree, inferInstance, inferInstance,
    bot_le, inferInstance, ⟨⟨fun _ _ ↦ Subsingleton.elim _ _⟩⟩,
    hno_compl, fun ⟨D, _, hcompl⟩ ↦ hno_compl ⟨D, hcompl⟩⟩

end FinThCounterexample

end Papers.arxiv_2301_02752
