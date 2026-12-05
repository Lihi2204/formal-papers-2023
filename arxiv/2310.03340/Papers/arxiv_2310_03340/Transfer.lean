module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Gupta, Sugata Mandal, "Constant rank
   subspaces of alternating bilinear forms from Galois Theory", arXiv:2310.03340,
   https://arxiv.org/abs/2310.03340. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.Norm.Defs
public import Papers.arxiv_2310_03340.SkewForms

import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.RingTheory.Norm.Transitivity
import TauCeti.FieldTheory.Galois.Hilbert90

/-!
# Cyclic Fixed Subfields, Norm Degeneracy Criteria, and Subspace Transfer

This module formalizes the first half of Section 3 of Ashish Gupta and Sugata Mandal,
*Constant rank subspaces of alternating bilinear forms from Galois Theory* (`arXiv:2310.03340v1`).

## Main declarations

* `Papers.«arxiv-2310.03340».fixedSubfield`, `Papers.«arxiv-2310.03340».mem_fixedSubfield_iff`,
  `Papers.«arxiv-2310.03340».finrank_fixedSubfield`,
  `Papers.«arxiv-2310.03340».finrank_fixedSubfield_top`,
  `Papers.«arxiv-2310.03340».finrank_fixedSubfield_top_of_dvd`,
  `Papers.«arxiv-2310.03340».finrank_fixedSubfield_of_dvd`
* `Papers.«arxiv-2310.03340».not_nondegenerate_skewForm_iff_norm_div_eq_one`,
  `Papers.«arxiv-2310.03340».not_nondegenerate_skewForm_iff_norm_mem_range`,
  `Papers.«arxiv-2310.03340».algebraMap_norm_fixedSubfield_two_eq_prod`
* `Papers.«arxiv-2310.03340».skewSubspaceEquivFixedSubfield`,
  `Papers.«arxiv-2310.03340».nondegenerate_skewForm_iff_fixedSubfield`,
  `Papers.«arxiv-2310.03340».transferSkewSubspace`,
  `Papers.«arxiv-2310.03340».finrank_transferSkewSubspace`,
  `Papers.«arxiv-2310.03340».isConstRankSubspace_finrank_transferSkewSubspace`,
  `Papers.«arxiv-2310.03340».isConstRankSubspace_sub_two_transferSkewSubspace`,
  `Papers.«arxiv-2310.03340».iSupIndep_transferSkewSubspace`,
  `Papers.«arxiv-2310.03340».transferSkewSubspace_iSup`,
  `Papers.«arxiv-2310.03340».iSup_transferSkewSubspace_eq`,
  `Papers.«arxiv-2310.03340».isInternal_comap_transferSkewSubspace`

## Source correspondence

* Section 3 first half (`\label{L_i}`, `\label{GMdegen-crit}`, `\eqref{form1}`, `\eqref{form2}`,
  `\label{crspn}`): `fixedSubfield`, `finrank_fixedSubfield`, `finrank_fixedSubfield_top`,
  `not_nondegenerate_skewForm_iff_norm_div_eq_one`,
  `not_nondegenerate_skewForm_iff_norm_mem_range`,
  `algebraMap_norm_fixedSubfield_two_eq_prod`, `skewSubspaceEquivFixedSubfield`,
  `nondegenerate_skewForm_iff_fixedSubfield`, `transferSkewSubspace`,
  `finrank_transferSkewSubspace`, `isConstRankSubspace_finrank_transferSkewSubspace`,
  `isConstRankSubspace_sub_two_transferSkewSubspace`, `isInternal_comap_transferSkewSubspace`.

## Formalization notes

(In `\label{GMdegen-crit}` the condition $N_{L/L_2}(\sigma(b)/b) = 1$ tacitly assumes
$b \neq 0$, made explicit in `not_nondegenerate_skewForm_iff_norm_div_eq_one`, while the norm
range characterization `not_nondegenerate_skewForm_iff_norm_mem_range` holds for all $b \in L$.)
-/

public section

namespace Papers.arxiv_2310_03340

section FixedSubfield

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- The intermediate field $L_i = L^{\langle \sigma^i \rangle}$ fixed by $\sigma^i$. -/
@[expose] noncomputable def fixedSubfield (σ : L ≃ₐ[K] L) (i : ℕ) : IntermediateField K L :=
  IntermediateField.fixedField (Subgroup.zpowers (σ ^ i))

/-- Definitional unfolding of `fixedSubfield`. -/
theorem fixedSubfield_def (σ : L ≃ₐ[K] L) (i : ℕ) :
    fixedSubfield K L σ i = IntermediateField.fixedField (Subgroup.zpowers (σ ^ i)) :=
  rfl

variable {K L}

/-- Membership in `fixedSubfield K L σ i` holds if and only if $\sigma^i(x) = x$. -/
theorem mem_fixedSubfield_iff (σ : L ≃ₐ[K] L) (i : ℕ) (x : L) :
    x ∈ fixedSubfield K L σ i ↔ (σ ^ i) x = x :=
  IntermediateField.mem_fixedField_zpowers_iff (σ ^ i) x

end FixedSubfield

section CyclicCriteria

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

omit [IsGalois K L] in
/-- The top degree $[L : L_i]$ equals $\mathrm{ord}(\sigma^i)$. -/
theorem finrank_fixedSubfield_top (σ : L ≃ₐ[K] L) (i : ℕ) :
    Module.finrank (fixedSubfield K L σ i) L = orderOf (σ ^ i) := by
  rw [fixedSubfield_def, IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers]

omit [IsGalois K L] in
/-- The bottom degree $[L_i : K]$ equals $[L : K] / \mathrm{ord}(\sigma^i)$. -/
theorem finrank_fixedSubfield (σ : L ≃ₐ[K] L) (i : ℕ) :
    Module.finrank K (fixedSubfield K L σ i) = Module.finrank K L / orderOf (σ ^ i) := by
  have hmul := Module.finrank_mul_finrank K (fixedSubfield K L σ i) L
  rw [finrank_fixedSubfield_top] at hmul
  rw [← hmul, Nat.mul_div_cancel _ (orderOf_pos (σ ^ i))]

/-- When $\mathrm{Gal}(L / K) = \langle \sigma \rangle$ and $0 < i \mid [L : K]$,
$[L : L_i] = [L : K] / i$. -/
theorem finrank_fixedSubfield_top_of_dvd {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) {i : ℕ} (hi : 0 < i)
    (hdvd : i ∣ Module.finrank K L) :
    Module.finrank (fixedSubfield K L σ i) L = Module.finrank K L / i := by
  have hord : orderOf σ = Module.finrank K L := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank]
  rw [finrank_fixedSubfield_top, orderOf_pow_of_dvd hi.ne' (hord ▸ hdvd), hord]

/-- When $\mathrm{Gal}(L / K) = \langle \sigma \rangle$ and $0 < i \mid [L : K]$,
$[L_i : K] = i$. -/
theorem finrank_fixedSubfield_of_dvd {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) {i : ℕ} (hi : 0 < i)
    (hdvd : i ∣ Module.finrank K L) :
    Module.finrank K (fixedSubfield K L σ i) = i := by
  have hmul := Module.finrank_mul_finrank K (fixedSubfield K L σ i) L
  rw [finrank_fixedSubfield_top_of_dvd hσ hi hdvd] at hmul
  have hdiv : 0 < Module.finrank K L / i := Nat.div_pos (Nat.le_of_dvd Module.finrank_pos hdvd) hi
  have hmul_eq : Module.finrank K (fixedSubfield K L σ i) * (Module.finrank K L / i) =
      i * (Module.finrank K L / i) := by
    rw [hmul, Nat.mul_div_cancel' hdvd]
  exact Nat.mul_right_cancel hdiv hmul_eq

omit [IsGalois K L] in
private lemma algebraMap_norm_fixedSubfield_two_apply (σ : L ≃ₐ[K] L) (x : L) :
    (Algebra.norm (fixedSubfield K L σ 2) (σ x) : L) =
      σ (Algebra.norm (fixedSubfield K L σ 2) x : L) := by
  have : IsGalois (fixedSubfield K L σ 2) L :=
    IntermediateField.isGalois_fixedField (Subgroup.zpowers (σ ^ 2))
  have hF : ∀ θ : L ≃ₐ[fixedSubfield K L σ 2] L,
      θ.restrictScalars K ∈ Subgroup.zpowers (σ ^ 2) :=
    fun θ ↦ AlgEquiv.restrictScalars_mem_zpowers (σ ^ 2) θ
  have hcomm : ∀ θ : L ≃ₐ[fixedSubfield K L σ 2] L, σ (θ x) = θ (σ x) := by
    intro θ
    obtain ⟨k, hk⟩ := hF θ
    have hcomm_aut : σ * θ.restrictScalars K = θ.restrictScalars K * σ := by
      rw [← hk]
      exact (Commute.zpow_right (Commute.pow_right rfl 2) k).eq
    simpa [AlgEquiv.mul_apply] using AlgEquiv.congr_fun hcomm_aut x
  change algebraMap (fixedSubfield K L σ 2) L (Algebra.norm (fixedSubfield K L σ 2) (σ x)) =
    σ (algebraMap (fixedSubfield K L σ 2) L (Algebra.norm (fixedSubfield K L σ 2) x))
  simp only [Algebra.norm_eq_prod_automorphisms, map_prod]
  exact Finset.prod_congr rfl fun θ _ ↦ (hcomm θ).symm

/-- **Cyclic norm degeneracy criterion (unit form)**: for $b \neq 0$,
$f_{b,\sigma}$ is degenerate if and only if $N_{L/L_2}(\sigma(b)/b) = 1$. -/
theorem not_nondegenerate_skewForm_iff_norm_div_eq_one (σ : L ≃ₐ[K] L) {b : L} (hb : b ≠ 0) :
    ¬ (skewForm K L σ b : LinearMap.BilinForm K L).Nondegenerate ↔
      Algebra.norm (fixedSubfield K L σ 2) (σ b / b) = 1 := by
  rw [← not_nondegenerate_skewForm_iff σ hb]
  let g : L ≃ₐ[fixedSubfield K L σ 2] L := (σ ^ 2).toFixedFieldAlgEquiv
  have hg_apply : ∀ y : L, g y = (σ ^ 2) y := AlgEquiv.toFixedFieldAlgEquiv_apply (σ ^ 2)
  have htop : Subgroup.zpowers g = ⊤ := (σ ^ 2).zpowers_toFixedFieldAlgEquiv_eq_top
  have hgen : ∀ θ : L ≃ₐ[fixedSubfield K L σ 2] L, θ ∈ Subgroup.zpowers g := fun θ ↦ by
    rw [htop]
    exact Subgroup.mem_top θ
  let u : Lˣ := Units.mk0 (σ b / b) (div_ne_zero (σ.map_ne_zero_iff.mpr hb) hb)
  have heq : (∃ c : Lˣ, σ b / b = (σ ^ 2) c / c) ↔ ∃ c : Lˣ, g • c / c = u := by
    refine exists_congr fun c ↦ ?_
    rw [Units.ext_iff]
    simp only [u, Units.val_div_eq_div_val, Units.val_mk0, AlgEquiv.smul_units_def,
      Units.coe_map, MonoidHom.coe_ofClass, hg_apply]
    exact eq_comm
  exact heq.trans
    (TauCeti.exists_smul_div_eq_iff_norm_eq_one (K := fixedSubfield K L σ 2) (L := L) hgen)

/-- **Cyclic norm degeneracy criterion**: when
$\mathrm{Gal}(L / K) = \langle \sigma \rangle$, for every $b \in L$, $f_{b,\sigma}$ is degenerate
if and only if $N_{L/L_2}(b) \in K$. -/
theorem not_nondegenerate_skewForm_iff_norm_mem_range {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) (b : L) :
    ¬ (skewForm K L σ b : LinearMap.BilinForm K L).Nondegenerate ↔
      (Algebra.norm (fixedSubfield K L σ 2) b : L) ∈ Set.range (algebraMap K L) := by
  by_cases hb : b = 0
  · subst hb
    have h0 : skewForm K L σ 0 = 0 := map_zero (skewFormMap K L σ)
    simp [h0, LinearMap.BilinForm.not_nondegenerate_zero]
  · rw [not_nondegenerate_skewForm_iff_norm_div_eq_one σ hb]
    have hnorm0 :
        algebraMap (fixedSubfield K L σ 2) L (Algebra.norm (fixedSubfield K L σ 2) b) ≠ 0 := by
      simp only [ne_eq, map_eq_zero, Algebra.norm_eq_zero_iff]
      exact hb
    have h1 : Algebra.norm (fixedSubfield K L σ 2) (σ b / b) = 1 ↔
        σ (Algebra.norm (fixedSubfield K L σ 2) b : L) =
          (Algebra.norm (fixedSubfield K L σ 2) b : L) := by
      rw [← (algebraMap (fixedSubfield K L σ 2) L).injective.eq_iff, div_eq_mul_inv, map_mul,
        Algebra.norm_inv, ← div_eq_mul_inv, map_div₀, map_one, div_eq_one_iff_eq hnorm0]
      change (Algebra.norm (fixedSubfield K L σ 2) (σ b) : L) =
          (Algebra.norm (fixedSubfield K L σ 2) b : L) ↔ _
      rw [algebraMap_norm_fixedSubfield_two_apply]
    rw [h1, IsGalois.mem_range_algebraMap_iff_fixed]
    refine ⟨fun hfix τ ↦ ?_, fun hall ↦ hall σ⟩
    obtain ⟨k, rfl⟩ := hσ τ
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih =>
        dsimp only at ih ⊢
        rw [zpow_add, zpow_one, AlgEquiv.mul_apply, hfix, ih]
    | pred k ih =>
        have hinv : σ⁻¹ (Algebra.norm (fixedSubfield K L σ 2) b : L) =
            (Algebra.norm (fixedSubfield K L σ 2) b : L) := by
          apply σ.injective
          rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply, hfix]
        dsimp only at ih ⊢
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, AlgEquiv.mul_apply, hinv, ih]

/-- In a cyclic extension of even degree $n = [L : K]$ generated by $\sigma$, the norm
$N_{L/L_2}(b)$ equals $\prod_{j=0}^{n/2 - 1} \sigma^{2j}(b)$. -/
theorem algebraMap_norm_fixedSubfield_two_eq_prod {σ : L ≃ₐ[K] L}
    (hσ : ∀ τ : L ≃ₐ[K] L, τ ∈ Subgroup.zpowers σ) (heven : Even (Module.finrank K L)) (b : L) :
    (Algebra.norm (fixedSubfield K L σ 2) b : L) =
      ∏ j ∈ Finset.range (Module.finrank K L / 2), (σ ^ (2 * j)) b := by
  let g : L ≃ₐ[fixedSubfield K L σ 2] L := (σ ^ 2).toFixedFieldAlgEquiv
  have hg_apply : ∀ y : L, g y = (σ ^ 2) y := AlgEquiv.toFixedFieldAlgEquiv_apply (σ ^ 2)
  have hres : AlgEquiv.restrictScalars K g = σ ^ 2 :=
    AlgEquiv.restrictScalars_toFixedFieldAlgEquiv (σ ^ 2)
  have htop : Subgroup.zpowers g = ⊤ := (σ ^ 2).zpowers_toFixedFieldAlgEquiv_eq_top
  have hgen : ∀ θ : L ≃ₐ[fixedSubfield K L σ 2] L, θ ∈ Subgroup.zpowers g := fun θ ↦ by
    rw [htop]
    exact Subgroup.mem_top θ
  have hfin_g : IsOfFinOrder g := isOfFinOrder_of_finite g
  have hord_g : orderOf g = Module.finrank K L / 2 := by
    have hord_res : orderOf g = orderOf (σ ^ 2) := by
      rw [← orderOf_injective (AlgEquiv.restrictScalarsHom K)
        (AlgEquiv.restrictScalarsHom_injective K) g,
        AlgEquiv.restrictScalarsHom_apply, hres]
    have hord_σ : orderOf σ = Module.finrank K L := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank]
    rw [hord_res, orderOf_pow_of_dvd two_ne_zero (hord_σ ▸ heven.two_dvd), hord_σ]
  change algebraMap (fixedSubfield K L σ 2) L (Algebra.norm (fixedSubfield K L σ 2) b) = _
  rw [Algebra.norm_eq_prod_automorphisms (fixedSubfield K L σ 2) b, ← hord_g]
  let e := (finEquivZPowers hfin_g).trans (Equiv.subtypeUnivEquiv hgen)
  rw [← Fintype.prod_equiv e (fun j : Fin (orderOf g) ↦ (g ^ (j : ℕ)) b)
    (fun θ : L ≃ₐ[fixedSubfield K L σ 2] L ↦ θ b) fun j ↦ by simp [e, finEquivZPowers_apply]]
  rw [Finset.prod_range]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hgpow : (g ^ (j : ℕ)) b = (σ ^ (2 * (j : ℕ))) b := by
    rw [pow_mul]
    induction (j : ℕ) with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih, hg_apply]
  exact hgpow

end CyclicCriteria

section Correspondence

private lemma toFixedFieldAlgEquiv_sq_ne_one {K L : Type*} [Field K] [Field L] [Algebra K L]
    {σ : L ≃ₐ[K] L} {i : ℕ} (hsq : (σ ^ i) ^ 2 ≠ 1) :
    ((σ ^ i).toFixedFieldAlgEquiv) ^ 2 ≠ 1 := by
  intro h
  apply hsq
  have hres := congrArg (AlgEquiv.restrictScalarsHom K) h
  simpa only [map_pow, map_one, AlgEquiv.restrictScalarsHom_apply,
    AlgEquiv.restrictScalars_toFixedFieldAlgEquiv] using hres

section ExplicitCorrespondence

private noncomputable def skewSubspaceEquivAux
    (K F L : Type*) [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra F L] [Algebra K L] [instST : IsScalarTower K F L]
    [FiniteDimensional K L] [IsGalois K L]
    [FiniteDimensional F L] [IsGalois F L]
    (θ : L ≃ₐ[K] L) (hθ : θ ^ 2 ≠ 1) (τ : L ≃ₐ[F] L) (hτ : τ ^ 2 ≠ 1) :
    skewSubspace K L θ ≃ₗ[K] RestrictScalars K F ↥(skewSubspace F L τ) :=
  let e1 : skewSubspace K L θ ≃ₗ[K] L := (skewFormEquivOfSqNeOne K L θ hθ).symm
  let e2 : L ≃ₗ[F] skewSubspace F L τ := skewFormEquivOfSqNeOne F L τ hτ
  let toR := (RestrictScalars.addEquiv K F ↥(skewSubspace F L τ)).symm
  let e2K : L ≃ₗ[K] RestrictScalars K F ↥(skewSubspace F L τ) :=
    { toFun := fun x ↦ toR (e2 x)
      invFun := fun y ↦ e2.symm (toR.symm y)
      left_inv := fun x ↦ by simp [toR]
      right_inv := fun y ↦ by simp [toR]
      map_add' := fun x y ↦ by simp [map_add]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]
        have hsmul : c • x = (algebraMap K F c) • x :=
          (IsScalarTower.algebraMap_smul F c x).symm
        rw [hsmul, map_smul]
        rfl }
  e1.trans e2K

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- **Correspondence `A^i ≃_K A^{\sim 1}`**: when $(\sigma^i)^2 \neq 1$, the
compositions $A^i \simeq_K L \simeq_K A^{\sim 1}$ yield a $K$-linear equivalence between
`skewSubspace K L (σ ^ i)` and
`RestrictScalars K (fixedSubfield K L σ i) ↥(skewSubspace (fixedSubfield K L σ i) L
  (σ ^ i).toFixedFieldAlgEquiv)`. -/
noncomputable def skewSubspaceEquivFixedSubfield (σ : L ≃ₐ[K] L) (i : ℕ)
    (hsq : (σ ^ i) ^ 2 ≠ 1) :
    skewSubspace K L (σ ^ i) ≃ₗ[K]
      RestrictScalars K (fixedSubfield K L σ i)
        ↥(skewSubspace (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv) :=
  skewSubspaceEquivAux K (fixedSubfield K L σ i) L
    (instST := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl) (σ ^ i) hsq
    (σ ^ i).toFixedFieldAlgEquiv (toFixedFieldAlgEquiv_sq_ne_one hsq)

/-- Transfer an `L_i`-subspace `W` of
`altSubmodule (fixedSubfield K L σ i) L (fixedSubfield K L σ i)` (intended with `W ≤ A^{\sim 1}`)
across `b ↦ f_{b,\sigma^i}` to a `K`-subspace of `altSubmodule K L K` contained in `A^i`. -/
@[expose] noncomputable def transferSkewSubspace (σ : L ≃ₐ[K] L) (i : ℕ)
    (W : Submodule (fixedSubfield K L σ i)
      (LinearMap.BilinMap.altSubmodule (fixedSubfield K L σ i) L (fixedSubfield K L σ i))) :
    Submodule K (LinearMap.BilinMap.altSubmodule K L K) :=
  ((W.comap (skewFormMap (fixedSubfield K L σ i) L
    (σ ^ i).toFixedFieldAlgEquiv)).restrictScalars K).map (skewFormMap K L (σ ^ i))

end ExplicitCorrespondence

section TransferBasic

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Every transferred subspace lies inside $A^i = \mathrm{skewSubspace}\;K\;L\;(\sigma^i)$. -/
theorem transferSkewSubspace_le (σ : L ≃ₐ[K] L) (i : ℕ)
    (W : Submodule (fixedSubfield K L σ i)
      (LinearMap.BilinMap.altSubmodule (fixedSubfield K L σ i) L (fixedSubfield K L σ i))) :
    transferSkewSubspace K L σ i W ≤ skewSubspace K L (σ ^ i) := by
  rintro f ⟨b, _, rfl⟩
  exact ⟨b, rfl⟩

/-- Membership characterization for `transferSkewSubspace`. -/
theorem mem_transferSkewSubspace_iff (σ : L ≃ₐ[K] L) (i : ℕ)
    (W : Submodule (fixedSubfield K L σ i)
      (LinearMap.BilinMap.altSubmodule (fixedSubfield K L σ i) L (fixedSubfield K L σ i)))
    (f : LinearMap.BilinMap.altSubmodule K L K) :
    f ∈ transferSkewSubspace K L σ i W ↔
      ∃ b : L, skewForm (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv b ∈ W ∧
        skewForm K L (σ ^ i) b = f :=
  Iff.rfl

/-- Transferring the full subspace $A^{\sim 1}$ recovers $A^i$. -/
@[simp]
theorem transferSkewSubspace_skewSubspace (σ : L ≃ₐ[K] L) (i : ℕ) :
    transferSkewSubspace K L σ i
        (skewSubspace (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv) =
      skewSubspace K L (σ ^ i) := by
  ext f
  rw [mem_transferSkewSubspace_iff]
  exact ⟨fun ⟨b, _, hb⟩ ↦ ⟨b, hb⟩, fun ⟨b, hb⟩ ↦ ⟨b, ⟨b, rfl⟩, hb⟩⟩

/-- Transfer is monotone in the submodule argument. -/
theorem transferSkewSubspace_mono (σ : L ≃ₐ[K] L) (i : ℕ)
    {W₁ W₂ : Submodule (fixedSubfield K L σ i)
      (LinearMap.BilinMap.altSubmodule (fixedSubfield K L σ i) L (fixedSubfield K L σ i))}
    (h : W₁ ≤ W₂) :
    transferSkewSubspace K L σ i W₁ ≤ transferSkewSubspace K L σ i W₂ := by
  rintro f ⟨b, hb, rfl⟩
  exact ⟨b, h hb, rfl⟩

end TransferBasic

section CorrespondenceAPI

private lemma skewSubspaceEquivAux_apply_skewForm
    (K F L : Type*) [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra F L] [Algebra K L] [instST : IsScalarTower K F L]
    [FiniteDimensional K L] [IsGalois K L]
    [FiniteDimensional F L] [IsGalois F L]
    (θ : L ≃ₐ[K] L) (hθ : θ ^ 2 ≠ 1) (τ : L ≃ₐ[F] L) (hτ : τ ^ 2 ≠ 1) (b : L) :
    ((RestrictScalars.addEquiv K F _
        (skewSubspaceEquivAux K F L θ hθ τ hτ
          ⟨skewForm K L θ b, ⟨b, rfl⟩⟩) :
        skewSubspace F L τ) :
        LinearMap.BilinMap.altSubmodule F L F) =
      skewForm F L τ b := by
  simp [skewSubspaceEquivAux]

private lemma skewSubspaceEquivAux_symm_apply_skewForm
    (K F L : Type*) [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra F L] [Algebra K L] [instST : IsScalarTower K F L]
    [FiniteDimensional K L] [IsGalois K L]
    [FiniteDimensional F L] [IsGalois F L]
    (θ : L ≃ₐ[K] L) (hθ : θ ^ 2 ≠ 1) (τ : L ≃ₐ[F] L) (hτ : τ ^ 2 ≠ 1) (b : L) :
    ((skewSubspaceEquivAux K F L θ hθ τ hτ).symm
        ((RestrictScalars.addEquiv K F _).symm
          ⟨skewForm F L τ b, ⟨b, rfl⟩⟩) :
        LinearMap.BilinMap.altSubmodule K L K) =
      skewForm K L θ b := by
  simp [skewSubspaceEquivAux]

private lemma nondegenerate_skewForm_iff_aux
    {K F L : Type*} [Field K] [Field F] [Field L]
    [Algebra F L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    (θ : L ≃ₐ[K] L) (τ : L ≃ₐ[F] L) (hθτ : ∀ x : L, τ x = θ x) (b : L) :
    (skewForm K L θ b : LinearMap.BilinForm K L).Nondegenerate ↔
      (skewForm F L τ b : LinearMap.BilinForm F L).Nondegenerate := by
  have h1 : (skewForm K L θ b : LinearMap.BilinForm K L).Nondegenerate ↔
      LinearMap.ker (skewForm K L θ b : LinearMap.BilinForm K L) = ⊥ :=
    LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot
  have h2 : (skewForm F L τ b : LinearMap.BilinForm F L).Nondegenerate ↔
      LinearMap.ker (skewForm F L τ b : LinearMap.BilinForm F L) = ⊥ :=
    LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot
  rw [h1, h2, Submodule.eq_bot_iff, Submodule.eq_bot_iff]
  simp_rw [mem_ker_skewForm_iff, hθτ]

private lemma finrank_transferSkewSubspace_aux
    (K F L : Type*) [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra F L] [Algebra K L] [instST : IsScalarTower K F L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    (θ : L ≃ₐ[K] L) (hθ : θ ^ 2 ≠ 1) (τ : L ≃ₐ[F] L) (hτ : τ ^ 2 ≠ 1)
    {W : Submodule F (LinearMap.BilinMap.altSubmodule F L F)}
    (hW : W ≤ skewSubspace F L τ) :
    Module.finrank K
        (((W.comap (skewFormMap F L τ)).restrictScalars K).map (skewFormMap K L θ)) =
      Module.finrank K F * Module.finrank F W := by
  have hφ_inj : Function.Injective (skewFormMap K L θ) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    exact (skewForm_eq_zero_iff_of_sq_ne_one hθ b).mp hb
  have hψ_inj : Function.Injective (skewFormMap F L τ) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    exact (skewForm_eq_zero_iff_of_sq_ne_one hτ b).mp hb
  have hmap : Module.finrank K
        (((W.comap (skewFormMap F L τ)).restrictScalars K).map (skewFormMap K L θ)) =
      Module.finrank K ((W.comap (skewFormMap F L τ)).restrictScalars K) :=
    (Submodule.equivMapOfInjective (skewFormMap K L θ) hφ_inj _).symm.finrank_eq
  have hmul : Module.finrank K ((W.comap (skewFormMap F L τ)).restrictScalars K) =
      Module.finrank K F *
        Module.finrank F ((W.comap (skewFormMap F L τ)).restrictScalars K) :=
    (Module.finrank_mul_finrank K F ((W.comap (skewFormMap F L τ)).restrictScalars K)).symm
  have hres : Module.finrank F ((W.comap (skewFormMap F L τ)).restrictScalars K) =
      Module.finrank F (W.comap (skewFormMap F L τ)) :=
    (Submodule.restrictScalarsEquiv K F L (W.comap (skewFormMap F L τ))).finrank_eq
  have hcomap : Module.finrank F (W.comap (skewFormMap F L τ)) = Module.finrank F W := by
    have hmap_eq : (W.comap (skewFormMap F L τ)).map (skewFormMap F L τ) = W := by
      rw [Submodule.map_comap_eq, ← skewSubspace_def, inf_of_le_right hW]
    rw [← (Submodule.equivMapOfInjective (skewFormMap F L τ) hψ_inj _).symm.finrank_eq, hmap_eq]
  rw [hmap, hmul, hres, hcomap]

private lemma iSupIndep_transferSkewSubspace_aux
    (K F L : Type*) [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra F L] [Algebra K L] [instST : IsScalarTower K F L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    {κ : Type*} (θ : L ≃ₐ[K] L) (hθ : θ ^ 2 ≠ 1) (τ : L ≃ₐ[F] L) (hτ : τ ^ 2 ≠ 1)
    {W : κ → Submodule F (LinearMap.BilinMap.altSubmodule F L F)}
    (hind : iSupIndep W) :
    iSupIndep (fun j ↦
      (((W j).comap (skewFormMap F L τ)).restrictScalars K).map (skewFormMap K L θ)) := by
  classical
  have hφ_inj : Function.Injective (skewFormMap K L θ) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    exact (skewForm_eq_zero_iff_of_sq_ne_one hθ b).mp hb
  have hψ_inj : Function.Injective (skewFormMap F L τ) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    exact (skewForm_eq_zero_iff_of_sq_ne_one hτ b).mp hb
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at hind ⊢
  intro s f hf hsum j hj
  have hex : ∀ k : κ, ∃ b : L, k ∈ s →
      skewForm F L τ b ∈ W k ∧ skewForm K L θ b = f k :=
    fun k ↦ if hk : k ∈ s then
      let ⟨b, hbw, hbf⟩ := hf k hk
      ⟨b, fun _ ↦ ⟨hbw, hbf⟩⟩
    else ⟨0, fun h ↦ absurd h hk⟩
  choose b hb using hex
  have hbsum : ∑ k ∈ s, b k = 0 := by
    apply hφ_inj
    rw [map_sum, map_zero, ← hsum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact (hb k hk).2
  have hψsum : ∑ k ∈ s, skewFormMap F L τ (b k) = 0 := by
    rw [← map_sum, hbsum, map_zero]
  have hψj : skewFormMap F L τ (b j) = 0 :=
    hind s (fun k ↦ skewFormMap F L τ (b k)) (fun k hk ↦ (hb k hk).1) hψsum j hj
  have hbj : b j = 0 := hψ_inj (hψj.trans (map_zero _).symm)
  rw [← (hb j hj).2, hbj, ← skewFormMap_apply, map_zero]

private lemma transferSkewSubspace_iSup_aux
    (K F L : Type*) [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra F L] [Algebra K L] [instST : IsScalarTower K F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    {κ : Type*} (θ : L ≃ₐ[K] L) (τ : L ≃ₐ[F] L) (hτ : τ ^ 2 ≠ 1)
    {W : κ → Submodule F (LinearMap.BilinMap.altSubmodule F L F)}
    (hW : ∀ j, W j ≤ skewSubspace F L τ) :
    (((⨆ j, W j).comap (skewFormMap F L τ)).restrictScalars K).map (skewFormMap K L θ) =
      ⨆ j, (((W j).comap (skewFormMap F L τ)).restrictScalars K).map (skewFormMap K L θ) := by
  have hψ_inj : Function.Injective (skewFormMap F L τ) := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    exact (skewForm_eq_zero_iff_of_sq_ne_one hτ b).mp hb
  have hsup_le : ⨆ j, W j ≤ skewSubspace F L τ := iSup_le hW
  have hmono : ∀ j, (((W j).comap (skewFormMap F L τ)).restrictScalars K).map
      (skewFormMap K L θ) ≤
      (((⨆ k, W k).comap (skewFormMap F L τ)).restrictScalars K).map (skewFormMap K L θ) :=
    fun j ↦ Submodule.map_mono
      (Submodule.restrictScalars_mono K (Submodule.comap_mono (le_iSup W j)))
  refine le_antisymm ?_ (iSup_le hmono)
  rintro f ⟨b, hb_mem, rfl⟩
  have hmem : ∀ x, x ∈ ⨆ j, W j →
      ∀ b' : L, skewForm F L τ b' = x →
        skewForm K L θ b' ∈
          ⨆ j, (((W j).comap (skewFormMap F L τ)).restrictScalars K).map (skewFormMap K L θ) := by
    intro x hx
    induction hx using Submodule.iSup_induction' with
    | mem j y hy =>
        intro b' hb'
        refine Submodule.mem_iSup_of_mem j ?_
        refine ⟨b', ?_, rfl⟩
        change (skewFormMap F L τ) b' ∈ W j
        rw [skewFormMap_apply, hb']
        exact hy
    | zero =>
        intro b' hb'
        have hb0 : b' = 0 := hψ_inj (by rw [skewFormMap_apply, map_zero, hb'])
        rw [hb0, ← skewFormMap_apply, map_zero]
        exact Submodule.zero_mem _
    | add x y hx_mem hy_mem ihx ihy =>
        intro b' hb'
        obtain ⟨bx, hbx⟩ := hsup_le hx_mem
        obtain ⟨by_, hby⟩ := hsup_le hy_mem
        have hb'_eq : b' = bx + by_ :=
          hψ_inj (by rw [map_add, hbx, hby, ← hb', skewFormMap_apply])
        rw [hb'_eq, ← skewFormMap_apply, map_add]
        exact Submodule.add_mem _ (ihx bx hbx) (ihy by_ hby)
  exact hmem _ hb_mem b rfl

private lemma iSupIndep_comap_subtype {R M κ : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {S : Submodule R M} {T : κ → Submodule R M} (hT : iSupIndep T) :
    iSupIndep (fun j ↦ (T j).comap S.subtype) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at hT ⊢
  intro s f hf hsum j hj
  have hsum_val : ∑ k ∈ s, (f k : M) = 0 := by
    rw [← Submodule.coe_sum, hsum, ZeroMemClass.coe_zero]
  exact Subtype.ext (hT s (fun k ↦ (f k : M)) (fun k hk ↦ hf k hk) hsum_val j hj)

private lemma iSupIndep_of_comap_subtype_le {R M κ : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {S : Submodule R M} {W : κ → Submodule R M}
    (hW : ∀ j, W j ≤ S) (hind_comap : iSupIndep (fun j ↦ (W j).comap S.subtype)) :
    iSupIndep W := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s f hf hsum j hj
  have hf_sub : ∀ k ∈ s, f k ∈ S := fun k hk ↦ hW k (hf k hk)
  let g : κ → S := fun k ↦ if hk : k ∈ s then ⟨f k, hf_sub k hk⟩ else 0
  have hg_mem : ∀ k ∈ s, g k ∈ (W k).comap S.subtype := fun k hk ↦ by
    simp [g, hk, hf k hk]
  have hg_sum : ∑ k ∈ s, g k = 0 := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, ZeroMemClass.coe_zero]
    rw [← hsum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [g, hk]
  have hgj :=
    (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hind_comap s g hg_mem hg_sum j hj
  simpa [g, hj] using congrArg Subtype.val hgj

private lemma iSup_eq_of_comap_subtype_eq_top {R M κ : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {S : Submodule R M} {W : κ → Submodule R M}
    (hW : ∀ j, W j ≤ S) (hsup_comap : ⨆ j, (W j).comap S.subtype = ⊤) :
    ⨆ j, W j = S := by
  refine le_antisymm (iSup_le hW) ?_
  intro x hx
  have hmem_W : ∀ z : S,
      z ∈ ⨆ j, (W j).comap S.subtype → (z : M) ∈ ⨆ j, W j := by
    intro z hz
    induction hz using Submodule.iSup_induction' with
    | mem j y hy => exact Submodule.mem_iSup_of_mem j hy
    | zero => exact Submodule.zero_mem _
    | add y z _ _ ihy ihz => exact Submodule.add_mem _ ihy ihz
  exact hmem_W ⟨x, hx⟩ (hsup_comap.symm ▸ Submodule.mem_top)

private lemma isInternal_comap_subtype_of_iSupIndep_of_iSup_eq {R M κ : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [DecidableEq κ] {S : Submodule R M}
    {T : κ → Submodule R M} (hT_le : ∀ j, T j ≤ S) (hT_ind : iSupIndep T)
    (hT_sup : ⨆ j, T j = S) :
    DirectSum.IsInternal (fun j ↦ (T j).comap S.subtype) := by
  have hsup_top : ⨆ j, (T j).comap S.subtype = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hx' : x ∈ ⨆ j, T j := hT_sup.symm ▸ hx
    have hle : ⨆ j, T j ≤ S := iSup_le hT_le
    have hmem : ∀ y, y ∈ ⨆ j, T j → ∀ (hy : y ∈ S),
        (⟨y, hy⟩ : S) ∈ ⨆ j, (T j).comap S.subtype := by
      intro y hy
      induction hy using Submodule.iSup_induction' with
      | mem j z hz =>
          intro _
          exact Submodule.mem_iSup_of_mem j hz
      | zero =>
          intro _
          exact Submodule.zero_mem _
      | add y z hy_mem hz_mem ihy ihz =>
          intro _
          exact Submodule.add_mem _ (ihy (hle hy_mem)) (ihz (hle hz_mem))
    exact hmem x hx' hx
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_comap_subtype hT_ind) hsup_top

private lemma isInternal_comap_transferSkewSubspace_aux
    (K F L : Type*) [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra F L] [Algebra K L] [instST : IsScalarTower K F L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    {κ : Type*} [DecidableEq κ] (θ : L ≃ₐ[K] L) (hθ : θ ^ 2 ≠ 1) (τ : L ≃ₐ[F] L) (hτ : τ ^ 2 ≠ 1)
    {W : κ → Submodule F (LinearMap.BilinMap.altSubmodule F L F)}
    (hW : ∀ j, W j ≤ skewSubspace F L τ)
    (hdec : DirectSum.IsInternal (fun j ↦ (W j).comap (skewSubspace F L τ).subtype)) :
    DirectSum.IsInternal (fun j ↦
      ((((W j).comap (skewFormMap F L τ)).restrictScalars K).map (skewFormMap K L θ)).comap
        (skewSubspace K L θ).subtype) := by
  have hind_W := iSupIndep_of_comap_subtype_le hW hdec.submodule_iSupIndep
  have hsup_W := iSup_eq_of_comap_subtype_eq_top hW hdec.submodule_iSup_eq_top
  have hind_tr := iSupIndep_transferSkewSubspace_aux K F L θ hθ τ hτ hind_W
  have hsup_tr :
      ⨆ j, (((W j).comap (skewFormMap F L τ)).restrictScalars K).map (skewFormMap K L θ) =
        skewSubspace K L θ := by
    rw [← transferSkewSubspace_iSup_aux K F L θ τ hτ hW, hsup_W]
    ext f
    exact ⟨fun ⟨b, _, hb⟩ ↦ ⟨b, hb⟩, fun ⟨b, hb⟩ ↦ ⟨b, ⟨b, rfl⟩, hb⟩⟩
  have htr_le : ∀ j,
      (((W j).comap (skewFormMap F L τ)).restrictScalars K).map (skewFormMap K L θ) ≤
        skewSubspace K L θ := by
    rintro j f ⟨b, _, rfl⟩
    exact ⟨b, rfl⟩
  exact isInternal_comap_subtype_of_iSupIndep_of_iSup_eq htr_le hind_tr hsup_tr

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- Applying `skewSubspaceEquivFixedSubfield` sends `skewForm K L (σ ^ i) b` to
`skewForm (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv b`. -/
@[simp]
theorem skewSubspaceEquivFixedSubfield_apply_skewForm (σ : L ≃ₐ[K] L) (i : ℕ)
    (hsq : (σ ^ i) ^ 2 ≠ 1) (b : L) :
    ((RestrictScalars.addEquiv K (fixedSubfield K L σ i) _
        (skewSubspaceEquivFixedSubfield K L σ i hsq
          ⟨skewForm K L (σ ^ i) b, ⟨b, rfl⟩⟩) :
        skewSubspace (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv) :
        LinearMap.BilinMap.altSubmodule (fixedSubfield K L σ i) L (fixedSubfield K L σ i)) =
      skewForm (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv b :=
  skewSubspaceEquivAux_apply_skewForm K (fixedSubfield K L σ i) L
    (instST := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl) (σ ^ i) hsq
    ((σ ^ i).toFixedFieldAlgEquiv : L ≃ₐ[fixedSubfield K L σ i] L)
    (toFixedFieldAlgEquiv_sq_ne_one hsq) b

/-- Applying `(skewSubspaceEquivFixedSubfield).symm` sends
`skewForm (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv b` to
`skewForm K L (σ ^ i) b`. -/
@[simp]
theorem skewSubspaceEquivFixedSubfield_symm_apply_skewForm (σ : L ≃ₐ[K] L) (i : ℕ)
    (hsq : (σ ^ i) ^ 2 ≠ 1) (b : L) :
    ((skewSubspaceEquivFixedSubfield K L σ i hsq).symm
        ((RestrictScalars.addEquiv K (fixedSubfield K L σ i) _).symm
          ⟨skewForm (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv b, ⟨b, rfl⟩⟩) :
        LinearMap.BilinMap.altSubmodule K L K) =
      skewForm K L (σ ^ i) b :=
  skewSubspaceEquivAux_symm_apply_skewForm K (fixedSubfield K L σ i) L
    (instST := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl) (σ ^ i) hsq
    ((σ ^ i).toFixedFieldAlgEquiv : L ≃ₐ[fixedSubfield K L σ i] L)
    (toFixedFieldAlgEquiv_sq_ne_one hsq) b

/-- Nondegeneracy preservation across `L_i`: `skewForm K L (σ ^ i) b` is nondegenerate over `K` if
and only if `skewForm (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv b` is nondegenerate
over `L_i`. -/
theorem nondegenerate_skewForm_iff_fixedSubfield (σ : L ≃ₐ[K] L) (i : ℕ) (b : L) :
    (skewForm K L (σ ^ i) b : LinearMap.BilinForm K L).Nondegenerate ↔
      (skewForm (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv b :
        LinearMap.BilinForm (fixedSubfield K L σ i) L).Nondegenerate := by
  let τ : L ≃ₐ[fixedSubfield K L σ i] L := (σ ^ i).toFixedFieldAlgEquiv
  have hτ : ∀ x : L, τ x = (σ ^ i) x := AlgEquiv.toFixedFieldAlgEquiv_apply (σ ^ i)
  exact nondegenerate_skewForm_iff_aux (σ ^ i) τ hτ b

/-- `skewForm K L (σ ^ i) b` belongs to `transferSkewSubspace K L σ i W` if and only if
`skewForm (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv b` belongs to `W`. -/
theorem skewForm_mem_transferSkewSubspace_iff (σ : L ≃ₐ[K] L) (i : ℕ) (hsq : (σ ^ i) ^ 2 ≠ 1)
    (W : Submodule (fixedSubfield K L σ i)
      (LinearMap.BilinMap.altSubmodule (fixedSubfield K L σ i) L (fixedSubfield K L σ i)))
    (b : L) :
    skewForm K L (σ ^ i) b ∈ transferSkewSubspace K L σ i W ↔
      skewForm (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv b ∈ W := by
  rw [mem_transferSkewSubspace_iff]
  constructor
  · rintro ⟨b', hb', hEq⟩
    have hsub : skewForm K L (σ ^ i) (b' - b) = 0 := by
      rw [← skewFormMap_apply, map_sub, skewFormMap_apply, skewFormMap_apply, hEq, sub_self]
    have hb_eq : b' = b := sub_eq_zero.mp ((skewForm_eq_zero_iff_of_sq_ne_one hsq _).mp hsub)
    exact hb_eq ▸ hb'
  · intro hb
    exact ⟨b, hb, rfl⟩

/-- Dimension scaling under `transferSkewSubspace`: for $W \le A^{\sim 1}$,
$\dim_K(\mathrm{transfer}(W)) = ([L : K] / \mathrm{ord}(\sigma^i)) \cdot \dim_{L_i}(W)$. -/
theorem finrank_transferSkewSubspace (σ : L ≃ₐ[K] L) (i : ℕ) (hsq : (σ ^ i) ^ 2 ≠ 1)
    {W : Submodule (fixedSubfield K L σ i)
      (LinearMap.BilinMap.altSubmodule (fixedSubfield K L σ i) L (fixedSubfield K L σ i))}
    (hW : W ≤ skewSubspace (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv) :
    Module.finrank K (transferSkewSubspace K L σ i W) =
      (Module.finrank K L / orderOf (σ ^ i)) *
        Module.finrank (fixedSubfield K L σ i) W := by
  have hfin := finrank_transferSkewSubspace_aux K (fixedSubfield K L σ i) L
    (instST := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl) (σ ^ i) hsq
    ((σ ^ i).toFixedFieldAlgEquiv : L ≃ₐ[fixedSubfield K L σ i] L)
    (toFixedFieldAlgEquiv_sq_ne_one hsq) hW
  exact hfin.trans (by rw [finrank_fixedSubfield])

/-- Nondegenerate constant-rank transfer across `L_i`: an $\mathrm{ord}(\sigma^i)$-subspace of
$A^{\sim 1}$ transfers to an $n$-subspace of $A^i$. -/
theorem isConstRankSubspace_finrank_transferSkewSubspace (σ : L ≃ₐ[K] L) (i : ℕ)
    (hsq : (σ ^ i) ^ 2 ≠ 1)
    {W : Submodule (fixedSubfield K L σ i)
      (LinearMap.BilinMap.altSubmodule (fixedSubfield K L σ i) L (fixedSubfield K L σ i))}
    (hc : IsConstRankSubspace (orderOf (σ ^ i)) W) :
    IsConstRankSubspace (Module.finrank K L) (transferSkewSubspace K L σ i W) := by
  rw [isConstRankSubspace_finrank_iff_nondegenerate]
  intro f hf hne
  obtain ⟨b, hbW, rfl⟩ := (mem_transferSkewSubspace_iff σ i W f).mp hf
  have hb0 : b ≠ 0 := by
    rintro rfl
    apply hne
    simp [← skewFormMap_apply]
  have hsq' := toFixedFieldAlgEquiv_sq_ne_one hsq
  have hf_ne : skewForm (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv b ≠ 0 := by
    intro h0
    exact hb0 ((skewForm_eq_zero_iff_of_sq_ne_one hsq' b).mp h0)
  have hdeg := hc _ hbW hf_ne
  rw [← finrank_fixedSubfield_top σ i] at hdeg
  have hnd := (bilinRank_eq_finrank_iff_nondegenerate _).mp hdeg
  exact (nondegenerate_skewForm_iff_fixedSubfield σ i b).mpr hnd

/-- Degenerate constant-rank transfer across `L_i`: when $\mathrm{ord}(\sigma^i)$ is even and
$(\sigma^i)^2 \neq 1$, an $(\mathrm{ord}(\sigma^i) - 2)$-subspace of $A^{\sim 1}$ transfers to an
$(n - 2(n / \mathrm{ord}(\sigma^i)))$-subspace of $A^i$. -/
theorem isConstRankSubspace_sub_two_transferSkewSubspace (σ : L ≃ₐ[K] L) (i : ℕ)
    (hsq : (σ ^ i) ^ 2 ≠ 1) (heven : Even (orderOf (σ ^ i)))
    {W : Submodule (fixedSubfield K L σ i)
      (LinearMap.BilinMap.altSubmodule (fixedSubfield K L σ i) L (fixedSubfield K L σ i))}
    (hc : IsConstRankSubspace (orderOf (σ ^ i) - 2) W) :
    IsConstRankSubspace (Module.finrank K L - 2 * (Module.finrank K L / orderOf (σ ^ i)))
      (transferSkewSubspace K L σ i W) := by
  intro f hf hne
  obtain ⟨b, hbW, rfl⟩ := (mem_transferSkewSubspace_iff σ i W f).mp hf
  have hb0 : b ≠ 0 := by
    rintro rfl
    apply hne
    simp [← skewFormMap_apply]
  have hsq' := toFixedFieldAlgEquiv_sq_ne_one hsq
  have hf_ne : skewForm (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv b ≠ 0 := by
    intro h0
    exact hb0 ((skewForm_eq_zero_iff_of_sq_ne_one hsq' b).mp h0)
  have hrk := hc _ hbW hf_ne
  have hord_pos : 0 < orderOf (σ ^ i) := orderOf_pos _
  have hord_ne2 : orderOf (σ ^ i) ≠ 2 := fun h2 ↦ hsq (h2 ▸ pow_orderOf_eq_one (σ ^ i))
  rcases heven with ⟨r, hr_eq⟩
  have hord_eq : orderOf (σ ^ i) = 2 * r := by omega
  have hr_ge2 : 2 ≤ r := by omega
  have hr_ge1 : 1 ≤ r := by omega
  have hnot_nd_L : ¬ (skewForm (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv b :
      LinearMap.BilinForm (fixedSubfield K L σ i) L).Nondegenerate := by
    have hnd := bilinRank_eq_finrank_iff_nondegenerate
      (skewForm (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv b :
        LinearMap.BilinForm (fixedSubfield K L σ i) L)
    rw [finrank_fixedSubfield_top] at hnd
    rw [← hnd.not]
    omega
  have hnot_nd_K : ¬ (skewForm K L (σ ^ i) b : LinearMap.BilinForm K L).Nondegenerate :=
    fun h ↦ hnot_nd_L ((nondegenerate_skewForm_iff_fixedSubfield σ i b).mp h)
  have hrk_K := (bilinRank_skewForm_eq_sub_iff_not_nondegenerate (σ ^ i) hord_eq hb0).mpr
    hnot_nd_K
  have hdvd : orderOf (σ ^ i) ∣ Module.finrank K L := by
    rw [← IsGalois.card_aut_eq_finrank K L, Nat.card_eq_fintype_card]
    exact orderOf_dvd_card
  have hdiv_eq : Module.finrank K L / r = 2 * (Module.finrank K L / orderOf (σ ^ i)) := by
    have h2dvd : 2 ∣ Module.finrank K L / r := by
      obtain ⟨q, hq⟩ := hdvd
      rw [hord_eq] at hq
      have hdiv : Module.finrank K L / r = 2 * q := by
        rw [hq, mul_assoc, Nat.mul_comm r, ← mul_assoc, Nat.mul_div_cancel _ hr_ge1]
      rw [hdiv]
      exact dvd_mul_right 2 q
    rw [hord_eq, Nat.mul_comm 2 r, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel' h2dvd]
  rw [hrk_K, hdiv_eq]

/-- Transfer preserves direct-sum independence of families of submodules. -/
theorem iSupIndep_transferSkewSubspace {κ : Type*} (σ : L ≃ₐ[K] L) (i : ℕ)
    (hsq : (σ ^ i) ^ 2 ≠ 1)
    {W : κ → Submodule (fixedSubfield K L σ i)
      (LinearMap.BilinMap.altSubmodule (fixedSubfield K L σ i) L (fixedSubfield K L σ i))}
    (hind : iSupIndep W) :
    iSupIndep (fun j ↦ transferSkewSubspace K L σ i (W j)) :=
  iSupIndep_transferSkewSubspace_aux K (fixedSubfield K L σ i) L
    (instST := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl) (σ ^ i) hsq
    ((σ ^ i).toFixedFieldAlgEquiv : L ≃ₐ[fixedSubfield K L σ i] L)
    (toFixedFieldAlgEquiv_sq_ne_one hsq) hind

/-- Transfer distributes over indexed suprema of submodules of $A^{\sim 1}$. -/
theorem transferSkewSubspace_iSup {κ : Type*} (σ : L ≃ₐ[K] L) (i : ℕ)
    (hsq : (σ ^ i) ^ 2 ≠ 1)
    {W : κ → Submodule (fixedSubfield K L σ i)
      (LinearMap.BilinMap.altSubmodule (fixedSubfield K L σ i) L (fixedSubfield K L σ i))}
    (hW : ∀ j, W j ≤ skewSubspace (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv) :
    transferSkewSubspace K L σ i (⨆ j, W j) =
      ⨆ j, transferSkewSubspace K L σ i (W j) := by
  have hsq' : ((σ ^ i).toFixedFieldAlgEquiv) ^ 2 ≠ 1 := toFixedFieldAlgEquiv_sq_ne_one hsq
  have : FiniteDimensional (fixedSubfield K L σ i) L := IntermediateField.finiteDimensional_right _
  have : Algebra.IsSeparable (fixedSubfield K L σ i) L :=
    (IsGalois.tower_top_intermediateField (fixedSubfield K L σ i) :
      IsGalois (fixedSubfield K L σ i) L).to_isSeparable
  let ψ := skewFormMap (fixedSubfield K L σ i) L
    ((σ ^ i).toFixedFieldAlgEquiv : L ≃ₐ[fixedSubfield K L σ i] L)
  have hψ_apply : ∀ z : L,
      ψ z = skewForm (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv z := fun _ ↦ rfl
  have hψ_inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    exact (skewForm_eq_zero_iff_of_sq_ne_one hsq' b).mp hb
  have hsup_le :
      ⨆ j, W j ≤ skewSubspace (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv :=
    iSup_le hW
  refine le_antisymm ?_ (iSup_le fun j ↦ transferSkewSubspace_mono σ i (le_iSup W j))
  intro f hf
  obtain ⟨b, hb_mem, rfl⟩ := (mem_transferSkewSubspace_iff σ i (⨆ j, W j) f).mp hf
  have hmem : ∀ x, x ∈ ⨆ j, W j →
      ∀ b' : L, skewForm (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv b' = x →
        skewForm K L (σ ^ i) b' ∈ ⨆ j, transferSkewSubspace K L σ i (W j) := by
    intro x hx
    induction hx using Submodule.iSup_induction' with
    | mem j y hy =>
        intro b' hb'
        refine Submodule.mem_iSup_of_mem j ?_
        exact (mem_transferSkewSubspace_iff σ i (W j) _).mpr ⟨b', hb'.symm ▸ hy, rfl⟩
    | zero =>
        intro b' hb'
        have hb0 : b' = 0 := hψ_inj (by rw [map_zero, hψ_apply, hb'])
        rw [hb0, ← skewFormMap_apply, map_zero]
        exact Submodule.zero_mem _
    | add x y hx_mem hy_mem ihx ihy =>
        intro b' hb'
        obtain ⟨bx, hbx⟩ := hsup_le hx_mem
        obtain ⟨by_, hby⟩ := hsup_le hy_mem
        have hb'_eq : b' = bx + by_ := by
          apply hψ_inj
          rw [map_add]
          exact (hψ_apply b').trans
            (hb'.trans (congrArg₂ (· + ·)
              ((hψ_apply bx).trans hbx).symm ((hψ_apply by_).trans hby).symm))
        rw [hb'_eq, ← skewFormMap_apply, map_add]
        exact Submodule.add_mem _ (ihx bx hbx) (ihy by_ hby)
  exact hmem _ hb_mem b rfl

/-- Transfer preserves generating families of $A^{\sim 1}$: if $\bigsqcup_j W_j = A^{\sim 1}$,
then $\bigsqcup_j \mathrm{transfer}(W_j) = A^i$. -/
theorem iSup_transferSkewSubspace_eq {κ : Type*} (σ : L ≃ₐ[K] L) (i : ℕ)
    (hsq : (σ ^ i) ^ 2 ≠ 1)
    {W : κ → Submodule (fixedSubfield K L σ i)
      (LinearMap.BilinMap.altSubmodule (fixedSubfield K L σ i) L (fixedSubfield K L σ i))}
    (hW : ∀ j, W j ≤ skewSubspace (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv)
    (hsup : ⨆ j, W j = skewSubspace (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv) :
    ⨆ j, transferSkewSubspace K L σ i (W j) = skewSubspace K L (σ ^ i) := by
  calc ⨆ j, transferSkewSubspace K L σ i (W j)
      = transferSkewSubspace K L σ i (⨆ j, W j) :=
          (transferSkewSubspace_iSup σ i hsq hW).symm
    _ = transferSkewSubspace K L σ i
          (skewSubspace (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv) :=
          congrArg (transferSkewSubspace K L σ i) hsup
    _ = skewSubspace K L (σ ^ i) := transferSkewSubspace_skewSubspace σ i

/-- Transfer preserves binary disjointness of submodules. -/
theorem transferSkewSubspace_disjoint (σ : L ≃ₐ[K] L) (i : ℕ) (hsq : (σ ^ i) ^ 2 ≠ 1)
    {W₁ W₂ : Submodule (fixedSubfield K L σ i)
      (LinearMap.BilinMap.altSubmodule (fixedSubfield K L σ i) L (fixedSubfield K L σ i))}
    (hdisj : Disjoint W₁ W₂) :
    Disjoint (transferSkewSubspace K L σ i W₁)
      (transferSkewSubspace K L σ i W₂) := by
  have hind : iSupIndep (fun b : Bool ↦ cond b W₁ W₂) :=
    (iSupIndep_pair Bool.false_ne_true.symm (by rintro (_ | _) <;> simp)).mpr hdisj
  have hind_tr := iSupIndep_transferSkewSubspace σ i hsq hind
  exact (iSupIndep_pair Bool.false_ne_true.symm (by rintro (_ | _) <;> simp)).mp hind_tr

/-- Transfer preserves binary suprema of submodules of $A^{\sim 1}$. -/
theorem transferSkewSubspace_sup (σ : L ≃ₐ[K] L) (i : ℕ) (hsq : (σ ^ i) ^ 2 ≠ 1)
    {W₁ W₂ : Submodule (fixedSubfield K L σ i)
      (LinearMap.BilinMap.altSubmodule (fixedSubfield K L σ i) L (fixedSubfield K L σ i))}
    (hW₁ : W₁ ≤ skewSubspace (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv)
    (hW₂ : W₂ ≤ skewSubspace (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv) :
    transferSkewSubspace K L σ i (W₁ ⊔ W₂) =
      transferSkewSubspace K L σ i W₁ ⊔ transferSkewSubspace K L σ i W₂ := by
  have hW : ∀ b : Bool, cond b W₁ W₂ ≤
      skewSubspace (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv := by
    intro b; cases b <;> assumption
  have heq := transferSkewSubspace_iSup σ i hsq hW
  simpa [iSup_bool_eq] using heq

/-- Transfer preserves internal direct-sum decompositions of $A^{\sim 1}$ into $A^i$. -/
theorem isInternal_comap_transferSkewSubspace {κ : Type*} [DecidableEq κ] (σ : L ≃ₐ[K] L)
    (i : ℕ) (hsq : (σ ^ i) ^ 2 ≠ 1)
    {W : κ → Submodule (fixedSubfield K L σ i)
      (LinearMap.BilinMap.altSubmodule (fixedSubfield K L σ i) L (fixedSubfield K L σ i))}
    (hW : ∀ j, W j ≤ skewSubspace (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv)
    (hdec : DirectSum.IsInternal (fun j ↦ (W j).comap
      (skewSubspace (fixedSubfield K L σ i) L (σ ^ i).toFixedFieldAlgEquiv).subtype)) :
    DirectSum.IsInternal (fun j ↦ (transferSkewSubspace K L σ i (W j)).comap
      (skewSubspace K L (σ ^ i)).subtype) :=
  isInternal_comap_transferSkewSubspace_aux K (fixedSubfield K L σ i) L
    (instST := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl) (σ ^ i) hsq
    ((σ ^ i).toFixedFieldAlgEquiv : L ≃ₐ[fixedSubfield K L σ i] L)
    (toFixedFieldAlgEquiv_sq_ne_one hsq) hW hdec

end CorrespondenceAPI

end Correspondence

end Papers.arxiv_2310_03340
