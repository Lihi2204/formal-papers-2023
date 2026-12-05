module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Raymond, "Shifts of finite type on
   locally finite groups", arXiv:2304.07582v2, https://arxiv.org/abs/2304.07582v2, DOI:
   https://doi.org/10.1017/etds.2024.14. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.AmenableEntropy
public import PaperLib.Dynamics.SymbolicDynamics.SubshiftAut
public import Mathlib.GroupTheory.GroupAction.Quotient

import Mathlib.SetTheory.Cardinal.Finite

/-!
# Free Extensions of Group Subshifts: Construction Conjugacy, Tower Law, and Entropy Invariance

This module formalizes Section 3.1 and the foundational construction, lattice, tower, and
topological-entropy properties of Section 3.2 of Raymond's *Shifts of Finite Type on Locally Finite
Groups* (`main.tex`, `arXiv:2304.07582`) under standard Lean axioms
on the canonical carrier `SymbolicDynamics.FullShift.MulSubshift A G`.

Because `Mathlib.Dynamics.SymbolicDynamics.Basic` defines the shift action by left translation
`mulShift g x h = x (g * h)` (so `mulShift (g₁ * g₂) x = mulShift g₂ (mulShift g₁ x)`), coset
decompositions use left cosets `G ⧸ H` and left coset choice functions `ζ : G ⧸ H → G` satisfying
`∀ q, (ζ q : G ⧸ H) = q`.

## Main declarations

* `Papers.«arxiv-2304.07582».IsLeftCosetChoice`, `Papers.«arxiv-2304.07582».cosetShift`,
  `Papers.«arxiv-2304.07582».freeExtensionHomeomorph`, and
  `Papers.«arxiv-2304.07582».freeExtensionHomeomorph_cosetShift`: left coset choice functions,
  the induced `G`-action on `(G ⧸ H) → (H → A)`, and its homeomorphic conjugacy with `(G → A,
  mulShift)`.
* `Papers.«arxiv-2304.07582».freeExtension`,
  `Papers.«arxiv-2304.07582».coe_freeExtension_eq_image_homeomorph`,
  `Papers.«arxiv-2304.07582».freeExtensionHomeomorph_image_pi_eq`,
  `Papers.«arxiv-2304.07582».freeExtension_comapMulEquiv_topEquiv`,
  `Papers.«arxiv-2304.07582».freeExtension_sInf`, and
  `Papers.«arxiv-2304.07582».freeExtension_iInf`: canonical free extension `freeExtension Y :
  MulSubshift A G` of `Y : MulSubshift A H`, identification with the `freeExtensionHomeomorph`
  image of `Y^(G ⧸ H)`, independence of `ζ`, full-group specialization, and arbitrary intersection
  commutation.
* `Papers.«arxiv-2304.07582».cosetSlice`, `Papers.«arxiv-2304.07582».sum_card_cosetSlice`,
  `Papers.«arxiv-2304.07582».admissibleBlocksFreeExtensionEquiv`,
  `Papers.«arxiv-2304.07582».natCard_admissibleBlocks_freeExtension_eq_prod`, and
  `Papers.«arxiv-2304.07582».natCard_admissibleBlocks_freeExtension_map`: coset-slice partition of
  finite windows `F : Finset G` and product factorization of admissible block cardinalities.
* `Papers.«arxiv-2304.07582».freeExtensionOfLE` and
  `Papers.«arxiv-2304.07582».freeExtension_freeExtensionOfLE`: free extension along subgroup
  inclusions `K ≤ H ≤ G` and the iterated extension tower law.
* `Papers.«arxiv-2304.07582».topEntropy_freeExtension` and
  `Papers.«arxiv-2304.07582».topEntropy_freeExtensionOfLE`: topological entropy invariance under
  free extensions for nonempty base subshifts over finite alphabets.
* `Papers.«arxiv-2304.07582».evenIntSubgroup`,
  `Papers.«arxiv-2304.07582».exists_isLeftCosetChoice_evenIntSubgroup`,
  `Papers.«arxiv-2304.07582».exists_not_isLeftCosetChoice_evenIntSubgroup`, and
  `Papers.«arxiv-2304.07582».topEntropy_freeExtension_constBoolSubshift_evenIntSubgroup`: positive
  and negative witnesses on `evenIntSubgroup ≤ Multiplicative ℤ`.

## Source correspondence

* `main.tex` (`arXiv:2304.07582`):
  - Section 3.1, lines 395--430 & `\label{FE:cons_conj}` (lines 433--472): `IsLeftCosetChoice`,
    `isLeftCosetChoice_out`, `cosetShift`, `freeExtensionHomeomorph`,
    `freeExtensionHomeomorph_cosetShift`.
  - Section 3.1, `\label{FE:unique_ext}` (lines 476--490): `coe_freeExtension_eq_image_homeomorph`,
    `freeExtensionHomeomorph_image_pi_eq`.
  - Section 3.1, `\label{FE:defn}` (lines 494--500): `freeExtension`, `mem_freeExtension_iff`,
    `freeExtension_comapMulEquiv_topEquiv`.
  - Section 3.2, `\label{FE:entropy}` (lines 508--513): `cosetSlice`, `sum_card_cosetSlice`,
    `admissibleBlocksFreeExtensionEquiv`, `natCard_admissibleBlocks_freeExtension_eq_prod`,
    `natCard_admissibleBlocks_freeExtension_map`, `topEntropy_freeExtension`,
    `topEntropy_freeExtensionOfLE`.
  - Section 3.2, `\label{FE:mult_ext}` (lines 517--530): `freeExtensionOfLE`,
    `freeExtension_freeExtensionOfLE`.
  - Section 3.2, `\label{FE:intersect}` (lines 534--551): `freeExtension_sInf`,
    `freeExtension_iInf`.

-/

public section
noncomputable section

namespace Papers.arxiv_2304_07582

open SymbolicDynamics SymbolicDynamics.FullShift Function Set
open scoped BigOperators

/-! ### 1. Left coset choice functions -/

section LeftCosetChoice

variable {G : Type*} [Group G]

/-- A **left coset choice function** (transversal) for `H ≤ G` is a section `ζ : G ⧸ H → G`
selecting a representative in each left coset `q : G ⧸ H`. -/
def IsLeftCosetChoice (H : Subgroup G) (ζ : G ⧸ H → G) : Prop :=
  ∀ q : G ⧸ H, (ζ q : G ⧸ H) = q

/-- Definitional expansion of `IsLeftCosetChoice`. -/
theorem isLeftCosetChoice_def (H : Subgroup G) (ζ : G ⧸ H → G) :
    IsLeftCosetChoice H ζ = ∀ q : G ⧸ H, (ζ q : G ⧸ H) = q := by rfl

@[simp, grind =]
theorem isLeftCosetChoice_iff {H : Subgroup G} {ζ : G ⧸ H → G} :
    IsLeftCosetChoice H ζ ↔ ∀ q : G ⧸ H, (ζ q : G ⧸ H) = q := by rfl

/-- `Quotient.out : G ⧸ H → G` is a left coset choice function for every subgroup `H ≤ G`. -/
theorem isLeftCosetChoice_out (H : Subgroup G) :
    IsLeftCosetChoice H (Quotient.out : G ⧸ H → G) :=
  QuotientGroup.out_eq'

/-- Every left coset choice function is injective. -/
theorem IsLeftCosetChoice.injective {H : Subgroup G} {ζ : G ⧸ H → G}
    (hζ : IsLeftCosetChoice H ζ) : Injective ζ := fun q₁ q₂ h ↦ by
  rw [← hζ q₁, ← hζ q₂, h]

/-- For every `g : G`, the deviation `(ζ (g : G ⧸ H))⁻¹ * g` lies in `H`. -/
theorem IsLeftCosetChoice.mem_subgroup {H : Subgroup G} {ζ : G ⧸ H → G}
    (hζ : IsLeftCosetChoice H ζ) (g : G) : (ζ (g : G ⧸ H))⁻¹ * g ∈ H :=
  QuotientGroup.eq.mp (hζ (g : G ⧸ H))

/-- For every `g : G` and `q : G ⧸ H`, the cocycle factor `(ζ (g • q))⁻¹ * (g * ζ q)` lies in
`H`. -/
theorem IsLeftCosetChoice.mul_mem_subgroup {H : Subgroup G} {ζ : G ⧸ H → G}
    (hζ : IsLeftCosetChoice H ζ) (g : G) (q : G ⧸ H) :
    (ζ (g • q))⁻¹ * (g * ζ q) ∈ H := by
  refine QuotientGroup.eq.mp ?_
  rw [hζ (g • q), ← smul_eq_mul, ← MulAction.Quotient.smul_mk, hζ q]

/-- For any `q : G ⧸ H` and `h : H`, `ζ q * h.1` belongs to the left coset `q`. -/
theorem IsLeftCosetChoice.mk_mul {H : Subgroup G} {ζ : G ⧸ H → G}
    (hζ : IsLeftCosetChoice H ζ) (q : G ⧸ H) (h : H) :
    ((ζ q * h.1 : G) : G ⧸ H) = q :=
  (QuotientGroup.mk_mul_of_mem (ζ q) h.2).trans (hζ q)

end LeftCosetChoice

/-! ### 2. Induced coset shifts and construction conjugacy -/

section CosetShiftAndHomeomorph

variable {A G : Type*} [Group G]

/-- Induced `G`-shift action on `(G ⧸ H) → (H → A)` determined by a left coset choice function `ζ`:
`g` permutes cosets via `q ↦ g • q` and shifts the `H`-configuration on `g • q` by the subgroup
cocycle `(ζ (g • q))⁻¹ * (g * ζ q) ∈ H`. -/
def cosetShift (H : Subgroup G) (ζ : G ⧸ H → G) (hζ : IsLeftCosetChoice H ζ)
    (g : G) (w : (G ⧸ H) → (H → A)) : (G ⧸ H) → (H → A) :=
  fun q ↦ mulShift ⟨(ζ (g • q))⁻¹ * (g * ζ q), hζ.mul_mem_subgroup g q⟩ (w (g • q))

/-- Definitional expansion of `cosetShift`. -/
theorem cosetShift_def (H : Subgroup G) (ζ : G ⧸ H → G) (hζ : IsLeftCosetChoice H ζ)
    (g : G) (w : (G ⧸ H) → (H → A)) :
    cosetShift H ζ hζ g w =
      fun q ↦ mulShift ⟨(ζ (g • q))⁻¹ * (g * ζ q), hζ.mul_mem_subgroup g q⟩ (w (g • q)) := by rfl

@[simp, grind =]
theorem cosetShift_apply (H : Subgroup G) (ζ : G ⧸ H → G) (hζ : IsLeftCosetChoice H ζ)
    (g : G) (w : (G ⧸ H) → (H → A)) (q : G ⧸ H) :
    cosetShift H ζ hζ g w q =
      mulShift ⟨(ζ (g • q))⁻¹ * (g * ζ q), hζ.mul_mem_subgroup g q⟩ (w (g • q)) := by rfl

variable [TopologicalSpace A]

/-- Homeomorphic identification `κ_ζ : ((G ⧸ H) → (H → A)) ≃ₜ (G → A)` assembling an
`H`-configuration on each left coset `q : G ⧸ H` into a global configuration on `G`. -/
def freeExtensionHomeomorph (H : Subgroup G) (ζ : G ⧸ H → G) (hζ : IsLeftCosetChoice H ζ) :
    ((G ⧸ H) → (H → A)) ≃ₜ (G → A) where
  toFun w x := w (x : G ⧸ H) ⟨(ζ (x : G ⧸ H))⁻¹ * x, hζ.mem_subgroup x⟩
  invFun x q h := x (ζ q * h.1)
  left_inv w := funext fun q ↦ funext fun h ↦ by
    have hq : ((ζ q * h.1 : G) : G ⧸ H) = q := hζ.mk_mul q h
    refine congr_arg₂ w hq (Subtype.ext ?_)
    dsimp only
    rw [hq, inv_mul_cancel_left]
  right_inv x := funext fun g ↦ congrArg x (mul_inv_cancel_left _ _)
  continuous_toFun := continuous_pi fun g ↦
    (continuous_apply (⟨(ζ (g : G ⧸ H))⁻¹ * g, hζ.mem_subgroup g⟩ : H)).comp
      (continuous_apply (g : G ⧸ H))
  continuous_invFun := continuous_pi fun q ↦ continuous_pi fun h ↦
    continuous_apply (ζ q * h.1)

/-- Definitional expansion of `freeExtensionHomeomorph`. -/
theorem freeExtensionHomeomorph_def (H : Subgroup G) (ζ : G ⧸ H → G)
    (hζ : IsLeftCosetChoice H ζ) (w : (G ⧸ H) → (H → A)) :
    freeExtensionHomeomorph H ζ hζ w =
      fun (x : G) ↦ w (x : G ⧸ H) ⟨(ζ (x : G ⧸ H))⁻¹ * x, hζ.mem_subgroup x⟩ := by rfl

/-- Definitional expansion of `(freeExtensionHomeomorph H ζ hζ).symm`. -/
theorem freeExtensionHomeomorph_symm_def (H : Subgroup G) (ζ : G ⧸ H → G)
    (hζ : IsLeftCosetChoice H ζ) (x : G → A) :
    (freeExtensionHomeomorph H ζ hζ).symm x = fun (q : G ⧸ H) (h : H) ↦ x (ζ q * h.1) := by rfl

@[simp, grind =]
theorem freeExtensionHomeomorph_apply (H : Subgroup G) (ζ : G ⧸ H → G)
    (hζ : IsLeftCosetChoice H ζ) (w : (G ⧸ H) → (H → A)) (x : G) :
    freeExtensionHomeomorph H ζ hζ w x =
      w (x : G ⧸ H) ⟨(ζ (x : G ⧸ H))⁻¹ * x, hζ.mem_subgroup x⟩ := by rfl

@[simp, grind =]
theorem freeExtensionHomeomorph_symm_apply (H : Subgroup G) (ζ : G ⧸ H → G)
    (hζ : IsLeftCosetChoice H ζ) (x : G → A) (q : G ⧸ H) (h : H) :
    (freeExtensionHomeomorph H ζ hζ).symm x q h = x (ζ q * h.1) := by rfl

/-- Evaluating `freeExtensionHomeomorph H ζ hζ w` at `ζ q * h.1` recovers `w q h`. -/
theorem freeExtensionHomeomorph_apply_mul (H : Subgroup G) (ζ : G ⧸ H → G)
    (hζ : IsLeftCosetChoice H ζ) (w : (G ⧸ H) → (H → A)) (q : G ⧸ H) (h : H) :
    freeExtensionHomeomorph H ζ hζ w (ζ q * h.1) = w q h :=
  congrFun (congrFun ((freeExtensionHomeomorph H ζ hζ).symm_apply_apply w) q) h

/-- **Construction conjugacy**: `freeExtensionHomeomorph H ζ hζ` intertwines `cosetShift H ζ hζ g`
with the full-shift action `mulShift g` for every `g : G`. -/
@[simp]
theorem freeExtensionHomeomorph_cosetShift (H : Subgroup G) (ζ : G ⧸ H → G)
    (hζ : IsLeftCosetChoice H ζ) (g : G) (w : (G ⧸ H) → (H → A)) :
    freeExtensionHomeomorph H ζ hζ (cosetShift H ζ hζ g w) =
      mulShift g (freeExtensionHomeomorph H ζ hζ w) := by
  funext x
  simp only [freeExtensionHomeomorph_apply, cosetShift_apply, mulShift_apply]
  have hsmul : g • (x : G ⧸ H) = ((g * x : G) : G ⧸ H) := rfl
  refine congr_arg₂ w hsmul (Subtype.ext ?_)
  change (ζ (g • (x : G ⧸ H)))⁻¹ * (g * ζ (x : G ⧸ H)) * ((ζ (x : G ⧸ H))⁻¹ * x) =
    (ζ ((g * x : G) : G ⧸ H))⁻¹ * (g * x)
  rw [hsmul, mul_assoc, mul_assoc, mul_inv_cancel_left]

@[simp]
theorem cosetShift_one (H : Subgroup G) (ζ : G ⧸ H → G) (hζ : IsLeftCosetChoice H ζ)
    (w : (G ⧸ H) → (H → A)) : cosetShift H ζ hζ 1 w = w :=
  (freeExtensionHomeomorph H ζ hζ).injective <| by
    rw [freeExtensionHomeomorph_cosetShift, mulShift_one]

/-- Composition of `cosetShift` agrees with multiplication in `G`. -/
theorem cosetShift_mul (H : Subgroup G) (ζ : G ⧸ H → G) (hζ : IsLeftCosetChoice H ζ)
    (g₁ g₂ : G) (w : (G ⧸ H) → (H → A)) :
    cosetShift H ζ hζ (g₁ * g₂) w = cosetShift H ζ hζ g₂ (cosetShift H ζ hζ g₁ w) :=
  (freeExtensionHomeomorph H ζ hζ).injective <| by
    simp only [freeExtensionHomeomorph_cosetShift, mulShift_mul]

/-- The induced coset shift map `cosetShift H ζ hζ g` is continuous. -/
@[fun_prop]
theorem continuous_cosetShift (H : Subgroup G) (ζ : G ⧸ H → G) (hζ : IsLeftCosetChoice H ζ)
    (g : G) : Continuous (cosetShift (A := A) H ζ hζ g) :=
  continuous_pi fun q ↦ (continuous_mulShift _).comp (continuous_apply (g • q))

end CosetShiftAndHomeomorph

/-! ### 3. Canonical `freeExtension`, transversal independence, and lattice properties -/

section FreeExtensionDef

variable {A G : Type*} [TopologicalSpace A] [Group G] {H : Subgroup G}

/-- The **free extension** of a subgroup subshift `Y : MulSubshift A H` to `G`, consisting of all
configurations `x : G → A` whose restriction `h ↦ x (g * h)` on every left coset `gH` belongs to
`Y`. -/
def freeExtension (Y : MulSubshift A H) : MulSubshift A G where
  carrier := {x : G → A | ∀ g : G, (fun h : H ↦ x (g * h.1)) ∈ Y}
  isClosed := by
    have heq : {x : G → A | ∀ g : G, (fun h : H ↦ x (g * h.1)) ∈ Y} =
        ⋂ g : G, (fun x (h : H) ↦ x (g * h.1)) ⁻¹' (Y : Set (H → A)) := by
      ext x; simp only [mem_ofPred_eq, mem_iInter, mem_preimage, SetLike.mem_coe]
    rw [heq]
    exact isClosed_iInter fun g ↦
      Y.isClosed.preimage (continuous_pi fun h ↦ continuous_apply (g * h.1))
  mapsTo g₁ x hx g₂ := by simpa only [mulShift_apply, mul_assoc] using hx (g₁ * g₂)

/-- Definitional expansion of `freeExtension`. -/
theorem freeExtension_def (Y : MulSubshift A H) :
    (freeExtension Y : Set (G → A)) =
      {x : G → A | ∀ g : G, (fun h : H ↦ x (g * h.1)) ∈ Y} := by rfl

@[simp, grind =]
theorem mem_freeExtension_iff {Y : MulSubshift A H} {x : G → A} :
    x ∈ freeExtension Y ↔ ∀ g : G, (fun h : H ↦ x (g * h.1)) ∈ Y := by rfl

/-- For any `x ∈ freeExtension Y` and `g : G`, the left-coset configuration `h ↦ x (g * h.1)`
belongs to `Y`. -/
theorem freeExtension_coset_mem {Y : MulSubshift A H} {x : G → A}
    (hx : x ∈ freeExtension Y) (g : G) : (fun h : H ↦ x (g * h.1)) ∈ Y :=
  mem_freeExtension_iff.mp hx g

/-- Restricting any configuration in `freeExtension Y` to `H` yields a configuration in `Y`. -/
theorem freeExtension_restrict_mem {Y : MulSubshift A H} {x : G → A}
    (hx : x ∈ freeExtension Y) : (fun h : H ↦ x h.1) ∈ Y := by
  simpa only [one_mul] using hx 1

/-- For any left coset choice function `ζ : G ⧸ H → G`, the carrier of `freeExtension Y` equals the
`freeExtensionHomeomorph H ζ hζ`-image of the product `Set.univ.pi (fun _ ↦ (Y : Set (H → A)))`. -/
theorem coe_freeExtension_eq_image_homeomorph (Y : MulSubshift A H)
    (ζ : G ⧸ H → G) (hζ : IsLeftCosetChoice H ζ) :
    (freeExtension Y : Set (G → A)) =
      freeExtensionHomeomorph H ζ hζ '' Set.univ.pi (fun _ : G ⧸ H ↦ (Y : Set (H → A))) := by
  ext x
  rw [SetLike.mem_coe, mem_freeExtension_iff, Homeomorph.image_eq_preimage_symm,
    mem_preimage, mem_univ_pi]
  simp only [SetLike.mem_coe]
  refine ⟨fun hx q ↦ hx (ζ q), fun hx g ↦ ?_⟩
  let q : G ⧸ H := (g : G ⧸ H)
  let k : H := ⟨(ζ q)⁻¹ * g, hζ.mem_subgroup g⟩
  have hshift : (fun h : H ↦ x (g * h.1)) = mulShift k (fun h : H ↦ x (ζ q * h.1)) :=
    funext fun h ↦ by
      simp only [mulShift_apply, Subgroup.coe_mul, k, mul_assoc, mul_inv_cancel_left]
  rw [hshift]
  exact Y.mapsTo k (hx q)

/-- Assembling a coset-indexed family of configurations in `Y` via `freeExtensionHomeomorph H ζ hζ`
yields a configuration in `freeExtension Y`. -/
theorem freeExtensionHomeomorph_mem {Y : MulSubshift A H} {ζ : G ⧸ H → G}
    (hζ : IsLeftCosetChoice H ζ) {w : (G ⧸ H) → (H → A)} (hw : ∀ q, w q ∈ Y) :
    freeExtensionHomeomorph H ζ hζ w ∈ freeExtension Y := by
  rw [← SetLike.mem_coe, coe_freeExtension_eq_image_homeomorph Y ζ hζ]
  exact mem_image_of_mem _ fun q _ ↦ hw q

/-- Every coset component of `(freeExtensionHomeomorph H ζ hζ).symm x` for `x ∈ freeExtension Y`
belongs to `Y`. -/
theorem freeExtensionHomeomorph_symm_mem {Y : MulSubshift A H} {ζ : G ⧸ H → G}
    (hζ : IsLeftCosetChoice H ζ) {x : G → A} (hx : x ∈ freeExtension Y) (q : G ⧸ H) :
    (freeExtensionHomeomorph H ζ hζ).symm x q ∈ Y :=
  mem_freeExtension_iff.mp hx (ζ q)

/-- **Choice-function independence**: for any `Y : MulSubshift A H` and any two left coset choice
functions `ζ₁, ζ₂ : G ⧸ H → G`, the images of `Y^(G ⧸ H)` under `freeExtensionHomeomorph H ζ₁` and
`freeExtensionHomeomorph H ζ₂` coincide. -/
theorem freeExtensionHomeomorph_image_pi_eq (Y : MulSubshift A H)
    {ζ₁ ζ₂ : G ⧸ H → G} (hζ₁ : IsLeftCosetChoice H ζ₁) (hζ₂ : IsLeftCosetChoice H ζ₂) :
    freeExtensionHomeomorph H ζ₁ hζ₁ '' Set.univ.pi (fun _ : G ⧸ H ↦ (Y : Set (H → A))) =
      freeExtensionHomeomorph H ζ₂ hζ₂ '' Set.univ.pi (fun _ : G ⧸ H ↦ (Y : Set (H → A))) :=
  (coe_freeExtension_eq_image_homeomorph Y ζ₁ hζ₁).symm.trans
    (coe_freeExtension_eq_image_homeomorph Y ζ₂ hζ₂)

/-- Every configuration `y ∈ Y` extends to a configuration `x ∈ freeExtension Y` agreeing with `y`
on `H`. -/
theorem exists_mem_freeExtension_restrict_eq {Y : MulSubshift A H} {y : H → A}
    (hy : y ∈ Y) : ∃ x ∈ freeExtension Y, ∀ h : H, x h.1 = y h := by
  let κ := freeExtensionHomeomorph (A := A) H Quotient.out (isLeftCosetChoice_out H)
  have hx₀ : κ (fun _ ↦ y) ∈ freeExtension Y :=
    freeExtensionHomeomorph_mem (isLeftCosetChoice_out H) fun _ ↦ hy
  refine ⟨mulShift (Quotient.out ((1 : G) : G ⧸ H)) (κ (fun _ ↦ y)),
    (freeExtension Y).mapsTo _ hx₀, fun h ↦ ?_⟩
  rw [mulShift_apply]
  exact freeExtensionHomeomorph_apply_mul H Quotient.out (isLeftCosetChoice_out H) _ _ h

/-- Extending a `G`-subshift pulled back to `(⊤ : Subgroup G)` along `Subgroup.topEquiv` recovers
the original `G`-subshift (`X^{\uparrow G} = X` when `H = G`). -/
@[simp]
theorem freeExtension_comapMulEquiv_topEquiv (X : MulSubshift A G) :
    freeExtension (X.comapMulEquiv Subgroup.topEquiv) = X := by
  ext x
  simp only [mem_freeExtension_iff, MulSubshift.mem_comapMulEquiv_iff]
  refine ⟨fun hx ↦ ?_, fun hx g ↦ ?_⟩
  · simpa only [Subgroup.topEquiv_symm_apply_coe, one_mul] using hx 1
  · have hshift : (fun g₂ : G ↦ x (g * (Subgroup.topEquiv.symm g₂).1)) = mulShift g x :=
      funext fun g₂ ↦ by simp [mulShift_apply]
    rw [hshift]
    exact X.mapsTo g hx

@[simp]
theorem freeExtension_bot : freeExtension (⊥ : MulSubshift A H) = ⊥ := by
  ext x; simp only [mem_freeExtension_iff, MulSubshift.notMem_bot, iff_false, not_forall]
  exact ⟨1, id⟩

@[simp]
theorem freeExtension_top : freeExtension (⊤ : MulSubshift A H) = ⊤ := by
  ext x; simp

/-- `freeExtension Y` is nonempty if and only if `Y` is nonempty. -/
theorem freeExtension_nonempty_iff {Y : MulSubshift A H} :
    (freeExtension Y : Set (G → A)).Nonempty ↔ (Y : Set (H → A)).Nonempty :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨fun h ↦ x h.1, freeExtension_restrict_mem hx⟩,
    fun ⟨_, hy⟩ ↦ let ⟨x, hx, _⟩ := exists_mem_freeExtension_restrict_eq hy; ⟨x, hx⟩⟩

/-- Taking free extensions is monotone in the base subshift. -/
theorem freeExtension_mono {Y₁ Y₂ : MulSubshift A H} (h : Y₁ ≤ Y₂) :
    freeExtension Y₁ ≤ freeExtension Y₂ := fun _ hx g ↦ h (hx g)

@[simp]
theorem freeExtension_le_iff {Y₁ Y₂ : MulSubshift A H} :
    freeExtension Y₁ ≤ freeExtension Y₂ ↔ Y₁ ≤ Y₂ := by
  refine ⟨fun h y hy ↦ ?_, freeExtension_mono⟩
  obtain ⟨x, hx₁, hxy⟩ := exists_mem_freeExtension_restrict_eq hy
  simpa only [funext hxy] using freeExtension_restrict_mem (h hx₁)

/-- Taking free extensions is injective on `MulSubshift A H`. -/
theorem freeExtension_injective :
    Injective (freeExtension (A := A) (H := H)) := fun _ _ h ↦
  le_antisymm (freeExtension_le_iff.mp h.le) (freeExtension_le_iff.mp h.ge)

@[simp]
theorem freeExtension_eq_iff {Y₁ Y₂ : MulSubshift A H} :
    freeExtension Y₁ = freeExtension Y₂ ↔ Y₁ = Y₂ :=
  freeExtension_injective.eq_iff

/-- Free extensions commute with arbitrary `sInf` intersections of subshifts. -/
theorem freeExtension_sInf (S : Set (MulSubshift A H)) :
    freeExtension (sInf S) = sInf (freeExtension '' S) := by
  ext x
  simp only [mem_freeExtension_iff, MulSubshift.mem_sInf, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  exact ⟨fun h X hX g ↦ h g X hX, fun h g X hX ↦ h X hX g⟩

/-- Free extensions commute with arbitrary indexed `⨅` intersections of subshifts. -/
theorem freeExtension_iInf {ι : Sort*} (Y : ι → MulSubshift A H) :
    freeExtension (⨅ i, Y i) = ⨅ i, freeExtension (Y i) := by
  rw [iInf, iInf, freeExtension_sInf, ← range_comp]; rfl

end FreeExtensionDef

/-! ### 4. Coset-slice partition and admissible-block factorization -/

section CosetSlice

variable {G : Type*} [Group G]

/-- The **coset slice** of a finite subset `F : Finset G` along a left coset `q : G ⧸ H` with
respect to `ζ : G ⧸ H → G`, consisting of all `h : H` with `ζ q * h.1 ∈ F`. -/
def cosetSlice (H : Subgroup G) (ζ : G ⧸ H → G) (F : Finset G) (q : G ⧸ H) : Finset H :=
  (F.finite_toSet.preimage
    (((mul_right_injective (ζ q)).comp Subtype.val_injective).injOn)).toFinset

/-- Definitional expansion of `cosetSlice`. -/
theorem cosetSlice_def (H : Subgroup G) (ζ : G ⧸ H → G) (F : Finset G) (q : G ⧸ H) :
    (cosetSlice H ζ F q : Set H) = {h : H | ζ q * h.1 ∈ F} := by
  ext h; simp [cosetSlice]

@[simp, grind =]
theorem mem_cosetSlice_iff {H : Subgroup G} {ζ : G ⧸ H → G} {F : Finset G} {q : G ⧸ H} {h : H} :
    h ∈ cosetSlice H ζ F q ↔ ζ q * h.1 ∈ F := by
  simp [cosetSlice]

/-- For a left coset choice function `ζ`, `cosetSlice H ζ F q` is nonempty iff `F` meets `q`. -/
theorem cosetSlice_nonempty_iff_exists {H : Subgroup G} {ζ : G ⧸ H → G}
    (hζ : IsLeftCosetChoice H ζ) (F : Finset G) (q : G ⧸ H) :
    (cosetSlice H ζ F q).Nonempty ↔ ∃ g ∈ F, (g : G ⧸ H) = q := by
  refine ⟨fun ⟨h, hh⟩ ↦ ⟨ζ q * h.1, mem_cosetSlice_iff.mp hh, hζ.mk_mul q h⟩,
    fun ⟨g, hgF, hgq⟩ ↦ ?_⟩
  have hmem : (ζ q)⁻¹ * g ∈ H := hgq ▸ hζ.mem_subgroup g
  exact ⟨⟨(ζ q)⁻¹ * g, hmem⟩, mem_cosetSlice_iff.mpr (by rw [mul_inv_cancel_left]; exact hgF)⟩

/-- For every coset `q` in the quotient image of `F`, `cosetSlice H ζ F q` is nonempty. -/
theorem cosetSlice_nonempty {H : Subgroup G} [DecidableEq (G ⧸ H)] {ζ : G ⧸ H → G}
    (hζ : IsLeftCosetChoice H ζ) {F : Finset G} {q : G ⧸ H}
    (hq : q ∈ F.image (fun g : G ↦ (g : G ⧸ H))) : (cosetSlice H ζ F q).Nonempty := by
  rcases Finset.mem_image.mp hq with ⟨g, hgF, rfl⟩
  exact (cosetSlice_nonempty_iff_exists hζ F _).mpr ⟨g, hgF, rfl⟩

/-- The cardinalities of the coset slices `cosetSlice H ζ F q` over `q ∈ F.image mk` sum to
`F.card`. -/
theorem sum_card_cosetSlice {H : Subgroup G} [DecidableEq (G ⧸ H)] {ζ : G ⧸ H → G}
    (hζ : IsLeftCosetChoice H ζ) (F : Finset G) :
    ∑ q ∈ F.image (fun g : G ↦ (g : G ⧸ H)), (cosetSlice H ζ F q).card = F.card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun g : G ↦ (g : G ⧸ H))
    (t := F.image (fun g : G ↦ (g : G ⧸ H))) (fun _ hg ↦ Finset.mem_image_of_mem _ hg)]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.card_bij (fun h _ ↦ ζ q * h.1) ?_ ?_ ?_
  · intro h hh
    exact Finset.mem_filter.mpr ⟨mem_cosetSlice_iff.mp hh, hζ.mk_mul q h⟩
  · intro _ _ _ _ heq
    exact Subtype.ext (mul_left_cancel heq)
  · intro g hg
    rcases Finset.mem_filter.mp hg with ⟨hgF, hgq⟩
    have hmem : (ζ q)⁻¹ * g ∈ H := hgq ▸ hζ.mem_subgroup g
    exact ⟨⟨(ζ q)⁻¹ * g, hmem⟩,
      mem_cosetSlice_iff.mpr (by rw [mul_inv_cancel_left]; exact hgF), mul_inv_cancel_left _ _⟩

end CosetSlice

section AdmissibleBlocksFactorization

variable {A G : Type*} [TopologicalSpace A] [Group G] {H : Subgroup G}

/-- Canonical bijection factoring `F`-admissible blocks of `freeExtension Y` into the product of
coset-slice admissible blocks of `Y` over `q ∈ F.image mk`, valid whenever `Y` or `F` is
nonempty. -/
def admissibleBlocksFreeExtensionEquiv [DecidableEq (G ⧸ H)] (Y : MulSubshift A H)
    (ζ : G ⧸ H → G) (hζ : IsLeftCosetChoice H ζ) (F : Finset G)
    (hYF : (Y : Set (H → A)).Nonempty ∨ F.Nonempty) :
    admissibleBlocks (freeExtension Y : Set (G → A)) F ≃
      ∀ q : F.image (fun g : G ↦ (g : G ⧸ H)),
        admissibleBlocks (Y : Set (H → A)) (cosetSlice H ζ F q.1) where
  toFun w q :=
    ⟨fun h ↦ w.1 ⟨ζ q.1 * h.1.1, mem_cosetSlice_iff.mp h.2⟩, by
      rcases w.2 with ⟨x, hx, hxw⟩
      refine ⟨fun h : H ↦ x (ζ q.1 * h.1), hx (ζ q.1), funext fun h ↦ ?_⟩
      exact congrFun hxw ⟨ζ q.1 * h.1.1, mem_cosetSlice_iff.mp h.2⟩⟩
  invFun v :=
    ⟨fun g ↦
      (v ⟨(g.1 : G ⧸ H), Finset.mem_image_of_mem _ g.2⟩).1
        ⟨⟨(ζ (g.1 : G ⧸ H))⁻¹ * g.1, hζ.mem_subgroup g.1⟩,
          mem_cosetSlice_iff.mpr (by rw [mul_inv_cancel_left]; exact g.2)⟩, by
      classical
      have hY : (Y : Set (H → A)).Nonempty := by
        rcases hYF with hY | ⟨g₀, hg₀⟩
        · exact hY
        · rcases (v ⟨(g₀ : G ⧸ H), Finset.mem_image_of_mem _ hg₀⟩).2 with ⟨y₀, hy₀, _⟩
          exact ⟨y₀, hy₀⟩
      let y₀ : H → A := Classical.choose hY
      have hy₀ : y₀ ∈ Y := Classical.choose_spec hY
      let u : (G ⧸ H) → (H → A) := fun q ↦
        if hq : q ∈ F.image (fun g : G ↦ (g : G ⧸ H)) then Classical.choose (v ⟨q, hq⟩).2 else y₀
      have hu : ∀ q : G ⧸ H, u q ∈ Y := fun q ↦ by
        dsimp only [u]
        split_ifs with hq
        · exact (Classical.choose_spec (v ⟨q, hq⟩).2).1
        · exact hy₀
      let x : G → A := freeExtensionHomeomorph H ζ hζ u
      have hx : x ∈ freeExtension Y := freeExtensionHomeomorph_mem hζ hu
      refine ⟨x, hx, funext fun g ↦ ?_⟩
      have hq : (g.1 : G ⧸ H) ∈ F.image (fun g : G ↦ (g : G ⧸ H)) :=
        Finset.mem_image_of_mem _ g.2
      simp only [x, freeExtensionHomeomorph_apply, u, hq, ↓reduceDIte]
      exact congrFun (Classical.choose_spec (v ⟨(g.1 : G ⧸ H), hq⟩).2).2
        ⟨⟨(ζ (g.1 : G ⧸ H))⁻¹ * g.1, hζ.mem_subgroup g.1⟩,
          mem_cosetSlice_iff.mpr (by rw [mul_inv_cancel_left]; exact g.2)⟩⟩
  left_inv w := Subtype.ext <| funext fun g ↦
    congrArg w.1 (Subtype.ext (mul_inv_cancel_left _ _))
  right_inv v := funext fun q ↦ Subtype.ext <| funext fun h ↦ by
    have hkey : ∀ (q₁ q₂ : F.image (fun g : G ↦ (g : G ⧸ H)))
        (h₁ : cosetSlice H ζ F q₁.1) (h₂ : cosetSlice H ζ F q₂.1),
        q₁ = q₂ → h₁.1 = h₂.1 → (v q₁).1 h₁ = (v q₂).1 h₂ := by
      rintro q₁ _ h₁ h₂ rfl hh; exact congrArg (v q₁).1 (Subtype.ext hh)
    refine hkey _ q _ h (Subtype.ext (hζ.mk_mul q.1 h.1)) (Subtype.ext ?_)
    dsimp only
    rw [hζ.mk_mul q.1 h.1, inv_mul_cancel_left]

@[simp, grind =]
theorem coe_admissibleBlocksFreeExtensionEquiv_apply [DecidableEq (G ⧸ H)] (Y : MulSubshift A H)
    (ζ : G ⧸ H → G) (hζ : IsLeftCosetChoice H ζ) (F : Finset G)
    (hYF : (Y : Set (H → A)).Nonempty ∨ F.Nonempty)
    (w : admissibleBlocks (freeExtension Y : Set (G → A)) F)
    (q : F.image (fun g : G ↦ (g : G ⧸ H))) (h : cosetSlice H ζ F q.1) :
    (admissibleBlocksFreeExtensionEquiv Y ζ hζ F hYF w q : cosetSlice H ζ F q.1 → A) h =
      (w : F → A) ⟨ζ q.1 * h.1.1, mem_cosetSlice_iff.mp h.2⟩ := by rfl

@[simp, grind =]
theorem coe_admissibleBlocksFreeExtensionEquiv_symm_apply [DecidableEq (G ⧸ H)]
    (Y : MulSubshift A H) (ζ : G ⧸ H → G) (hζ : IsLeftCosetChoice H ζ) (F : Finset G)
    (hYF : (Y : Set (H → A)).Nonempty ∨ F.Nonempty)
    (v : ∀ q : F.image (fun g : G ↦ (g : G ⧸ H)),
      admissibleBlocks (Y : Set (H → A)) (cosetSlice H ζ F q.1))
    (g : F) :
    ((admissibleBlocksFreeExtensionEquiv Y ζ hζ F hYF).symm v : F → A) g =
      (v ⟨(g.1 : G ⧸ H), Finset.mem_image_of_mem _ g.2⟩ :
          cosetSlice H ζ F (g.1 : G ⧸ H) → A)
        ⟨⟨(ζ (g.1 : G ⧸ H))⁻¹ * g.1, hζ.mem_subgroup g.1⟩,
          mem_cosetSlice_iff.mpr (by rw [mul_inv_cancel_left]; exact g.2)⟩ := by rfl

/-- Product factorization of the number of `F`-admissible blocks of `freeExtension Y` for any
nonempty base subshift `Y : MulSubshift A H`. -/
theorem natCard_admissibleBlocks_freeExtension_eq_prod [DecidableEq (G ⧸ H)]
    (Y : MulSubshift A H) (ζ : G ⧸ H → G) (hζ : IsLeftCosetChoice H ζ) (F : Finset G)
    (hY : (Y : Set (H → A)).Nonempty) :
    Nat.card (admissibleBlocks (freeExtension Y : Set (G → A)) F) =
      ∏ q ∈ F.image (fun g : G ↦ (g : G ⧸ H)),
        Nat.card (admissibleBlocks (Y : Set (H → A)) (cosetSlice H ζ F q)) := by
  rw [Nat.card_congr (admissibleBlocksFreeExtensionEquiv Y ζ hζ F (.inl hY)), Nat.card_pi,
    Finset.prod_coe_sort (F.image (fun g : G ↦ (g : G ⧸ H)))
      (fun q ↦ Nat.card (admissibleBlocks (Y : Set (H → A)) (cosetSlice H ζ F q)))]

/-- Product factorization of the number of `F`-admissible blocks of `freeExtension Y` for any
nonempty finite window `F : Finset G` (holding even when `Y = ⊥`). -/
theorem natCard_admissibleBlocks_freeExtension_eq_prod_of_nonempty [DecidableEq (G ⧸ H)]
    (Y : MulSubshift A H) (ζ : G ⧸ H → G) (hζ : IsLeftCosetChoice H ζ) {F : Finset G}
    (hF : F.Nonempty) :
    Nat.card (admissibleBlocks (freeExtension Y : Set (G → A)) F) =
      ∏ q ∈ F.image (fun g : G ↦ (g : G ⧸ H)),
        Nat.card (admissibleBlocks (Y : Set (H → A)) (cosetSlice H ζ F q)) := by
  rw [Nat.card_congr (admissibleBlocksFreeExtensionEquiv Y ζ hζ F (.inr hF)), Nat.card_pi,
    Finset.prod_coe_sort (F.image (fun g : G ↦ (g : G ⧸ H)))
      (fun q ↦ Nat.card (admissibleBlocks (Y : Set (H → A)) (cosetSlice H ζ F q)))]

/-- Canonical bijection between `U`-admissible blocks of `Y` and `U.map Subtype.val`-admissible
blocks of `freeExtension Y` (holding unconditionally, including when `Y = ⊥` or `U = ∅`). -/
def admissibleBlocksFreeExtensionMapEquiv (Y : MulSubshift A H) (U : Finset H) :
    admissibleBlocks (freeExtension Y : Set (G → A))
        (U.map ⟨Subtype.val, Subtype.val_injective⟩) ≃
      admissibleBlocks (Y : Set (H → A)) U where
  toFun w :=
    ⟨fun u ↦ w.1 ⟨u.1.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩, by
      rcases w.2 with ⟨x, hx, hxw⟩
      refine ⟨fun h : H ↦ x h.1, freeExtension_restrict_mem hx, funext fun u ↦ ?_⟩
      exact congrFun hxw ⟨u.1.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩⟩
  invFun v :=
    ⟨fun g ↦ v.1 ⟨⟨g.1, let ⟨h, _, hh⟩ := Finset.mem_map.mp g.2; hh ▸ h.2⟩, by
      rcases Finset.mem_map.mp g.2 with ⟨h, hhU, hh⟩
      dsimp only [Function.Embedding.coeFn_mk] at hh
      exact (Subtype.ext hh : h = ⟨g.1, _⟩) ▸ hhU⟩, by
      rcases v.2 with ⟨y, hy, hyv⟩
      obtain ⟨x, hx, hxy⟩ := exists_mem_freeExtension_restrict_eq hy
      refine ⟨x, hx, funext fun g ↦ ?_⟩
      rcases Finset.mem_map.mp g.2 with ⟨h, hhU, hhg⟩
      dsimp only [Function.Embedding.coeFn_mk] at hhg
      have hsub : (⟨⟨g.1, let ⟨h, _, hh⟩ := Finset.mem_map.mp g.2; hh ▸ h.2⟩, by
          rcases Finset.mem_map.mp g.2 with ⟨h', hh', hh⟩
          dsimp only [Function.Embedding.coeFn_mk] at hh
          exact (Subtype.ext hh : h' = ⟨g.1, _⟩) ▸ hh'⟩ : U) = ⟨h, hhU⟩ :=
        Subtype.ext (Subtype.ext hhg.symm)
      change x g.1 = v.1 _
      rw [hsub, ← congrFun hyv ⟨h, hhU⟩]
      dsimp only
      rw [← hxy h]
      exact congrArg x hhg.symm⟩
  left_inv w := Subtype.ext <| funext fun g ↦ congrArg w.1 (Subtype.ext rfl)
  right_inv v := Subtype.ext <| funext fun u ↦ congrArg v.1 (Subtype.ext (Subtype.ext rfl))

@[simp, grind =]
theorem coe_admissibleBlocksFreeExtensionMapEquiv_apply (Y : MulSubshift A H) (U : Finset H)
    (w : admissibleBlocks (freeExtension Y : Set (G → A))
      (U.map ⟨Subtype.val, Subtype.val_injective⟩)) (u : U) :
    (admissibleBlocksFreeExtensionMapEquiv Y U w : U → A) u =
      (w : U.map ⟨Subtype.val, Subtype.val_injective⟩ → A)
        ⟨u.1.1, Finset.mem_map.mpr ⟨u.1, u.2, rfl⟩⟩ := by rfl

@[simp, grind =]
theorem coe_admissibleBlocksFreeExtensionMapEquiv_symm_apply (Y : MulSubshift A H) (U : Finset H)
    (v : admissibleBlocks (Y : Set (H → A)) U) (u : H) (hu : u ∈ U) :
    ((admissibleBlocksFreeExtensionMapEquiv Y U).symm v :
        U.map ⟨Subtype.val, Subtype.val_injective⟩ → A)
      ⟨u.1, Finset.mem_map_of_mem ⟨Subtype.val, Subtype.val_injective⟩ hu⟩ =
      (v : U → A) ⟨u, hu⟩ :=
  congrFun (congrArg Subtype.val ((admissibleBlocksFreeExtensionMapEquiv Y U).right_inv v)) ⟨u, hu⟩

/-- For every `U : Finset H`, the number of admissible blocks of `freeExtension Y` on
`U.map Subtype.val` equals the number of `U`-admissible blocks of `Y`. -/
theorem natCard_admissibleBlocks_freeExtension_map (Y : MulSubshift A H) (U : Finset H) :
    Nat.card (admissibleBlocks (freeExtension Y : Set (G → A))
        (U.map ⟨Subtype.val, Subtype.val_injective⟩)) =
      Nat.card (admissibleBlocks (Y : Set (H → A)) U) :=
  Nat.card_congr (admissibleBlocksFreeExtensionMapEquiv Y U)

end AdmissibleBlocksFactorization

/-! ### 5. Subgroup-inclusion free extensions and iterated tower law -/

section FreeExtensionOfLE

variable {A G : Type*} [TopologicalSpace A] [Group G] {K H : Subgroup G}

/-- Free extension of a subshift `Y : MulSubshift A K` along an inclusion `hKH : K ≤ H` of
subgroups of `G`, producing a subshift in `MulSubshift A H`. -/
def freeExtensionOfLE (Y : MulSubshift A K) (hKH : K ≤ H) : MulSubshift A H where
  carrier := {y : H → A | ∀ h : H, (fun k : K ↦ y ⟨h.1 * k.1, H.mul_mem h.2 (hKH k.2)⟩) ∈ Y}
  isClosed := by
    have heq : {y : H → A | ∀ h : H,
          (fun k : K ↦ y ⟨h.1 * k.1, H.mul_mem h.2 (hKH k.2)⟩) ∈ Y} =
        ⋂ h : H, (fun y (k : K) ↦ y ⟨h.1 * k.1, H.mul_mem h.2 (hKH k.2)⟩) ⁻¹'
          (Y : Set (K → A)) := by
      ext y; simp only [mem_ofPred_eq, mem_iInter, mem_preimage, SetLike.mem_coe]
    rw [heq]
    exact isClosed_iInter fun h ↦
      Y.isClosed.preimage (continuous_pi fun k ↦ continuous_apply _)
  mapsTo h₁ y hy h₂ := by
    have heq : (fun k : K ↦ mulShift h₁ y ⟨h₂.1 * k.1, H.mul_mem h₂.2 (hKH k.2)⟩) =
        (fun k : K ↦ y ⟨(h₁ * h₂).1 * k.1, H.mul_mem (h₁ * h₂).2 (hKH k.2)⟩) :=
      funext fun k ↦ congrArg y (Subtype.ext (mul_assoc h₁.1 h₂.1 k.1).symm)
    rw [heq]
    exact hy (h₁ * h₂)

/-- Definitional expansion of `freeExtensionOfLE`. -/
theorem freeExtensionOfLE_def (Y : MulSubshift A K) (hKH : K ≤ H) :
    (freeExtensionOfLE Y hKH : Set (H → A)) =
      {y : H → A | ∀ h : H, (fun k : K ↦ y ⟨h.1 * k.1, H.mul_mem h.2 (hKH k.2)⟩) ∈ Y} := by rfl

@[simp, grind =]
theorem mem_freeExtensionOfLE_iff {Y : MulSubshift A K} {hKH : K ≤ H} {y : H → A} :
    y ∈ freeExtensionOfLE Y hKH ↔
      ∀ h : H, (fun k : K ↦ y ⟨h.1 * k.1, H.mul_mem h.2 (hKH k.2)⟩) ∈ Y := by rfl

/-- **Tower law for free extensions**: extending `Y : MulSubshift A K` first to `H` (for `K ≤ H`)
and then to `G` yields the same `G`-subshift as extending `Y` directly to `G`. -/
theorem freeExtension_freeExtensionOfLE (Y : MulSubshift A K) (hKH : K ≤ H) :
    freeExtension (freeExtensionOfLE Y hKH) = freeExtension Y := by
  ext x
  simp only [mem_freeExtension_iff, mem_freeExtensionOfLE_iff]
  refine ⟨fun hx g ↦ ?_, fun hx g h ↦ ?_⟩
  · simpa only [OneMemClass.coe_one, one_mul] using hx g 1
  · simpa only [mul_assoc] using hx (g * h.1)

/-- `freeExtensionOfLE Y hKH` is nonempty if and only if `Y` is nonempty. -/
theorem freeExtensionOfLE_nonempty_iff {Y : MulSubshift A K} (hKH : K ≤ H) :
    (freeExtensionOfLE Y hKH : Set (H → A)).Nonempty ↔ (Y : Set (K → A)).Nonempty := by
  rw [← freeExtension_nonempty_iff, freeExtension_freeExtensionOfLE, freeExtension_nonempty_iff]

end FreeExtensionOfLE

/-! ### 6. Topological entropy invariance under free extensions -/

section FreeExtensionEntropy

variable {A G : Type*} [TopologicalSpace A] [Finite A] [Group G]

/-- **Free-extension topological entropy invariance**: for any group `G`, subgroup `H ≤ G`, finite
alphabet `A`, and nonempty subshift `Y : MulSubshift A H`, `(freeExtension Y).topEntropy =
Y.topEntropy`. -/
theorem topEntropy_freeExtension {H : Subgroup G} {Y : MulSubshift A H}
    (hY : (Y : Set (H → A)).Nonempty) :
    (freeExtension Y).topEntropy = Y.topEntropy := by
  classical
  refine le_antisymm ?_ ?_
  · refine (MulSubshift.le_topEntropy_iff Y).mpr fun U hU ↦ ?_
    let F : Finset G := U.map ⟨Subtype.val, Subtype.val_injective⟩
    have hF : F.Nonempty := hU.map
    have hcard : Nat.card (admissibleBlocks (freeExtension Y : Set (G → A)) F) =
        Nat.card (admissibleBlocks (Y : Set (H → A)) U) :=
      natCard_admissibleBlocks_freeExtension_map Y U
    have hFcard : F.card = U.card := Finset.card_map _
    simpa only [hcard, hFcard] using (freeExtension Y).topEntropy_le_div hF
  · refine (MulSubshift.le_topEntropy_iff (freeExtension Y)).mpr fun F hF ↦ ?_
    let ζ : G ⧸ H → G := Quotient.out
    have hζ : IsLeftCosetChoice H ζ := isLeftCosetChoice_out H
    let Q : Finset (G ⧸ H) := F.image fun g : G ↦ (g : G ⧸ H)
    have hprod : Nat.card (admissibleBlocks (freeExtension Y : Set (G → A)) F) =
        ∏ q ∈ Q, Nat.card (admissibleBlocks (Y : Set (H → A)) (cosetSlice H ζ F q)) :=
      natCard_admissibleBlocks_freeExtension_eq_prod_of_nonempty Y ζ hζ hF
    have hpos_slice : ∀ q ∈ Q,
        0 < Nat.card (admissibleBlocks (Y : Set (H → A)) (cosetSlice H ζ F q)) := fun q _ ↦ by
      have _ : Nonempty (admissibleBlocks (Y : Set (H → A)) (cosetSlice H ζ F q)) :=
        (admissibleBlocks_nonempty_iff.mpr hY).to_subtype
      exact Nat.card_pos
    have hlog : Real.log (Nat.card (admissibleBlocks (freeExtension Y : Set (G → A)) F) : ℝ) =
        ∑ q ∈ Q,
          Real.log (Nat.card (admissibleBlocks (Y : Set (H → A)) (cosetSlice H ζ F q)) : ℝ) := by
      rw [hprod, Nat.cast_prod]
      exact Real.log_prod fun q hq ↦ Nat.cast_ne_zero.mpr (hpos_slice q hq).ne'
    have hterm : ∀ q ∈ Q,
        ((cosetSlice H ζ F q).card : ℝ) * Y.topEntropy ≤
          Real.log (Nat.card (admissibleBlocks (Y : Set (H → A)) (cosetSlice H ζ F q)) : ℝ) :=
      fun q hq ↦ by
        have hq_ne : (cosetSlice H ζ F q).Nonempty := cosetSlice_nonempty hζ hq
        have hdiv := Y.topEntropy_le_div hq_ne
        have hq_pos : (0 : ℝ) < (cosetSlice H ζ F q).card := Nat.cast_pos.mpr hq_ne.card_pos
        rw [mul_comm]
        exact (le_div_iff₀ hq_pos).mp hdiv
    have hsum_le : (F.card : ℝ) * Y.topEntropy ≤
        Real.log (Nat.card (admissibleBlocks (freeExtension Y : Set (G → A)) F) : ℝ) := by
      rw [hlog, ← sum_card_cosetSlice hζ F, Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_le_sum hterm
    have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
    rw [le_div_iff₀ hF_pos, mul_comm]
    exact hsum_le

/-- Free-extension topological entropy invariance along subgroup inclusions `K ≤ H`. -/
theorem topEntropy_freeExtensionOfLE {K H : Subgroup G} {Y : MulSubshift A K}
    (hKH : K ≤ H) (hY : (Y : Set (K → A)).Nonempty) :
    (freeExtensionOfLE Y hKH).topEntropy = Y.topEntropy := by
  have hY' : ((freeExtensionOfLE Y hKH : MulSubshift A H) : Set (H → A)).Nonempty :=
    (freeExtensionOfLE_nonempty_iff hKH).mpr hY
  rw [← topEntropy_freeExtension hY', freeExtension_freeExtensionOfLE, topEntropy_freeExtension hY]

end FreeExtensionEntropy

/-! ### 7. Non-vacuity and separation witnesses on `evenIntSubgroup ≤ Multiplicative ℤ` -/

section Witnesses

/-- The index-`2` subgroup of even integers inside `Multiplicative ℤ`. -/
def evenIntSubgroup : Subgroup (Multiplicative ℤ) where
  carrier := {g : Multiplicative ℤ | 2 ∣ Multiplicative.toAdd g}
  one_mem' := ⟨0, rfl⟩
  mul_mem' := fun ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨m + n, by simp [hm, hn, mul_add]⟩
  inv_mem' := fun ⟨m, hm⟩ ↦ ⟨-m, by simp [hm]⟩

/-- Definitional expansion of `evenIntSubgroup`. -/
theorem evenIntSubgroup_def :
    (evenIntSubgroup : Set (Multiplicative ℤ)) =
      {g : Multiplicative ℤ | 2 ∣ Multiplicative.toAdd g} := by rfl

@[simp, grind =]
theorem mem_evenIntSubgroup_iff {g : Multiplicative ℤ} :
    g ∈ evenIntSubgroup ↔ 2 ∣ Multiplicative.toAdd g := by rfl

/-- Positive witness for `IsLeftCosetChoice` on the nontrivial subgroup `evenIntSubgroup`. -/
theorem exists_isLeftCosetChoice_evenIntSubgroup :
    ∃ ζ : Multiplicative ℤ ⧸ evenIntSubgroup → Multiplicative ℤ,
      IsLeftCosetChoice evenIntSubgroup ζ :=
  ⟨Quotient.out, isLeftCosetChoice_out evenIntSubgroup⟩

/-- Negative witness for `IsLeftCosetChoice`: the constant map `q ↦ 1` fails to be a left coset
choice function for `evenIntSubgroup ≤ Multiplicative ℤ`. -/
theorem exists_not_isLeftCosetChoice_evenIntSubgroup :
    ∃ ζ : Multiplicative ℤ ⧸ evenIntSubgroup → Multiplicative ℤ,
      ¬ IsLeftCosetChoice evenIntSubgroup ζ := by
  refine ⟨fun _ ↦ 1, fun h ↦ ?_⟩
  have h1 := QuotientGroup.eq.mp
    (h (QuotientGroup.mk (Multiplicative.ofAdd (1 : ℤ))))
  simp only [inv_one, one_mul, mem_evenIntSubgroup_iff, toAdd_ofAdd] at h1
  omega

/-- Concrete entropy-invariance witness: the four-point free extension of `constBoolSubshift
evenIntSubgroup` to `Multiplicative ℤ` has topological entropy `0`. -/
theorem topEntropy_freeExtension_constBoolSubshift_evenIntSubgroup :
    (freeExtension (constBoolSubshift evenIntSubgroup)).topEntropy = 0 := by
  have hne : (constBoolSubshift evenIntSubgroup : Set (evenIntSubgroup → Bool)).Nonempty :=
    ⟨fun _ ↦ false, mem_constBoolSubshift_iff.mpr fun _ _ ↦ rfl⟩
  have hinf : Infinite evenIntSubgroup :=
    Infinite.of_injective (fun n : ℕ ↦ (⟨Multiplicative.ofAdd (2 * (n : ℤ)), ⟨n, rfl⟩⟩ :
      evenIntSubgroup)) fun m n hmn ↦ by
        have hval := congrArg (fun x : evenIntSubgroup ↦ Multiplicative.toAdd x.1) hmn
        dsimp only [toAdd_ofAdd] at hval
        omega
  have hfin : (constBoolSubshift evenIntSubgroup : Set (evenIntSubgroup → Bool)).Finite := by
    refine Set.Finite.subset (s := {fun _ ↦ false, fun _ ↦ true}) (Set.toFinite _) fun y hy ↦ ?_
    rw [SetLike.mem_coe, mem_constBoolSubshift_iff] at hy
    cases h1 : y 1
    · exact Or.inl (funext fun k ↦ (hy k 1).trans h1)
    · exact Or.inr (funext fun k ↦ (hy k 1).trans h1)
  rw [topEntropy_freeExtension hne]
  exact MulSubshift.topEntropy_eq_zero_of_finite_of_infinite hfin

end Witnesses

end Papers.arxiv_2304_07582
