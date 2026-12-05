module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Araghi Rostami, M. Parvizi, P.
   Niroomand, "Subgroup Theorems for the $\tilde{B_0}$-invariant of groups", arXiv:2303.05765,
   https://arxiv.org/abs/2303.05765. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2303.05765/README.md.
-/

public import Papers.arxiv_2303_05765.Preliminaries

import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

/-!
# Baer Invariants, Varietal $\tilde{B_0}$-Invariants, and Direct-Product Decomposition

This module develops the theory of Baer relator subgroups, Baer invariants, varietal
$\tilde{B_0}$-invariants, and the direct-product decomposition for outer commutator varieties under
standard Lean axioms for Z. Araghi Rostami, M. Parvizi, and P. Niroomand, *Subgroup Theorems for
the $\tilde{B_0}$-invariant of groups* (`arXiv:2303.05765`):

1. **Baer relator subgroups and Baer invariants**: `baerRelatorSubgroup` ($[R V^* F]$), its
   universal property `map_le_marginalSubgroup_quotient_iff`, functoriality, verbal invariance under
   endomorphisms congruent to `id` modulo `R`, commutativity of `(R ⊓ Group.verbalSubgroup F V)`
   modulo `[R V^* F]`, `baerInvariantPres`, `baerInvariant`, presentation independence
   (`baerInvariantPresEquiv`), and functoriality (`baerInvariantMap`, `baerInvariantCongr`).
2. **Varietal $\tilde{B_0}$-invariants**: `bogomolovRelatorSubgroup`, its exact identification
   `bogomolovRelatorSubgroup_eq_closure_of_isOuterCommWordSet` with
   $\langle R \cap T(F) \rangle$ for outer commutator word sets, `bogomolovInvariantPres`,
   `bogomolovInvariant`, commutativity (`instCommGroupBogomolovInvariant`), the canonical
   surjection `baerToBogomolovHom`, presentation independence (`bogomolovInvariantPresEquiv`),
   functoriality (`bogomolovInvariantMap`, `bogomolovInvariantCongr`), triviality on groups in the
   variety, and specializations `bogomolovMultiplier` and `nilpotentBogomolovMultiplier`.
3. **Direct-product formula**: `bogomolovInvariantProdEquiv` establishing
   $\mathcal{V}\tilde{B_0}(G_1 \times G_2) \cong \mathcal{V}\tilde{B_0}(G_1) \times
   \mathcal{V}\tilde{B_0}(G_2)$ for any set of outer commutator words.

## Main declarations

* `Papers.«arxiv-2303.05765».baerRelatorSubgroup`, `Papers.«arxiv-2303.05765».baerInvariantPres`,
  `Papers.«arxiv-2303.05765».baerInvariant`, `Papers.«arxiv-2303.05765».baerInvariantPresEquiv`,
  `Papers.«arxiv-2303.05765».baerInvariantMap`, `Papers.«arxiv-2303.05765».baerInvariantCongr`
* `Papers.«arxiv-2303.05765».bogomolovRelatorSubgroup`,
  `Papers.«arxiv-2303.05765».bogomolovRelatorSubgroup_eq_closure_of_isOuterCommWordSet`,
  `Papers.«arxiv-2303.05765».bogomolovInvariantPres`,
  `Papers.«arxiv-2303.05765».bogomolovInvariant`,
  `Papers.«arxiv-2303.05765».instCommGroupBogomolovInvariant`,
  `Papers.«arxiv-2303.05765».baerToBogomolovHom`,
  `Papers.«arxiv-2303.05765».bogomolovInvariantPresEquiv`,
  `Papers.«arxiv-2303.05765».bogomolovInvariantProdEquiv`,
  `Papers.«arxiv-2303.05765».bogomolovMultiplier`,
  `Papers.«arxiv-2303.05765».nilpotentBogomolovMultiplier`

## Source correspondence

* `main.tex` lines 58–71 (`\label{p2.1}`).
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2303_05765

/-! ### 1. Baer Relator Subgroup and Baer Invariant -/

section BaerInvariant

private theorem baer_gen_mem_verbalSubgroup {V : Set (FreeGroup ℕ)} {F : Type*} [Group F]
    {v : FreeGroup ℕ} (hv : v ∈ V) (i : ℕ) (f : ℕ → F) (r : F) :
    FreeGroup.evalWord v (Function.update f i (f i * r)) * (FreeGroup.evalWord v f)⁻¹ ∈
      Group.verbalSubgroup F V :=
  (Group.verbalSubgroup F V).mul_mem (Group.evalWord_mem_verbalSubgroup hv _)
    ((Group.verbalSubgroup F V).inv_mem (Group.evalWord_mem_verbalSubgroup hv _))

private theorem baer_gen_mem_normal {F : Type*} [Group F] {R : Subgroup F}
    [R.Normal] (v : FreeGroup ℕ) (i : ℕ) (f : ℕ → F) {r : F} (hr : r ∈ R) :
    FreeGroup.evalWord v (Function.update f i (f i * r)) * (FreeGroup.evalWord v f)⁻¹ ∈ R := by
  let q := QuotientGroup.mk' R
  rw [← QuotientGroup.eq_one_iff]
  change q (FreeGroup.evalWord v (Function.update f i (f i * r)) * (FreeGroup.evalWord v f)⁻¹) = 1
  rw [map_mul, map_inv, FreeGroup.map_evalWord, FreeGroup.map_evalWord]
  have hupd : q ∘ Function.update f i (f i * r) = q ∘ f := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [q, (QuotientGroup.eq_one_iff r).mpr hr]
    · simp [hj]
  rw [hupd, mul_inv_cancel]

/-- The Baer relator subgroup $[R V^* F]$ of `F` relative to `R : Subgroup F` and word set
`V : Set (FreeGroup ℕ)`. -/
@[expose]
def baerRelatorSubgroup (V : Set (FreeGroup ℕ)) (F : Type*) [Group F] (R : Subgroup F) :
    Subgroup F :=
  Subgroup.normalClosure {x : F | ∃ v ∈ V, ∃ (i : ℕ) (f : ℕ → F) (r : F),
    r ∈ R ∧ FreeGroup.evalWord v (Function.update f i (f i * r)) * (FreeGroup.evalWord v f)⁻¹ = x}

/-- Definitional unfolding of `baerRelatorSubgroup`. -/
theorem baerRelatorSubgroup_def (V : Set (FreeGroup ℕ)) (F : Type*) [Group F] (R : Subgroup F) :
    baerRelatorSubgroup V F R = Subgroup.normalClosure {x : F | ∃ v ∈ V, ∃ (i : ℕ) (f : ℕ → F)
      (r : F), r ∈ R ∧
        FreeGroup.evalWord v (Function.update f i (f i * r)) * (FreeGroup.evalWord v f)⁻¹ = x} :=
  rfl

/-- Every `baerRelatorSubgroup V F R` is normal in `F`. -/
instance instNormalBaerRelatorSubgroup (V : Set (FreeGroup ℕ)) (F : Type*) [Group F]
    (R : Subgroup F) : (baerRelatorSubgroup V F R).Normal := by
  rw [baerRelatorSubgroup_def]
  infer_instance

/-- Universal property of `baerRelatorSubgroup`: `R.map (QuotientGroup.mk' N)` is marginal in
`F ⧸ N` if and only if `baerRelatorSubgroup V F R ≤ N`. -/
theorem map_le_marginalSubgroup_quotient_iff (V : Set (FreeGroup ℕ)) {F : Type*} [Group F]
    (R N : Subgroup F) [N.Normal] :
    R.map (QuotientGroup.mk' N) ≤ marginalSubgroup (F ⧸ N) V ↔ baerRelatorSubgroup V F R ≤ N := by
  let q := QuotientGroup.mk' N
  rw [baerRelatorSubgroup_def, ← Subgroup.normalClosure_subset_iff]
  constructor
  · rintro h _ ⟨v, hv, i, f, r, hr, rfl⟩
    have hmr := h (Subgroup.mem_map_of_mem q hr)
    have heq := (mem_marginalSubgroup_iff.mp hmr) v hv i (q ∘ f)
    have hupd : Function.update (q ∘ f) i ((q ∘ f) i * q r) =
        q ∘ Function.update f i (f i * r) := by
      ext j
      by_cases hj : j = i <;> simp [hj]
    rw [hupd, ← FreeGroup.map_evalWord, ← FreeGroup.map_evalWord] at heq
    rw [SetLike.mem_coe, ← QuotientGroup.eq_one_iff]
    change q (FreeGroup.evalWord v (Function.update f i (f i * r)) *
      (FreeGroup.evalWord v f)⁻¹) = 1
    rw [map_mul, map_inv, heq, mul_inv_cancel]
  · rintro h _ ⟨r, hr, rfl⟩
    rw [mem_marginalSubgroup_iff]
    intro v hv i g
    choose f hf using fun j ↦ QuotientGroup.mk'_surjective N (g j)
    have hcomp : q ∘ f = g := funext hf
    have hupd : Function.update g i (g i * q r) = q ∘ Function.update f i (f i * r) := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self, Function.comp_apply, map_mul]
        exact congrArg (· * q r) (hf j).symm
      · simp only [Function.update_of_ne hj, Function.comp_apply]
        exact (hf j).symm
    rw [hupd, ← hcomp, ← FreeGroup.map_evalWord, ← FreeGroup.map_evalWord]
    have hmem : FreeGroup.evalWord v (Function.update f i (f i * r)) *
        (FreeGroup.evalWord v f)⁻¹ ∈ N :=
      h ⟨v, hv, i, f, r, hr, rfl⟩
    have hq1 : q (FreeGroup.evalWord v (Function.update f i (f i * r)) *
        (FreeGroup.evalWord v f)⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
    rwa [map_mul, map_inv, mul_inv_eq_one] at hq1

/-- If `R` is normal in `F`, then `baerRelatorSubgroup V F R ≤ R ⊓ Group.verbalSubgroup F V`. -/
theorem baerRelatorSubgroup_le_inf_verbalSubgroup (V : Set (FreeGroup ℕ)) {F : Type*} [Group F]
    (R : Subgroup F) [R.Normal] :
    baerRelatorSubgroup V F R ≤ R ⊓ Group.verbalSubgroup F V := by
  rw [baerRelatorSubgroup_def]
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨v, hv, i, f, r, hr, rfl⟩
  exact ⟨baer_gen_mem_normal v i f hr, baer_gen_mem_verbalSubgroup hv i f r⟩

/-- `baerRelatorSubgroup V F R` is contained in `R` whenever `R` is normal. -/
theorem baerRelatorSubgroup_le_left (V : Set (FreeGroup ℕ)) {F : Type*} [Group F] (R : Subgroup F)
    [R.Normal] : baerRelatorSubgroup V F R ≤ R :=
  (baerRelatorSubgroup_le_inf_verbalSubgroup V R).trans inf_le_left

/-- `baerRelatorSubgroup V F R` is always contained in `Group.verbalSubgroup F V`. -/
theorem baerRelatorSubgroup_le_verbalSubgroup (V : Set (FreeGroup ℕ)) {F : Type*} [Group F]
    (R : Subgroup F) : baerRelatorSubgroup V F R ≤ Group.verbalSubgroup F V := by
  rw [baerRelatorSubgroup_def]
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨v, hv, i, f, r, _, rfl⟩
  exact baer_gen_mem_verbalSubgroup hv i f r

/-- Normal subgroup instance on `baerRelatorSubgroup V F R` viewed inside
`R ⊓ Group.verbalSubgroup F V`. -/
instance instNormalBaerRelatorSubgroupOfInf (V : Set (FreeGroup ℕ)) {F : Type*} [Group F]
    (R : Subgroup F) :
    ((baerRelatorSubgroup V F R).subgroupOf (R ⊓ Group.verbalSubgroup F V)).Normal :=
  Subgroup.normal_subgroupOf

/-- Functoriality of `baerRelatorSubgroup`: if `R₁.map φ ≤ R₂`, then
`(baerRelatorSubgroup V F₁ R₁).map φ ≤ baerRelatorSubgroup V F₂ R₂`. -/
theorem map_baerRelatorSubgroup_le (V : Set (FreeGroup ℕ)) {F₁ F₂ : Type*} [Group F₁] [Group F₂]
    (φ : F₁ →* F₂) {R₁ : Subgroup F₁} {R₂ : Subgroup F₂} (hR : R₁.map φ ≤ R₂) :
    (baerRelatorSubgroup V F₁ R₁).map φ ≤ baerRelatorSubgroup V F₂ R₂ := by
  rw [Subgroup.map_le_iff_le_comap, baerRelatorSubgroup_def]
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨v, hv, i, f, r, hr, rfl⟩
  change φ (FreeGroup.evalWord v (Function.update f i (f i * r)) *
    (FreeGroup.evalWord v f)⁻¹) ∈ baerRelatorSubgroup V F₂ R₂
  rw [map_mul, map_inv, FreeGroup.map_evalWord, FreeGroup.map_evalWord]
  have hupd : φ ∘ Function.update f i (f i * r) =
      Function.update (φ ∘ f) i ((φ ∘ f) i * φ r) := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  rw [hupd]
  exact Subgroup.subset_normalClosure
    ⟨v, hv, i, φ ∘ f, φ r, hR (Subgroup.mem_map_of_mem φ hr), rfl⟩

/-- If `R.map φ ≤ marginalSubgroup H V`, then `baerRelatorSubgroup V F R ≤ φ.ker`. -/
theorem map_baerRelatorSubgroup_le_ker (V : Set (FreeGroup ℕ)) {F H : Type*} [Group F] [Group H]
    (φ : F →* H) {R : Subgroup F} (hφ : R.map φ ≤ marginalSubgroup H V) :
    baerRelatorSubgroup V F R ≤ φ.ker := by
  rw [baerRelatorSubgroup_def]
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨v, hv, i, f, r, hr, rfl⟩
  change φ (FreeGroup.evalWord v (Function.update f i (f i * r)) *
    (FreeGroup.evalWord v f)⁻¹) = 1
  rw [map_mul, map_inv, FreeGroup.map_evalWord, FreeGroup.map_evalWord]
  have hupd : φ ∘ Function.update f i (f i * r) =
      Function.update (φ ∘ f) i ((φ ∘ f) i * φ r) := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  rw [hupd, (mem_marginalSubgroup_iff.mp (hφ (Subgroup.mem_map_of_mem φ hr))) v hv i (φ ∘ f),
    mul_inv_cancel]

/-- Any endomorphism `θ : F →* F` congruent to the identity modulo a subgroup `R` fixes
`Group.verbalSubgroup F V` modulo `baerRelatorSubgroup V F R`. -/
theorem inv_mul_apply_mem_baerRelatorSubgroup_of_mem_verbalSubgroup (V : Set (FreeGroup ℕ))
    {F : Type*} [Group F] {R : Subgroup F} (θ : F →* F)
    (hθ : ∀ x : F, x⁻¹ * θ x ∈ R) {u : F} (hu : u ∈ Group.verbalSubgroup F V) :
    u⁻¹ * θ u ∈ baerRelatorSubgroup V F R := by
  let B := baerRelatorSubgroup V F R
  let q := QuotientGroup.mk' B
  have hRmarg : R.map q ≤ marginalSubgroup (F ⧸ B) V :=
    (map_le_marginalSubgroup_quotient_iff V R B).mpr le_rfl
  rw [Group.verbalSubgroup_eq_closure] at hu
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hu
  · rintro _ hx
    rcases Set.mem_iUnion₂.mp hx with ⟨v, hv, f, rfl⟩
    rw [← QuotientGroup.eq_one_iff]
    change q ((FreeGroup.evalWord v f)⁻¹ * θ (FreeGroup.evalWord v f)) = 1
    rw [map_mul, map_inv, FreeGroup.map_evalWord, FreeGroup.map_evalWord]
    have hcongr := evalWord_congr_mod_marginalSubgroup (G := F ⧸ B) hv (g₁ := q ∘ f)
      (g₂ := q ∘ θ ∘ f) fun i ↦ by
        change (q (f i))⁻¹ * q (θ (f i)) ∈ marginalSubgroup (F ⧸ B) V
        rw [← map_inv, ← map_mul]
        exact hRmarg (Subgroup.mem_map_of_mem q (hθ (f i)))
    have hcomp : FreeGroup.evalWord v (q ∘ θ ∘ f) = q (FreeGroup.evalWord v (θ ∘ f)) :=
      (FreeGroup.map_evalWord q v (θ ∘ f)).symm
    rw [← FreeGroup.map_evalWord q v (θ ∘ f)] at hcongr
    rw [← hcongr, inv_mul_cancel]
  · simp
  · intro x y _ _ hx hy
    have heq : (x * y)⁻¹ * θ (x * y) =
        (y⁻¹ * (x⁻¹ * θ x) * y) * (y⁻¹ * θ y) := by
      rw [map_mul, mul_inv_rev]
      group
    rw [heq]
    have hconj : y⁻¹ * (x⁻¹ * θ x) * y ∈ B := by
      simpa using (instNormalBaerRelatorSubgroup V F R).conj_mem (x⁻¹ * θ x) hx y⁻¹
    exact B.mul_mem hconj hy
  · intro x _ hx
    have heq : (x⁻¹)⁻¹ * θ x⁻¹ = x * (x⁻¹ * θ x)⁻¹ * x⁻¹ := by
      rw [inv_inv, map_inv]
      group
    rw [heq]
    simpa using (instNormalBaerRelatorSubgroup V F R).conj_mem (x⁻¹ * θ x)⁻¹ (B.inv_mem hx) x

/-- The commutator `[R ⊓ V(F), R ⊓ V(F)]` lies in `baerRelatorSubgroup V F R`. -/
theorem commutator_inf_verbalSubgroup_le_baerRelatorSubgroup (V : Set (FreeGroup ℕ)) {F : Type*}
    [Group F] (R : Subgroup F) :
    ⁅R ⊓ Group.verbalSubgroup F V, R ⊓ Group.verbalSubgroup F V⁆ ≤
      baerRelatorSubgroup V F R := by
  let B := baerRelatorSubgroup V F R
  let q := QuotientGroup.mk' B
  have hRmarg : R.map q ≤ marginalSubgroup (F ⧸ B) V :=
    (map_le_marginalSubgroup_quotient_iff V R B).mpr le_rfl
  have hmap : ⁅R ⊓ Group.verbalSubgroup F V, R ⊓ Group.verbalSubgroup F V⁆.map q = ⊥ := by
    rw [Subgroup.map_commutator]
    refine eq_bot_iff.mpr (le_trans (Subgroup.commutator_mono
      ((Subgroup.map_mono inf_le_right).trans (Group.map_verbalSubgroup_le q V))
      ((Subgroup.map_mono inf_le_left).trans hRmarg))
      (commutator_verbalSubgroup_marginalSubgroup_eq_bot (F ⧸ B) V).le)
  rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hmap

/-- The presentation-level Baer invariant $\mathcal{V}\mathcal{M}(F, R) =
(R \cap V(F)) / [R V^* F]$. -/
@[expose]
def baerInvariantPres (V : Set (FreeGroup ℕ)) (F : Type*) [Group F] (R : Subgroup F) :
    Type _ :=
  ↥(R ⊓ Group.verbalSubgroup F V) ⧸
    (baerRelatorSubgroup V F R).subgroupOf (R ⊓ Group.verbalSubgroup F V)

/-- Definitional unfolding of `baerInvariantPres`. -/
theorem baerInvariantPres_def (V : Set (FreeGroup ℕ)) (F : Type*) [Group F] (R : Subgroup F) :
    baerInvariantPres V F R =
      (↥(R ⊓ Group.verbalSubgroup F V) ⧸
        (baerRelatorSubgroup V F R).subgroupOf (R ⊓ Group.verbalSubgroup F V)) :=
  rfl

/-- Group instance on `baerInvariantPres`. -/
instance instGroupBaerInvariantPres (V : Set (FreeGroup ℕ)) (F : Type*) [Group F]
    (R : Subgroup F) : Group (baerInvariantPres V F R) :=
  QuotientGroup.Quotient.group _

/-- Every presentation-level Baer invariant `baerInvariantPres V F R` is commutative. -/
instance instIsMulCommutativeBaerInvariantPres (V : Set (FreeGroup ℕ)) (F : Type*) [Group F]
    (R : Subgroup F) : IsMulCommutative (baerInvariantPres V F R) := by
  let A := R ⊓ Group.verbalSubgroup F V
  let N := (baerRelatorSubgroup V F R).subgroupOf A
  change IsMulCommutative (A ⧸ N)
  refine ⟨⟨fun x y ↦ ?_⟩⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
  rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
  have hmem : ⁅b.1⁻¹, a.1⁻¹⁆ ∈ baerRelatorSubgroup V F R :=
    commutator_inf_verbalSubgroup_le_baerRelatorSubgroup V R
      (Subgroup.commutator_mem_commutator (A.inv_mem b.2) (A.inv_mem a.2))
  simpa [commutatorElement_def, mul_assoc] using hmem

/-- `CommGroup` instance on `baerInvariantPres V F R` extending the quotient `Group` instance
definitionally. -/
instance instCommGroupBaerInvariantPres (V : Set (FreeGroup ℕ)) (F : Type*) [Group F]
    (R : Subgroup F) : CommGroup (baerInvariantPres V F R) :=
  { instGroupBaerInvariantPres V F R with
    mul_comm := (instIsMulCommutativeBaerInvariantPres V F R).is_comm.comm }

/-- Induced homomorphism `baerInvariantPres V F₁ R₁ →* baerInvariantPres V F₂ R₂` from a group
homomorphism `φ : F₁ →* F₂` mapping `R₁` into `R₂`. -/
@[expose]
def baerInvariantPresMap (V : Set (FreeGroup ℕ)) {F₁ F₂ : Type*} [Group F₁] [Group F₂]
    {R₁ : Subgroup F₁} {R₂ : Subgroup F₂} (φ : F₁ →* F₂)
    (hR : R₁.map φ ≤ R₂) :
    baerInvariantPres V F₁ R₁ →* baerInvariantPres V F₂ R₂ :=
  let hA : (R₁ ⊓ Group.verbalSubgroup F₁ V).map φ ≤ R₂ ⊓ Group.verbalSubgroup F₂ V :=
    le_inf ((Subgroup.map_mono inf_le_left).trans hR)
      ((Subgroup.map_mono inf_le_right).trans (Group.map_verbalSubgroup_le φ V))
  let φA : ↥(R₁ ⊓ Group.verbalSubgroup F₁ V) →* ↥(R₂ ⊓ Group.verbalSubgroup F₂ V) :=
    (φ.comp (R₁ ⊓ Group.verbalSubgroup F₁ V).subtype).codRestrict _ fun x ↦
      hA (Subgroup.mem_map_of_mem φ x.2)
  QuotientGroup.map _ _ φA fun x (hx : x.1 ∈ baerRelatorSubgroup V F₁ R₁) ↦ by
    rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf]
    exact map_baerRelatorSubgroup_le V φ hR (Subgroup.mem_map_of_mem φ hx)

/-- Application formula for `baerInvariantPresMap` on coset representatives. -/
@[simp, grind =]
theorem baerInvariantPresMap_mk (V : Set (FreeGroup ℕ)) {F₁ F₂ : Type*} [Group F₁] [Group F₂]
    {R₁ : Subgroup F₁} {R₂ : Subgroup F₂} (φ : F₁ →* F₂)
    (hR : R₁.map φ ≤ R₂) (x : ↥(R₁ ⊓ Group.verbalSubgroup F₁ V)) :
    baerInvariantPresMap V φ hR (QuotientGroup.mk x) =
      QuotientGroup.mk (⟨φ x.1,
        ⟨hR (Subgroup.mem_map_of_mem φ x.2.1),
          Group.map_verbalSubgroup_le φ V (Subgroup.mem_map_of_mem φ x.2.2)⟩⟩ :
          ↥(R₂ ⊓ Group.verbalSubgroup F₂ V)) :=
  rfl

/-- Functoriality of `baerInvariantPresMap` on identity homomorphisms. -/
@[simp]
theorem baerInvariantPresMap_id (V : Set (FreeGroup ℕ)) {F : Type*} [Group F]
    {R : Subgroup F} (hR : R.map (MonoidHom.id F) ≤ R) :
    baerInvariantPresMap V (MonoidHom.id F) hR = MonoidHom.id (baerInvariantPres V F R) := by
  ext x
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  rfl

/-- Functoriality of `baerInvariantPresMap` under composition. -/
theorem baerInvariantPresMap_comp (V : Set (FreeGroup ℕ)) {F₁ F₂ F₃ : Type*} [Group F₁] [Group F₂]
    [Group F₃] {R₁ : Subgroup F₁} {R₂ : Subgroup F₂} {R₃ : Subgroup F₃}
    (φ : F₁ →* F₂) (ψ : F₂ →* F₃)
    (hR₁₂ : R₁.map φ ≤ R₂) (hR₂₃ : R₂.map ψ ≤ R₃) (hR₁₃ : R₁.map (ψ.comp φ) ≤ R₃) :
    baerInvariantPresMap V (ψ.comp φ) hR₁₃ =
      (baerInvariantPresMap V ψ hR₂₃).comp (baerInvariantPresMap V φ hR₁₂) := by
  ext x
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  rfl

/-- If `φ, ψ : F₁ →* F₂` agree modulo `R₂` (`(φ x)⁻¹ * ψ x ∈ R₂`), then for every
`u ∈ Group.verbalSubgroup F₁ V`, `(φ u)⁻¹ * ψ u ∈ baerRelatorSubgroup V F₂ R₂`. -/
theorem inv_mul_apply_mem_baerRelatorSubgroup_of_hom {V : Set (FreeGroup ℕ)} {F₁ F₂ : Type*}
    [Group F₁] [Group F₂] {R₂ : Subgroup F₂} (φ ψ : F₁ →* F₂)
    (hcongr : ∀ x : F₁, (φ x)⁻¹ * ψ x ∈ R₂) {u : F₁} (hu : u ∈ Group.verbalSubgroup F₁ V) :
    (φ u)⁻¹ * ψ u ∈ baerRelatorSubgroup V F₂ R₂ := by
  let B := baerRelatorSubgroup V F₂ R₂
  let q := QuotientGroup.mk' B
  have hRmarg : R₂.map q ≤ marginalSubgroup (F₂ ⧸ B) V :=
    (map_le_marginalSubgroup_quotient_iff V R₂ B).mpr le_rfl
  rw [Group.verbalSubgroup_eq_closure] at hu
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hu
  · rintro _ hx
    rcases Set.mem_iUnion₂.mp hx with ⟨v, hv, f, rfl⟩
    rw [← QuotientGroup.eq_one_iff]
    change q ((φ (FreeGroup.evalWord v f))⁻¹ * ψ (FreeGroup.evalWord v f)) = 1
    rw [map_mul, map_inv, FreeGroup.map_evalWord, FreeGroup.map_evalWord,
      FreeGroup.map_evalWord, FreeGroup.map_evalWord]
    have hcongr_v := evalWord_congr_mod_marginalSubgroup (G := F₂ ⧸ B) hv
      (g₁ := q ∘ (φ ∘ f)) (g₂ := q ∘ (ψ ∘ f)) fun i ↦ by
        change (q (φ (f i)))⁻¹ * q (ψ (f i)) ∈ marginalSubgroup (F₂ ⧸ B) V
        rw [← map_inv, ← map_mul]
        exact hRmarg (Subgroup.mem_map_of_mem q (hcongr (f i)))
    change (FreeGroup.evalWord v (q ∘ (φ ∘ f)))⁻¹ * FreeGroup.evalWord v (q ∘ (ψ ∘ f)) = 1
    rw [← hcongr_v, inv_mul_cancel]
  · simp
  · intro x y _ _ hx hy
    have heq : (φ (x * y))⁻¹ * ψ (x * y) =
        ((φ y)⁻¹ * ((φ x)⁻¹ * ψ x) * φ y) * ((φ y)⁻¹ * ψ y) := by
      rw [map_mul, map_mul, mul_inv_rev]
      group
    rw [heq]
    have hconj : (φ y)⁻¹ * ((φ x)⁻¹ * ψ x) * φ y ∈ B := by
      simpa using (instNormalBaerRelatorSubgroup V F₂ R₂).conj_mem ((φ x)⁻¹ * ψ x) hx (φ y)⁻¹
    exact B.mul_mem hconj hy
  · intro x _ hx
    have heq : (φ x⁻¹)⁻¹ * ψ x⁻¹ = φ x * ((φ x)⁻¹ * ψ x)⁻¹ * (φ x)⁻¹ := by
      rw [map_inv, map_inv, inv_inv]
      group
    rw [heq]
    simpa using (instNormalBaerRelatorSubgroup V F₂ R₂).conj_mem ((φ x)⁻¹ * ψ x)⁻¹
      (B.inv_mem hx) (φ x)

/-- Two homomorphisms `φ, ψ : F₁ →* F₂` mapping `R₁` into `R₂` and agreeing modulo `R₂` induce the
exact same map `baerInvariantPres V F₁ R₁ →* baerInvariantPres V F₂ R₂`. -/
theorem baerInvariantPresMap_eq_of_inv_mul_mem (V : Set (FreeGroup ℕ)) {F₁ F₂ : Type*} [Group F₁]
    [Group F₂] {R₁ : Subgroup F₁} {R₂ : Subgroup F₂} (φ ψ : F₁ →* F₂)
    (hφ : R₁.map φ ≤ R₂) (hψ : R₁.map ψ ≤ R₂) (hcongr : ∀ x : F₁, (φ x)⁻¹ * ψ x ∈ R₂) :
    baerInvariantPresMap V φ hφ = baerInvariantPresMap V ψ hψ := by
  ext x
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  rw [baerInvariantPresMap_mk, baerInvariantPresMap_mk]
  let y₁ : ↥(R₂ ⊓ Group.verbalSubgroup F₂ V) := ⟨φ u.1,
    ⟨hφ (Subgroup.mem_map_of_mem φ u.2.1),
      Group.map_verbalSubgroup_le φ V (Subgroup.mem_map_of_mem φ u.2.2)⟩⟩
  let y₂ : ↥(R₂ ⊓ Group.verbalSubgroup F₂ V) := ⟨ψ u.1,
    ⟨hψ (Subgroup.mem_map_of_mem ψ u.2.1),
      Group.map_verbalSubgroup_le ψ V (Subgroup.mem_map_of_mem ψ u.2.2)⟩⟩
  change (QuotientGroup.mk y₁ : baerInvariantPres V F₂ R₂) = QuotientGroup.mk y₂
  rw [QuotientGroup.eq]
  change y₁⁻¹ * y₂ ∈ (baerRelatorSubgroup V F₂ R₂).subgroupOf (R₂ ⊓ Group.verbalSubgroup F₂ V)
  rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
  exact inv_mul_apply_mem_baerRelatorSubgroup_of_hom φ ψ hcongr u.2.2

/-- The canonical Baer invariant $\mathcal{V}\mathcal{M}(G)$ defined using the tautological free
presentation `FreeGroup.lift (id : G → G)`. -/
@[expose]
def baerInvariant (V : Set (FreeGroup ℕ)) (G : Type*) [Group G] : Type _ :=
  baerInvariantPres V (FreeGroup G) (FreeGroup.lift (id : G → G)).ker

/-- Definitional unfolding of `baerInvariant`. -/
theorem baerInvariant_def (V : Set (FreeGroup ℕ)) (G : Type*) [Group G] :
    baerInvariant V G = baerInvariantPres V (FreeGroup G) (FreeGroup.lift (id : G → G)).ker :=
  rfl

/-- Commutative group instance on `baerInvariant`. -/
instance instCommGroupBaerInvariant (V : Set (FreeGroup ℕ)) (G : Type*) [Group G] :
    CommGroup (baerInvariant V G) :=
  instCommGroupBaerInvariantPres V (FreeGroup G) (FreeGroup.lift (id : G → G)).ker

/-- Presentation independence of the Baer invariant: any surjective presentation
`π : FreeGroup α →* G` yields a multiplicative isomorphism
`baerInvariant V G ≃* baerInvariantPres V (FreeGroup α) π.ker`. -/
noncomputable def baerInvariantPresEquiv {α : Type*} (V : Set (FreeGroup ℕ)) {G : Type*} [Group G]
    (π : FreeGroup α →* G) (hπ : Function.Surjective π) :
    baerInvariant V G ≃* baerInvariantPres V (FreeGroup α) π.ker := by
  classical
  let π₀ : FreeGroup G →* G := FreeGroup.lift (id : G → G)
  let s : G → FreeGroup α := fun g ↦ Classical.choose (hπ g)
  have hs : ∀ g : G, π (s g) = g := fun g ↦ Classical.choose_spec (hπ g)
  let φ : FreeGroup G →* FreeGroup α := FreeGroup.lift s
  let ψ : FreeGroup α →* FreeGroup G := FreeGroup.lift (fun a ↦ FreeGroup.of (π (FreeGroup.of a)))
  have hπφ : π.comp φ = π₀ := FreeGroup.ext_hom _ _ fun g ↦ by simp [φ, π₀, hs g]
  have hπ₀ψ : π₀.comp ψ = π := FreeGroup.ext_hom _ _ fun a ↦ by simp [ψ, π₀]
  have hφker : π₀.ker.map φ ≤ π.ker := by
    rintro _ ⟨x, hx, rfl⟩
    rw [MonoidHom.mem_ker, ← MonoidHom.comp_apply, hπφ]
    exact hx
  have hψker : π.ker.map ψ ≤ π₀.ker := by
    rintro _ ⟨x, hx, rfl⟩
    rw [MonoidHom.mem_ker, ← MonoidHom.comp_apply, hπ₀ψ]
    exact hx
  have hcomp_ker₁ : π₀.ker.map (ψ.comp φ) ≤ π₀.ker := by
    rw [← Subgroup.map_map]
    exact (Subgroup.map_mono hφker).trans hψker
  have hcomp_ker₂ : π.ker.map (φ.comp ψ) ≤ π.ker := by
    rw [← Subgroup.map_map]
    exact (Subgroup.map_mono hψker).trans hφker
  have hleft_congr : ∀ x : FreeGroup G, (ψ (φ x))⁻¹ * x ∈ π₀.ker := fun x ↦ by
    rw [MonoidHom.mem_ker, map_mul, map_inv, ← MonoidHom.comp_apply, hπ₀ψ,
      ← MonoidHom.comp_apply, hπφ, inv_mul_cancel]
  have hright_congr : ∀ x : FreeGroup α, (φ (ψ x))⁻¹ * x ∈ π.ker := fun x ↦ by
    rw [MonoidHom.mem_ker, map_mul, map_inv, ← MonoidHom.comp_apply, hπφ,
      ← MonoidHom.comp_apply, hπ₀ψ, inv_mul_cancel]
  have hleft_eq : baerInvariantPresMap V (ψ.comp φ) hcomp_ker₁ =
      baerInvariantPresMap V (MonoidHom.id (FreeGroup G)) (by simp) :=
    baerInvariantPresMap_eq_of_inv_mul_mem V (ψ.comp φ) (MonoidHom.id (FreeGroup G)) _ _
      hleft_congr
  have hright_eq : baerInvariantPresMap V (φ.comp ψ) hcomp_ker₂ =
      baerInvariantPresMap V (MonoidHom.id (FreeGroup α)) (by simp) :=
    baerInvariantPresMap_eq_of_inv_mul_mem V (φ.comp ψ) (MonoidHom.id (FreeGroup α)) _ _
      hright_congr
  let f : baerInvariant V G →* baerInvariantPres V (FreeGroup α) π.ker :=
    baerInvariantPresMap V φ hφker
  let g : baerInvariantPres V (FreeGroup α) π.ker →* baerInvariant V G :=
    baerInvariantPresMap V ψ hψker
  refine MonoidHom.toMulEquiv f g ?_ ?_
  · change (baerInvariantPresMap V ψ hψker).comp (baerInvariantPresMap V φ hφker) =
      MonoidHom.id (baerInvariantPres V (FreeGroup G) π₀.ker)
    rw [← baerInvariantPresMap_comp V φ ψ hφker hψker hcomp_ker₁,
      hleft_eq, baerInvariantPresMap_id]
  · change (baerInvariantPresMap V φ hφker).comp (baerInvariantPresMap V ψ hψker) =
      MonoidHom.id (baerInvariantPres V (FreeGroup α) π.ker)
    rw [← baerInvariantPresMap_comp V ψ φ hψker hφker hcomp_ker₂,
      hright_eq, baerInvariantPresMap_id]

/-- Functoriality of `baerInvariant`: any group homomorphism `φ : G₁ →* G₂` induces
`baerInvariantMap V φ : baerInvariant V G₁ →* baerInvariant V G₂`. -/
def baerInvariantMap (V : Set (FreeGroup ℕ)) {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (φ : G₁ →* G₂) : baerInvariant V G₁ →* baerInvariant V G₂ :=
  let φF : FreeGroup G₁ →* FreeGroup G₂ := FreeGroup.lift (FreeGroup.of ∘ φ)
  have hker : (FreeGroup.lift (id : G₁ → G₁)).ker.map φF ≤
      (FreeGroup.lift (id : G₂ → G₂)).ker := by
    rintro _ ⟨x, hx, rfl⟩
    have hcomm : (FreeGroup.lift (id : G₂ → G₂)).comp φF =
        φ.comp (FreeGroup.lift (id : G₁ → G₁)) :=
      FreeGroup.ext_hom _ _ fun g ↦ by simp [φF]
    rw [MonoidHom.mem_ker, ← MonoidHom.comp_apply, hcomm, MonoidHom.comp_apply,
      MonoidHom.mem_ker.mp hx, map_one]
  baerInvariantPresMap V φF hker

/-- Presentation-level Baer invariant isomorphism induced by a group isomorphism `e : G₁ ≃* G₂`.
-/
def baerInvariantCongr (V : Set (FreeGroup ℕ)) {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) : baerInvariant V G₁ ≃* baerInvariant V G₂ :=
  let π₁ : FreeGroup G₁ →* G₁ := FreeGroup.lift (id : G₁ → G₁)
  let π₂ : FreeGroup G₂ →* G₂ := FreeGroup.lift (id : G₂ → G₂)
  let φF : FreeGroup G₁ →* FreeGroup G₂ := FreeGroup.lift (FreeGroup.of ∘ e)
  let ψF : FreeGroup G₂ →* FreeGroup G₁ := FreeGroup.lift (FreeGroup.of ∘ e.symm)
  have hker₁ : π₁.ker.map φF ≤ π₂.ker := by
    rintro _ ⟨x, hx, rfl⟩
    have hcomm : π₂.comp φF = (e : G₁ →* G₂).comp π₁ := FreeGroup.ext_hom _ _ fun g ↦ by
      simp [π₁, π₂, φF]
    rw [MonoidHom.mem_ker, ← MonoidHom.comp_apply, hcomm, MonoidHom.comp_apply,
      MonoidHom.mem_ker.mp hx, map_one]
  have hker₂ : π₂.ker.map ψF ≤ π₁.ker := by
    rintro _ ⟨x, hx, rfl⟩
    have hcomm : π₁.comp ψF = (e.symm : G₂ →* G₁).comp π₂ := FreeGroup.ext_hom _ _ fun g ↦ by
      simp [π₁, π₂, ψF]
    rw [MonoidHom.mem_ker, ← MonoidHom.comp_apply, hcomm, MonoidHom.comp_apply,
      MonoidHom.mem_ker.mp hx, map_one]
  have hleft : ψF.comp φF = MonoidHom.id (FreeGroup G₁) :=
    FreeGroup.ext_hom _ _ fun g ↦ by simp [φF, ψF]
  have hright : φF.comp ψF = MonoidHom.id (FreeGroup G₂) :=
    FreeGroup.ext_hom _ _ fun g ↦ by simp [φF, ψF]
  let f : baerInvariant V G₁ →* baerInvariant V G₂ := baerInvariantPresMap V φF hker₁
  let g : baerInvariant V G₂ →* baerInvariant V G₁ := baerInvariantPresMap V ψF hker₂
  MonoidHom.toMulEquiv f g
    (by
      change (baerInvariantPresMap V ψF hker₂).comp (baerInvariantPresMap V φF hker₁) =
        MonoidHom.id (baerInvariantPres V (FreeGroup G₁) π₁.ker)
      rw [← baerInvariantPresMap_comp V φF ψF hker₁ hker₂
        (by rw [hleft, Subgroup.map_id])]
      simp_rw [hleft]
      exact baerInvariantPresMap_id V _)
    (by
      change (baerInvariantPresMap V φF hker₁).comp (baerInvariantPresMap V ψF hker₂) =
        MonoidHom.id (baerInvariantPres V (FreeGroup G₂) π₂.ker)
      rw [← baerInvariantPresMap_comp V ψF φF hker₂ hker₁
        (by rw [hright, Subgroup.map_id])]
      simp_rw [hright]
      exact baerInvariantPresMap_id V _)

end BaerInvariant

/-! ### 2. The Varietal $\tilde{B_0}$-Invariant -/

section BogomolovInvariant

/-- The Bogomolov relator subgroup $\mathcal{K}_{\mathcal{V}}(F, R) =
[R V^* F] \cdot \langle R \cap T(F) \rangle$ inside `F`, where `T(F)` is `wordValueSet F V`. -/
@[expose]
def bogomolovRelatorSubgroup (V : Set (FreeGroup ℕ)) (F : Type*) [Group F] (R : Subgroup F) :
    Subgroup F :=
  baerRelatorSubgroup V F R ⊔ Subgroup.closure ((R : Set F) ∩ wordValueSet F V)

/-- Definitional unfolding of `bogomolovRelatorSubgroup`. -/
theorem bogomolovRelatorSubgroup_def (V : Set (FreeGroup ℕ)) (F : Type*) [Group F]
    (R : Subgroup F) :
    bogomolovRelatorSubgroup V F R =
      baerRelatorSubgroup V F R ⊔ Subgroup.closure ((R : Set F) ∩ wordValueSet F V) :=
  rfl

/-- If `R` is normal in `F`, then `Subgroup.closure ((R : Set F) ∩ wordValueSet F V)` is normal
in `F`. -/
instance instNormalClosureInterWordValueSet (V : Set (FreeGroup ℕ)) (F : Type*) [Group F]
    (R : Subgroup F) [hR : R.Normal] :
    (Subgroup.closure ((R : Set F) ∩ wordValueSet F V)).Normal := by
  have heq : ((R : Set F) ∩ wordValueSet F V) = wordValueSet F V ∩ (R : Set F) :=
    Set.inter_comm _ _
  rw [heq]
  infer_instance

/-- Every `bogomolovRelatorSubgroup V F R` is normal in `F` whenever `R` is normal in `F`. -/
instance instNormalBogomolovRelatorSubgroup (V : Set (FreeGroup ℕ)) (F : Type*) [Group F]
    (R : Subgroup F) [R.Normal] : (bogomolovRelatorSubgroup V F R).Normal := by
  rw [bogomolovRelatorSubgroup_def]
  infer_instance

/-- `baerRelatorSubgroup V F R` is contained in `bogomolovRelatorSubgroup V F R`. -/
theorem baerRelatorSubgroup_le_bogomolovRelatorSubgroup (V : Set (FreeGroup ℕ)) (F : Type*)
    [Group F] (R : Subgroup F) :
    baerRelatorSubgroup V F R ≤ bogomolovRelatorSubgroup V F R :=
  le_sup_left

/-- For any set `V` of outer commutator words and normal subgroup `R` of `F`, the Baer relator
subgroup `[R V^* F]` is contained in `⟨R ∩ T(F)⟩`, so `bogomolovRelatorSubgroup V F R` coincides
exactly with `Subgroup.closure ((R : Set F) ∩ wordValueSet F V)`. -/
theorem bogomolovRelatorSubgroup_eq_closure_of_isOuterCommWordSet {V : Set (FreeGroup ℕ)}
    (hV : IsOuterCommWordSet V) {F : Type*} [Group F] (R : Subgroup F) [R.Normal] :
    bogomolovRelatorSubgroup V F R = Subgroup.closure ((R : Set F) ∩ wordValueSet F V) := by
  let K₀ : Subgroup F := Subgroup.closure ((R : Set F) ∩ wordValueSet F V)
  have hK₀_le : K₀ ≤ R := by
    rw [Subgroup.closure_le]
    exact Set.inter_subset_left
  let q₀ := QuotientGroup.mk' K₀
  have hdisj : ∀ z ∈ R.map q₀, z ∈ wordValueSet (F ⧸ K₀) V → z = 1 := by
    intro z hz hzV
    rcases mem_wordValueSet_iff.mp hzV with rfl | ⟨v, hv, hzv⟩
    · rfl
    · rw [← Group.map_wordValues_of_surjective q₀ (QuotientGroup.mk'_surjective K₀) v] at hzv
      rcases hzv with ⟨y, hyW, rfl⟩
      rcases hz with ⟨r, hr, hqr⟩
      have hdiff : r⁻¹ * y ∈ K₀ := (QuotientGroup.eq_one_iff _).mp <| by
        change q₀ (r⁻¹ * y) = 1
        rw [map_mul, map_inv, hqr, inv_mul_cancel]
      have hyR : y ∈ R := by simpa using R.mul_mem hr (hK₀_le hdiff)
      have hyK₀ : y ∈ K₀ :=
        Subgroup.subset_closure ⟨hyR, mem_wordValueSet_iff.mpr (Or.inr ⟨v, hv, hyW⟩)⟩
      exact (QuotientGroup.eq_one_iff y).mpr hyK₀
  have hmarg : R.map q₀ ≤ marginalSubgroup (F ⧸ K₀) V :=
    normal_le_marginalSubgroup_of_disjoint_wordValueSet hV (R.map q₀) hdisj
  have hbaer : baerRelatorSubgroup V F R ≤ K₀ :=
    (map_le_marginalSubgroup_quotient_iff V R K₀).mp hmarg
  rw [bogomolovRelatorSubgroup_def]
  exact sup_eq_right.mpr hbaer

/-- If `R` is normal in `F`, then
`bogomolovRelatorSubgroup V F R ≤ R ⊓ Group.verbalSubgroup F V`. -/
theorem bogomolovRelatorSubgroup_le_inf_verbalSubgroup (V : Set (FreeGroup ℕ)) {F : Type*} [Group F]
    (R : Subgroup F) [R.Normal] :
    bogomolovRelatorSubgroup V F R ≤ R ⊓ Group.verbalSubgroup F V := by
  rw [bogomolovRelatorSubgroup_def]
  refine sup_le (baerRelatorSubgroup_le_inf_verbalSubgroup V R) ?_
  rw [Subgroup.closure_le]
  rintro x ⟨hxR, hxV⟩
  refine ⟨hxR, ?_⟩
  rw [← closure_wordValueSet_eq_verbalSubgroup]
  exact Subgroup.subset_closure hxV

/-- Normal subgroup instance on `bogomolovRelatorSubgroup V F R` viewed inside
`R ⊓ Group.verbalSubgroup F V`. -/
instance instNormalBogomolovRelatorSubgroupOfInf (V : Set (FreeGroup ℕ)) {F : Type*} [Group F]
    (R : Subgroup F) [R.Normal] :
    ((bogomolovRelatorSubgroup V F R).subgroupOf (R ⊓ Group.verbalSubgroup F V)).Normal :=
  Subgroup.normal_subgroupOf

/-- Functoriality of `bogomolovRelatorSubgroup`: if `R₁.map φ ≤ R₂`, then
`(bogomolovRelatorSubgroup V F₁ R₁).map φ ≤ bogomolovRelatorSubgroup V F₂ R₂`. -/
theorem map_bogomolovRelatorSubgroup_le (V : Set (FreeGroup ℕ)) {F₁ F₂ : Type*} [Group F₁]
    [Group F₂] (φ : F₁ →* F₂) {R₁ : Subgroup F₁} {R₂ : Subgroup F₂} (hR : R₁.map φ ≤ R₂) :
    (bogomolovRelatorSubgroup V F₁ R₁).map φ ≤ bogomolovRelatorSubgroup V F₂ R₂ := by
  rw [bogomolovRelatorSubgroup_def, Subgroup.map_sup, bogomolovRelatorSubgroup_def]
  refine sup_le ((map_baerRelatorSubgroup_le V φ hR).trans le_sup_left) ?_
  refine le_trans ?_ le_sup_right
  rw [MonoidHom.map_closure, Subgroup.closure_le]
  rintro _ ⟨x, ⟨hxR, hxV⟩, rfl⟩
  refine Subgroup.subset_closure ⟨hR (Subgroup.mem_map_of_mem φ hxR), ?_⟩
  exact image_wordValueSet_subset φ V ⟨x, hxV, rfl⟩

/-- The presentation-level varietal $\tilde{B_0}$-invariant $\mathcal{V}\tilde{B_0}(F, R) =
(R \cap V(F)) / ([R V^* F] \langle R \cap T(F) \rangle)$. -/
@[expose]
def bogomolovInvariantPres (V : Set (FreeGroup ℕ)) (F : Type*) [Group F] (R : Subgroup F) :
    Type _ :=
  ↥(R ⊓ Group.verbalSubgroup F V) ⧸
    (bogomolovRelatorSubgroup V F R).subgroupOf (R ⊓ Group.verbalSubgroup F V)

/-- Definitional unfolding of `bogomolovInvariantPres`. -/
theorem bogomolovInvariantPres_def (V : Set (FreeGroup ℕ)) (F : Type*) [Group F]
    (R : Subgroup F) :
    bogomolovInvariantPres V F R =
      (↥(R ⊓ Group.verbalSubgroup F V) ⧸
        (bogomolovRelatorSubgroup V F R).subgroupOf (R ⊓ Group.verbalSubgroup F V)) :=
  rfl

/-- Group instance on `bogomolovInvariantPres`. -/
instance instGroupBogomolovInvariantPres (V : Set (FreeGroup ℕ)) (F : Type*) [Group F]
    (R : Subgroup F) [R.Normal] : Group (bogomolovInvariantPres V F R) :=
  QuotientGroup.Quotient.group _

/-- `IsMulCommutative` instance on `bogomolovInvariantPres V F R` (valid unconditionally, since
it is a quotient of the commutative group `baerInvariantPres V F R`). -/
instance instIsMulCommutativeBogomolovInvariantPres (V : Set (FreeGroup ℕ)) (F : Type*) [Group F]
    (R : Subgroup F) [R.Normal] : IsMulCommutative (bogomolovInvariantPres V F R) := by
  let A := R ⊓ Group.verbalSubgroup F V
  let N := (bogomolovRelatorSubgroup V F R).subgroupOf A
  change IsMulCommutative (A ⧸ N)
  refine ⟨⟨fun x y ↦ ?_⟩⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
  rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
  have hmem : ⁅b.1⁻¹, a.1⁻¹⁆ ∈ bogomolovRelatorSubgroup V F R :=
    baerRelatorSubgroup_le_bogomolovRelatorSubgroup V F R
      (commutator_inf_verbalSubgroup_le_baerRelatorSubgroup V R
        (Subgroup.commutator_mem_commutator (A.inv_mem b.2) (A.inv_mem a.2)))
  simpa [commutatorElement_def, mul_assoc] using hmem

/-- `CommGroup` instance on `bogomolovInvariantPres V F R`. -/
instance instCommGroupBogomolovInvariantPres (V : Set (FreeGroup ℕ)) (F : Type*) [Group F]
    (R : Subgroup F) [R.Normal] : CommGroup (bogomolovInvariantPres V F R) :=
  { instGroupBogomolovInvariantPres V F R with
    mul_comm := (instIsMulCommutativeBogomolovInvariantPres V F R).is_comm.comm }

/-- Canonical surjective quotient homomorphism `baerInvariantPres V F R →*
bogomolovInvariantPres V F R`. -/
def baerToBogomolovPresHom (V : Set (FreeGroup ℕ)) (F : Type*) [Group F] (R : Subgroup F)
    [R.Normal] : baerInvariantPres V F R →* bogomolovInvariantPres V F R :=
  QuotientGroup.map _ _ (MonoidHom.id _)
    (Subgroup.comap_mono (baerRelatorSubgroup_le_bogomolovRelatorSubgroup V F R))

/-- Surjectivity of `baerToBogomolovPresHom`. -/
theorem baerToBogomolovPresHom_surjective (V : Set (FreeGroup ℕ)) (F : Type*) [Group F]
    (R : Subgroup F) [R.Normal] :
    Function.Surjective (baerToBogomolovPresHom V F R) := by
  intro y
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨QuotientGroup.mk u, rfl⟩

/-- Kernel of `baerToBogomolovPresHom`: the subgroup generated by elements of
`R ⊓ wordValueSet F V` modulo `baerRelatorSubgroup V F R`. -/
theorem ker_baerToBogomolovPresHom (V : Set (FreeGroup ℕ)) (F : Type*) [Group F]
    (R : Subgroup F) [R.Normal] :
    (baerToBogomolovPresHom V F R).ker =
      ((bogomolovRelatorSubgroup V F R).subgroupOf (R ⊓ Group.verbalSubgroup F V)).map
        (QuotientGroup.mk' ((baerRelatorSubgroup V F R).subgroupOf
          (R ⊓ Group.verbalSubgroup F V))) := by
  ext x
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  change (QuotientGroup.mk u : bogomolovInvariantPres V F R) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  constructor
  · intro hu
    exact ⟨u, hu, rfl⟩
  · rintro ⟨v, hv, heq⟩
    have hv' : (QuotientGroup.mk v : baerInvariantPres V F R) = QuotientGroup.mk u := heq
    rw [QuotientGroup.eq] at hv'
    have hmul : v⁻¹ * u ∈ (baerRelatorSubgroup V F R).subgroupOf (R ⊓ Group.verbalSubgroup F V) :=
      hv'
    have hmul' : v⁻¹ * u ∈ (bogomolovRelatorSubgroup V F R).subgroupOf
        (R ⊓ Group.verbalSubgroup F V) :=
      Subgroup.comap_mono (baerRelatorSubgroup_le_bogomolovRelatorSubgroup V F R) hmul
    simpa using ((bogomolovRelatorSubgroup V F R).subgroupOf
      (R ⊓ Group.verbalSubgroup F V)).mul_mem hv hmul'

/-- Induced homomorphism `bogomolovInvariantPres V F₁ R₁ →* bogomolovInvariantPres V F₂ R₂`. -/
@[expose]
def bogomolovInvariantPresMap (V : Set (FreeGroup ℕ)) {F₁ F₂ : Type*} [Group F₁] [Group F₂]
    {R₁ : Subgroup F₁} {R₂ : Subgroup F₂} [R₁.Normal] [R₂.Normal] (φ : F₁ →* F₂)
    (hR : R₁.map φ ≤ R₂) :
    bogomolovInvariantPres V F₁ R₁ →* bogomolovInvariantPres V F₂ R₂ :=
  let hA : (R₁ ⊓ Group.verbalSubgroup F₁ V).map φ ≤ R₂ ⊓ Group.verbalSubgroup F₂ V :=
    le_inf ((Subgroup.map_mono inf_le_left).trans hR)
      ((Subgroup.map_mono inf_le_right).trans (Group.map_verbalSubgroup_le φ V))
  let φA : ↥(R₁ ⊓ Group.verbalSubgroup F₁ V) →* ↥(R₂ ⊓ Group.verbalSubgroup F₂ V) :=
    (φ.comp (R₁ ⊓ Group.verbalSubgroup F₁ V).subtype).codRestrict _ fun x ↦
      hA (Subgroup.mem_map_of_mem φ x.2)
  QuotientGroup.map _ _ φA fun x (hx : x.1 ∈ bogomolovRelatorSubgroup V F₁ R₁) ↦ by
    rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf]
    exact map_bogomolovRelatorSubgroup_le V φ hR (Subgroup.mem_map_of_mem φ hx)

/-- Application formula for `bogomolovInvariantPresMap` on coset representatives. -/
@[simp, grind =]
theorem bogomolovInvariantPresMap_mk (V : Set (FreeGroup ℕ)) {F₁ F₂ : Type*} [Group F₁] [Group F₂]
    {R₁ : Subgroup F₁} {R₂ : Subgroup F₂} [R₁.Normal] [R₂.Normal] (φ : F₁ →* F₂)
    (hR : R₁.map φ ≤ R₂) (x : ↥(R₁ ⊓ Group.verbalSubgroup F₁ V)) :
    bogomolovInvariantPresMap V φ hR (QuotientGroup.mk x) =
      QuotientGroup.mk (⟨φ x.1,
        ⟨hR (Subgroup.mem_map_of_mem φ x.2.1),
          Group.map_verbalSubgroup_le φ V (Subgroup.mem_map_of_mem φ x.2.2)⟩⟩ :
          ↥(R₂ ⊓ Group.verbalSubgroup F₂ V)) :=
  rfl

/-- Functoriality of `bogomolovInvariantPresMap` on identity homomorphisms. -/
@[simp]
theorem bogomolovInvariantPresMap_id (V : Set (FreeGroup ℕ)) {F : Type*} [Group F]
    {R : Subgroup F} [R.Normal] (hR : R.map (MonoidHom.id F) ≤ R) :
    bogomolovInvariantPresMap V (MonoidHom.id F) hR =
      MonoidHom.id (bogomolovInvariantPres V F R) := by
  ext x
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  rfl

/-- Functoriality of `bogomolovInvariantPresMap` under composition. -/
theorem bogomolovInvariantPresMap_comp (V : Set (FreeGroup ℕ)) {F₁ F₂ F₃ : Type*} [Group F₁]
    [Group F₂] [Group F₃] {R₁ : Subgroup F₁} {R₂ : Subgroup F₂} {R₃ : Subgroup F₃}
    [R₁.Normal] [R₂.Normal] [R₃.Normal] (φ : F₁ →* F₂) (ψ : F₂ →* F₃)
    (hR₁₂ : R₁.map φ ≤ R₂) (hR₂₃ : R₂.map ψ ≤ R₃) (hR₁₃ : R₁.map (ψ.comp φ) ≤ R₃) :
    bogomolovInvariantPresMap V (ψ.comp φ) hR₁₃ =
      (bogomolovInvariantPresMap V ψ hR₂₃).comp (bogomolovInvariantPresMap V φ hR₁₂) := by
  ext x
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  rfl

/-- Two homomorphisms `φ, ψ : F₁ →* F₂` mapping `R₁` into `R₂` and agreeing modulo `R₂` induce the
exact same map `bogomolovInvariantPres V F₁ R₁ →* bogomolovInvariantPres V F₂ R₂`. -/
theorem bogomolovInvariantPresMap_eq_of_inv_mul_mem (V : Set (FreeGroup ℕ)) {F₁ F₂ : Type*}
    [Group F₁] [Group F₂] {R₁ : Subgroup F₁} {R₂ : Subgroup F₂} [R₁.Normal] [R₂.Normal]
    (φ ψ : F₁ →* F₂) (hφ : R₁.map φ ≤ R₂) (hψ : R₁.map ψ ≤ R₂)
    (hcongr : ∀ x : F₁, (φ x)⁻¹ * ψ x ∈ R₂) :
    bogomolovInvariantPresMap V φ hφ = bogomolovInvariantPresMap V ψ hψ := by
  ext x
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  rw [bogomolovInvariantPresMap_mk, bogomolovInvariantPresMap_mk]
  let y₁ : ↥(R₂ ⊓ Group.verbalSubgroup F₂ V) := ⟨φ u.1,
    ⟨hφ (Subgroup.mem_map_of_mem φ u.2.1),
      Group.map_verbalSubgroup_le φ V (Subgroup.mem_map_of_mem φ u.2.2)⟩⟩
  let y₂ : ↥(R₂ ⊓ Group.verbalSubgroup F₂ V) := ⟨ψ u.1,
    ⟨hψ (Subgroup.mem_map_of_mem ψ u.2.1),
      Group.map_verbalSubgroup_le ψ V (Subgroup.mem_map_of_mem ψ u.2.2)⟩⟩
  change (QuotientGroup.mk y₁ : bogomolovInvariantPres V F₂ R₂) = QuotientGroup.mk y₂
  rw [QuotientGroup.eq]
  change y₁⁻¹ * y₂ ∈ (bogomolovRelatorSubgroup V F₂ R₂).subgroupOf (R₂ ⊓ Group.verbalSubgroup F₂ V)
  rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
  exact baerRelatorSubgroup_le_bogomolovRelatorSubgroup V F₂ R₂
    (inv_mul_apply_mem_baerRelatorSubgroup_of_hom φ ψ hcongr u.2.2)

/-- The canonical varietal $\tilde{B_0}$-invariant $\mathcal{V}\tilde{B_0}(G)$ defined via the
tautological free presentation `FreeGroup.lift (id : G → G)`. -/
@[expose]
def bogomolovInvariant (V : Set (FreeGroup ℕ)) (G : Type*) [Group G] : Type _ :=
  bogomolovInvariantPres V (FreeGroup G) (FreeGroup.lift (id : G → G)).ker

/-- Definitional unfolding of `bogomolovInvariant`. -/
theorem bogomolovInvariant_def (V : Set (FreeGroup ℕ)) (G : Type*) [Group G] :
    bogomolovInvariant V G =
      bogomolovInvariantPres V (FreeGroup G) (FreeGroup.lift (id : G → G)).ker :=
  rfl

/-- Commutative group instance on `bogomolovInvariant`. -/
instance instCommGroupBogomolovInvariant (V : Set (FreeGroup ℕ)) (G : Type*) [Group G] :
    CommGroup (bogomolovInvariant V G) :=
  instCommGroupBogomolovInvariantPres V (FreeGroup G) (FreeGroup.lift (id : G → G)).ker

/-- Canonical surjective homomorphism `baerInvariant V G →* bogomolovInvariant V G`. -/
def baerToBogomolovHom (V : Set (FreeGroup ℕ)) (G : Type*) [Group G] :
    baerInvariant V G →* bogomolovInvariant V G :=
  baerToBogomolovPresHom V (FreeGroup G) (FreeGroup.lift (id : G → G)).ker

/-- Surjectivity of `baerToBogomolovHom`. -/
theorem baerToBogomolovHom_surjective (V : Set (FreeGroup ℕ)) (G : Type*) [Group G] :
    Function.Surjective (baerToBogomolovHom V G) :=
  baerToBogomolovPresHom_surjective V (FreeGroup G) (FreeGroup.lift (id : G → G)).ker

/-- Presentation independence of $\mathcal{V}\tilde{B_0}(G)$: any surjective presentation
`π : FreeGroup α →* G` yields a multiplicative isomorphism
`bogomolovInvariant V G ≃* bogomolovInvariantPres V (FreeGroup α) π.ker`. -/
noncomputable def bogomolovInvariantPresEquiv {α : Type*} (V : Set (FreeGroup ℕ)) {G : Type*}
    [Group G] (π : FreeGroup α →* G) (hπ : Function.Surjective π) :
    bogomolovInvariant V G ≃* bogomolovInvariantPres V (FreeGroup α) π.ker := by
  classical
  let π₀ : FreeGroup G →* G := FreeGroup.lift (id : G → G)
  let s : G → FreeGroup α := fun g ↦ Classical.choose (hπ g)
  have hs : ∀ g : G, π (s g) = g := fun g ↦ Classical.choose_spec (hπ g)
  let φ : FreeGroup G →* FreeGroup α := FreeGroup.lift s
  let ψ : FreeGroup α →* FreeGroup G := FreeGroup.lift (fun a ↦ FreeGroup.of (π (FreeGroup.of a)))
  have hπφ : π.comp φ = π₀ := FreeGroup.ext_hom _ _ fun g ↦ by simp [φ, π₀, hs g]
  have hπ₀ψ : π₀.comp ψ = π := FreeGroup.ext_hom _ _ fun a ↦ by simp [ψ, π₀]
  have hφker : π₀.ker.map φ ≤ π.ker := by
    rintro _ ⟨x, hx, rfl⟩
    rw [MonoidHom.mem_ker, ← MonoidHom.comp_apply, hπφ]
    exact hx
  have hψker : π.ker.map ψ ≤ π₀.ker := by
    rintro _ ⟨x, hx, rfl⟩
    rw [MonoidHom.mem_ker, ← MonoidHom.comp_apply, hπ₀ψ]
    exact hx
  have hcomp_ker₁ : π₀.ker.map (ψ.comp φ) ≤ π₀.ker := by
    rw [← Subgroup.map_map]
    exact (Subgroup.map_mono hφker).trans hψker
  have hcomp_ker₂ : π.ker.map (φ.comp ψ) ≤ π.ker := by
    rw [← Subgroup.map_map]
    exact (Subgroup.map_mono hψker).trans hφker
  have hleft_congr : ∀ x : FreeGroup G, (ψ (φ x))⁻¹ * x ∈ π₀.ker := fun x ↦ by
    rw [MonoidHom.mem_ker, map_mul, map_inv, ← MonoidHom.comp_apply, hπ₀ψ,
      ← MonoidHom.comp_apply, hπφ, inv_mul_cancel]
  have hright_congr : ∀ x : FreeGroup α, (φ (ψ x))⁻¹ * x ∈ π.ker := fun x ↦ by
    rw [MonoidHom.mem_ker, map_mul, map_inv, ← MonoidHom.comp_apply, hπφ,
      ← MonoidHom.comp_apply, hπ₀ψ, inv_mul_cancel]
  have hleft_eq : bogomolovInvariantPresMap V (ψ.comp φ) hcomp_ker₁ =
      bogomolovInvariantPresMap V (MonoidHom.id (FreeGroup G)) (by simp) :=
    bogomolovInvariantPresMap_eq_of_inv_mul_mem V (ψ.comp φ) (MonoidHom.id (FreeGroup G)) _ _
      hleft_congr
  have hright_eq : bogomolovInvariantPresMap V (φ.comp ψ) hcomp_ker₂ =
      bogomolovInvariantPresMap V (MonoidHom.id (FreeGroup α)) (by simp) :=
    bogomolovInvariantPresMap_eq_of_inv_mul_mem V (φ.comp ψ) (MonoidHom.id (FreeGroup α)) _ _
      hright_congr
  let f : bogomolovInvariant V G →* bogomolovInvariantPres V (FreeGroup α) π.ker :=
    bogomolovInvariantPresMap V φ hφker
  let g : bogomolovInvariantPres V (FreeGroup α) π.ker →* bogomolovInvariant V G :=
    bogomolovInvariantPresMap V ψ hψker
  refine MonoidHom.toMulEquiv f g ?_ ?_
  · change (bogomolovInvariantPresMap V ψ hψker).comp (bogomolovInvariantPresMap V φ hφker) =
      MonoidHom.id (bogomolovInvariantPres V (FreeGroup G) π₀.ker)
    rw [← bogomolovInvariantPresMap_comp V φ ψ hφker hψker hcomp_ker₁,
      hleft_eq, bogomolovInvariantPresMap_id]
  · change (bogomolovInvariantPresMap V φ hφker).comp (bogomolovInvariantPresMap V ψ hψker) =
      MonoidHom.id (bogomolovInvariantPres V (FreeGroup α) π.ker)
    rw [← bogomolovInvariantPresMap_comp V ψ φ hψker hφker hcomp_ker₂,
      hright_eq, bogomolovInvariantPresMap_id]

/-- Functoriality of `bogomolovInvariant`: any group homomorphism `φ : G₁ →* G₂` induces
`bogomolovInvariantMap V φ : bogomolovInvariant V G₁ →* bogomolovInvariant V G₂`. -/
def bogomolovInvariantMap (V : Set (FreeGroup ℕ)) {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (φ : G₁ →* G₂) : bogomolovInvariant V G₁ →* bogomolovInvariant V G₂ :=
  let φF : FreeGroup G₁ →* FreeGroup G₂ := FreeGroup.lift (FreeGroup.of ∘ φ)
  have hker : (FreeGroup.lift (id : G₁ → G₁)).ker.map φF ≤
      (FreeGroup.lift (id : G₂ → G₂)).ker := by
    rintro _ ⟨x, hx, rfl⟩
    have hcomm : (FreeGroup.lift (id : G₂ → G₂)).comp φF =
        φ.comp (FreeGroup.lift (id : G₁ → G₁)) :=
      FreeGroup.ext_hom _ _ fun g ↦ by simp [φF]
    rw [MonoidHom.mem_ker, ← MonoidHom.comp_apply, hcomm, MonoidHom.comp_apply,
      MonoidHom.mem_ker.mp hx, map_one]
  bogomolovInvariantPresMap V φF hker

/-- Isomorphic groups have isomorphic $\mathcal{V}\tilde{B_0}$-invariants. -/
def bogomolovInvariantCongr (V : Set (FreeGroup ℕ)) {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) : bogomolovInvariant V G₁ ≃* bogomolovInvariant V G₂ :=
  let π₁ : FreeGroup G₁ →* G₁ := FreeGroup.lift (id : G₁ → G₁)
  let π₂ : FreeGroup G₂ →* G₂ := FreeGroup.lift (id : G₂ → G₂)
  let φF : FreeGroup G₁ →* FreeGroup G₂ := FreeGroup.lift (FreeGroup.of ∘ e)
  let ψF : FreeGroup G₂ →* FreeGroup G₁ := FreeGroup.lift (FreeGroup.of ∘ e.symm)
  have hker₁ : π₁.ker.map φF ≤ π₂.ker := by
    rintro _ ⟨x, hx, rfl⟩
    have hcomm : π₂.comp φF = (e : G₁ →* G₂).comp π₁ := FreeGroup.ext_hom _ _ fun g ↦ by
      simp [π₁, π₂, φF]
    rw [MonoidHom.mem_ker, ← MonoidHom.comp_apply, hcomm, MonoidHom.comp_apply,
      MonoidHom.mem_ker.mp hx, map_one]
  have hker₂ : π₂.ker.map ψF ≤ π₁.ker := by
    rintro _ ⟨x, hx, rfl⟩
    have hcomm : π₁.comp ψF = (e.symm : G₂ →* G₁).comp π₂ := FreeGroup.ext_hom _ _ fun g ↦ by
      simp [π₁, π₂, ψF]
    rw [MonoidHom.mem_ker, ← MonoidHom.comp_apply, hcomm, MonoidHom.comp_apply,
      MonoidHom.mem_ker.mp hx, map_one]
  have hleft : ψF.comp φF = MonoidHom.id (FreeGroup G₁) :=
    FreeGroup.ext_hom _ _ fun g ↦ by simp [φF, ψF]
  have hright : φF.comp ψF = MonoidHom.id (FreeGroup G₂) :=
    FreeGroup.ext_hom _ _ fun g ↦ by simp [φF, ψF]
  let f : bogomolovInvariant V G₁ →* bogomolovInvariant V G₂ :=
    bogomolovInvariantPresMap V φF hker₁
  let g : bogomolovInvariant V G₂ →* bogomolovInvariant V G₁ :=
    bogomolovInvariantPresMap V ψF hker₂
  MonoidHom.toMulEquiv f g
    (by
      change (bogomolovInvariantPresMap V ψF hker₂).comp (bogomolovInvariantPresMap V φF hker₁) =
        MonoidHom.id (bogomolovInvariantPres V (FreeGroup G₁) π₁.ker)
      rw [← bogomolovInvariantPresMap_comp V φF ψF hker₁ hker₂
        (by rw [hleft, Subgroup.map_id])]
      simp_rw [hleft]
      exact bogomolovInvariantPresMap_id V _)
    (by
      change (bogomolovInvariantPresMap V φF hker₁).comp (bogomolovInvariantPresMap V ψF hker₂) =
        MonoidHom.id (bogomolovInvariantPres V (FreeGroup G₂) π₂.ker)
      rw [← bogomolovInvariantPresMap_comp V ψF φF hker₂ hker₁
        (by rw [hright, Subgroup.map_id])]
      simp_rw [hright]
      exact bogomolovInvariantPresMap_id V _)

/-- If `G` belongs to the variety `V` (i.e., `Group.verbalSubgroup G V = ⊥`), then
`bogomolovInvariant V G` is trivial (`Subsingleton`). -/
theorem subsingleton_bogomolovInvariant_of_verbalSubgroup_eq_bot
    (V : Set (FreeGroup ℕ)) (G : Type*) [Group G] (hV : Group.verbalSubgroup G V = ⊥) :
    Subsingleton (bogomolovInvariant V G) := by
  let π₀ := FreeGroup.lift (id : G → G)
  have hV_le : Group.verbalSubgroup (FreeGroup G) V ≤ π₀.ker := by
    rw [← Group.satisfiesIdentitySet_quotient_iff (G := FreeGroup G) (N := π₀.ker) V]
    have hGsat : Group.SatisfiesIdentitySet G V :=
      (Group.verbalSubgroup_eq_bot_iff_satisfiesIdentitySet V).mp hV
    intro v hv
    exact Group.SatisfiesIdentity.of_injective (hGsat v hv) (QuotientGroup.kerLift π₀)
      (QuotientGroup.kerLift_injective π₀)
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective y
  have hsub : Group.verbalSubgroup (FreeGroup G) V ≤
      bogomolovRelatorSubgroup V (FreeGroup G) π₀.ker := by
    rw [← closure_wordValueSet_eq_verbalSubgroup, bogomolovRelatorSubgroup_def]
    refine le_trans (Subgroup.closure_mono ?_) le_sup_right
    intro w hw
    exact ⟨hV_le ((closure_wordValueSet_eq_verbalSubgroup (FreeGroup G) V) ▸
      Subgroup.subset_closure hw), hw⟩
  have heq1 : (QuotientGroup.mk u : bogomolovInvariant V G) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr (hsub u.2.2))
  have heq2 : (QuotientGroup.mk v : bogomolovInvariant V G) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr (hsub v.2.2))
  exact heq1.trans heq2.symm

/-- Classical Bogomolov multiplier $\tilde{B_0}(G)$: the specialization of `bogomolovInvariant`
to the abelian variety `{abelianWord}`. -/
@[expose]
def bogomolovMultiplier (G : Type*) [Group G] : Type _ :=
  bogomolovInvariant {abelianWord} G

/-- Definitional unfolding of `bogomolovMultiplier`. -/
theorem bogomolovMultiplier_def (G : Type*) [Group G] :
    bogomolovMultiplier G = bogomolovInvariant {abelianWord} G :=
  rfl

/-- Commutative group instance on `bogomolovMultiplier`. -/
instance instCommGroupBogomolovMultiplier (G : Type*) [Group G] :
    CommGroup (bogomolovMultiplier G) :=
  instCommGroupBogomolovInvariant {abelianWord} G

/-- Nilpotent Bogomolov multiplier of class `c`: the specialization of `bogomolovInvariant` to
`{nilpotentWordNat c}`. -/
@[expose]
def nilpotentBogomolovMultiplier (c : ℕ) (G : Type*) [Group G] : Type _ :=
  bogomolovInvariant {nilpotentWordNat c} G

/-- Definitional unfolding of `nilpotentBogomolovMultiplier`. -/
theorem nilpotentBogomolovMultiplier_def (c : ℕ) (G : Type*) [Group G] :
    nilpotentBogomolovMultiplier c G = bogomolovInvariant {nilpotentWordNat c} G :=
  rfl

/-- Commutative group instance on `nilpotentBogomolovMultiplier`. -/
instance instCommGroupNilpotentBogomolovMultiplier (c : ℕ) (G : Type*) [Group G] :
    CommGroup (nilpotentBogomolovMultiplier c G) :=
  instCommGroupBogomolovInvariant _ G

/-- At nilpotency class `1`, `nilpotentBogomolovMultiplier 1 G` coincides with the classical
Bogomolov multiplier `bogomolovMultiplier G`. -/
theorem nilpotentBogomolovMultiplier_one_eq (G : Type*) [Group G] :
    nilpotentBogomolovMultiplier 1 G = bogomolovMultiplier G := by
  rw [nilpotentBogomolovMultiplier_def, bogomolovMultiplier_def, nilpotentWordNat_succ,
    nilpotentWordNat_zero, abelianWord_def]

end BogomolovInvariant

/-! ### 3. Direct-Product Formula for Outer Commutator Varieties -/

section DirectProduct

open scoped Pointwise

private theorem normal_map_verbalSubgroup_of_normal {G : Type*} [Group G] (N : Subgroup G)
    [hN : N.Normal] (V : Set (FreeGroup ℕ)) :
    ((Group.verbalSubgroup N V).map N.subtype).Normal := by
  refine ⟨fun x hx c ↦ ?_⟩
  rcases hx with ⟨u, hu, rfl⟩
  let φ : N →* N :=
    { toFun := fun n ↦ ⟨c * n.1 * c⁻¹, hN.conj_mem n.1 n.2 c⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b ↦ Subtype.ext (by simp) }
  exact ⟨φ u, Group.map_verbalSubgroup_le φ V (Subgroup.mem_map_of_mem φ hu), rfl⟩

private theorem map_verbalSubgroup_eq_of_retract {V : Set (FreeGroup ℕ)} {F F₁ Q : Type*}
    [Group F] [Group F₁] [Group Q] (q : F →* Q) (j : F₁ →* F) (p : F →* F₁)
    {M : Subgroup F} (hjM : ∀ x : F₁, j x ∈ M)
    (hdiff : ∀ u ∈ M, q ((j (p u))⁻¹ * u) ∈ marginalSubgroup Q V) :
    (Group.verbalSubgroup F₁ V).map (q.comp j) =
      (Group.verbalSubgroup (M.map q) V).map (M.map q).subtype := by
  let N : Subgroup Q := M.map q
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    let jN : F₁ →* N := (q.comp j).codRestrict N fun x ↦ Subgroup.mem_map_of_mem q (hjM x)
    exact ⟨jN u, Group.map_verbalSubgroup_le jN V (Subgroup.mem_map_of_mem jN hu), rfl⟩
  · rw [Group.verbalSubgroup_eq_closure N V, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨_, hx, rfl⟩
    rcases Set.mem_iUnion₂.mp hx with ⟨v, hv, a, rfl⟩
    rw [FreeGroup.map_evalWord]
    choose u hu_mem hu_eq using fun i ↦ (a i).2
    have hcongr := evalWord_congr_mod_marginalSubgroup (G := Q) hv
      (g₁ := fun i ↦ q (j (p (u i)))) (g₂ := N.subtype ∘ a) fun i ↦ by
      change (q (j (p (u i))))⁻¹ * (a i).1 ∈ marginalSubgroup Q V
      rw [← hu_eq i, ← map_inv, ← map_mul]
      exact hdiff (u i) (hu_mem i)
    rw [← hcongr]
    exact ⟨FreeGroup.evalWord v (p ∘ u), Group.evalWord_mem_verbalSubgroup hv _, by
      rw [FreeGroup.map_evalWord]; rfl⟩

private theorem verbalSubgroup_quotient_le_sum_factors {V : Set (FreeGroup ℕ)}
    (hV : IsOuterCommWordSet V) (G₁ G₂ : Type*) [Group G₁] [Group G₂] :
    let F := FreeGroup (G₁ ⊕ G₂)
    let j₁ : FreeGroup G₁ →* F := FreeGroup.lift (FreeGroup.of ∘ Sum.inl)
    let j₂ : FreeGroup G₂ →* F := FreeGroup.lift (FreeGroup.of ∘ Sum.inr)
    let π : F →* G₁ × G₂ :=
      FreeGroup.lift (Sum.elim (fun g₁ ↦ (g₁, (1 : G₂))) (fun g₂ ↦ ((1 : G₁), g₂)))
    let K := bogomolovRelatorSubgroup V F π.ker
    let q := QuotientGroup.mk' K
    let W₁ : Subgroup (F ⧸ K) := (Group.verbalSubgroup (FreeGroup G₁) V).map (q.comp j₁)
    let W₂ : Subgroup (F ⧸ K) := (Group.verbalSubgroup (FreeGroup G₂) V).map (q.comp j₂)
    W₁.Normal ∧ W₂.Normal ∧ Group.verbalSubgroup (F ⧸ K) V ≤ W₁ ⊔ W₂ := by
  classical
  let π₁₀ : FreeGroup G₁ →* G₁ := FreeGroup.lift (id : G₁ → G₁)
  let π₂₀ : FreeGroup G₂ →* G₂ := FreeGroup.lift (id : G₂ → G₂)
  let R₁₀ := π₁₀.ker
  let R₂₀ := π₂₀.ker
  let j₁ : FreeGroup G₁ →* FreeGroup (G₁ ⊕ G₂) := FreeGroup.lift (FreeGroup.of ∘ Sum.inl)
  let j₂ : FreeGroup G₂ →* FreeGroup (G₁ ⊕ G₂) := FreeGroup.lift (FreeGroup.of ∘ Sum.inr)
  let p₁ : FreeGroup (G₁ ⊕ G₂) →* FreeGroup G₁ := FreeGroup.lift (Sum.elim FreeGroup.of (fun _ ↦ 1))
  let p₂ : FreeGroup (G₁ ⊕ G₂) →* FreeGroup G₂ := FreeGroup.lift (Sum.elim (fun _ ↦ 1) FreeGroup.of)
  let π : FreeGroup (G₁ ⊕ G₂) →* G₁ × G₂ :=
    FreeGroup.lift (Sum.elim (fun g₁ ↦ (g₁, (1 : G₂))) (fun g₂ ↦ ((1 : G₁), g₂)))
  have hp₁j₁ : p₁.comp j₁ = MonoidHom.id (FreeGroup G₁) :=
    FreeGroup.ext_hom _ _ fun g₁ ↦ by simp [p₁, j₁]
  have hp₁j₂ : p₁.comp j₂ = 1 :=
    FreeGroup.ext_hom _ _ fun g₂ ↦ by simp [p₁, j₂]
  have hp₂j₂ : p₂.comp j₂ = MonoidHom.id (FreeGroup G₂) :=
    FreeGroup.ext_hom _ _ fun g₂ ↦ by simp [p₂, j₂]
  have hp₂j₁ : p₂.comp j₁ = 1 :=
    FreeGroup.ext_hom _ _ fun g₁ ↦ by simp [p₂, j₁]
  have hπ_eq : π = MonoidHom.prod (π₁₀.comp p₁) (π₂₀.comp p₂) :=
    FreeGroup.ext_hom _ _ fun s ↦ by cases s <;> simp [π, π₁₀, π₂₀, p₁, p₂]
  let R := π.ker
  have hmemR : ∀ x : FreeGroup (G₁ ⊕ G₂), x ∈ R ↔ p₁ x ∈ R₁₀ ∧ p₂ x ∈ R₂₀ := fun x ↦ by
    simp [R, R₁₀, R₂₀, hπ_eq, MonoidHom.mem_ker, Prod.ext_iff]
  let K := bogomolovRelatorSubgroup V (FreeGroup (G₁ ⊕ G₂)) R
  let Q := FreeGroup (G₁ ⊕ G₂) ⧸ K
  let q := QuotientGroup.mk' K
  have hK_leR : K ≤ R := (bogomolovRelatorSubgroup_le_inf_verbalSubgroup V R).trans inf_le_left
  let N₁ : Subgroup Q := p₁.ker.map q
  let N₂ : Subgroup Q := p₂.ker.map q
  have hN₁ : N₁.Normal :=
    Subgroup.Normal.map (MonoidHom.normal_ker p₁) q (QuotientGroup.mk'_surjective K)
  have hN₂ : N₂.Normal :=
    Subgroup.Normal.map (MonoidHom.normal_ker p₂) q (QuotientGroup.mk'_surjective K)
  have hinf_le : N₁ ⊓ N₂ ≤ R.map q := by
    rintro z ⟨⟨m₁, hm₁, hqm₁⟩, ⟨m₂, hm₂, hqm₂⟩⟩
    have hdiff : m₁⁻¹ * m₂ ∈ K := (QuotientGroup.eq_one_iff _).mp <| by
      change q (m₁⁻¹ * m₂) = 1
      rw [map_mul, map_inv, hqm₁, hqm₂, inv_mul_cancel]
    have hp₁m₂ : p₁ m₂ ∈ R₁₀ := by
      have h1 := ((hmemR _).mp (hK_leR hdiff)).1
      rw [map_mul, map_inv, MonoidHom.mem_ker.mp hm₁, inv_one, one_mul] at h1
      exact h1
    exact ⟨m₂, (hmemR m₂).mpr ⟨hp₁m₂, (MonoidHom.mem_ker.mp hm₂) ▸ R₂₀.one_mem⟩, hqm₂⟩
  have hR_disj : ∀ z ∈ R.map q, z ∈ wordValueSet Q V → z = 1 := by
    intro z hz hzV
    rcases mem_wordValueSet_iff.mp hzV with rfl | ⟨v, hv, hzv⟩
    · rfl
    · rw [← Group.map_wordValues_of_surjective q (QuotientGroup.mk'_surjective K) v] at hzv
      rcases hzv with ⟨y, hyW, rfl⟩
      rcases hz with ⟨r, hr, hqr⟩
      have hdiff : r⁻¹ * y ∈ K := (QuotientGroup.eq_one_iff _).mp <| by
        change q (r⁻¹ * y) = 1
        rw [map_mul, map_inv, hqr, inv_mul_cancel]
      have hyR : y ∈ R := by simpa using R.mul_mem hr (hK_leR hdiff)
      have hyK : y ∈ K := by
        change y ∈ bogomolovRelatorSubgroup V (FreeGroup (G₁ ⊕ G₂)) R
        rw [bogomolovRelatorSubgroup_def]
        exact Subgroup.mem_sup_right
          (Subgroup.subset_closure ⟨hyR, mem_wordValueSet_iff.mpr (Or.inr ⟨v, hv, hyW⟩)⟩)
      exact (QuotientGroup.eq_one_iff y).mpr hyK
  have hR_marg : R.map q ≤ marginalSubgroup Q V :=
    normal_le_marginalSubgroup_of_disjoint_wordValueSet hV (R.map q) hR_disj
  have hQ_mul : ∀ y : Q, ∃ a ∈ N₂, ∃ b ∈ N₁, y = a * b := by
    have htop : N₂ ⊔ N₁ = ⊤ := by
      rw [eq_top_iff]
      intro y hy
      clear hy
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K y
      suffices h : q x ∈ N₂ ⊔ N₁ from h
      induction x using FreeGroup.induction_on with
      | one => exact (N₂ ⊔ N₁).one_mem
      | of s =>
        cases s with
        | inl g₁ => exact Subgroup.mem_sup_left (Subgroup.mem_map_of_mem q (by simp [p₂]))
        | inr g₂ => exact Subgroup.mem_sup_right (Subgroup.mem_map_of_mem q (by simp [p₁]))
      | inv_of s =>
        rw [map_inv]
        refine (N₂ ⊔ N₁).inv_mem ?_
        cases s with
        | inl g₁ => exact Subgroup.mem_sup_left (Subgroup.mem_map_of_mem q (by simp [p₂]))
        | inr g₂ => exact Subgroup.mem_sup_right (Subgroup.mem_map_of_mem q (by simp [p₁]))
      | mul u v hu hv => rw [map_mul]; exact (N₂ ⊔ N₁).mul_mem hu hv
    intro y
    have hy : y ∈ ((N₂ ⊔ N₁ : Subgroup Q) : Set Q) := htop ▸ Subgroup.mem_top y
    rw [Subgroup.mul_normal N₂ N₁] at hy
    rcases Set.mem_mul.mp hy with ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  let W₁ : Subgroup Q := (Group.verbalSubgroup (FreeGroup G₁) V).map (q.comp j₁)
  let W₂ : Subgroup Q := (Group.verbalSubgroup (FreeGroup G₂) V).map (q.comp j₂)
  have hW₁_eq : W₁ = (Group.verbalSubgroup N₂ V).map N₂.subtype :=
    map_verbalSubgroup_eq_of_retract q j₁ p₁
      (fun x ↦ by
        change p₂ (j₁ x) = 1
        rw [← MonoidHom.comp_apply, hp₂j₁]; rfl)
      (fun u hu ↦ hR_marg (Subgroup.mem_map_of_mem q ((hmemR _).mpr ⟨by
        have h1 : p₁ ((j₁ (p₁ u))⁻¹ * u) = 1 := by
          rw [map_mul, map_inv, ← MonoidHom.comp_apply, hp₁j₁, MonoidHom.id_apply, inv_mul_cancel]
        rw [h1]; exact R₁₀.one_mem, by
        have h2 : p₂ ((j₁ (p₁ u))⁻¹ * u) = 1 := by
          rw [map_mul, map_inv, ← MonoidHom.comp_apply, hp₂j₁, MonoidHom.one_apply, inv_one,
            one_mul, MonoidHom.mem_ker.mp hu]
        rw [h2]; exact R₂₀.one_mem⟩)))
  have hW₂_eq : W₂ = (Group.verbalSubgroup N₁ V).map N₁.subtype :=
    map_verbalSubgroup_eq_of_retract q j₂ p₂
      (fun x ↦ by
        change p₁ (j₂ x) = 1
        rw [← MonoidHom.comp_apply, hp₁j₂]; rfl)
      (fun u hu ↦ hR_marg (Subgroup.mem_map_of_mem q ((hmemR _).mpr ⟨by
        have h1 : p₁ ((j₂ (p₂ u))⁻¹ * u) = 1 := by
          rw [map_mul, map_inv, ← MonoidHom.comp_apply, hp₁j₂, MonoidHom.one_apply, inv_one,
            one_mul, MonoidHom.mem_ker.mp hu]
        rw [h1]; exact R₁₀.one_mem, by
        have h2 : p₂ ((j₂ (p₂ u))⁻¹ * u) = 1 := by
          rw [map_mul, map_inv, ← MonoidHom.comp_apply, hp₂j₂, MonoidHom.id_apply, inv_mul_cancel]
        rw [h2]; exact R₂₀.one_mem⟩)))
  refine ⟨by change W₁.Normal; rw [hW₁_eq]; exact normal_map_verbalSubgroup_of_normal N₂ V,
    by change W₂.Normal; rw [hW₂_eq]; exact normal_map_verbalSubgroup_of_normal N₁ V, ?_⟩
  change Group.verbalSubgroup Q V ≤ W₁ ⊔ W₂
  rw [Group.verbalSubgroup_eq_closure Q V, Subgroup.closure_le]
  rintro _ hx
  rcases Set.mem_iUnion₂.mp hx with ⟨v, hv, g, rfl⟩
  choose a ha b hb hgab using fun i ↦ hQ_mul (g i)
  have hsplit : FreeGroup.evalWord v g = FreeGroup.evalWord v a * FreeGroup.evalWord v b := by
    have hg_eq : g = fun i ↦ a i * b i := funext hgab
    rw [hg_eq]
    have hvv : IsOuterCommWord v := (isOuterCommWordSet_def V ▸ hV) v hv
    exact evalWord_mul_of_normal_inf_wordValues_eq_bot hvv N₂ N₁
      (fun z hz hzw ↦
        hR_disj z (hinf_le ⟨hz.2, hz.1⟩) (mem_wordValueSet_iff.mpr (Or.inr ⟨v, hv, hzw⟩)))
      ha hb
  rw [hsplit]
  have ha_mem : FreeGroup.evalWord v a ∈ W₁ := by
    rw [hW₁_eq]
    refine ⟨FreeGroup.evalWord v (fun i ↦ (⟨a i, ha i⟩ : N₂)),
      Group.evalWord_mem_verbalSubgroup hv _, ?_⟩
    rw [FreeGroup.map_evalWord]; rfl
  have hb_mem : FreeGroup.evalWord v b ∈ W₂ := by
    rw [hW₂_eq]
    refine ⟨FreeGroup.evalWord v (fun i ↦ (⟨b i, hb i⟩ : N₁)),
      Group.evalWord_mem_verbalSubgroup hv _, ?_⟩
    rw [FreeGroup.map_evalWord]; rfl
  exact (W₁ ⊔ W₂).mul_mem (Subgroup.mem_sup_left ha_mem) (Subgroup.mem_sup_right hb_mem)

/-- **Direct-Product Decomposition of $\mathcal{V}\tilde{B_0}$**: for any set `V` of outer
commutator words and arbitrary groups `G₁` and `G₂`,
`bogomolovInvariant V (G₁ × G₂) ≃* bogomolovInvariant V G₁ × bogomolovInvariant V G₂`. -/
noncomputable def bogomolovInvariantProdEquiv {V : Set (FreeGroup ℕ)} (hV : IsOuterCommWordSet V)
    (G₁ G₂ : Type*) [Group G₁] [Group G₂] :
    bogomolovInvariant V (G₁ × G₂) ≃* bogomolovInvariant V G₁ × bogomolovInvariant V G₂ := by
  let π₁₀ : FreeGroup G₁ →* G₁ := FreeGroup.lift (id : G₁ → G₁)
  let π₂₀ : FreeGroup G₂ →* G₂ := FreeGroup.lift (id : G₂ → G₂)
  let R₁₀ := π₁₀.ker
  let R₂₀ := π₂₀.ker
  let j₁ : FreeGroup G₁ →* FreeGroup (G₁ ⊕ G₂) := FreeGroup.lift (FreeGroup.of ∘ Sum.inl)
  let j₂ : FreeGroup G₂ →* FreeGroup (G₁ ⊕ G₂) := FreeGroup.lift (FreeGroup.of ∘ Sum.inr)
  let p₁ : FreeGroup (G₁ ⊕ G₂) →* FreeGroup G₁ := FreeGroup.lift (Sum.elim FreeGroup.of (fun _ ↦ 1))
  let p₂ : FreeGroup (G₁ ⊕ G₂) →* FreeGroup G₂ := FreeGroup.lift (Sum.elim (fun _ ↦ 1) FreeGroup.of)
  let π : FreeGroup (G₁ ⊕ G₂) →* G₁ × G₂ :=
    FreeGroup.lift (Sum.elim (fun g₁ ↦ (g₁, (1 : G₂))) (fun g₂ ↦ ((1 : G₁), g₂)))
  have hπ_surj : Function.Surjective π := by
    rintro ⟨g₁, g₂⟩
    exact ⟨FreeGroup.of (Sum.inl g₁) * FreeGroup.of (Sum.inr g₂), by simp [π]⟩
  have hp₁j₁ : p₁.comp j₁ = MonoidHom.id (FreeGroup G₁) :=
    FreeGroup.ext_hom _ _ fun g₁ ↦ by simp [p₁, j₁]
  have hp₁j₂ : p₁.comp j₂ = 1 :=
    FreeGroup.ext_hom _ _ fun g₂ ↦ by simp [p₁, j₂]
  have hp₂j₂ : p₂.comp j₂ = MonoidHom.id (FreeGroup G₂) :=
    FreeGroup.ext_hom _ _ fun g₂ ↦ by simp [p₂, j₂]
  have hp₂j₁ : p₂.comp j₁ = 1 :=
    FreeGroup.ext_hom _ _ fun g₁ ↦ by simp [p₂, j₁]
  have hπ_eq : π = MonoidHom.prod (π₁₀.comp p₁) (π₂₀.comp p₂) :=
    FreeGroup.ext_hom _ _ fun s ↦ by cases s <;> simp [π, π₁₀, π₂₀, p₁, p₂]
  let R := π.ker
  have hmemR : ∀ x : FreeGroup (G₁ ⊕ G₂), x ∈ R ↔ p₁ x ∈ R₁₀ ∧ p₂ x ∈ R₂₀ := fun x ↦ by
    simp [R, R₁₀, R₂₀, hπ_eq, MonoidHom.mem_ker, Prod.ext_iff]
  have hRp₁ : R.map p₁ ≤ R₁₀ := fun _ ⟨x, hx, h⟩ ↦ h ▸ ((hmemR x).mp hx).1
  have hRp₂ : R.map p₂ ≤ R₂₀ := fun _ ⟨x, hx, h⟩ ↦ h ▸ ((hmemR x).mp hx).2
  have hRj₁ : R₁₀.map j₁ ≤ R := by
    rintro _ ⟨x, hx, rfl⟩
    refine (hmemR _).mpr ⟨?_, ?_⟩
    · rw [← MonoidHom.comp_apply, hp₁j₁]; exact hx
    · rw [← MonoidHom.comp_apply, hp₂j₁, MonoidHom.one_apply]; exact R₂₀.one_mem
  have hRj₂ : R₂₀.map j₂ ≤ R := by
    rintro _ ⟨x, hx, rfl⟩
    refine (hmemR _).mpr ⟨?_, ?_⟩
    · rw [← MonoidHom.comp_apply, hp₁j₂, MonoidHom.one_apply]; exact R₁₀.one_mem
    · rw [← MonoidHom.comp_apply, hp₂j₂]; exact hx
  let K := bogomolovRelatorSubgroup V (FreeGroup (G₁ ⊕ G₂)) R
  let q := QuotientGroup.mk' K
  let W₁ : Subgroup (FreeGroup (G₁ ⊕ G₂) ⧸ K) :=
    (Group.verbalSubgroup (FreeGroup G₁) V).map (q.comp j₁)
  let W₂ : Subgroup (FreeGroup (G₁ ⊕ G₂) ⧸ K) :=
    (Group.verbalSubgroup (FreeGroup G₂) V).map (q.comp j₂)
  obtain ⟨hW₁_norm, hW₂_norm, hVQ_le⟩ := verbalSubgroup_quotient_le_sum_factors hV G₁ G₂
  let fwd : bogomolovInvariantPres V (FreeGroup (G₁ ⊕ G₂)) R →*
      bogomolovInvariant V G₁ × bogomolovInvariant V G₂ :=
    MonoidHom.prod (bogomolovInvariantPresMap V p₁ hRp₁) (bogomolovInvariantPresMap V p₂ hRp₂)
  have hfwd_surj : Function.Surjective fwd := by
    rintro ⟨y₁, y₂⟩
    let y₁' : bogomolovInvariantPres V (FreeGroup G₁) R₁₀ := y₁
    let y₂' : bogomolovInvariantPres V (FreeGroup G₂) R₂₀ := y₂
    refine ⟨bogomolovInvariantPresMap V j₁ hRj₁ y₁' * bogomolovInvariantPresMap V j₂ hRj₂ y₂', ?_⟩
    have hcomp₁₁ : (bogomolovInvariantPresMap V p₁ hRp₁).comp
        (bogomolovInvariantPresMap V j₁ hRj₁) = MonoidHom.id _ := by
      have hker : R₁₀.map (p₁.comp j₁) ≤ R₁₀ := by rw [hp₁j₁]; simp
      rw [← bogomolovInvariantPresMap_comp V j₁ p₁ hRj₁ hRp₁ hker]
      simp_rw [hp₁j₁]
      exact bogomolovInvariantPresMap_id V _
    have hcomp₁₂ : (bogomolovInvariantPresMap V p₁ hRp₁).comp
        (bogomolovInvariantPresMap V j₂ hRj₂) = 1 := by
      have hker : R₂₀.map (p₁.comp j₂) ≤ R₁₀ := by rw [hp₁j₂]; simp
      rw [← bogomolovInvariantPresMap_comp V j₂ p₁ hRj₂ hRp₁ hker]
      simp_rw [hp₁j₂]
      ext z
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective z
      exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr (Subgroup.one_mem _))
    have hcomp₂₁ : (bogomolovInvariantPresMap V p₂ hRp₂).comp
        (bogomolovInvariantPresMap V j₁ hRj₁) = 1 := by
      have hker : R₁₀.map (p₂.comp j₁) ≤ R₂₀ := by rw [hp₂j₁]; simp
      rw [← bogomolovInvariantPresMap_comp V j₁ p₂ hRj₁ hRp₂ hker]
      simp_rw [hp₂j₁]
      ext z
      obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective z
      exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_subgroupOf.mpr (Subgroup.one_mem _))
    have hcomp₂₂ : (bogomolovInvariantPresMap V p₂ hRp₂).comp
        (bogomolovInvariantPresMap V j₂ hRj₂) = MonoidHom.id _ := by
      have hker : R₂₀.map (p₂.comp j₂) ≤ R₂₀ := by rw [hp₂j₂]; simp
      rw [← bogomolovInvariantPresMap_comp V j₂ p₂ hRj₂ hRp₂ hker]
      simp_rw [hp₂j₂]
      exact bogomolovInvariantPresMap_id V _
    ext
    · change bogomolovInvariantPresMap V p₁ hRp₁
        (bogomolovInvariantPresMap V j₁ hRj₁ y₁' * bogomolovInvariantPresMap V j₂ hRj₂ y₂') = y₁'
      rw [map_mul, ← MonoidHom.comp_apply, hcomp₁₁, ← MonoidHom.comp_apply, hcomp₁₂,
        MonoidHom.id_apply, MonoidHom.one_apply, mul_one]
    · change bogomolovInvariantPresMap V p₂ hRp₂
        (bogomolovInvariantPresMap V j₁ hRj₁ y₁' * bogomolovInvariantPresMap V j₂ hRj₂ y₂') = y₂'
      rw [map_mul, ← MonoidHom.comp_apply, hcomp₂₁, ← MonoidHom.comp_apply, hcomp₂₂,
        MonoidHom.one_apply, MonoidHom.id_apply, one_mul]
  have hfwd_inj : Function.Injective fwd := by
    rw [injective_iff_map_eq_one]
    intro y hy
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    have hy₁ : bogomolovInvariantPresMap V p₁ hRp₁ (QuotientGroup.mk x) = 1 :=
      congr_arg Prod.fst hy
    have hy₂ : bogomolovInvariantPresMap V p₂ hRp₂ (QuotientGroup.mk x) = 1 :=
      congr_arg Prod.snd hy
    rw [bogomolovInvariantPresMap_mk] at hy₁ hy₂
    have hp₁x : p₁ x.1 ∈ bogomolovRelatorSubgroup V (FreeGroup G₁) R₁₀ :=
      Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp hy₁)
    have hp₂x : p₂ x.1 ∈ bogomolovRelatorSubgroup V (FreeGroup G₂) R₂₀ :=
      Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp hy₂)
    have hqx_mem : q x.1 ∈ ((W₁ ⊔ W₂ : Subgroup (FreeGroup (G₁ ⊕ G₂) ⧸ K)) : Set _) :=
      hVQ_le (Group.map_verbalSubgroup_le q V (Subgroup.mem_map_of_mem q x.2.2))
    rw [Subgroup.mul_normal W₁ W₂] at hqx_mem
    rcases Set.mem_mul.mp hqx_mem with ⟨_, ⟨v₁, hv₁, rfl⟩, _, ⟨v₂, hv₂, rfl⟩, hqeq⟩
    have hdiffK : (j₁ v₁ * j₂ v₂)⁻¹ * x.1 ∈ K := (QuotientGroup.eq_one_iff _).mp <| by
      change q ((j₁ v₁ * j₂ v₂)⁻¹ * x.1) = 1
      rw [map_mul, map_inv, map_mul]
      change (q (j₁ v₁) * q (j₂ v₂))⁻¹ * q x.1 = 1
      simp only [MonoidHom.comp_apply] at hqeq
      rw [hqeq, inv_mul_cancel]
    have hv₁K₁ : v₁ ∈ bogomolovRelatorSubgroup V (FreeGroup G₁) R₁₀ := by
      have hp₁diff : p₁ ((j₁ v₁ * j₂ v₂)⁻¹ * x.1) ∈
          bogomolovRelatorSubgroup V (FreeGroup G₁) R₁₀ :=
        map_bogomolovRelatorSubgroup_le V p₁ hRp₁ (Subgroup.mem_map_of_mem p₁ hdiffK)
      have hsimp : p₁ ((j₁ v₁ * j₂ v₂)⁻¹ * x.1) = v₁⁻¹ * p₁ x.1 := by
        rw [map_mul, map_inv, map_mul, ← MonoidHom.comp_apply, hp₁j₁, ← MonoidHom.comp_apply,
          hp₁j₂, MonoidHom.id_apply, MonoidHom.one_apply, mul_one]
      rw [hsimp] at hp₁diff
      simpa [mul_assoc] using (bogomolovRelatorSubgroup V (FreeGroup G₁) R₁₀).mul_mem hp₁x
        ((bogomolovRelatorSubgroup V (FreeGroup G₁) R₁₀).inv_mem hp₁diff)
    have hv₂K₂ : v₂ ∈ bogomolovRelatorSubgroup V (FreeGroup G₂) R₂₀ := by
      have hp₂diff : p₂ ((j₁ v₁ * j₂ v₂)⁻¹ * x.1) ∈
          bogomolovRelatorSubgroup V (FreeGroup G₂) R₂₀ :=
        map_bogomolovRelatorSubgroup_le V p₂ hRp₂ (Subgroup.mem_map_of_mem p₂ hdiffK)
      have hsimp : p₂ ((j₁ v₁ * j₂ v₂)⁻¹ * x.1) = v₂⁻¹ * p₂ x.1 := by
        rw [map_mul, map_inv, map_mul, ← MonoidHom.comp_apply, hp₂j₁, ← MonoidHom.comp_apply,
          hp₂j₂, MonoidHom.one_apply, MonoidHom.id_apply, one_mul]
      rw [hsimp] at hp₂diff
      simpa [mul_assoc] using (bogomolovRelatorSubgroup V (FreeGroup G₂) R₂₀).mul_mem hp₂x
        ((bogomolovRelatorSubgroup V (FreeGroup G₂) R₂₀).inv_mem hp₂diff)
    have hxK : x.1 ∈ K := by
      have hj₁K : j₁ v₁ ∈ K :=
        map_bogomolovRelatorSubgroup_le V j₁ hRj₁ (Subgroup.mem_map_of_mem j₁ hv₁K₁)
      have hj₂K : j₂ v₂ ∈ K :=
        map_bogomolovRelatorSubgroup_le V j₂ hRj₂ (Subgroup.mem_map_of_mem j₂ hv₂K₂)
      simpa [mul_assoc] using K.mul_mem (K.mul_mem hj₁K hj₂K) hdiffK
    exact (QuotientGroup.eq_one_iff x).mpr (Subgroup.mem_subgroupOf.mpr hxK)
  exact (bogomolovInvariantPresEquiv V π hπ_surj).trans
    (MulEquiv.ofBijective fwd ⟨hfwd_inj, hfwd_surj⟩)

end DirectProduct

end Papers.arxiv_2303_05765
