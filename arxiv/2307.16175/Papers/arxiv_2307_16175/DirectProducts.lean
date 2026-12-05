module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sabri Najafi, Shaban Ghalandarzadeh, Arezou Ranjbar Nejad Esfahani, Fateme Olia,
"phi-delta-S-primary submodule", arXiv:2307.16175v1 (2023-07-30),
https://arxiv.org/abs/2307.16175v1. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.RingTheory.Ideal.Prod
public import Papers.arxiv_2307_16175.Defs

/-!
# Direct Products of $\phi$-$\delta$-$S$-Primary Submodules

This module formalizes Section 4 of `arXiv:2307.16175v1` (`main.tex:512-560`; Example 4.5 at
`main.tex:565-567` is formalized in `Examples.lean`) strictly inside
`namespace Papers.arxiv_2307_16175` under standard Lean axioms, constructing the product
$(R_1 \times R_2)$-module structure on $M_1 \times M_2$, the product submodule correspondence,
product ideal expansions $\delta_\times$ and submodule reductions $\phi_\times$, and the product
characterization theorems.

## Main declarations

- `ProdModule.instSMulProdModule`, `ProdModule.instModuleProdModule`: scoped
  $(R_1 \times R_2)$-scalar action and module structure on $M_1 \times M_2$ via
  `(r₁, r₂) • (m₁, m₂) = (r₁ • m₁, r₂ • m₂)`.
- `prodSubmodule`, `prodSubmodule_mem_iff`, `coe_prodSubmodule`, `prodSubmodule_top_top`,
  `prodSubmodule_bot_bot`, `prodSubmodule_mono`, `submodule_eq_prodSubmodule`,
  `submoduleProdEquiv`, `colon_univ_prodSubmodule`: canonical identification
  $\mathcal{L}(M_1 \times M_2) \simeq_o \mathcal{L}(M_1) \times \mathcal{L}(M_2)$ and full-module
  colon ideal formula $(N_1 \times N_2 :_{R_1 \times R_2} M_1 \times M_2) = (N_1 :_{R_1} M_1) \times
  (N_2 :_{R_2} M_2)$.
- `idealExpansionProd`, `idealExpansionProd_apply`: product ideal expansion
  $\delta_\times(I_1 \times I_2) = \delta_1(I_1) \times \delta_2(I_2)$.
- `idealReductionProd`, `evalSet_idealReductionProd`, `submoduleReductionProd`,
  `evalSet_submoduleReductionProd`: product submodule reductions on
  $\mathcal{L}(R_1 \times R_2)$ and $\mathcal{L}(M_1 \times M_2)$ given by
  $\phi_\times(N_1 \times N_2) = \phi_1(N_1) \times \phi_2(N_2)$.
- `isPhiDeltaSPrimary_prodSubmodule_top_iff_of_ne_top`: Theorem 4.1 (, repaired with
  standing hypothesis $\phi_2(M_2) \ne M_2$).
- `isPhiDeltaSPrimary_prodSubmodule_top_iff_of_eq_top`: Theorem 4.2 (, repaired with
  standing hypothesis $\phi_2(M_2) = M_2$).
- `isPhiDeltaSPrimary_top_prodSubmodule_iff_of_ne_top`,
  `isPhiDeltaSPrimary_top_prodSubmodule_iff_of_eq_top`: Remark 3 (symmetric $M_1 \times N_2$
  characterizations).
- `isPhiDeltaSPrimary_or_of_prodSubmodule`, `isPhiDeltaSPrimaryIdeal_or_of_prod`:
  Proposition 4.3 and Corollary 4.4 (a $\phi_\times$-$\delta_\times$-$(S_1 \times S_2)$-primary
  product submodule or product ideal has at least one primary factor).

## Source correspondence

- `main.tex` (`arXiv:2307.16175v1`, Section 4, lines 512--560;
  Example 4.5 at lines 565--567 is formalized in `Examples.lean`):
  - Product action, $\delta_\times$, and $\phi_\times$ (`main.tex:513`): `ProdModule`,
    `idealExpansionProd`, `submoduleReductionProd`.
  - Theorem 4.1 (, `main.tex:515-526`):
    `isPhiDeltaSPrimary_prodSubmodule_top_iff_of_ne_top`.
  - Theorem 4.2 (, `main.tex:529-538`):
    `isPhiDeltaSPrimary_prodSubmodule_top_iff_of_eq_top`.
  - Remark 3 (`main.tex:541-543`): `isPhiDeltaSPrimary_top_prodSubmodule_iff_of_ne_top`,
    `isPhiDeltaSPrimary_top_prodSubmodule_iff_of_eq_top`.
  - Proposition 4.3 (`main.tex:546-555`): `isPhiDeltaSPrimary_or_of_prodSubmodule`.
  - Corollary 4.4 (`main.tex:557-560`): `isPhiDeltaSPrimaryIdeal_or_of_prod`.

## Formalization Notes

In `arXiv:2307.16175v1`, Theorem 4.1 (, `main.tex:515-518`) places $\phi_2(M_2) \ne
M_2$ inside clause (2), and Theorem 4.2 (, `main.tex:529-532`) places $\phi_2(M_2) =
M_2$ inside clause (1); both conditions are actually theorem-level standing hypotheses, since (1)
does not imply $\phi_2(M_2) \ne M_2$ in Theorem 4.1 and (2) does not imply $\phi_2(M_2) = M_2$ in
Theorem 4.2. Both theorems are formalized here with the repaired standing hypotheses; see
`README.md#formalization-notes` and `Papers/arxiv_2307_16175/Counterexamples.lean`.
-/

public section

namespace Papers.arxiv_2307_16175

/-! ### Product $(R_1 \times R_2)$-module structure on $M_1 \times M_2$ -/

namespace ProdModule

/-- Componentwise scalar multiplication of `R₁ × R₂` on `M₁ × M₂`:
`(r₁, r₂) • (m₁, m₂) = (r₁ • m₁, r₂ • m₂)`. -/
scoped instance instSMulProdModule {R₁ R₂ M₁ M₂ : Type*} [SMul R₁ M₁] [SMul R₂ M₂] :
    SMul (R₁ × R₂) (M₁ × M₂) where
  smul r m := (r.1 • m.1, r.2 • m.2)

@[scoped simp]
theorem prod_smul_def {R₁ R₂ M₁ M₂ : Type*} [SMul R₁ M₁] [SMul R₂ M₂]
    (r : R₁ × R₂) (m : M₁ × M₂) :
    r • m = (r.1 • m.1, r.2 • m.2) :=
  rfl

/-- Componentwise `(R₁ × R₂)`-module structure on `M₁ × M₂`. -/
scoped instance instModuleProdModule {R₁ R₂ M₁ M₂ : Type*} [Semiring R₁] [Semiring R₂]
    [AddCommMonoid M₁] [AddCommMonoid M₂] [Module R₁ M₁] [Module R₂ M₂] :
    Module (R₁ × R₂) (M₁ × M₂) where
  one_smul m := by ext <;> exact one_smul _ _
  mul_smul r s m := by ext <;> exact mul_smul _ _ _
  smul_zero r := by ext <;> exact smul_zero _
  smul_add r m n := by ext <;> exact smul_add _ _ _
  add_smul r s m := by ext <;> exact add_smul _ _ _
  zero_smul m := by ext <;> exact zero_smul _ _

end ProdModule

open scoped ProdModule

/-! ### Submodules of `M₁ × M₂` and product colon ideals -/

section ProdSubmodule

variable {R₁ R₂ M₁ M₂ : Type*} [Semiring R₁] [Semiring R₂]
  [AddCommMonoid M₁] [AddCommMonoid M₂] [Module R₁ M₁] [Module R₂ M₂]

/-- The product submodule $N_1 \times N_2 \le M_1 \times M_2$ over $R_1 \times R_2$. -/
@[expose]
def prodSubmodule (N₁ : Submodule R₁ M₁) (N₂ : Submodule R₂ M₂) :
    Submodule (R₁ × R₂) (M₁ × M₂) where
  carrier := (N₁ : Set M₁) ×ˢ (N₂ : Set M₂)
  add_mem' hx hy := ⟨N₁.add_mem hx.1 hy.1, N₂.add_mem hx.2 hy.2⟩
  zero_mem' := ⟨N₁.zero_mem, N₂.zero_mem⟩
  smul_mem' r _ hx := ⟨N₁.smul_mem r.1 hx.1, N₂.smul_mem r.2 hx.2⟩

@[simp]
theorem coe_prodSubmodule (N₁ : Submodule R₁ M₁) (N₂ : Submodule R₂ M₂) :
    ((prodSubmodule N₁ N₂ : Submodule (R₁ × R₂) (M₁ × M₂)) : Set (M₁ × M₂)) =
      (N₁ : Set M₁) ×ˢ (N₂ : Set M₂) :=
  rfl

@[simp]
theorem mem_prodSubmodule {N₁ : Submodule R₁ M₁} {N₂ : Submodule R₂ M₂} {m : M₁ × M₂} :
    m ∈ prodSubmodule N₁ N₂ ↔ m.1 ∈ N₁ ∧ m.2 ∈ N₂ :=
  Iff.rfl

@[simp]
theorem prodSubmodule_top_top :
    prodSubmodule (⊤ : Submodule R₁ M₁) (⊤ : Submodule R₂ M₂) = ⊤ := by
  ext m; simp

@[simp]
theorem prodSubmodule_bot_bot :
    prodSubmodule (⊥ : Submodule R₁ M₁) (⊥ : Submodule R₂ M₂) = ⊥ := by
  ext ⟨m₁, m₂⟩; simp

theorem prodSubmodule_mono {N₁ N₁' : Submodule R₁ M₁} {N₂ N₂' : Submodule R₂ M₂}
    (h₁ : N₁ ≤ N₁') (h₂ : N₂ ≤ N₂') :
    prodSubmodule N₁ N₂ ≤ prodSubmodule N₁' N₂' :=
  Set.prod_mono h₁ h₂

@[simp]
theorem prodSubmodule_eq_top_iff {N₁ : Submodule R₁ M₁} {N₂ : Submodule R₂ M₂} :
    prodSubmodule N₁ N₂ = ⊤ ↔ N₁ = ⊤ ∧ N₂ = ⊤ := by
  simp only [Submodule.eq_top_iff', mem_prodSubmodule, Prod.forall]
  refine ⟨fun h ↦ ⟨fun m₁ ↦ (h m₁ 0).1, fun m₂ ↦ (h 0 m₂).2⟩,
    fun ⟨h₁, h₂⟩ m₁ m₂ ↦ ⟨h₁ m₁, h₂ m₂⟩⟩

@[simp]
theorem prodSubmodule_inj {N₁ N₁' : Submodule R₁ M₁} {N₂ N₂' : Submodule R₂ M₂} :
    prodSubmodule N₁ N₂ = prodSubmodule N₁' N₂' ↔ N₁ = N₁' ∧ N₂ = N₂' := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
  · ext m₁
    have hm := SetLike.ext_iff.mp h (m₁, (0 : M₂))
    simpa only [mem_prodSubmodule, N₂.zero_mem, N₂'.zero_mem, and_true] using hm
  · ext m₂
    have hm := SetLike.ext_iff.mp h ((0 : M₁), m₂)
    simpa only [mem_prodSubmodule, N₁.zero_mem, N₁'.zero_mem, true_and] using hm

/-- First projection of an `(R₁ × R₂)`-submodule of `M₁ × M₂` as an `R₁`-submodule of `M₁`. -/
def prodFstSubmodule (N : Submodule (R₁ × R₂) (M₁ × M₂)) : Submodule R₁ M₁ where
  carrier := {m₁ : M₁ | (m₁, (0 : M₂)) ∈ N}
  add_mem' hx hy := by
    simpa only [Set.mem_ofPred_eq, Prod.mk_add_mk, add_zero] using N.add_mem hx hy
  zero_mem' := N.zero_mem
  smul_mem' r₁ _ hx := by
    have hsm : ((r₁, (0 : R₂)) : R₁ × R₂) • (_, (0 : M₂)) ∈ N := N.smul_mem (r₁, (0 : R₂)) hx
    simpa only [Set.mem_ofPred_eq, ProdModule.prod_smul_def, smul_zero] using hsm

/-- Second projection of an `(R₁ × R₂)`-submodule of `M₁ × M₂` as an `R₂`-submodule of `M₂`. -/
def prodSndSubmodule (N : Submodule (R₁ × R₂) (M₁ × M₂)) : Submodule R₂ M₂ where
  carrier := {m₂ : M₂ | ((0 : M₁), m₂) ∈ N}
  add_mem' hx hy := by
    simpa only [Set.mem_ofPred_eq, Prod.mk_add_mk, zero_add] using N.add_mem hx hy
  zero_mem' := N.zero_mem
  smul_mem' r₂ _ hx := by
    have hsm : (((0 : R₁), r₂) : R₁ × R₂) • ((0 : M₁), _) ∈ N := N.smul_mem ((0 : R₁), r₂) hx
    simpa only [Set.mem_ofPred_eq, ProdModule.prod_smul_def, smul_zero] using hsm

@[simp]
theorem mem_prodFstSubmodule {N : Submodule (R₁ × R₂) (M₁ × M₂)} {m₁ : M₁} :
    m₁ ∈ prodFstSubmodule N ↔ (m₁, (0 : M₂)) ∈ N :=
  Iff.rfl

@[simp]
theorem mem_prodSndSubmodule {N : Submodule (R₁ × R₂) (M₁ × M₂)} {m₂ : M₂} :
    m₂ ∈ prodSndSubmodule N ↔ ((0 : M₁), m₂) ∈ N :=
  Iff.rfl

@[simp]
theorem prodFstSubmodule_prodSubmodule (N₁ : Submodule R₁ M₁) (N₂ : Submodule R₂ M₂) :
    prodFstSubmodule (prodSubmodule N₁ N₂) = N₁ := by
  ext m₁; simp [N₂.zero_mem]

@[simp]
theorem prodSndSubmodule_prodSubmodule (N₁ : Submodule R₁ M₁) (N₂ : Submodule R₂ M₂) :
    prodSndSubmodule (prodSubmodule N₁ N₂) = N₂ := by
  ext m₂; simp [N₁.zero_mem]

/-- Every `(R₁ × R₂)`-submodule of `M₁ × M₂` is a product `prodSubmodule N₁ N₂`. -/
theorem submodule_eq_prodSubmodule (N : Submodule (R₁ × R₂) (M₁ × M₂)) :
    N = prodSubmodule (prodFstSubmodule N) (prodSndSubmodule N) := by
  ext ⟨m₁, m₂⟩
  rw [mem_prodSubmodule, mem_prodFstSubmodule, mem_prodSndSubmodule]
  refine ⟨fun hm ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · have h1 : ((1 : R₁), (0 : R₂)) • (m₁, m₂) ∈ N := N.smul_mem ((1 : R₁), (0 : R₂)) hm
    simpa only [ProdModule.prod_smul_def, one_smul, zero_smul] using h1
  · have h2 : ((0 : R₁), (1 : R₂)) • (m₁, m₂) ∈ N := N.smul_mem ((0 : R₁), (1 : R₂)) hm
    simpa only [ProdModule.prod_smul_def, zero_smul, one_smul] using h2
  · simpa only [Prod.mk_add_mk, add_zero, zero_add] using N.add_mem h₁ h₂

/-- Order isomorphism between `(R₁ × R₂)`-submodules of `M₁ × M₂` and pairs of submodules of
`M₁` and `M₂`. -/
@[expose] def submoduleProdEquiv :
    Submodule (R₁ × R₂) (M₁ × M₂) ≃o Submodule R₁ M₁ × Submodule R₂ M₂ where
  toFun N := ⟨prodFstSubmodule N, prodSndSubmodule N⟩
  invFun p := prodSubmodule p.1 p.2
  left_inv N := (submodule_eq_prodSubmodule N).symm
  right_inv p := by ext <;> simp
  map_rel_iff' {N₁ N₂} := by
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun m₁ hm ↦ h hm, fun m₂ hm ↦ h hm⟩⟩
    rw [submodule_eq_prodSubmodule N₁, submodule_eq_prodSubmodule N₂]
    exact prodSubmodule_mono h.1 h.2

@[simp]
theorem submoduleProdEquiv_symm_apply (N₁ : Submodule R₁ M₁) (N₂ : Submodule R₂ M₂) :
    (submoduleProdEquiv (R₁ := R₁) (R₂ := R₂) (M₁ := M₁) (M₂ := M₂)).symm ⟨N₁, N₂⟩ =
      prodSubmodule N₁ N₂ :=
  rfl

/-- Full-module colon ideal of `prodSubmodule N₁ N₂`:
`(N₁ × N₂ :_{R₁ × R₂} M₁ × M₂) = (N₁ :_{R₁} M₁) × (N₂ :_{R₂} M₂)`. -/
@[simp]
theorem colon_univ_prodSubmodule (N₁ : Submodule R₁ M₁) (N₂ : Submodule R₂ M₂) :
    (prodSubmodule N₁ N₂).colon Set.univ =
      Ideal.prod (N₁.colon Set.univ) (N₂.colon Set.univ) := by
  ext ⟨r₁, r₂⟩
  simp only [Submodule.mem_colon, Set.mem_univ, forall_true_left, Prod.forall, mem_prodSubmodule,
    ProdModule.prod_smul_def, Ideal.mem_prod]
  refine ⟨fun h ↦ ⟨fun m₁ ↦ (h m₁ 0).1, fun m₂ ↦ (h 0 m₂).2⟩,
    fun ⟨h₁, h₂⟩ m₁ m₂ ↦ ⟨h₁ m₁, h₂ m₂⟩⟩

end ProdSubmodule

/-! ### Product ideal expansions and submodule reductions -/

section ProdOperators

variable {R₁ R₂ M₁ M₂ : Type*} [CommSemiring R₁] [CommSemiring R₂]
  [AddCommMonoid M₁] [AddCommMonoid M₂] [Module R₁ M₁] [Module R₂ M₂]

/-- Product ideal expansion $\delta_\times(I_1 \times I_2) = \delta_1(I_1) \times \delta_2(I_2)$ on
`Ideal (R₁ × R₂)`. -/
def idealExpansionProd (δ₁ : IdealExpansion R₁) (δ₂ : IdealExpansion R₂) :
    IdealExpansion (R₁ × R₂) where
  toFun I := Ideal.prod (δ₁ (Ideal.idealProdEquiv I).1) (δ₂ (Ideal.idealProdEquiv I).2)
  mono' {I J} hIJ := by
    have hmap := Ideal.idealProdEquiv.monotone hIJ
    exact Ideal.prod_mono (δ₁.mono hmap.1) (δ₂.mono hmap.2)
  le_apply' I := by
    calc
      I = Ideal.idealProdEquiv.symm (Ideal.idealProdEquiv I) :=
        (Ideal.idealProdEquiv.symm_apply_apply I).symm
      _ = Ideal.prod (Ideal.idealProdEquiv I).1 (Ideal.idealProdEquiv I).2 := rfl
      _ ≤ Ideal.prod (δ₁ (Ideal.idealProdEquiv I).1) (δ₂ (Ideal.idealProdEquiv I).2) :=
        Ideal.prod_mono (δ₁.le_apply _) (δ₂.le_apply _)

@[simp]
theorem idealExpansionProd_apply (δ₁ : IdealExpansion R₁) (δ₂ : IdealExpansion R₂)
    (I₁ : Ideal R₁) (I₂ : Ideal R₂) :
    idealExpansionProd δ₁ δ₂ (Ideal.prod I₁ I₂) = Ideal.prod (δ₁ I₁) (δ₂ I₂) := by
  change Ideal.prod (δ₁ (Ideal.idealProdEquiv (Ideal.prod I₁ I₂)).1)
    (δ₂ (Ideal.idealProdEquiv (Ideal.prod I₁ I₂)).2) = Ideal.prod (δ₁ I₁) (δ₂ I₂)
  rw [← Ideal.idealProdEquiv_symm_apply I₁ I₂, Ideal.idealProdEquiv.apply_symm_apply]

/-- Product submodule reduction on `Ideal (R₁ × R₂)` using Mathlib's `Semiring.toModule`:
$\phi_\times(I_1 \times I_2) = \phi_1(I_1) \times \phi_2(I_2)$. -/
def idealReductionProd (φ₁ : SubmoduleReduction R₁ R₁) (φ₂ : SubmoduleReduction R₂ R₂) :
    SubmoduleReduction (R₁ × R₂) (R₁ × R₂) where
  toFun I :=
    match φ₁ (Ideal.idealProdEquiv I).1, φ₂ (Ideal.idealProdEquiv I).2 with
    | some J₁, some J₂ => some (Ideal.prod J₁ J₂)
    | _, _ => none
  mono' {I K} hIK := by
    have h1 : (Ideal.idealProdEquiv I).1 ≤ (Ideal.idealProdEquiv K).1 :=
      (Ideal.idealProdEquiv.monotone hIK).1
    have h2 : (Ideal.idealProdEquiv I).2 ≤ (Ideal.idealProdEquiv K).2 :=
      (Ideal.idealProdEquiv.monotone hIK).2
    have hm1 := φ₁.evalSet_mono h1
    have hm2 := φ₂.evalSet_mono h2
    rw [SubmoduleReduction.evalSet_def, SubmoduleReduction.evalSet_def] at hm1 hm2
    cases hφ1I : φ₁ (Ideal.idealProdEquiv I).1 with
    | none => simp [SubmoduleReduction.optToSet_none]
    | some J₁ =>
      cases hφ2I : φ₂ (Ideal.idealProdEquiv I).2 with
      | none => simp [SubmoduleReduction.optToSet_none]
      | some J₂ =>
        cases hφ1K : φ₁ (Ideal.idealProdEquiv K).1 with
        | none =>
          rw [hφ1I, hφ1K, SubmoduleReduction.optToSet_some,
            SubmoduleReduction.optToSet_none] at hm1
          exact False.elim (hm1 J₁.zero_mem)
        | some J₁' =>
          cases hφ2K : φ₂ (Ideal.idealProdEquiv K).2 with
          | none =>
            rw [hφ2I, hφ2K, SubmoduleReduction.optToSet_some,
              SubmoduleReduction.optToSet_none] at hm2
            exact False.elim (hm2 J₂.zero_mem)
          | some J₂' =>
            rw [hφ1I, hφ1K, SubmoduleReduction.optToSet_some,
              SubmoduleReduction.optToSet_some] at hm1
            rw [hφ2I, hφ2K, SubmoduleReduction.optToSet_some,
              SubmoduleReduction.optToSet_some] at hm2
            simp only [SubmoduleReduction.optToSet_some, SetLike.coe_subset_coe]
            exact Ideal.prod_mono hm1 hm2
  le_apply' I := by
    have hs1 := φ₁.evalSet_subset (Ideal.idealProdEquiv I).1
    have hs2 := φ₂.evalSet_subset (Ideal.idealProdEquiv I).2
    rw [SubmoduleReduction.evalSet_def] at hs1 hs2
    cases hφ1I : φ₁ (Ideal.idealProdEquiv I).1 with
    | none => simp [SubmoduleReduction.optToSet_none]
    | some J₁ =>
      cases hφ2I : φ₂ (Ideal.idealProdEquiv I).2 with
      | none => simp [SubmoduleReduction.optToSet_none]
      | some J₂ =>
        rw [hφ1I, SubmoduleReduction.optToSet_some] at hs1
        rw [hφ2I, SubmoduleReduction.optToSet_some] at hs2
        have hsub : Ideal.prod J₁ J₂ ≤ I := by
          calc
            Ideal.prod J₁ J₂ ≤ Ideal.prod (Ideal.idealProdEquiv I).1
                (Ideal.idealProdEquiv I).2 := Ideal.prod_mono hs1 hs2
            _ = Ideal.idealProdEquiv.symm (Ideal.idealProdEquiv I) := rfl
            _ = I := Ideal.idealProdEquiv.symm_apply_apply I
        simpa only [SubmoduleReduction.optToSet_some] using SetLike.coe_subset_coe.mpr hsub

@[simp]
theorem evalSet_idealReductionProd (φ₁ : SubmoduleReduction R₁ R₁)
    (φ₂ : SubmoduleReduction R₂ R₂) (I₁ : Ideal R₁) (I₂ : Ideal R₂) :
    (idealReductionProd φ₁ φ₂).evalSet (Ideal.prod I₁ I₂) =
      φ₁.evalSet I₁ ×ˢ φ₂.evalSet I₂ := by
  rw [SubmoduleReduction.evalSet_def]
  change SubmoduleReduction.optToSet
    (match φ₁ (Ideal.idealProdEquiv (Ideal.prod I₁ I₂)).1,
        φ₂ (Ideal.idealProdEquiv (Ideal.prod I₁ I₂)).2 with
      | some J₁, some J₂ => some (Ideal.prod J₁ J₂)
      | _, _ => none) = φ₁.evalSet I₁ ×ˢ φ₂.evalSet I₂
  have h1 : (Ideal.idealProdEquiv (Ideal.prod I₁ I₂)).1 = I₁ := by
    rw [← Ideal.idealProdEquiv_symm_apply I₁ I₂, Ideal.idealProdEquiv.apply_symm_apply]
  have h2 : (Ideal.idealProdEquiv (Ideal.prod I₁ I₂)).2 = I₂ := by
    rw [← Ideal.idealProdEquiv_symm_apply I₁ I₂, Ideal.idealProdEquiv.apply_symm_apply]
  rw [h1, h2, SubmoduleReduction.evalSet_def, SubmoduleReduction.evalSet_def]
  cases hφ1 : φ₁ I₁ with
  | none => simp [SubmoduleReduction.optToSet_none]
  | some J₁ =>
    cases hφ2 : φ₂ I₂ with
    | none => simp [SubmoduleReduction.optToSet_none]
    | some J₂ =>
      ext ⟨x, y⟩
      simp [SubmoduleReduction.optToSet_some]

/-- Product submodule reduction $\phi_\times(N_1 \times N_2) = \phi_1(N_1) \times \phi_2(N_2)$ on
`Submodule (R₁ × R₂) (M₁ × M₂)`. -/
def submoduleReductionProd (φ₁ : SubmoduleReduction R₁ M₁) (φ₂ : SubmoduleReduction R₂ M₂) :
    SubmoduleReduction (R₁ × R₂) (M₁ × M₂) where
  toFun N :=
    match φ₁ (submoduleProdEquiv N).1, φ₂ (submoduleProdEquiv N).2 with
    | some L₁, some L₂ => some (prodSubmodule L₁ L₂)
    | _, _ => none
  mono' {N K} hNK := by
    have h1 : (submoduleProdEquiv N).1 ≤ (submoduleProdEquiv K).1 :=
      (submoduleProdEquiv.monotone hNK).1
    have h2 : (submoduleProdEquiv N).2 ≤ (submoduleProdEquiv K).2 :=
      (submoduleProdEquiv.monotone hNK).2
    have hm1 := φ₁.evalSet_mono h1
    have hm2 := φ₂.evalSet_mono h2
    rw [SubmoduleReduction.evalSet_def, SubmoduleReduction.evalSet_def] at hm1 hm2
    cases hφ1N : φ₁ (submoduleProdEquiv N).1 with
    | none => simp [SubmoduleReduction.optToSet_none]
    | some L₁ =>
      cases hφ2N : φ₂ (submoduleProdEquiv N).2 with
      | none => simp [SubmoduleReduction.optToSet_none]
      | some L₂ =>
        cases hφ1K : φ₁ (submoduleProdEquiv K).1 with
        | none =>
          rw [hφ1N, hφ1K, SubmoduleReduction.optToSet_some,
            SubmoduleReduction.optToSet_none] at hm1
          exact False.elim (hm1 L₁.zero_mem)
        | some L₁' =>
          cases hφ2K : φ₂ (submoduleProdEquiv K).2 with
          | none =>
            rw [hφ2N, hφ2K, SubmoduleReduction.optToSet_some,
              SubmoduleReduction.optToSet_none] at hm2
            exact False.elim (hm2 L₂.zero_mem)
          | some L₂' =>
            rw [hφ1N, hφ1K, SubmoduleReduction.optToSet_some,
              SubmoduleReduction.optToSet_some] at hm1
            rw [hφ2N, hφ2K, SubmoduleReduction.optToSet_some,
              SubmoduleReduction.optToSet_some] at hm2
            simp only [SubmoduleReduction.optToSet_some, SetLike.coe_subset_coe]
            exact prodSubmodule_mono hm1 hm2
  le_apply' N := by
    have hs1 := φ₁.evalSet_subset (submoduleProdEquiv N).1
    have hs2 := φ₂.evalSet_subset (submoduleProdEquiv N).2
    rw [SubmoduleReduction.evalSet_def] at hs1 hs2
    cases hφ1N : φ₁ (submoduleProdEquiv N).1 with
    | none => simp [SubmoduleReduction.optToSet_none]
    | some L₁ =>
      cases hφ2N : φ₂ (submoduleProdEquiv N).2 with
      | none => simp [SubmoduleReduction.optToSet_none]
      | some L₂ =>
        rw [hφ1N, SubmoduleReduction.optToSet_some] at hs1
        rw [hφ2N, SubmoduleReduction.optToSet_some] at hs2
        have hsub : prodSubmodule L₁ L₂ ≤ N := by
          rw [submodule_eq_prodSubmodule N]
          exact prodSubmodule_mono hs1 hs2
        simpa only [SubmoduleReduction.optToSet_some] using SetLike.coe_subset_coe.mpr hsub

@[simp]
theorem evalSet_submoduleReductionProd (φ₁ : SubmoduleReduction R₁ M₁)
    (φ₂ : SubmoduleReduction R₂ M₂) (N₁ : Submodule R₁ M₁) (N₂ : Submodule R₂ M₂) :
    (submoduleReductionProd φ₁ φ₂).evalSet (prodSubmodule N₁ N₂) =
      φ₁.evalSet N₁ ×ˢ φ₂.evalSet N₂ := by
  rw [SubmoduleReduction.evalSet_def]
  change SubmoduleReduction.optToSet
    (match φ₁ (submoduleProdEquiv (prodSubmodule N₁ N₂)).1,
        φ₂ (submoduleProdEquiv (prodSubmodule N₁ N₂)).2 with
      | some L₁, some L₂ => some (prodSubmodule L₁ L₂)
      | _, _ => none) = φ₁.evalSet N₁ ×ˢ φ₂.evalSet N₂
  have h1 : (submoduleProdEquiv (prodSubmodule N₁ N₂)).1 = N₁ := by
    rw [← submoduleProdEquiv_symm_apply N₁ N₂, submoduleProdEquiv.apply_symm_apply]
  have h2 : (submoduleProdEquiv (prodSubmodule N₁ N₂)).2 = N₂ := by
    rw [← submoduleProdEquiv_symm_apply N₁ N₂, submoduleProdEquiv.apply_symm_apply]
  rw [h1, h2, SubmoduleReduction.evalSet_def, SubmoduleReduction.evalSet_def]
  cases hφ1 : φ₁ N₁ with
  | none => simp [SubmoduleReduction.optToSet_none]
  | some L₁ =>
    cases hφ2 : φ₂ N₂ with
    | none => simp [SubmoduleReduction.optToSet_none]
    | some L₂ => simp [SubmoduleReduction.optToSet_some, coe_prodSubmodule]

end ProdOperators

/-! ### Direct product characterizations (Theorems 4.1--4.2, Remark 3, Prop 4.3, Cor 4.4) -/

section DirectProductTheorems

variable {R₁ R₂ M₁ M₂ : Type*} [CommSemiring R₁] [CommSemiring R₂]
  [AddCommMonoid M₁] [AddCommMonoid M₂] [Module R₁ M₁] [Module R₂ M₂]

private theorem disjoint_idealExpansionProd_top_right_iff (δ₁ : IdealExpansion R₁)
    (δ₂ : IdealExpansion R₂) (S₁ : Submonoid R₁) (S₂ : Submonoid R₂) (N₁ : Submodule R₁ M₁) :
    Disjoint (idealExpansionProd δ₁ δ₂ ((prodSubmodule N₁ (⊤ : Submodule R₂ M₂)).colon Set.univ) :
        Set (R₁ × R₂)) ((S₁.prod S₂ : Submonoid (R₁ × R₂)) : Set (R₁ × R₂)) ↔
      Disjoint (δ₁ (N₁.colon Set.univ) : Set R₁) (S₁ : Set R₁) := by
  rw [colon_univ_prodSubmodule, Submodule.top_colon, idealExpansionProd_apply, δ₂.apply_top]
  simp only [Set.disjoint_left, SetLike.mem_coe, Ideal.mem_prod, Submonoid.mem_prod, Prod.forall]
  refine ⟨fun h r₁ hr₁ hs₁ ↦ h r₁ 1 ⟨hr₁, trivial⟩ ⟨hs₁, S₂.one_mem⟩,
    fun h r₁ r₂ hr hs ↦ h hr.1 hs.1⟩

private theorem disjoint_idealExpansionProd_top_left_iff (δ₁ : IdealExpansion R₁)
    (δ₂ : IdealExpansion R₂) (S₁ : Submonoid R₁) (S₂ : Submonoid R₂) (N₂ : Submodule R₂ M₂) :
    Disjoint (idealExpansionProd δ₁ δ₂ ((prodSubmodule (⊤ : Submodule R₁ M₁) N₂).colon Set.univ) :
        Set (R₁ × R₂)) ((S₁.prod S₂ : Submonoid (R₁ × R₂)) : Set (R₁ × R₂)) ↔
      Disjoint (δ₂ (N₂.colon Set.univ) : Set R₂) (S₂ : Set R₂) := by
  rw [colon_univ_prodSubmodule, Submodule.top_colon, idealExpansionProd_apply, δ₁.apply_top]
  simp only [Set.disjoint_left, SetLike.mem_coe, Ideal.mem_prod, Submonoid.mem_prod, Prod.forall]
  refine ⟨fun h r₂ hr₂ hs₂ ↦ h 1 r₂ ⟨trivial, hr₂⟩ ⟨S₁.one_mem, hs₂⟩,
    fun h r₁ r₂ hr hs ↦ h hr.2 hs.2⟩

private theorem isDeltaSPrimary_prodSubmodule_top_of_isDeltaSPrimary {δ₁ : IdealExpansion R₁}
    {δ₂ : IdealExpansion R₂} {S₁ : Submonoid R₁} {S₂ : Submonoid R₂}
    {N₁ : Submodule R₁ M₁} {s₁ : S₁} (s₂ : S₂) (hN₁ : IsDeltaSPrimary δ₁ S₁ N₁ s₁) :
    IsDeltaSPrimary (idealExpansionProd δ₁ δ₂) (S₁.prod S₂)
      (prodSubmodule N₁ (⊤ : Submodule R₂ M₂)) ⟨(s₁, s₂), s₁.2, s₂.2⟩ := by
  rw [isDeltaSPrimary_def]
  refine ⟨fun htop ↦ hN₁.1 ((prodSubmodule_eq_top_iff.mp htop).1),
    (disjoint_idealExpansionProd_top_right_iff δ₁ δ₂ S₁ S₂ N₁).mpr hN₁.2.1,
    fun {a m} ham ↦ ?_⟩
  rw [mem_prodSubmodule, ProdModule.prod_smul_def] at ham
  rcases hN₁.2.2 ham.1 with ha₁ | hm₁
  · refine Or.inl ?_
    rw [colon_univ_prodSubmodule, Submodule.top_colon, idealExpansionProd_apply, δ₂.apply_top]
    exact ⟨ha₁, trivial⟩
  · exact Or.inr ⟨hm₁, trivial⟩

private theorem isDeltaSPrimary_top_prodSubmodule_of_isDeltaSPrimary {δ₁ : IdealExpansion R₁}
    {δ₂ : IdealExpansion R₂} {S₁ : Submonoid R₁} {S₂ : Submonoid R₂}
    {N₂ : Submodule R₂ M₂} (s₁ : S₁) {s₂ : S₂} (hN₂ : IsDeltaSPrimary δ₂ S₂ N₂ s₂) :
    IsDeltaSPrimary (idealExpansionProd δ₁ δ₂) (S₁.prod S₂)
      (prodSubmodule (⊤ : Submodule R₁ M₁) N₂) ⟨(s₁, s₂), s₁.2, s₂.2⟩ := by
  rw [isDeltaSPrimary_def]
  refine ⟨fun htop ↦ hN₂.1 ((prodSubmodule_eq_top_iff.mp htop).2),
    (disjoint_idealExpansionProd_top_left_iff δ₁ δ₂ S₁ S₂ N₂).mpr hN₂.2.1,
    fun {a m} ham ↦ ?_⟩
  rw [mem_prodSubmodule, ProdModule.prod_smul_def] at ham
  rcases hN₂.2.2 ham.2 with ha₂ | hm₂
  · refine Or.inl ?_
    rw [colon_univ_prodSubmodule, Submodule.top_colon, idealExpansionProd_apply, δ₁.apply_top]
    exact ⟨trivial, ha₂⟩
  · exact Or.inr ⟨trivial, hm₂⟩

/-- Theorem 4.1 (, repaired): assuming $\phi_2(M_2) \ne M_2$, the product submodule
$N_1 \times M_2$ is $\phi_\times$-$\delta_\times$-$(S_1 \times S_2)$-primary associated to
$(s_1, s_2)$ if and only if $N_1$ is $\delta_1$-$S_1$-primary associated to $s_1$ and
$N_1 \times M_2$ is $\delta_\times$-$(S_1 \times S_2)$-primary associated to $(s_1, s_2)$. -/
theorem isPhiDeltaSPrimary_prodSubmodule_top_iff_of_ne_top
    {φ₁ : SubmoduleReduction R₁ M₁} {φ₂ : SubmoduleReduction R₂ M₂}
    {δ₁ : IdealExpansion R₁} {δ₂ : IdealExpansion R₂}
    {S₁ : Submonoid R₁} {S₂ : Submonoid R₂}
    {N₁ : Submodule R₁ M₁} {s₁ : S₁} {s₂ : S₂}
    (hφ₂ : φ₂.evalSet ⊤ ≠ (⊤ : Set M₂)) :
    IsPhiDeltaSPrimary (submoduleReductionProd φ₁ φ₂) (idealExpansionProd δ₁ δ₂)
        (S₁.prod S₂) (prodSubmodule N₁ (⊤ : Submodule R₂ M₂)) ⟨(s₁, s₂), s₁.2, s₂.2⟩ ↔
      IsDeltaSPrimary δ₁ S₁ N₁ s₁ ∧
        IsDeltaSPrimary (idealExpansionProd δ₁ δ₂) (S₁.prod S₂)
          (prodSubmodule N₁ (⊤ : Submodule R₂ M₂)) ⟨(s₁, s₂), s₁.2, s₂.2⟩ := by
  constructor
  · intro h
    have hdisj : Disjoint (δ₁ (N₁.colon Set.univ) : Set R₁) (S₁ : Set R₁) :=
      (disjoint_idealExpansionProd_top_right_iff δ₁ δ₂ S₁ S₂ N₁).mp h.2.1
    have hne : N₁ ≠ ⊤ := fun htop ↦ h.1 (by simp [htop])
    have hm₂ : ∃ m₂ : M₂, m₂ ∉ φ₂.evalSet ⊤ := by
      by_contra hall
      push Not at hall
      exact hφ₂ (Set.eq_univ_iff_forall.mpr hall)
    obtain ⟨m₂, hm₂⟩ := hm₂
    have hN₁ : IsDeltaSPrimary δ₁ S₁ N₁ s₁ := by
      rw [isDeltaSPrimary_def]
      refine ⟨hne, hdisj, fun {a m₁} ham₁ ↦ ?_⟩
      have ham : ((a, (1 : R₂)) : R₁ × R₂) • (m₁, m₂) ∈
          prodSubmodule N₁ (⊤ : Submodule R₂ M₂) := ⟨ham₁, trivial⟩
      have hnotφ : ((a, (1 : R₂)) : R₁ × R₂) • (m₁, m₂) ∉
          (submoduleReductionProd φ₁ φ₂).evalSet (prodSubmodule N₁ (⊤ : Submodule R₂ M₂)) := by
        rw [evalSet_submoduleReductionProd, Set.mem_prod, ProdModule.prod_smul_def, one_smul]
        exact fun hc ↦ hm₂ hc.2
      rcases h.2.2 ham hnotφ with ha | hm
      · rw [colon_univ_prodSubmodule, Submodule.top_colon, idealExpansionProd_apply,
          δ₂.apply_top] at ha
        exact Or.inl ha.1
      · exact Or.inr hm.1
    exact ⟨hN₁, isDeltaSPrimary_prodSubmodule_top_of_isDeltaSPrimary s₂ hN₁⟩
  · rintro ⟨_, hδ⟩
    exact hδ.isPhiDeltaSPrimary _

/-- Theorem 4.2 (, repaired): assuming $\phi_2(M_2) = M_2$, the product submodule
$N_1 \times M_2$ is $\phi_\times$-$\delta_\times$-$(S_1 \times S_2)$-primary associated to
$(s_1, s_2)$ if and only if $N_1$ is $\phi_1$-$\delta_1$-$S_1$-primary associated to $s_1$. -/
theorem isPhiDeltaSPrimary_prodSubmodule_top_iff_of_eq_top
    {φ₁ : SubmoduleReduction R₁ M₁} {φ₂ : SubmoduleReduction R₂ M₂}
    {δ₁ : IdealExpansion R₁} {δ₂ : IdealExpansion R₂}
    {S₁ : Submonoid R₁} {S₂ : Submonoid R₂}
    {N₁ : Submodule R₁ M₁} {s₁ : S₁} {s₂ : S₂}
    (hφ₂ : φ₂.evalSet ⊤ = (⊤ : Set M₂)) :
    IsPhiDeltaSPrimary (submoduleReductionProd φ₁ φ₂) (idealExpansionProd δ₁ δ₂)
        (S₁.prod S₂) (prodSubmodule N₁ (⊤ : Submodule R₂ M₂)) ⟨(s₁, s₂), s₁.2, s₂.2⟩ ↔
      IsPhiDeltaSPrimary φ₁ δ₁ S₁ N₁ s₁ := by
  constructor
  · intro h
    rw [isPhiDeltaSPrimary_def]
    refine ⟨fun htop ↦ h.1 (by simp [htop]),
      (disjoint_idealExpansionProd_top_right_iff δ₁ δ₂ S₁ S₂ N₁).mp h.2.1,
      fun {a₁ m₁} ham₁ hn₁ ↦ ?_⟩
    have ham : ((a₁, (0 : R₂)) : R₁ × R₂) • (m₁, (0 : M₂)) ∈
        prodSubmodule N₁ (⊤ : Submodule R₂ M₂) := ⟨ham₁, trivial⟩
    have hnotφ : ((a₁, (0 : R₂)) : R₁ × R₂) • (m₁, (0 : M₂)) ∉
        (submoduleReductionProd φ₁ φ₂).evalSet (prodSubmodule N₁ (⊤ : Submodule R₂ M₂)) := by
      rw [evalSet_submoduleReductionProd, Set.mem_prod, ProdModule.prod_smul_def]
      exact fun hc ↦ hn₁ hc.1
    rcases h.2.2 ham hnotφ with ha | hm
    · rw [colon_univ_prodSubmodule, Submodule.top_colon, idealExpansionProd_apply,
        δ₂.apply_top] at ha
      exact Or.inl ha.1
    · exact Or.inr hm.1
  · intro hN₁
    rw [isPhiDeltaSPrimary_def]
    refine ⟨fun htop ↦ hN₁.1 (prodSubmodule_eq_top_iff.mp htop).1,
      (disjoint_idealExpansionProd_top_right_iff δ₁ δ₂ S₁ S₂ N₁).mpr hN₁.2.1,
      fun {a m} ham hnotφ ↦ ?_⟩
    have hn₁ : a.1 • m.1 ∉ φ₁.evalSet N₁ := fun hc ↦ by
      apply hnotφ
      rw [evalSet_submoduleReductionProd, Set.mem_prod, ProdModule.prod_smul_def, hφ₂]
      exact ⟨hc, trivial⟩
    rcases hN₁.2.2 ham.1 hn₁ with ha₁ | hm₁
    · refine Or.inl ?_
      rw [colon_univ_prodSubmodule, Submodule.top_colon, idealExpansionProd_apply, δ₂.apply_top]
      exact ⟨ha₁, trivial⟩
    · exact Or.inr ⟨hm₁, trivial⟩

/-- Remark 3 (first half): symmetric Theorem 4.1 for $M_1 \times N_2$ when $\phi_1(M_1) \ne M_1$. -/
theorem isPhiDeltaSPrimary_top_prodSubmodule_iff_of_ne_top
    {φ₁ : SubmoduleReduction R₁ M₁} {φ₂ : SubmoduleReduction R₂ M₂}
    {δ₁ : IdealExpansion R₁} {δ₂ : IdealExpansion R₂}
    {S₁ : Submonoid R₁} {S₂ : Submonoid R₂}
    {N₂ : Submodule R₂ M₂} {s₁ : S₁} {s₂ : S₂}
    (hφ₁ : φ₁.evalSet ⊤ ≠ (⊤ : Set M₁)) :
    IsPhiDeltaSPrimary (submoduleReductionProd φ₁ φ₂) (idealExpansionProd δ₁ δ₂)
        (S₁.prod S₂) (prodSubmodule (⊤ : Submodule R₁ M₁) N₂) ⟨(s₁, s₂), s₁.2, s₂.2⟩ ↔
      IsDeltaSPrimary δ₂ S₂ N₂ s₂ ∧
        IsDeltaSPrimary (idealExpansionProd δ₁ δ₂) (S₁.prod S₂)
          (prodSubmodule (⊤ : Submodule R₁ M₁) N₂) ⟨(s₁, s₂), s₁.2, s₂.2⟩ := by
  constructor
  · intro h
    have hdisj : Disjoint (δ₂ (N₂.colon Set.univ) : Set R₂) (S₂ : Set R₂) :=
      (disjoint_idealExpansionProd_top_left_iff δ₁ δ₂ S₁ S₂ N₂).mp h.2.1
    have hne : N₂ ≠ ⊤ := fun htop ↦ h.1 (by simp [htop])
    have hm₁ : ∃ m₁ : M₁, m₁ ∉ φ₁.evalSet ⊤ := by
      by_contra hall
      push Not at hall
      exact hφ₁ (Set.eq_univ_iff_forall.mpr hall)
    obtain ⟨m₁, hm₁⟩ := hm₁
    have hN₂ : IsDeltaSPrimary δ₂ S₂ N₂ s₂ := by
      rw [isDeltaSPrimary_def]
      refine ⟨hne, hdisj, fun {a m₂} ham₂ ↦ ?_⟩
      have ham : (((1 : R₁), a) : R₁ × R₂) • (m₁, m₂) ∈
          prodSubmodule (⊤ : Submodule R₁ M₁) N₂ := ⟨trivial, ham₂⟩
      have hnotφ : (((1 : R₁), a) : R₁ × R₂) • (m₁, m₂) ∉
          (submoduleReductionProd φ₁ φ₂).evalSet (prodSubmodule (⊤ : Submodule R₁ M₁) N₂) := by
        rw [evalSet_submoduleReductionProd, Set.mem_prod, ProdModule.prod_smul_def, one_smul]
        exact fun hc ↦ hm₁ hc.1
      rcases h.2.2 ham hnotφ with ha | hm
      · rw [colon_univ_prodSubmodule, Submodule.top_colon, idealExpansionProd_apply,
          δ₁.apply_top] at ha
        exact Or.inl ha.2
      · exact Or.inr hm.2
    exact ⟨hN₂, isDeltaSPrimary_top_prodSubmodule_of_isDeltaSPrimary s₁ hN₂⟩
  · rintro ⟨_, hδ⟩
    exact hδ.isPhiDeltaSPrimary _

/-- Remark 3 (second half): symmetric Theorem 4.2 for $M_1 \times N_2$ when $\phi_1(M_1) = M_1$. -/
theorem isPhiDeltaSPrimary_top_prodSubmodule_iff_of_eq_top
    {φ₁ : SubmoduleReduction R₁ M₁} {φ₂ : SubmoduleReduction R₂ M₂}
    {δ₁ : IdealExpansion R₁} {δ₂ : IdealExpansion R₂}
    {S₁ : Submonoid R₁} {S₂ : Submonoid R₂}
    {N₂ : Submodule R₂ M₂} {s₁ : S₁} {s₂ : S₂}
    (hφ₁ : φ₁.evalSet ⊤ = (⊤ : Set M₁)) :
    IsPhiDeltaSPrimary (submoduleReductionProd φ₁ φ₂) (idealExpansionProd δ₁ δ₂)
        (S₁.prod S₂) (prodSubmodule (⊤ : Submodule R₁ M₁) N₂) ⟨(s₁, s₂), s₁.2, s₂.2⟩ ↔
      IsPhiDeltaSPrimary φ₂ δ₂ S₂ N₂ s₂ := by
  constructor
  · intro h
    rw [isPhiDeltaSPrimary_def]
    refine ⟨fun htop ↦ h.1 (by simp [htop]),
      (disjoint_idealExpansionProd_top_left_iff δ₁ δ₂ S₁ S₂ N₂).mp h.2.1,
      fun {a₂ m₂} ham₂ hn₂ ↦ ?_⟩
    have ham : (((0 : R₁), a₂) : R₁ × R₂) • ((0 : M₁), m₂) ∈
        prodSubmodule (⊤ : Submodule R₁ M₁) N₂ := ⟨trivial, ham₂⟩
    have hnotφ : (((0 : R₁), a₂) : R₁ × R₂) • ((0 : M₁), m₂) ∉
        (submoduleReductionProd φ₁ φ₂).evalSet (prodSubmodule (⊤ : Submodule R₁ M₁) N₂) := by
      rw [evalSet_submoduleReductionProd, Set.mem_prod, ProdModule.prod_smul_def]
      exact fun hc ↦ hn₂ hc.2
    rcases h.2.2 ham hnotφ with ha | hm
    · rw [colon_univ_prodSubmodule, Submodule.top_colon, idealExpansionProd_apply,
        δ₁.apply_top] at ha
      exact Or.inl ha.2
    · exact Or.inr hm.2
  · intro hN₂
    rw [isPhiDeltaSPrimary_def]
    refine ⟨fun htop ↦ hN₂.1 (prodSubmodule_eq_top_iff.mp htop).2,
      (disjoint_idealExpansionProd_top_left_iff δ₁ δ₂ S₁ S₂ N₂).mpr hN₂.2.1,
      fun {a m} ham hnotφ ↦ ?_⟩
    have hn₂ : a.2 • m.2 ∉ φ₂.evalSet N₂ := fun hc ↦ by
      apply hnotφ
      rw [evalSet_submoduleReductionProd, Set.mem_prod, ProdModule.prod_smul_def, hφ₁]
      exact ⟨trivial, hc⟩
    rcases hN₂.2.2 ham.2 hn₂ with ha₂ | hm₂
    · refine Or.inl ?_
      rw [colon_univ_prodSubmodule, Submodule.top_colon, idealExpansionProd_apply, δ₁.apply_top]
      exact ⟨trivial, ha₂⟩
    · exact Or.inr ⟨trivial, hm₂⟩

/-- Proposition 4.3: if $N_1 \times N_2$ is a
$\phi_\times$-$\delta_\times$-$(S_1 \times S_2)$-primary submodule of $M_1 \times M_2$
associated to $(s_1, s_2)$, then either $N_1$ is $\phi_1$-$\delta_1$-$S_1$-primary associated to
$s_1$ or $N_2$ is $\phi_2$-$\delta_2$-$S_2$-primary associated to $s_2$. -/
theorem isPhiDeltaSPrimary_or_of_prodSubmodule
    {φ₁ : SubmoduleReduction R₁ M₁} {φ₂ : SubmoduleReduction R₂ M₂}
    {δ₁ : IdealExpansion R₁} {δ₂ : IdealExpansion R₂}
    {S₁ : Submonoid R₁} {S₂ : Submonoid R₂}
    {N₁ : Submodule R₁ M₁} {N₂ : Submodule R₂ M₂} {s₁ : S₁} {s₂ : S₂}
    (hN : IsPhiDeltaSPrimary (submoduleReductionProd φ₁ φ₂) (idealExpansionProd δ₁ δ₂)
      (S₁.prod S₂) (prodSubmodule N₁ N₂) ⟨(s₁, s₂), s₁.2, s₂.2⟩) :
    IsPhiDeltaSPrimary φ₁ δ₁ S₁ N₁ s₁ ∨ IsPhiDeltaSPrimary φ₂ δ₂ S₂ N₂ s₂ := by
  have hdisj : Disjoint (δ₁ (N₁.colon Set.univ) : Set R₁) (S₁ : Set R₁) ∨
      Disjoint (δ₂ (N₂.colon Set.univ) : Set R₂) (S₂ : Set R₂) := by
    by_contra hnot
    rw [not_or] at hnot
    obtain ⟨h1, h2⟩ := hnot
    rw [Set.not_disjoint_iff] at h1 h2
    obtain ⟨x₁, hx₁δ, hx₁S⟩ := h1
    obtain ⟨x₂, hx₂δ, hx₂S⟩ := h2
    have hd := hN.2.1
    rw [Set.disjoint_left] at hd
    have hmemδ : (x₁, x₂) ∈
        idealExpansionProd δ₁ δ₂ ((prodSubmodule N₁ N₂).colon Set.univ) := by
      rw [colon_univ_prodSubmodule, idealExpansionProd_apply]
      exact ⟨hx₁δ, hx₂δ⟩
    exact hd hmemδ ⟨hx₁S, hx₂S⟩
  have hcol1 : ∀ (h : Disjoint (δ₁ (N₁.colon Set.univ) : Set R₁) (S₁ : Set R₁)), N₁ ≠ ⊤ := by
    intro h htop
    rw [Set.disjoint_left] at h
    exact h (by rw [htop, Submodule.top_colon, δ₁.apply_top]; trivial) S₁.one_mem
  have hcol2 : ∀ (h : Disjoint (δ₂ (N₂.colon Set.univ) : Set R₂) (S₂ : Set R₂)), N₂ ≠ ⊤ := by
    intro h htop
    rw [Set.disjoint_left] at h
    exact h (by rw [htop, Submodule.top_colon, δ₂.apply_top]; trivial) S₂.one_mem
  rcases hdisj with hd₁ | hd₂
  · refine Or.inl ⟨hcol1 hd₁, hd₁, fun {r₁ m₁} hm₁ hn₁ ↦ ?_⟩
    have ham : ((r₁, (1 : R₂)) : R₁ × R₂) • (m₁, (0 : M₂)) ∈ prodSubmodule N₁ N₂ := by
      rw [mem_prodSubmodule, ProdModule.prod_smul_def, smul_zero]
      exact ⟨hm₁, N₂.zero_mem⟩
    have hnotφ : ((r₁, (1 : R₂)) : R₁ × R₂) • (m₁, (0 : M₂)) ∉
        (submoduleReductionProd φ₁ φ₂).evalSet (prodSubmodule N₁ N₂) := by
      rw [evalSet_submoduleReductionProd, Set.mem_prod, ProdModule.prod_smul_def]
      exact fun hc ↦ hn₁ hc.1
    rcases hN.2.2 ham hnotφ with ha | hm
    · rw [colon_univ_prodSubmodule, idealExpansionProd_apply] at ha
      exact Or.inl ha.1
    · exact Or.inr hm.1
  · refine Or.inr ⟨hcol2 hd₂, hd₂, fun {r₂ m₂} hm₂ hn₂ ↦ ?_⟩
    have ham : (((1 : R₁), r₂) : R₁ × R₂) • ((0 : M₁), m₂) ∈ prodSubmodule N₁ N₂ := by
      rw [mem_prodSubmodule, ProdModule.prod_smul_def, smul_zero]
      exact ⟨N₁.zero_mem, hm₂⟩
    have hnotφ : (((1 : R₁), r₂) : R₁ × R₂) • ((0 : M₁), m₂) ∉
        (submoduleReductionProd φ₁ φ₂).evalSet (prodSubmodule N₁ N₂) := by
      rw [evalSet_submoduleReductionProd, Set.mem_prod, ProdModule.prod_smul_def]
      exact fun hc ↦ hn₂ hc.2
    rcases hN.2.2 ham hnotφ with ha | hm
    · rw [colon_univ_prodSubmodule, idealExpansionProd_apply] at ha
      exact Or.inl ha.2
    · exact Or.inr hm.2

/-- Corollary 4.4: if $P_1 \times P_2$ is a $\phi_\times$-$\delta_\times$-$(S_1 \times S_2)$-primary
ideal of $R_1 \times R_2$ associated to $(s_1, s_2)$, then either $P_1$ is
$\phi_1$-$\delta_1$-$S_1$-primary associated to $s_1$ or $P_2$ is
$\phi_2$-$\delta_2$-$S_2$-primary associated to $s_2$. -/
theorem isPhiDeltaSPrimaryIdeal_or_of_prod
    {φ₁ : SubmoduleReduction R₁ R₁} {φ₂ : SubmoduleReduction R₂ R₂}
    {δ₁ : IdealExpansion R₁} {δ₂ : IdealExpansion R₂}
    {S₁ : Submonoid R₁} {S₂ : Submonoid R₂}
    {P₁ : Ideal R₁} {P₂ : Ideal R₂} {s₁ : S₁} {s₂ : S₂}
    (hP : IsPhiDeltaSPrimaryIdeal (idealReductionProd φ₁ φ₂) (idealExpansionProd δ₁ δ₂)
      (S₁.prod S₂) (Ideal.prod P₁ P₂) ⟨(s₁, s₂), s₁.2, s₂.2⟩) :
    IsPhiDeltaSPrimaryIdeal φ₁ δ₁ S₁ P₁ s₁ ∨ IsPhiDeltaSPrimaryIdeal φ₂ δ₂ S₂ P₂ s₂ := by
  have hdisj : Disjoint (P₁ : Set R₁) (S₁ : Set R₁) ∨ Disjoint (P₂ : Set R₂) (S₂ : Set R₂) := by
    by_contra hnot
    rw [not_or] at hnot
    obtain ⟨h1, h2⟩ := hnot
    rw [Set.not_disjoint_iff] at h1 h2
    obtain ⟨x₁, hx₁P, hx₁S⟩ := h1
    obtain ⟨x₂, hx₂P, hx₂S⟩ := h2
    have hd := hP.2.1
    rw [Set.disjoint_left] at hd
    exact hd (SetLike.mem_coe.mpr ((Ideal.mem_prod P₁ P₂ (x := (x₁, x₂))).mpr ⟨hx₁P, hx₂P⟩))
      ⟨hx₁S, hx₂S⟩
  have hne1 : Disjoint (P₁ : Set R₁) (S₁ : Set R₁) → P₁ ≠ ⊤ := fun h htop ↦
    Set.disjoint_left.mp h (htop ▸ Submodule.mem_top) S₁.one_mem
  have hne2 : Disjoint (P₂ : Set R₂) (S₂ : Set R₂) → P₂ ≠ ⊤ := fun h htop ↦
    Set.disjoint_left.mp h (htop ▸ Submodule.mem_top) S₂.one_mem
  rcases hdisj with hd₁ | hd₂
  · refine Or.inl ⟨hne1 hd₁, hd₁, fun {a₁ b₁} hab₁ hn₁ ↦ ?_⟩
    have hab : (a₁, (1 : R₂)) * (b₁, (0 : R₂)) ∈ Ideal.prod P₁ P₂ := by
      simp [Ideal.mem_prod, hab₁]
    have hnot : (a₁, (1 : R₂)) * (b₁, (0 : R₂)) ∉
        (idealReductionProd φ₁ φ₂).evalSet (Ideal.prod P₁ P₂) := by
      rw [evalSet_idealReductionProd, Set.mem_prod]
      exact fun hc ↦ hn₁ hc.1
    rcases hP.2.2 hab hnot with ha | hb
    · rw [Ideal.mem_prod] at ha
      exact Or.inl ha.1
    · rw [idealExpansionProd_apply, Ideal.mem_prod] at hb
      exact Or.inr hb.1
  · refine Or.inr ⟨hne2 hd₂, hd₂, fun {a₂ b₂} hab₂ hn₂ ↦ ?_⟩
    have hab : ((1 : R₁), a₂) * ((0 : R₁), b₂) ∈ Ideal.prod P₁ P₂ := by
      simp [Ideal.mem_prod, hab₂]
    have hnot : ((1 : R₁), a₂) * ((0 : R₁), b₂) ∉
        (idealReductionProd φ₁ φ₂).evalSet (Ideal.prod P₁ P₂) := by
      rw [evalSet_idealReductionProd, Set.mem_prod]
      exact fun hc ↦ hn₂ hc.2
    rcases hP.2.2 hab hnot with ha | hb
    · rw [Ideal.mem_prod] at ha
      exact Or.inl ha.2
    · rw [idealExpansionProd_apply, Ideal.mem_prod] at hb
      exact Or.inr hb.2

end DirectProductTheorems

end Papers.arxiv_2307_16175
