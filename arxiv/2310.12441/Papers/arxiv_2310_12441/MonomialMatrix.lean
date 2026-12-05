module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dengfa Liu, Hongbo Li, "Large-Plaintext
   Functional Bootstrapping in FHE with Small Bootstrapping Keys", arXiv:2310.12441 (v1),
   https://arxiv.org/abs/2310.12441. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.JordanNormalForm.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2310_12441.Basic
public import TauCeti.LinearAlgebra.Monomial

import Mathlib.Data.Finite.Perm
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural Theory of Monic Monomial Permutation Matrix Representations

Section 3 structural group-representation results for `arXiv:2310.12441v1`: equivalence of linear
group representations, embedding of `MMPM_r` into `TauCeti.monomialGroup` and explicit group
cardinality `(2 * N) ^ r * r!`, cyclic-block similarity decomposition of monic monomial
permutation matrices, and exact multiplicative order formulas. The faithful action, orbit-count
formula, and transitivity criterion on `MMIV_r` are proved in `Papers.arxiv_2310_12441.Orbits`.
All proofs hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_12441.AreEquivalentReps`, `Papers.arxiv_2310_12441.mmpmLinearRep`,
  `Papers.arxiv_2310_12441.mmpmToMonomialGroup`, `Papers.arxiv_2310_12441.card_mmpmSubgroup`,
  `Papers.arxiv_2310_12441.range_mmpmRep_eq_zpowers`: representation equivalence, monomial-group
  embedding, finiteness and cardinality of `MMPM_r`, and cyclic image generation.
- `Papers.arxiv_2310_12441.IsPermSimilar`,
  `Papers.arxiv_2310_12441.exists_permSimilar_cyclicBlock_fromBlocks`,
  `Papers.arxiv_2310_12441.exists_permSimilar_sigmaBlockDiag_cyclic`: two-block and full
  multi-block cyclic monomial decomposition up to permutation similarity and matrix similarity.
- `Papers.arxiv_2310_12441.orderOf_cyclicMonomialMatrix`,
  `Papers.arxiv_2310_12441.orderOf_isSimilar_sigmaBlockDiag_cyclic`: exact multiplicative order
  of a cyclic monomial block and least-common-multiple order formula across blocks.

## Source correspondence

- `Large-Plaintext.tex:826-1029` (`\label{BP:1}`, Lemma 1 `\label{structure:0}`, Lemma 2
  `\label{structure:1}`, Lemma 4 `\label{order:1}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_12441

open Matrix

/-! ### 1. Representation Equivalence, Monomial Group Embedding, and Finiteness -/

/-- Two `𝔽`-linear representations `Φ₁ : G →* GL_𝔽(V₁)` and `Φ₂ : G →* GL_𝔽(V₂)` are equivalent
if an `𝔽`-linear isomorphism `T : V₁ ≃ₗ[𝔽] V₂` conjugates `Φ₁ g` to `Φ₂ g` for every `g : G`. -/
def AreEquivalentReps {𝔽 G V₁ V₂ : Type*} [Field 𝔽] [Group G]
    [AddCommGroup V₁] [Module 𝔽 V₁] [AddCommGroup V₂] [Module 𝔽 V₂]
    (Φ₁ : G →* LinearMap.GeneralLinearGroup 𝔽 V₁)
    (Φ₂ : G →* LinearMap.GeneralLinearGroup 𝔽 V₂) : Prop :=
  ∃ T : V₁ ≃ₗ[𝔽] V₂, ∀ g : G,
    (Φ₂ g : V₂ →ₗ[𝔽] V₂) =
      (T : V₁ →ₗ[𝔽] V₂) ∘ₗ (Φ₁ g : V₁ →ₗ[𝔽] V₁) ∘ₗ (T.symm : V₂ →ₗ[𝔽] V₁)

theorem areEquivalentReps_def {𝔽 G V₁ V₂ : Type*} [Field 𝔽] [Group G]
    [AddCommGroup V₁] [Module 𝔽 V₁] [AddCommGroup V₂] [Module 𝔽 V₂]
    (Φ₁ : G →* LinearMap.GeneralLinearGroup 𝔽 V₁)
    (Φ₂ : G →* LinearMap.GeneralLinearGroup 𝔽 V₂) :
    AreEquivalentReps Φ₁ Φ₂ =
      ∃ T : V₁ ≃ₗ[𝔽] V₂, ∀ g : G,
        (Φ₂ g : V₂ →ₗ[𝔽] V₂) =
          (T : V₁ →ₗ[𝔽] V₂) ∘ₗ (Φ₁ g : V₁ →ₗ[𝔽] V₁) ∘ₗ (T.symm : V₂ →ₗ[𝔽] V₁) := by rfl

@[simp]
theorem areEquivalentReps_iff {𝔽 G V₁ V₂ : Type*} [Field 𝔽] [Group G]
    [AddCommGroup V₁] [Module 𝔽 V₁] [AddCommGroup V₂] [Module 𝔽 V₂]
    {Φ₁ : G →* LinearMap.GeneralLinearGroup 𝔽 V₁}
    {Φ₂ : G →* LinearMap.GeneralLinearGroup 𝔽 V₂} :
    AreEquivalentReps Φ₁ Φ₂ ↔
      ∃ T : V₁ ≃ₗ[𝔽] V₂, ∀ g : G,
        (Φ₂ g : V₂ →ₗ[𝔽] V₂) =
          (T : V₁ →ₗ[𝔽] V₂) ∘ₗ (Φ₁ g : V₁ →ₗ[𝔽] V₁) ∘ₗ (T.symm : V₂ →ₗ[𝔽] V₁) := by rfl

/-- Reflexivity of representation equivalence. -/
theorem AreEquivalentReps.refl {𝔽 G V : Type*} [Field 𝔽] [Group G]
    [AddCommGroup V] [Module 𝔽 V] (Φ : G →* LinearMap.GeneralLinearGroup 𝔽 V) :
    AreEquivalentReps Φ Φ :=
  ⟨LinearEquiv.refl 𝔽 V, fun g ↦ by ext x; simp⟩

/-- Symmetry of representation equivalence. -/
theorem AreEquivalentReps.symm {𝔽 G V₁ V₂ : Type*} [Field 𝔽] [Group G]
    [AddCommGroup V₁] [Module 𝔽 V₁] [AddCommGroup V₂] [Module 𝔽 V₂]
    {Φ₁ : G →* LinearMap.GeneralLinearGroup 𝔽 V₁}
    {Φ₂ : G →* LinearMap.GeneralLinearGroup 𝔽 V₂} (h : AreEquivalentReps Φ₁ Φ₂) :
    AreEquivalentReps Φ₂ Φ₁ := by
  rcases h with ⟨T, hT⟩
  refine ⟨T.symm, fun g ↦ ?_⟩
  ext x
  have hg := LinearMap.congr_fun (hT g) (T x)
  simpa using (congrArg T.symm hg).symm

/-- Transitivity of representation equivalence. -/
theorem AreEquivalentReps.trans {𝔽 G V₁ V₂ V₃ : Type*} [Field 𝔽] [Group G]
    [AddCommGroup V₁] [Module 𝔽 V₁] [AddCommGroup V₂] [Module 𝔽 V₂]
    [AddCommGroup V₃] [Module 𝔽 V₃]
    {Φ₁ : G →* LinearMap.GeneralLinearGroup 𝔽 V₁}
    {Φ₂ : G →* LinearMap.GeneralLinearGroup 𝔽 V₂}
    {Φ₃ : G →* LinearMap.GeneralLinearGroup 𝔽 V₃}
    (h₁₂ : AreEquivalentReps Φ₁ Φ₂) (h₂₃ : AreEquivalentReps Φ₂ Φ₃) :
    AreEquivalentReps Φ₁ Φ₃ := by
  rcases h₁₂ with ⟨T₁, hT₁⟩
  rcases h₂₃ with ⟨T₂, hT₂⟩
  refine ⟨T₁.trans T₂, fun g ↦ ?_⟩
  ext x
  simp [hT₂ g, hT₁ g]

/-- Canonical `NegacyclicField N`-linear representation on `Fin r → NegacyclicField N` attached
to a homomorphism `Φ : G →* mmpmSubgroup N r`. -/
noncomputable def mmpmLinearRep {N r : ℕ} [Fact (IsPowerOfTwo N)] {G : Type*} [Group G]
    (Φ : G →* mmpmSubgroup N r) :
    G →* LinearMap.GeneralLinearGroup (NegacyclicField N) (Fin r → NegacyclicField N) :=
  (Matrix.GeneralLinearGroup.toLin).toMonoidHom.comp ((mmpmSubgroup N r).subtype.comp Φ)

theorem mmpmLinearRep_def {N r : ℕ} [Fact (IsPowerOfTwo N)] {G : Type*} [Group G]
    (Φ : G →* mmpmSubgroup N r) :
    mmpmLinearRep Φ =
      (Matrix.GeneralLinearGroup.toLin).toMonoidHom.comp ((mmpmSubgroup N r).subtype.comp Φ) := by
  rfl

private noncomputable def mmpmUnits (N : ℕ) [Fact (IsPowerOfTwo N)] {r : ℕ}
    (u : Fin r → Fin (2 * N)) (φ : Equiv.Perm (Fin r)) : Fin r → (NegacyclicField N)ˣ :=
  fun j ↦ Units.mk0 ((negacyclicGen ℚ N) ^ (u (φ j) : ℕ)) (negacyclicFieldGen_pow_ne_zero N _)

private lemma toLin_mmpmGL_mem_monomialGroup (N : ℕ) [Fact (IsPowerOfTwo N)] {r : ℕ}
    {g : GL (Fin r) (NegacyclicField N)} (hg : g ∈ mmpmSubgroup N r) :
    LinearMap.GeneralLinearGroup.generalLinearEquiv (NegacyclicField N)
        (Fin r → NegacyclicField N) (Matrix.GeneralLinearGroup.toLin g) ∈
      TauCeti.monomialGroup (NegacyclicField N) (Fin r) := by
  rw [mem_mmpmSubgroup_iff, isMMPMMatrix_iff_exists_mmpmMatrix] at hg
  rcases hg with ⟨u, φ, hval⟩
  rw [TauCeti.mem_monomialGroup]
  refine ⟨mmpmUnits N u φ, φ, ?_⟩
  apply LinearEquiv.ext
  intro v
  ext i
  have hm : LinearMap.toMatrix'
      (TauCeti.monomialEquiv (mmpmUnits N u φ) φ :
        (Fin r → NegacyclicField N) →ₗ[NegacyclicField N] Fin r → NegacyclicField N) =
      g.val := by
    ext a b
    rw [TauCeti.toMatrix'_monomialEquiv, hval, mmpmMatrix_apply]
    by_cases hab : φ b = a
    · subst hab; simp [mmpmUnits]
    · have hba : a ≠ φ b := Ne.symm hab
      simp [hab, hba]
  have hv := LinearMap.congr_fun (Matrix.toLin'_toMatrix'
    (TauCeti.monomialEquiv (mmpmUnits N u φ) φ :
      (Fin r → NegacyclicField N) →ₗ[NegacyclicField N] Fin r → NegacyclicField N)) v
  rw [hm] at hv
  exact congrFun hv.symm i

/-- Canonical injective group homomorphism embedding `mmpmSubgroup N r` into
`TauCeti.monomialGroup (NegacyclicField N) (Fin r)`. -/
noncomputable def mmpmToMonomialGroup (N r : ℕ) [Fact (IsPowerOfTwo N)] :
    mmpmSubgroup N r →* TauCeti.monomialGroup (NegacyclicField N) (Fin r) where
  toFun g :=
    ⟨LinearMap.GeneralLinearGroup.generalLinearEquiv (NegacyclicField N)
        (Fin r → NegacyclicField N) (Matrix.GeneralLinearGroup.toLin g.1),
      toLin_mmpmGL_mem_monomialGroup N g.2⟩
  map_one' := by
    ext v i
    simp
  map_mul' a b := by
    ext v i
    simp

/-- The embedding of `mmpmSubgroup N r` into `TauCeti.monomialGroup` is injective. -/
theorem mmpmToMonomialGroup_injective (N r : ℕ) [Fact (IsPowerOfTwo N)] :
    Function.Injective (mmpmToMonomialGroup N r) := by
  intro a b hab
  have h1 := congrArg Subtype.val hab
  have h2 := (LinearMap.GeneralLinearGroup.generalLinearEquiv (NegacyclicField N)
    (Fin r → NegacyclicField N)).injective h1
  exact Subtype.ext (Matrix.GeneralLinearGroup.toLin.injective h2)

/-- Uniqueness of the exponent vector `u` and permutation `φ` in `mmpmMatrix N u φ`. -/
theorem mmpmMatrix_injective (N r : ℕ) [Fact (IsPowerOfTwo N)] :
    Function.Injective
      (fun p : (Fin r → Fin (2 * N)) × Equiv.Perm (Fin r) ↦ mmpmMatrix N p.1 p.2) := by
  rintro ⟨u₁, φ₁⟩ ⟨u₂, φ₂⟩ h
  have hφ : φ₁ = φ₂ := by
    ext j
    have hj := congrFun (congrFun h (φ₁ j)) j
    simp only [mmpmMatrix_apply, ↓reduceIte] at hj
    by_cases heq : φ₁ j = φ₂ j
    · rw [heq]
    · simp only [heq, ↓reduceIte] at hj
      exact absurd hj (negacyclicFieldGen_pow_ne_zero N _)
  subst hφ
  have hu : u₁ = u₂ := by
    funext i
    have hi := congrFun (congrFun h i) (φ₁.symm i)
    simp only [mmpmMatrix_apply, Equiv.apply_symm_apply, ↓reduceIte] at hi
    have hmod := (negacyclicFieldGen_pow_eq_iff N).mp hi
    ext
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (u₁ i).isLt, Nat.mod_eq_of_lt (u₂ i).isLt] using hmod
  subst hu
  rfl

private lemma mmpmGL_mem_mmpmSubgroup (N : ℕ) [Fact (IsPowerOfTwo N)] {r : ℕ}
    (u : Fin r → Fin (2 * N)) (φ : Equiv.Perm (Fin r)) :
    mmpmGL N u φ ∈ mmpmSubgroup N r := by
  rw [mem_mmpmSubgroup_iff, mmpmGL_val]
  exact (isMMPMMatrix_iff_exists_mmpmMatrix N r _).mpr ⟨u, φ, rfl⟩

/-- Explicit bijection between `(Fin r → Fin (2 * N)) × Equiv.Perm (Fin r)` and
`mmpmSubgroup N r`. -/
noncomputable def mmpmSubgroupEquiv (N r : ℕ) [Fact (IsPowerOfTwo N)] :
    ((Fin r → Fin (2 * N)) × Equiv.Perm (Fin r)) ≃ mmpmSubgroup N r :=
  Equiv.ofBijective
    (fun p ↦ ⟨mmpmGL N p.1 p.2, mmpmGL_mem_mmpmSubgroup N p.1 p.2⟩)
    ⟨fun p₁ p₂ hp ↦ by
        have hval : (mmpmGL N p₁.1 p₁.2).val = (mmpmGL N p₂.1 p₂.2).val :=
          congrArg (fun x : mmpmSubgroup N r ↦ x.1.val) hp
        rw [mmpmGL_val, mmpmGL_val] at hval
        exact mmpmMatrix_injective N r hval,
      fun ⟨g, hg⟩ ↦ by
        rw [mem_mmpmSubgroup_iff, isMMPMMatrix_iff_exists_mmpmMatrix] at hg
        rcases hg with ⟨u, φ, hval⟩
        exact ⟨(u, φ), Subtype.ext (Units.ext (by rw [mmpmGL_val, hval]))⟩⟩

/-- The subgroup `mmpmSubgroup N r` of `r × r` monic monomial permutation matrices is finite. -/
instance instFiniteMmpmSubgroup (N r : ℕ) [Fact (IsPowerOfTwo N)] :
    Finite (mmpmSubgroup N r) :=
  Finite.of_equiv _ (mmpmSubgroupEquiv N r)

/-- Explicit cardinality `|MMPM_r| = (2 * N) ^ r * r!` of the monic monomial permutation group. -/
theorem card_mmpmSubgroup (N r : ℕ) [Fact (IsPowerOfTwo N)] :
    Nat.card (mmpmSubgroup N r) = (2 * N) ^ r * r.factorial := by
  classical
  let e := mmpmSubgroupEquiv N r
  rw [← Nat.card_congr e, Nat.card_prod]
  simp [Nat.card_eq_fintype_card, Fintype.card_perm]

private lemma exists_zpow_ofAdd_one {q' : ℕ} (g : Multiplicative (ZMod q')) :
    ∃ z : ℤ, g = (Multiplicative.ofAdd (1 : ZMod q')) ^ z := by
  rcases ZMod.intCast_surjective (Multiplicative.toAdd g) with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  have h1 : (Multiplicative.ofAdd (1 : ZMod q')) ^ z =
      Multiplicative.ofAdd (z • (1 : ZMod q')) := (ofAdd_zsmul z (1 : ZMod q')).symm
  rw [h1, zsmul_one, hz, ofAdd_toAdd]

/-- For any cyclic representation `Φ : Multiplicative (ZMod q') →* mmpmSubgroup N r`, the image
`Φ(ℤ_{q'})` is the cyclic subgroup generated by `Φ(1)`. -/
theorem range_mmpmRep_eq_zpowers {N r q' : ℕ} [Fact (IsPowerOfTwo N)]
    (Φ : Multiplicative (ZMod q') →* mmpmSubgroup N r) :
    MonoidHom.range Φ = Subgroup.zpowers (Φ (Multiplicative.ofAdd 1)) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨g, rfl⟩
    rcases exists_zpow_ofAdd_one g with ⟨z, rfl⟩
    rw [map_zpow]
    exact ⟨z, rfl⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨(Multiplicative.ofAdd 1) ^ z, map_zpow Φ _ z⟩

/-- Two cyclic representations `Φ₁, Φ₂ : Multiplicative (ZMod q') →* mmpmSubgroup N r` yield
equivalent linear representations if and only if their generator matrices `Φ₁(1)` and `Φ₂(1)` are
similar over `NegacyclicField N`. -/
theorem areEquivalentReps_mmpmLinearRep_iff_isSimilar {N r q' : ℕ} [Fact (IsPowerOfTwo N)]
    (Φ₁ Φ₂ : Multiplicative (ZMod q') →* mmpmSubgroup N r) :
    AreEquivalentReps (mmpmLinearRep Φ₁) (mmpmLinearRep Φ₂) ↔
      Matrix.IsSimilar (mmpmRepMatrix Φ₁ 1) (mmpmRepMatrix Φ₂ 1) := by
  rw [Matrix.IsSimilar.linearEquiv_conj]
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨T, LinearMap.ext fun v ↦ ?_⟩
    have h1 := LinearMap.congr_fun (hT (Multiplicative.ofAdd 1)) v
    simpa [mmpmLinearRep_def, mmpmRepMatrix_def, LinearEquiv.conj_apply] using h1.symm
  · rintro ⟨T, hT⟩
    refine ⟨T, fun g ↦ ?_⟩
    let conjHom : LinearMap.GeneralLinearGroup (NegacyclicField N) (Fin r → NegacyclicField N) →*
        LinearMap.GeneralLinearGroup (NegacyclicField N) (Fin r → NegacyclicField N) :=
      { toFun f :=
          { val := (T : _ →ₗ[_] _) ∘ₗ f.val ∘ₗ (T.symm : _ →ₗ[_] _)
            inv := (T : _ →ₗ[_] _) ∘ₗ f.inv ∘ₗ (T.symm : _ →ₗ[_] _)
            val_inv := LinearMap.ext fun v ↦ by
              simp only [Units.inv_eq_val_inv, mul_apply_eq_comp, LinearMap.coe_comp,
                LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.symm_apply_apply,
                one_apply_eq_self]
              change T ((f * f⁻¹).val (T.symm v)) = v; simp
            inv_val := LinearMap.ext fun v ↦ by
              simp only [Units.inv_eq_val_inv, mul_apply_eq_comp, LinearMap.coe_comp,
                LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.symm_apply_apply,
                one_apply_eq_self]
              change T ((f⁻¹ * f).val (T.symm v)) = v; simp }
        map_one' := Units.ext (LinearMap.ext fun v ↦ by simp)
        map_mul' a b := Units.ext (LinearMap.ext fun v ↦ by simp) }
    have hgen : conjHom (mmpmLinearRep Φ₁ (Multiplicative.ofAdd 1)) =
        mmpmLinearRep Φ₂ (Multiplicative.ofAdd 1) :=
      Units.ext <| LinearMap.ext fun v ↦ by
        simpa [conjHom, mmpmLinearRep_def, mmpmRepMatrix_def, LinearEquiv.conj_apply] using
          LinearMap.congr_fun hT v
    rcases exists_zpow_ofAdd_one g with ⟨z, rfl⟩
    have hgz : conjHom (mmpmLinearRep Φ₁ ((Multiplicative.ofAdd (1 : ZMod q')) ^ z)) =
        mmpmLinearRep Φ₂ ((Multiplicative.ofAdd (1 : ZMod q')) ^ z) := by
      rw [map_zpow, map_zpow, map_zpow, hgen]
    exact (congrArg Units.val hgz).symm

/-! ### 2. Permutation Similarity and Cyclic-Block Decomposition -/

/-- Two `r × r` matrices `A` and `B` are permutation-similar if `B = A.submatrix ψ ψ` for some
coordinate permutation `ψ : Equiv.Perm (Fin r)`. -/
def IsPermSimilar {R : Type*} {r : ℕ} (A B : Matrix (Fin r) (Fin r) R) : Prop :=
  ∃ ψ : Equiv.Perm (Fin r), A.submatrix ψ ψ = B

theorem isPermSimilar_def {R : Type*} {r : ℕ} (A B : Matrix (Fin r) (Fin r) R) :
    IsPermSimilar A B = ∃ ψ : Equiv.Perm (Fin r), A.submatrix ψ ψ = B := by rfl

@[simp]
theorem isPermSimilar_iff {R : Type*} {r : ℕ} {A B : Matrix (Fin r) (Fin r) R} :
    IsPermSimilar A B ↔ ∃ ψ : Equiv.Perm (Fin r), A.submatrix ψ ψ = B := by rfl

/-- Reflexivity of permutation similarity. -/
theorem IsPermSimilar.refl {R : Type*} {r : ℕ} (A : Matrix (Fin r) (Fin r) R) :
    IsPermSimilar A A := ⟨Equiv.refl (Fin r), by ext i j; rfl⟩

/-- Symmetry of permutation similarity. -/
theorem IsPermSimilar.symm {R : Type*} {r : ℕ} {A B : Matrix (Fin r) (Fin r) R}
    (h : IsPermSimilar A B) : IsPermSimilar B A := by
  rcases h with ⟨ψ, rfl⟩; exact ⟨ψ.symm, by ext i j; simp⟩

/-- Transitivity of permutation similarity. -/
theorem IsPermSimilar.trans {R : Type*} {r : ℕ} {A B C : Matrix (Fin r) (Fin r) R}
    (hAB : IsPermSimilar A B) (hBC : IsPermSimilar B C) : IsPermSimilar A C := by
  rcases hAB with ⟨ψ₁, rfl⟩; rcases hBC with ⟨ψ₂, rfl⟩
  exact ⟨ψ₂.trans ψ₁, by ext i j; rfl⟩

/-- Every permutation-similar pair of matrices over a commutative ring is matrix-similar. -/
theorem IsPermSimilar.isSimilar {R : Type*} [CommRing R] {r : ℕ}
    {A B : Matrix (Fin r) (Fin r) R} (h : IsPermSimilar A B) :
    Matrix.IsSimilar A B := by
  rcases h with ⟨ψ, rfl⟩; exact Matrix.IsSimilar.reindex ψ.symm A

/-- Permutation conjugation of `mmpmMatrix N u φ` along `ψ` yields
`mmpmMatrix N (u ∘ ψ) (ψ⁻¹ * φ * ψ)`. -/
theorem submatrix_mmpmMatrix (N : ℕ) {r : ℕ} (u : Fin r → Fin (2 * N))
    (φ ψ : Equiv.Perm (Fin r)) :
    (mmpmMatrix N u φ).submatrix ψ ψ = mmpmMatrix N (u ∘ ψ) (ψ.symm * φ * ψ) := by
  ext i j
  simp only [Matrix.submatrix_apply, mmpmMatrix_apply, Function.comp_apply, Equiv.Perm.coe_mul]
  have hiff : (ψ i = φ (ψ j)) ↔ (i = ψ.symm (φ (ψ j))) := (Equiv.eq_symm_apply ψ).symm
  by_cases h : ψ i = φ (ψ j)
  · simp [hiff.mp h]
  · simp [h, mt hiff.mpr h]

private lemma exists_pos_period_perm {r : ℕ} (φ : Equiv.Perm (Fin r))
    (x : Fin r) : ∃ m : ℕ, 1 ≤ m ∧ m ≤ r ∧ (φ^[m]) x = x := by
  have hcard : Fintype.card (Fin r) < Fintype.card (Fin (r + 1)) := by simp
  rcases Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (r + 1) ↦ (φ^[k.val]) x) hcard with
    ⟨a, b, hab_ne, hab_eq⟩
  wlog hlt : a.val < b.val generalizing a b
  · exact this b a hab_ne.symm hab_eq.symm
      (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hab_ne.symm))
  refine ⟨b.val - a.val, by omega, by omega, ?_⟩
  have hiter : (φ^[a.val]) ((φ^[b.val - a.val]) x) = (φ^[a.val]) x := by
    rw [← Function.iterate_add_apply, show a.val + (b.val - a.val) = b.val by omega, hab_eq]
  exact (φ.injective.iterate a.val) hiter

/-- Any `r × r` monic monomial permutation matrix (`r > 0`) is permutation-similar (and hence
matrix-similar) to a two-block diagonal matrix whose upper-left `r₁ × r₁` block (`1 ≤ r₁ ≤ r`) is
`cyclicMonomialMatrix N u₁` and whose lower-right `(r - r₁) × (r - r₁)` block lies in
`MMPM_{r - r₁}`. -/
theorem exists_permSimilar_cyclicBlock_fromBlocks (N : ℕ) [hN : Fact (IsPowerOfTwo N)] {r : ℕ}
    (hr : 0 < r) {A : Matrix (Fin r) (Fin r) (NegacyclicField N)} (hA : IsMMPMMatrix N r A) :
    ∃ (r₁ : ℕ) (_ : 1 ≤ r₁) (hr₁_le : r₁ ≤ r) (u₁ : Fin r₁ → Fin (2 * N))
      (B : Matrix (Fin (r - r₁)) (Fin (r - r₁)) (NegacyclicField N)),
      IsMMPMMatrix N (r - r₁) B ∧
        IsPermSimilar A
          ((Matrix.fromBlocks (cyclicMonomialMatrix N u₁) 0 0 B).reindex
            (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr₁_le)))
            (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr₁_le)))) := by
  classical
  rcases (isMMPMMatrix_iff_exists_mmpmMatrix N r A).mp hA with ⟨u, φ, rfl⟩
  let zero : Fin r := ⟨0, hr⟩
  have hper := exists_pos_period_perm φ zero
  let r₁ : ℕ := Nat.find hper
  obtain ⟨hr₁_pos, hr₁_le, hr₁_fix⟩ := Nat.find_spec hper
  have hr₁_min : ∀ m : ℕ, 1 ≤ m → m < r₁ → (φ^[m]) zero ≠ zero := fun m hm₁ hmlt hfix ↦
    Nat.find_min hper hmlt ⟨hm₁, by omega, hfix⟩
  let orb : Fin r₁ → Fin r := fun t ↦ (φ^[t.val]) zero
  have horb_inj : Function.Injective orb := by
    intro t₁ t₂ ht
    rcases lt_trichotomy t₁.val t₂.val with hlt | heq | hgt
    · have hsum : t₁.val + (t₂.val - t₁.val) = t₂.val := by omega
      have hiter : (φ^[t₁.val]) ((φ^[t₂.val - t₁.val]) zero) = (φ^[t₁.val]) zero := by
        rw [← Function.iterate_add_apply, hsum]
        exact ht.symm
      exact absurd ((φ.injective.iterate t₁.val) hiter) (hr₁_min (t₂.val - t₁.val) (by omega)
        (by omega))
    · exact Fin.ext heq
    · have hsum : t₂.val + (t₁.val - t₂.val) = t₁.val := by omega
      have hiter : (φ^[t₂.val]) ((φ^[t₁.val - t₂.val]) zero) = (φ^[t₂.val]) zero := by
        rw [← Function.iterate_add_apply, hsum]
        exact ht
      exact absurd ((φ.injective.iterate t₂.val) hiter) (hr₁_min (t₁.val - t₂.val) (by omega)
        (by omega))
  have horb_step : ∀ t : Fin r₁, φ (orb t) = orb ((cyclicPredPerm r₁).symm t) := by
    intro t
    by_cases hlast : t.val + 1 = r₁
    · have hsymm : (cyclicPredPerm r₁).symm t = ⟨0, hr₁_pos⟩ := by
        ext
        rw [cyclicPredPerm_symm_apply, hlast, Nat.mod_self]
      rw [hsymm]
      change φ ((φ^[t.val]) zero) = zero
      rw [← Function.iterate_succ_apply' φ t.val zero, Nat.succ_eq_add_one, hlast, hr₁_fix]
    · have hlt : t.val + 1 < r₁ := by have := t.isLt; omega
      have hsymm : (cyclicPredPerm r₁).symm t = ⟨t.val + 1, hlt⟩ := by
        ext
        rw [cyclicPredPerm_symm_apply, Nat.mod_eq_of_lt hlt]
      rw [hsymm]
      exact (Function.iterate_succ_apply' φ t.val zero).symm
  let S : Finset (Fin r) := Finset.univ.image orb
  have hS_iff : ∀ x : Fin r, φ x ∈ S ↔ x ∈ S := by
    intro x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨t, -, ht⟩
      have ht' : φ (orb (cyclicPredPerm r₁ t)) = φ x := by
        rw [horb_step, Equiv.symm_apply_apply, ht]
      rw [← φ.injective ht']
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨t, -, rfl⟩
      rw [horb_step]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let eS : Fin r₁ ≃ {x : Fin r // x ∈ S} :=
    Equiv.ofBijective (fun t ↦ ⟨orb t, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩)
      ⟨fun a b hab ↦ horb_inj (congrArg Subtype.val hab), fun ⟨x, hx⟩ ↦ by
        rcases Finset.mem_image.mp hx with ⟨t, -, rfl⟩
        exact ⟨t, rfl⟩⟩
  have hcard_compl : Fintype.card (Fin (r - r₁)) = Fintype.card {x : Fin r // x ∉ S} := by
    have hcardS : S.card = r₁ := by
      rw [Finset.card_image_of_injective _ horb_inj, Finset.card_univ, Fintype.card_fin]
    have h1 : Fintype.card {x : Fin r // x ∉ S} = Sᶜ.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun x := ⟨x.1, Finset.mem_compl.mpr x.2⟩
          invFun x := ⟨x.1, Finset.mem_compl.mp x.2⟩
          left_inv _ := rfl
          right_inv _ := rfl }
    rw [Fintype.card_fin, h1, Finset.card_compl, Fintype.card_fin, hcardS]
  let eSc : Fin (r - r₁) ≃ {x : Fin r // x ∉ S} := Fintype.equivOfCardEq hcard_compl
  let eSplit : Fin r₁ ⊕ Fin (r - r₁) ≃ Fin r :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr₁_le))
  let ψ : Equiv.Perm (Fin r) :=
    eSplit.symm.trans ((Equiv.sumCongr eS eSc).trans (Equiv.sumCompl (· ∈ S)))
  let φCompl : Equiv.Perm {x : Fin r // x ∉ S} :=
    { toFun x := ⟨φ x.1, mt (hS_iff x.1).mp x.2⟩
      invFun x := ⟨φ.symm x.1, fun hm ↦ x.2 (by simpa using (hS_iff (φ.symm x.1)).mpr hm)⟩
      left_inv x := Subtype.ext (φ.symm_apply_apply x.1)
      right_inv x := Subtype.ext (φ.apply_symm_apply x.1) }
  let φ₂ : Equiv.Perm (Fin (r - r₁)) := eSc.trans (φCompl.trans eSc.symm)
  let u₁ : Fin r₁ → Fin (2 * N) := fun t ↦ u (orb t)
  let u₂ : Fin (r - r₁) → Fin (2 * N) := fun s ↦ u (eSc s).1
  refine ⟨r₁, hr₁_pos, hr₁_le, u₁, mmpmMatrix N u₂ φ₂,
    (isMMPMMatrix_iff_exists_mmpmMatrix N (r - r₁) _).mpr ⟨u₂, φ₂, rfl⟩, ψ, ?_⟩
  ext i j
  rcases eSplit.surjective i with ⟨i', rfl⟩
  rcases eSplit.surjective j with ⟨j', rfl⟩
  rw [Matrix.submatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  change mmpmMatrix N u φ (ψ (eSplit i')) (ψ (eSplit j')) =
    Matrix.fromBlocks (cyclicMonomialMatrix N u₁) 0 0 (mmpmMatrix N u₂ φ₂)
      (eSplit.symm (eSplit i')) (eSplit.symm (eSplit j'))
  rw [eSplit.symm_apply_apply, eSplit.symm_apply_apply]
  have hψ_inl : ∀ t : Fin r₁, ψ (eSplit (Sum.inl t)) = orb t := fun t ↦ by
    simp only [ψ, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.sumCompl_apply_inl]
    rfl
  have hψ_inr : ∀ s : Fin (r - r₁), ψ (eSplit (Sum.inr s)) = (eSc s).1 := fun s ↦ by
    simp [ψ]
  rcases i' with i₁ | i₂ <;> rcases j' with j₁ | j₂
  · rw [hψ_inl, hψ_inl, Matrix.fromBlocks_apply₁₁, cyclicMonomialMatrix_def, mmpmMatrix_apply,
      mmpmMatrix_apply, horb_step j₁]
    simp [horb_inj.eq_iff, u₁]
  · have hψi : ψ (eSplit (Sum.inl i₁)) ∈ S := by
      rw [hψ_inl]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hψj : φ (ψ (eSplit (Sum.inr j₂))) ∉ S := by
      rw [hψ_inr]
      exact mt (hS_iff _).mp (eSc j₂).2
    have hne : ψ (eSplit (Sum.inl i₁)) ≠ φ (ψ (eSplit (Sum.inr j₂))) := fun h ↦ hψj (h ▸ hψi)
    simp [mmpmMatrix_apply, hne]
  · have hψi : ψ (eSplit (Sum.inr i₂)) ∉ S := by
      rw [hψ_inr]
      exact (eSc i₂).2
    have hψj : φ (ψ (eSplit (Sum.inl j₁))) ∈ S := by
      rw [hψ_inl, horb_step]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hne : ψ (eSplit (Sum.inr i₂)) ≠ φ (ψ (eSplit (Sum.inl j₁))) := fun h ↦ hψi (h ▸ hψj)
    simp [mmpmMatrix_apply, hne]
  · rw [hψ_inr, hψ_inr, Matrix.fromBlocks_apply₂₂, mmpmMatrix_apply, mmpmMatrix_apply]
    have hφ₂ : (eSc (φ₂ j₂)).1 = φ (eSc j₂).1 := by
      simp [φ₂, φCompl]
    have hiff : ((eSc i₂).1 = φ (eSc j₂).1) ↔ (i₂ = φ₂ j₂) := by
      rw [← hφ₂, Subtype.coe_inj, eSc.apply_eq_iff_eq]
    simp [hiff, u₂]

/-- Every `r × r` monic monomial permutation matrix (`r > 0`) is permutation-similar (and hence
matrix-similar) to a flattened block-diagonal matrix `sigmaBlockDiag` of positive-size cyclic
monomial blocks `cyclicMonomialMatrix N (u k)`. -/
theorem exists_permSimilar_sigmaBlockDiag_cyclic (N : ℕ) [Fact (IsPowerOfTwo N)] :
    ∀ {r : ℕ}, 0 < r → ∀ {A : Matrix (Fin r) (Fin r) (NegacyclicField N)},
      IsMMPMMatrix N r A →
      ∃ (h : ℕ) (_ : 1 ≤ h) (dims : Fin h → ℕ) (_ : ∀ k, 1 ≤ dims k)
        (hsum : ∑ k, dims k = r) (u : (k : Fin h) → Fin (dims k) → Fin (2 * N)),
        IsPermSimilar A
          (Matrix.sigmaBlockDiag dims hsum (fun k ↦ cyclicMonomialMatrix N (u k))) := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr A hA
    rcases exists_permSimilar_cyclicBlock_fromBlocks N hr hA with
      ⟨r₁, hr₁_pos, hr₁_le, u₁, B, hB, hPerm₁⟩
    let eSplit : Fin r₁ ⊕ Fin (r - r₁) ≃ Fin r :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr₁_le))
    by_cases hfull : r₁ = r
    · subst hfull
      have hsum : ∑ _ : Fin 1, r₁ = r₁ := by simp
      refine ⟨1, le_rfl, fun _ ↦ r₁, fun _ ↦ hr₁_pos, hsum, fun _ ↦ u₁, hPerm₁.trans ?_⟩
      let eSigma : (Σ _ : Fin 1, Fin r₁) ≃ Fin r₁ :=
        finSigmaFinEquiv.trans (finCongr hsum)
      let eOne : (Σ _ : Fin 1, Fin r₁) ≃ Fin r₁ ⊕ Fin (r₁ - r₁) :=
        { toFun p := Sum.inl p.2
          invFun s := s.elim (fun i ↦ ⟨0, i⟩) (fun z ↦ Fin.elim0 (Fin.cast (Nat.sub_self r₁) z))
          left_inv p := by
            rcases p with ⟨k, i⟩
            exact Sigma.ext (Subsingleton.elim 0 k) (heq_of_eq rfl)
          right_inv s := by
            rcases s with i | z
            · rfl
            · exact Fin.elim0 (Fin.cast (Nat.sub_self r₁) z) }
      let ψ₁ : Equiv.Perm (Fin r₁) := eSigma.symm.trans (eOne.trans eSplit)
      refine ⟨ψ₁, ?_⟩
      ext a b
      rcases eSigma.surjective a with ⟨⟨ka, ia⟩, rfl⟩
      rcases eSigma.surjective b with ⟨⟨kb, ib⟩, rfl⟩
      rw [Matrix.sigmaBlockDiag_def, Matrix.submatrix_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      change (Matrix.fromBlocks (cyclicMonomialMatrix N u₁) 0 0 B)
          (eSplit.symm (ψ₁ (eSigma ⟨ka, ia⟩))) (eSplit.symm (ψ₁ (eSigma ⟨kb, ib⟩))) =
        Matrix.blockDiagonal' (fun _ : Fin 1 ↦ cyclicMonomialMatrix N u₁)
          (eSigma.symm (eSigma ⟨ka, ia⟩)) (eSigma.symm (eSigma ⟨kb, ib⟩))
      have hka : ka = 0 := Subsingleton.elim ka 0
      have hkb : kb = 0 := Subsingleton.elim kb 0
      subst hka hkb
      have h1 : ∀ i, eSplit.symm (ψ₁ (eSigma ⟨0, i⟩)) = Sum.inl i := fun i ↦ by
        simp [ψ₁, eOne]
      rw [h1, h1, eSigma.symm_apply_apply, eSigma.symm_apply_apply]
      simp [Matrix.blockDiagonal'_apply]
    · have hr_lt : r - r₁ < r := by omega
      have hr_sub_pos : 0 < r - r₁ := by omega
      rcases ih (r - r₁) hr_lt hr_sub_pos hB with
        ⟨h', hh', dims', hdims', hsum', u', ψB, hB_eq⟩
      let dims : Fin (h' + 1) → ℕ := Fin.cons r₁ dims'
      have hdims : ∀ k : Fin (h' + 1), 1 ≤ dims k :=
        Fin.cases hr₁_pos hdims'
      have hsum : ∑ k : Fin (h' + 1), dims k = r := by
        rw [Fin.sum_univ_succ]
        simp only [dims, Fin.cons_zero, Fin.cons_succ, hsum']
        omega
      let u : (k : Fin (h' + 1)) → Fin (dims k) → Fin (2 * N) :=
        Fin.cases u₁ u'
      refine ⟨h' + 1, by omega, dims, hdims, hsum, u, hPerm₁.trans ?_⟩
      let eSigma' : (Σ k : Fin h', Fin (dims' k)) ≃ Fin (r - r₁) :=
        finSigmaFinEquiv.trans (finCongr hsum')
      let eSigma : (Σ k : Fin (h' + 1), Fin (dims k)) ≃ Fin r :=
        finSigmaFinEquiv.trans (finCongr hsum)
      let eAssoc : (Σ k : Fin (h' + 1), Fin (dims k)) ≃
          Fin r₁ ⊕ (Σ k : Fin h', Fin (dims' k)) :=
        { toFun p := Fin.cases (motive := fun k ↦ Fin (dims k) →
              Fin r₁ ⊕ (Σ k' : Fin h', Fin (dims' k')))
            (fun i ↦ Sum.inl i) (fun k' i ↦ Sum.inr ⟨k', i⟩) p.1 p.2
          invFun s := s.elim (fun i ↦ ⟨0, i⟩) (fun q ↦ ⟨q.1.succ, q.2⟩)
          left_inv p := by
            rcases p with ⟨k, i⟩
            refine Fin.cases (motive := fun k ↦ ∀ i : Fin (dims k),
              Sum.elim (fun i ↦ (⟨0, i⟩ : Σ k : Fin (h' + 1), Fin (dims k)))
                (fun q ↦ ⟨q.1.succ, q.2⟩)
                (Fin.cases (motive := fun k ↦ Fin (dims k) →
                  Fin r₁ ⊕ (Σ k' : Fin h', Fin (dims' k')))
                  (fun i ↦ Sum.inl i) (fun k' i ↦ Sum.inr ⟨k', i⟩) k i) = ⟨k, i⟩)
              (fun _ ↦ rfl) (fun _ _ ↦ rfl) k i
          right_inv s := by
            rcases s with i | ⟨k', i⟩ <;> rfl }
      let eMid : Fin r₁ ⊕ (Σ k : Fin h', Fin (dims' k)) ≃ Fin r :=
        (Equiv.sumCongr (Equiv.refl (Fin r₁)) (eSigma'.trans ψB)).trans eSplit
      let ψStep : Equiv.Perm (Fin r) := eSigma.symm.trans (eAssoc.trans eMid)
      refine ⟨ψStep, ?_⟩
      ext a b
      rcases eSigma.surjective a with ⟨pa, rfl⟩
      rcases eSigma.surjective b with ⟨pb, rfl⟩
      rw [Matrix.sigmaBlockDiag_def, Matrix.submatrix_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      have hpa : ψStep (eSigma pa) = eMid (eAssoc pa) := by simp [ψStep]
      have hpb : ψStep (eSigma pb) = eMid (eAssoc pb) := by simp [ψStep]
      change (Matrix.fromBlocks (cyclicMonomialMatrix N u₁) 0 0 B)
          (eSplit.symm (ψStep (eSigma pa))) (eSplit.symm (ψStep (eSigma pb))) =
        Matrix.blockDiagonal' (fun k ↦ cyclicMonomialMatrix N (u k))
          (eSigma.symm (eSigma pa)) (eSigma.symm (eSigma pb))
      rw [hpa, hpb, eSigma.symm_apply_apply, eSigma.symm_apply_apply]
      have hMid : ∀ s, eSplit.symm (eMid s) =
          Equiv.sumCongr (Equiv.refl (Fin r₁)) (eSigma'.trans ψB) s :=
        fun s ↦ eSplit.symm_apply_apply _
      rw [hMid, hMid]
      rcases eAssoc.symm.surjective pa with ⟨sa, rfl⟩
      rcases eAssoc.symm.surjective pb with ⟨sb, rfl⟩
      rw [eAssoc.apply_symm_apply, eAssoc.apply_symm_apply]
      have hB' : ∀ p q : Σ k : Fin h', Fin (dims' k),
          B (ψB (eSigma' p)) (ψB (eSigma' q)) =
            Matrix.blockDiagonal' (fun k ↦ cyclicMonomialMatrix N (u' k)) p q := fun p q ↦ by
        simpa [Matrix.sigmaBlockDiag_def, eSigma', Matrix.reindex_apply,
          Matrix.submatrix_apply] using congrFun (congrFun hB_eq (eSigma' p)) (eSigma' q)
      rcases sa with ia | ⟨ka', ia⟩ <;> rcases sb with ib | ⟨kb', ib⟩
      · change cyclicMonomialMatrix N u₁ ia ib =
            Matrix.blockDiagonal' (fun k ↦ cyclicMonomialMatrix N (u k)) ⟨0, ia⟩ ⟨0, ib⟩
        exact (Matrix.blockDiagonal'_apply_eq (fun k ↦ cyclicMonomialMatrix N (u k)) 0
          (ia : Fin (dims 0)) (ib : Fin (dims 0))).symm
      · change (0 : Matrix (Fin r₁) (Fin (r - r₁)) (NegacyclicField N)) ia
            (ψB (eSigma' ⟨kb', ib⟩)) =
            Matrix.blockDiagonal' (fun k ↦ cyclicMonomialMatrix N (u k)) ⟨0, ia⟩ ⟨kb'.succ, ib⟩
        rw [Matrix.zero_apply, Matrix.blockDiagonal'_apply_ne
          (fun k ↦ cyclicMonomialMatrix N (u k)) (k := 0) (k' := kb'.succ) ia ib
          (Fin.succ_ne_zero kb').symm]
      · change (0 : Matrix (Fin (r - r₁)) (Fin r₁) (NegacyclicField N))
            (ψB (eSigma' ⟨ka', ia⟩)) ib =
            Matrix.blockDiagonal' (fun k ↦ cyclicMonomialMatrix N (u k)) ⟨ka'.succ, ia⟩ ⟨0, ib⟩
        rw [Matrix.zero_apply, Matrix.blockDiagonal'_apply_ne
          (fun k ↦ cyclicMonomialMatrix N (u k)) (k := ka'.succ) (k' := 0) ia ib
          (Fin.succ_ne_zero ka')]
      · change B (ψB (eSigma' ⟨ka', ia⟩)) (ψB (eSigma' ⟨kb', ib⟩)) =
            Matrix.blockDiagonal' (fun k ↦ cyclicMonomialMatrix N (u k))
              ⟨ka'.succ, ia⟩ ⟨kb'.succ, ib⟩
        rw [hB']
        by_cases hk : ka' = kb'
        · subst hk
          rw [Matrix.blockDiagonal'_apply_eq (fun k ↦ cyclicMonomialMatrix N (u' k)) ka' ia ib,
            Matrix.blockDiagonal'_apply_eq (fun k ↦ cyclicMonomialMatrix N (u k)) ka'.succ
              (ia : Fin (dims ka'.succ)) (ib : Fin (dims ka'.succ))]
          rfl
        · rw [Matrix.blockDiagonal'_apply_ne (fun k ↦ cyclicMonomialMatrix N (u' k)) ia ib hk,
            Matrix.blockDiagonal'_apply_ne (fun k ↦ cyclicMonomialMatrix N (u k))
              (k := ka'.succ) (k' := kb'.succ) ia ib (Fin.succ_inj.ne.mpr hk)]

/-- Matrix-similarity corollary of `exists_permSimilar_sigmaBlockDiag_cyclic` for cyclic-group
representation generators `mmpmRepMatrix Φ 1`. -/
theorem mmpmRepMatrix_isSimilar_sigmaBlockDiag_cyclic {N r q' : ℕ} [Fact (IsPowerOfTwo N)]
    (hr : 0 < r) (Φ : Multiplicative (ZMod q') →* mmpmSubgroup N r) :
    ∃ (h : ℕ) (_ : 1 ≤ h) (dims : Fin h → ℕ) (_ : ∀ k, 1 ≤ dims k)
      (hsum : ∑ k, dims k = r) (u : (k : Fin h) → Fin (dims k) → Fin (2 * N)),
      Matrix.IsSimilar (mmpmRepMatrix Φ 1)
        (Matrix.sigmaBlockDiag dims hsum (fun k ↦ cyclicMonomialMatrix N (u k))) := by
  have hmem : IsMMPMMatrix N r (mmpmRepMatrix Φ 1) := by
    rw [mmpmRepMatrix_def, ← mem_mmpmSubgroup_iff]; exact (Φ (Multiplicative.ofAdd 1)).2
  rcases exists_permSimilar_sigmaBlockDiag_cyclic N hr hmem with
    ⟨h, hh, dims, hdims, hsum, u, hPerm⟩
  exact ⟨h, hh, dims, hdims, hsum, u, hPerm.isSimilar⟩

/-! ### 3. Multiplicative Order of Cyclic Monomial Blocks and Block-Diagonal Representations -/

private lemma cyclicPredPerm_iterate_ne_self {r b : ℕ} (hb0 : 0 < b) (hblt : b < r)
    (j : Fin r) : (cyclicPredPerm r)^[b] j ≠ j := by
  intro heq
  have hval := congrArg Fin.val heq
  rw [cyclicPredPerm_iterate_val] at hval
  have hmod : j.val + b * (r - 1) ≡ j.val + 0 [MOD r] := by
    rw [Nat.ModEq, hval, add_zero, Nat.mod_eq_of_lt j.isLt]
  have hadd := (Nat.ModEq.add_left_cancel' j.val hmod).add_right b
  have hr1 : b * (r - 1) + b = b * r := by
    calc b * (r - 1) + b = b * (r - 1 + 1) := by ring
      _ = b * r := by rw [show r - 1 + 1 = r by omega]
  rw [hr1, zero_add] at hadd
  have hb_mod : b % r = 0 := by
    have : (b * r) % r = b % r := hadd; simpa [Nat.mul_mod_left] using this.symm
  rw [Nat.mod_eq_of_lt hblt] at hb_mod
  omega

/-- Exact multiplicative order `r * orderOf (x ^ (∑_i u_i))` of a positive-size cyclic monomial
matrix `cyclicMonomialMatrix N u`. -/
theorem orderOf_cyclicMonomialMatrix (N : ℕ) [hN : Fact (IsPowerOfTwo N)] {r : ℕ} (hr : 0 < r)
    (u : Fin r → Fin (2 * N)) :
    orderOf (cyclicMonomialMatrix N u) =
      r * orderOf ((negacyclicGen ℚ N) ^ (∑ i : Fin r, (u i : ℕ))) := by
  let A := cyclicMonomialMatrix N u
  let s : NegacyclicField N := (negacyclicGen ℚ N) ^ (∑ i : Fin r, (u i : ℕ))
  let d := orderOf s
  have hs_pow : s ^ (2 * N) = 1 := by
    dsimp [s]; rw [← pow_mul, mul_comm, pow_mul, negacyclicGen_pow_two_mul, one_pow]
  have hd_pos : 0 < d := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨2 * N, by linarith [hN.out.pos], hs_pow⟩)
  have hArd : A ^ (r * d) = 1 := by
    rw [pow_mul, cyclicMonomialMatrix_pow_dim, smul_pow, pow_orderOf_eq_one, one_pow, one_smul]
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hArd) ?_
  let c := orderOf A
  have hAc : A ^ c = 1 := pow_orderOf_eq_one A
  let a := c / r
  let b := c % r
  have hc_eq : r * a + b = c := Nat.div_add_mod c r
  have hb_lt : b < r := Nat.mod_lt c hr
  have hsplit : (s ^ a) • (A ^ b) = 1 := by
    calc (s ^ a) • (A ^ b)
        = ((s • (1 : Matrix (Fin r) (Fin r) (NegacyclicField N))) ^ a) * A ^ b := by
          rw [smul_pow, one_pow, Matrix.smul_mul, Matrix.one_mul]
      _ = (A ^ r) ^ a * A ^ b := by rw [cyclicMonomialMatrix_pow_dim]
      _ = A ^ (r * a + b) := by rw [← pow_mul, ← pow_add]
      _ = 1 := by rw [hc_eq, hAc]
  have hb0 : b = 0 := by
    by_contra hb_ne
    have h00 := congrFun (congrFun hsplit ⟨0, hr⟩) ⟨0, hr⟩
    rw [Matrix.smul_apply, smul_eq_mul, cyclicMonomialMatrix_pow, Matrix.one_apply] at h00
    simp [cyclicPredPerm_iterate_ne_self (Nat.pos_of_ne_zero hb_ne) hb_lt ⟨0, hr⟩] at h00
  have h00 := congrFun (congrFun hsplit ⟨0, hr⟩) ⟨0, hr⟩
  rw [hb0, pow_zero, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h00
  simp only [↓reduceIte, mul_one] at h00
  change r * d ∣ c
  rw [show c = r * a by omega]
  exact Nat.mul_dvd_mul_left r (orderOf_dvd_of_pow_eq_one h00)

/-- Similar matrices over a commutative ring have equal multiplicative order. -/
theorem isSimilar_orderOf_eq {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι R} (h : Matrix.IsSimilar A B) :
    orderOf A = orderOf B := by
  have hpow : ∀ m : ℕ, A ^ m = 1 ↔ B ^ m = 1 := fun m ↦ by
    rcases Matrix.isSimilar_iff.mp h with ⟨P, hP⟩
    have hPm : P.val * A ^ m * P.inv = B ^ m := by
      induction m with
      | zero => simp
      | succ m ih =>
        calc P.val * A ^ (m + 1) * P.inv
            = (P.val * A ^ m * P.inv) * (P.val * A * P.inv) := by simp [pow_succ, Matrix.mul_assoc]
          _ = B ^ (m + 1) := by rw [ih, hP, pow_succ]
    refine ⟨fun hAm ↦ by rw [← hPm, hAm, Matrix.mul_one, P.val_inv], fun hBm ↦ ?_⟩
    calc A ^ m = P.inv * (P.val * A ^ m * P.inv) * P.val := by simp [Matrix.mul_assoc]
      _ = P.inv * 1 * P.val := by rw [hPm, hBm]
      _ = 1 := by simp
  by_cases hfin : IsOfFinOrder A
  · have hfinB : IsOfFinOrder B := by
      rw [isOfFinOrder_iff_pow_eq_one] at hfin ⊢
      rcases hfin with ⟨m, hm, hAm⟩; exact ⟨m, hm, (hpow m).mp hAm⟩
    exact Nat.dvd_antisymm
      (orderOf_dvd_of_pow_eq_one ((hpow (orderOf B)).mpr (pow_orderOf_eq_one B)))
      (orderOf_dvd_of_pow_eq_one ((hpow (orderOf A)).mp (pow_orderOf_eq_one A)))
  · have hfinB : ¬IsOfFinOrder B := fun hb ↦ hfin <| by
      rw [isOfFinOrder_iff_pow_eq_one] at hb ⊢
      rcases hb with ⟨m, hm, hBm⟩; exact ⟨m, hm, (hpow m).mpr hBm⟩
    rw [orderOf_eq_zero_iff.mpr hfin, orderOf_eq_zero_iff.mpr hfinB]

/-- Least-common-multiple order formula for any matrix similar to a block-diagonal decomposition
of cyclic monomial blocks. -/
theorem orderOf_isSimilar_sigmaBlockDiag_cyclic {N r h : ℕ} [Fact (IsPowerOfTwo N)]
    {dims : Fin h → ℕ} (hsum : ∑ k, dims k = r)
    (u : (k : Fin h) → Fin (dims k) → Fin (2 * N))
    {A : Matrix (Fin r) (Fin r) (NegacyclicField N)}
    (hSim : Matrix.IsSimilar A
      (Matrix.sigmaBlockDiag dims hsum (fun k ↦ cyclicMonomialMatrix N (u k)))) :
    orderOf A = Finset.univ.lcm (fun k : Fin h ↦ orderOf (cyclicMonomialMatrix N (u k))) := by
  rw [isSimilar_orderOf_eq hSim]
  let B := fun k : Fin h ↦ cyclicMonomialMatrix N (u k)
  let L := Finset.univ.lcm (fun k : Fin h ↦ orderOf (B k))
  have hpowL : Matrix.sigmaBlockDiag dims hsum B ^ L = 1 := by
    rw [← Matrix.sigmaBlockDiag_pow, ← Matrix.sigmaBlockDiag_one dims hsum]
    exact congrArg _ (funext fun k ↦ orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_lcm
      (Finset.mem_univ k)))
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hpowL) ?_
  refine Finset.lcm_dvd fun k _ ↦ orderOf_dvd_of_pow_eq_one ?_
  have hm := pow_orderOf_eq_one (Matrix.sigmaBlockDiag dims hsum B)
  rw [← Matrix.sigmaBlockDiag_pow, ← Matrix.sigmaBlockDiag_one dims hsum] at hm
  ext i j
  have hij := congrArg (fun M ↦ M (Fin.cast hsum (finSigmaFinEquiv ⟨k, i⟩))
    (Fin.cast hsum (finSigmaFinEquiv ⟨k, j⟩))) hm
  simpa only [Matrix.sigmaBlockDiag_apply_same, Pi.one_apply] using hij

end Papers.arxiv_2310_12441
