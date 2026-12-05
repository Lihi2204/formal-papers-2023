module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Głowacki, Leon Loveridge, James
   Waldron, "Quantum Reference Frames on Finite Homogeneous Spaces", arXiv:2302.05354 (v1),
   https://arxiv.org/abs/2302.05354. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05354.Setup
public import Mathlib.Data.List.TFAE
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.Analysis.CStarAlgebra.State.Space
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities
import TauCeti.Analysis.InnerProductSpace.Trace.Free

/-!
# Preliminaries: States, Characters, and Born-Rule Localisability

This module formalizes Section 2, Subsection 2.2 (*States and Probabilities*, `subsec:sap`) of
*Quantum Reference Frames on Finite Homogeneous Spaces* (`arXiv:2302.05354v1`) by Jan Głowacki,
Leon Loveridge, and James Waldron, under standard Lean axioms.

## Main declarations

* `fixedSubspace`, `fixedSubspace_frameRep_eq_span_const`, `finrank_fixedSubspace_frameRep`,
  `pureProj_constVec_mem_invariantSubalgebra`, `canonicalProj_mem_invariantSubalgebra_iff`:
  the one-dimensional $G$-invariant subspace $L^2(X)^G = \mathbb{C}\mathbf{1}$, invariance of
  $P_{\mathbf{1}}$, and non-invariance of $P_x$ unless $G$ acts trivially on $X$.
* `conj_pureProj_eq_iff`, `frameRep_eigenvector_iff`, `frobenius_character_equiv`,
  `finrank_hom_character_frameRep`, `invariant_pureProj_iff_character`,
  `invariantPureProjEquivCharacter`:
  eigenvector characterization of invariant pure states, Frobenius reciprocity
  $\mathrm{Hom}_G(\mathbb{C}_\chi, L^2(X)) \simeq \mathrm{Hom}_H(\mathbb{C}_\chi, \mathbb{C})$
  with dimension $1$ if $\chi|_{G_x} = 1$ and $0$ otherwise, and the bijection between
  $G$-invariant pure state projections and 1D characters trivial on $G_x$.
* `maxMixedState`, `isDensityOp_maxMixedState`, `maxMixedState_mem_invariantSubalgebra`:
  the maximally mixed invariant state $\frac{1}{|X|} \mathbb{I}$.
* `IsPOVM`, `IsPVM`, `IsDensityOp`, `IsPureDensityOp`, `densityOpEquivStateSpace`, `bornProb`,
  `HasNormOneProperty`, `normOneProperty_tfae`, `bornProb_canonicalProj_of_invariant`,
  `bornProb_canonicalProj_pureProj_eq_maxMixedState`:
  finite POVMs and PVMs, density operators and their trace-duality Riesz bijection with
  `TauCeti.stateSpace (K →L[ℂ] K)`, Born rule probabilities $p_\rho^E(x) = \mathrm{tr}[E(x)\rho]$,
  Proposition 1 (`prop:no1`) on the norm-1 property and pure-state localisability, and uniformity
  of $p_\rho^P$ for every $G$-invariant state $\rho$.

## Source correspondence

* `file.tex` (`arXiv:2302.05354v1`), Section 2.2 (*States and
  Probabilities*, `\label{subsec:sap}`): `fixedSubspace` through
  `bornProb_canonicalProj_pureProj_eq_maxMixedState`, including Proposition 1 (`\label{prop:no1}`,
  `normOneProperty_tfae`).
-/

@[expose] public section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Pointwise

namespace Papers.arxiv_2302_05354


section InvariantVectorsAndCharacters

/-- The subspace `K^G` of vectors invariant under a unitary representation `U`. -/
def fixedSubspace {G K : Type*} [Group G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (U : G →* unitary (K →L[ℂ] K)) : Submodule ℂ K where
  carrier := { φ | ∀ g : G, (U g).1 φ = φ }
  zero_mem' _ := map_zero _
  add_mem' {φ ψ} hφ hψ g := by rw [map_add, hφ g, hψ g]
  smul_mem' c {φ} hφ g := by rw [map_smul, hφ g]

@[simp]
theorem mem_fixedSubspace_iff {G K : Type*} [Group G] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {U : G →* unitary (K →L[ℂ] K)} {φ : K} :
    φ ∈ fixedSubspace U ↔ ∀ g : G, (U g).1 φ = φ := Iff.rfl

/-- For a transitive `G`-action on `X`, the `G`-invariant vectors `L²(X)^G` are spanned by the
constant function `𝟏`. -/
theorem fixedSubspace_frameRep_eq_span_const (G X : Type*) [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] [Fintype X] :
    fixedSubspace (frameRep (G := G) (X := X)) = ℂ ∙ constVec X := by
  apply le_antisymm
  · intro f hf
    rw [Submodule.mem_span_singleton]
    rcases isEmpty_or_nonempty X with hemp | hne
    · refine ⟨0, ?_⟩; ext x; exact hemp.elim x
    · let x₀ : X := Classical.arbitrary X
      refine ⟨f x₀, ?_⟩
      ext y
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₀ y
      have hfg := congr_fun (congr_arg (⇑) (hf g⁻¹)) x₀
      simp only [frameRep_apply, inv_inv] at hfg
      simp [hfg]
  · rw [Submodule.span_singleton_le_iff_mem, mem_fixedSubspace_iff]
    intro g; exact frameRep_constVec g

/-- When `X` is nonempty, `dim L²(X)^G = 1`. -/
theorem finrank_fixedSubspace_frameRep (G X : Type*) [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] [Fintype X] [Nonempty X] :
    Module.finrank ℂ (fixedSubspace (frameRep (G := G) (X := X))) = 1 := by
  rw [fixedSubspace_frameRep_eq_span_const, finrank_span_singleton (constVec_ne_zero X)]

/-- The pure state projection `P_𝟏` onto the constant function `𝟏` is `H`-invariant for every
subgroup `H ≤ G`. -/
theorem pureProj_constVec_mem_invariantSubalgebra (G X : Type*) [Group G] [MulAction G X]
    [Fintype X] (H : Subgroup G) :
    pureProj (constVec X) ∈ invariantSubalgebra (frameRep (G := G) (X := X)) H := by
  rw [mem_invariantSubalgebra_iff]
  intro h _
  rw [conjAction_apply_comp, conj_pureProj, frameRep_constVec]

/-- A canonical point projection `P_x` is `G`-invariant under a transitive `G`-action if and only
if `G` acts trivially on `X`. -/
theorem canonicalProj_mem_invariantSubalgebra_iff (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] [Fintype X] [DecidableEq X] (x : X) :
    canonicalProj x ∈ invariantSubalgebra (frameRep (G := G) (X := X)) ⊤ ↔
      ∀ (g : G) (y : X), g • y = y := by
  refine ⟨fun hinv g y => ?_, fun htriv => ?_⟩
  · have hfix : ∀ k : G, k • x = x := fun k => by
      have hk : canonicalProj (k • x) = canonicalProj x := by
        have hk0 := hinv k trivial
        rw [conjAction_apply_comp, covariant_canonicalProj] at hk0
        exact hk0
      have heval : canonicalProj (k • x) (basisVec x) = canonicalProj x (basisVec x) :=
        DFunLike.congr_fun hk (basisVec x)
      rw [canonicalProj_apply, canonicalProj_apply, basisVec_apply, basisVec_apply] at heval
      by_cases hkx : k • x = x
      · exact hkx
      · simp [hkx] at heval
        exact False.elim (basisVec_ne_zero x heval.symm)
    obtain ⟨k, rfl⟩ := MulAction.exists_smul_eq G x y
    rw [← mul_smul, hfix (g * k), hfix k]
  · rw [mem_invariantSubalgebra_iff]
    intro g _
    rw [conjAction_apply_comp, covariant_canonicalProj, htriv g x]

/-- A nonzero rank-one projection `P_φ` is invariant under a unitary `U` if and only if `φ` is an
eigenvector of `U` with unit-modulus eigenvalue. -/
theorem conj_pureProj_eq_iff {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (U : unitary (K →L[ℂ] K)) {φ : K} (hφ : φ ≠ 0) :
    U.1 ∘L pureProj φ ∘L star U.1 = pureProj φ ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ U.1 φ = c • φ := by
  rw [conj_pureProj]
  refine ⟨fun h => ?_, ?_⟩
  · have happly : pureProj (U.1 φ) (U.1 φ) = pureProj φ (U.1 φ) :=
      DFunLike.congr_fun h (U.1 φ)
    rw [pureProj_apply_self, pureProj_apply] at happly
    refine ⟨⟪φ, U.1 φ⟫_ℂ / ((‖φ‖ ^ 2 : ℝ) : ℂ), ?_, happly⟩
    have hnorm : ‖U.1 φ‖ = ‖(⟪φ, U.1 φ⟫_ℂ / ((‖φ‖ ^ 2 : ℝ) : ℂ)) • φ‖ :=
      congr_arg norm happly
    rw [Unitary.norm_map, norm_smul] at hnorm
    exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hφ) (by linarith)
  · rintro ⟨c, hc, hU⟩
    have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
    rw [hU, pureProj_smul hc0]

/-- Coordinate form of the eigenvalue equation `U_R(g) φ = c • φ` on `L²(X)`:
`φ(g⁻¹ • x) = c * φ(x)` for all `x ∈ X`. -/
theorem frameRep_eigenvector_iff {G X : Type*} [Group G] [MulAction G X] [Fintype X]
    (φ : l2Space X) (g : G) (c : ℂ) :
    (frameRep g).1 φ = c • φ ↔ ∀ x : X, φ (g⁻¹ • x) = c * φ x := by
  simp only [PiLp.ext_iff, frameRep_apply, PiLp.smul_apply, smul_eq_mul]

/-- The representation of `G` on `L²(X)` induced by `frameRep`, viewed as a `Representation ℂ G`. -/
noncomputable def frameRepRepresentation (G X : Type*) [Group G] [MulAction G X] [Fintype X] :
    Representation ℂ G (l2Space X) where
  toFun g := ((frameRep (X := X) g).1 : l2Space X →ₗ[ℂ] l2Space X)
  map_one' := by ext f x; simp
  map_mul' g h := by ext f x; simp

@[simp]
theorem frameRepRepresentation_apply (G X : Type*) [Group G] [MulAction G X] [Fintype X]
    (g : G) (f : l2Space X) :
    frameRepRepresentation G X g f = (frameRep g).1 f := by unfold frameRepRepresentation; rfl

/-- Frobenius reciprocity for one-dimensional characters `χ : G →* ℂˣ`:
`Hom_G(ℂ_χ, L²(X)) ≃ₗ[ℂ] Hom_H(ℂ_χ, ℂ)` where `H = G_x` is the stabiliser of `x ∈ X`. -/
noncomputable def frobenius_character_equiv (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] [Fintype X] (x : X) (χ : G →* ℂˣ) :
    Representation.IntertwiningMap (Representation.ofLinearCharacter χ)
      (frameRepRepresentation G X) ≃ₗ[ℂ]
    Representation.IntertwiningMap
      ((Representation.ofLinearCharacter χ).comp (MulAction.stabilizer G x).subtype)
      (Representation.trivial ℂ (MulAction.stabilizer G x) ℂ) where
  toFun T :=
    { toLinearMap :=
        { toFun := fun v => T v x
          map_add' := fun v w => by rw [map_add]; rfl
          map_smul' := fun c v => by rw [map_smul]; rfl }
      isIntertwining' h := by
        apply LinearMap.ext; intro v
        have hT := congr_fun (congr_arg (⇑) (LinearMap.congr_fun (T.isIntertwining' h.1) v)) x
        simp only [LinearMap.comp_apply, Representation.ofLinearCharacter_apply,
          frameRepRepresentation_apply, frameRep_apply] at hT
        have hhx : h.1⁻¹ • x = x := (MulAction.stabilizer G x).inv_mem h.2
        rw [hhx] at hT
        simpa [Representation.trivial_apply] using hT }
  invFun S :=
    { toLinearMap :=
        { toFun v := WithLp.toLp 2 fun y : X =>
            (χ (MulAction.exists_smul_eq G x y).choose : ℂ)⁻¹ * S v
          map_add' v w := by ext y; simp [mul_add]
          map_smul' c v := by
            ext y; dsimp
            rw [← smul_eq_mul (a := c), map_smul, smul_eq_mul]; ring }
      isIntertwining' g := by
        apply LinearMap.ext; intro v; ext y
        simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
          Representation.ofLinearCharacter_apply, frameRepRepresentation_apply, frameRep_apply,
          WithLp.ofLp_toLp]
        have hSv : S ((χ g : ℂ) * v) = (χ g : ℂ) * S v := by
          simpa using S.map_smul (χ g : ℂ) v
        rw [hSv]
        set g₁ := (MulAction.exists_smul_eq G x y).choose
        have hg₁ : g₁ • x = y := (MulAction.exists_smul_eq G x y).choose_spec
        set g₂ := (MulAction.exists_smul_eq G x (g⁻¹ • y)).choose
        have hg₂ : g₂ • x = g⁻¹ • y := (MulAction.exists_smul_eq G x (g⁻¹ • y)).choose_spec
        have hstab : g₁⁻¹ * (g * g₂) ∈ MulAction.stabilizer G x := by
          rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hg₂, smul_inv_smul,
            ← hg₁, inv_smul_smul]
        have hS := LinearMap.congr_fun (S.isIntertwining' ⟨g₁⁻¹ * (g * g₂), hstab⟩) v
        simp only [LinearMap.comp_apply, MonoidHom.comp_apply,
          Representation.ofLinearCharacter_apply, Subgroup.coe_subtype,
          Representation.trivial_apply] at hS
        have hS' : (χ (g₁⁻¹ * (g * g₂)) : ℂ) * S v = S v := by
          rw [← smul_eq_mul, ← map_smul]
          exact hS
        have hχg : (χ g : ℂ) ≠ 0 := Units.ne_zero _
        have hχg₁ : (χ g₁ : ℂ) ≠ 0 := Units.ne_zero _
        have hχs : (χ (g₁⁻¹ * (g * g₂)) : ℂ) ≠ 0 := Units.ne_zero _
        have hg₂_eq : (χ g₂ : ℂ)⁻¹ =
            (χ g : ℂ) * (χ g₁ : ℂ)⁻¹ * (χ (g₁⁻¹ * (g * g₂)) : ℂ)⁻¹ := by
          have hmul : g₂ = g⁻¹ * (g₁ * (g₁⁻¹ * (g * g₂))) := by simp [← mul_assoc]
          calc
            (χ g₂ : ℂ)⁻¹ = ((χ (g⁻¹ * (g₁ * (g₁⁻¹ * (g * g₂)))) : ℂ))⁻¹ := by rw [← hmul]
            _ = ((χ g : ℂ)⁻¹ * ((χ g₁ : ℂ) * (χ (g₁⁻¹ * (g * g₂)) : ℂ)))⁻¹ := by
                simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
            _ = (χ g : ℂ) * (χ g₁ : ℂ)⁻¹ * (χ (g₁⁻¹ * (g * g₂)) : ℂ)⁻¹ := by
                field_simp [hχg, hχg₁, hχs]
        symm
        rw [hg₂_eq]
        calc
          (χ g : ℂ) * (χ g₁ : ℂ)⁻¹ * (χ (g₁⁻¹ * (g * g₂)) : ℂ)⁻¹ * S v
              = (χ g : ℂ) * ((χ g₁ : ℂ)⁻¹ * ((χ (g₁⁻¹ * (g * g₂)) : ℂ)⁻¹ * S v)) := by ring
          _ = (χ g : ℂ) * ((χ g₁ : ℂ)⁻¹ * (χ (g₁⁻¹ * (g * g₂)) : ℂ)⁻¹ *
                ((χ (g₁⁻¹ * (g * g₂)) : ℂ) * S v)) := by
                rw [hS']; ring
          _ = (χ g : ℂ) * ((χ g₁ : ℂ)⁻¹ * S v) := by
                field_simp [hχg, hχg₁, hχs]
          _ = (χ g₁ : ℂ)⁻¹ * ((χ g : ℂ) * S v) := by ring }
  map_add' _ _ := Representation.IntertwiningMap.ext (LinearMap.ext fun _ => by simp)
  map_smul' _ _ := Representation.IntertwiningMap.ext (LinearMap.ext fun _ => by simp)
  left_inv T := by
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_)
    ext y
    change (χ (MulAction.exists_smul_eq G x y).choose : ℂ)⁻¹ * T v x = T v y
    set g := (MulAction.exists_smul_eq G x y).choose
    have hg : g • x = y := (MulAction.exists_smul_eq G x y).choose_spec
    have hT := congr_fun (congr_arg (⇑) (LinearMap.congr_fun (T.isIntertwining' g⁻¹) v)) x
    simp only [LinearMap.comp_apply, frameRepRepresentation_apply, frameRep_apply, inv_inv, hg,
      Representation.ofLinearCharacter_apply] at hT
    have hT_smul : T.toLinearMap ((χ g⁻¹ : ℂ) * v) = (χ g : ℂ)⁻¹ • T.toLinearMap v := by
      rw [← smul_eq_mul, T.toLinearMap.map_smul, map_inv, Units.val_inv_eq_inv_val]
    rw [hT_smul] at hT
    simpa [PiLp.smul_apply, smul_eq_mul] using hT
  right_inv S := by
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_)
    change (χ (MulAction.exists_smul_eq G x x).choose : ℂ)⁻¹ * S v = S v
    set g := (MulAction.exists_smul_eq G x x).choose
    have hg : g • x = x := (MulAction.exists_smul_eq G x x).choose_spec
    have hS := LinearMap.congr_fun (S.isIntertwining' ⟨g, hg⟩) v
    simp only [LinearMap.comp_apply, MonoidHom.comp_apply, Representation.ofLinearCharacter_apply,
      Subgroup.coe_subtype, Representation.trivial_apply] at hS
    have hS' : (χ g : ℂ) * S v = S v := by
      rw [← smul_eq_mul, ← map_smul]
      exact hS
    conv_lhs => rw [← hS']
    rw [inv_mul_cancel_left₀ (Units.ne_zero _)]

/-- Dimension formula from Frobenius reciprocity: `dim Hom_G(ℂ_χ, L²(X))` is `1` if `χ` is
trivial on `G_x`, and `0` otherwise. -/
theorem finrank_hom_character_frameRep (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] [Fintype X] (x : X) (χ : G →* ℂˣ) :
    Module.finrank ℂ
      (Representation.IntertwiningMap (Representation.ofLinearCharacter χ)
        (frameRepRepresentation G X)) =
      @ite ℕ (∀ h ∈ MulAction.stabilizer G x, χ h = 1) (Classical.propDecidable _) 1 0 := by
  rw [(frobenius_character_equiv G x χ).finrank_eq]
  split_ifs with htriv
  · have heq : Nonempty
        (Representation.IntertwiningMap
          ((Representation.ofLinearCharacter χ).comp (MulAction.stabilizer G x).subtype)
          (Representation.trivial ℂ (MulAction.stabilizer G x) ℂ) ≃ₗ[ℂ] ℂ) := by
      refine ⟨{
        toFun := fun S => S 1
        invFun := fun c =>
          { toLinearMap := LinearMap.toSpanSingleton ℂ ℂ c
            isIntertwining' := fun h => LinearMap.ext fun v => by
              simp [MonoidHom.comp_apply, htriv h.1 h.2] }
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun S => by
          refine Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_)
          change v * S 1 = S v
          rw [← smul_eq_mul, ← map_smul S, smul_eq_mul, mul_one]
        right_inv := fun c => by simp }⟩
    obtain ⟨e⟩ := heq
    rw [e.finrank_eq, Module.finrank_self]
  · have hsub : Subsingleton
        (Representation.IntertwiningMap
          ((Representation.ofLinearCharacter χ).comp (MulAction.stabilizer G x).subtype)
          (Representation.trivial ℂ (MulAction.stabilizer G x) ℂ)) := by
      refine ⟨fun S₁ S₂ => ?_⟩
      push Not at htriv
      obtain ⟨h, hh, hne⟩ := htriv
      have hzero : ∀ S : Representation.IntertwiningMap
          ((Representation.ofLinearCharacter χ).comp (MulAction.stabilizer G x).subtype)
          (Representation.trivial ℂ (MulAction.stabilizer G x) ℂ), S 1 = 0 := by
        intro S
        have hS := LinearMap.congr_fun (S.isIntertwining' ⟨h, hh⟩) 1
        simp only [LinearMap.comp_apply, MonoidHom.comp_apply,
          Representation.ofLinearCharacter_apply, Subgroup.coe_subtype, mul_one,
          Representation.trivial_apply] at hS
        have hS' : (χ h : ℂ) * S 1 = S 1 := by
          have h1 : (χ h : ℂ) = (χ h : ℂ) • (1 : ℂ) := by simp
          have h2 := LinearMap.congr_arg (f := S.toLinearMap) h1
          rw [S.toLinearMap.map_smul, smul_eq_mul] at h2
          exact h2.symm.trans hS
        have hsub0 : ((χ h : ℂ) - 1) * S 1 = 0 := by linear_combination hS'
        exact (mul_eq_zero.mp hsub0).resolve_left
          (sub_ne_zero.mpr (fun heq => hne (Units.ext heq)))
      refine Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_)
      have hv : v = v • (1 : ℂ) := by simp
      rw [hv, S₁.toLinearMap.map_smul, S₂.toLinearMap.map_smul]
      change v • S₁ 1 = v • S₂ 1
      rw [hzero S₁, hzero S₂]
    exact Module.finrank_zero_of_subsingleton

theorem finrank_hom_character_frameRep_eq_one (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] [Fintype X] (x : X) (χ : G →* ℂˣ)
    (htriv : ∀ h ∈ MulAction.stabilizer G x, χ h = 1) :
    Module.finrank ℂ
      (Representation.IntertwiningMap (Representation.ofLinearCharacter χ)
        (frameRepRepresentation G X)) = 1 := by
  rw [finrank_hom_character_frameRep G x χ]; split_ifs; rfl

theorem finrank_hom_character_frameRep_eq_zero (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] [Fintype X] (x : X) (χ : G →* ℂˣ)
    (hntriv : ¬ ∀ h ∈ MulAction.stabilizer G x, χ h = 1) :
    Module.finrank ℂ
      (Representation.IntertwiningMap (Representation.ofLinearCharacter χ)
        (frameRepRepresentation G X)) = 0 := by
  rw [finrank_hom_character_frameRep G x χ]; split_ifs; rfl

/-- Every one-dimensional character `χ : G →* ℂˣ` of a finite group `G` takes values in the unit
circle `S¹`. -/
theorem norm_character_eq_one {G : Type*} [Group G] [Finite G] (χ : G →* ℂˣ) (g : G) :
    ‖(χ g : ℂ)‖ = 1 := by
  have : Fintype G := Fintype.ofFinite G
  have hpow : (χ g : ℂ) ^ Fintype.card G = 1 := by
    have h1 : χ g ^ Fintype.card G = 1 := by rw [← map_pow, pow_card_eq_one, map_one]
    simpa [Units.val_pow_eq_pow_val] using congr_arg Units.val h1
  have hnorm : ‖(χ g : ℂ)‖ ^ Fintype.card G = 1 := by
    rw [← norm_pow, hpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp hnorm

private lemma apply_ne_zero_of_eigenvector {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] [Fintype X] (x : X) {φ : l2Space X} (hφ : φ ≠ 0)
    (c : G → ℂ) (hc : ∀ g : G, (frameRep g).1 φ = c g • φ) :
    φ x ≠ 0 := by
  intro hx0; apply hφ; ext y
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
  have hgy := congr_fun (congr_arg (⇑) (hc g⁻¹)) x
  simp only [frameRep_apply, inv_inv, PiLp.smul_apply, smul_eq_mul, hx0, mul_zero] at hgy
  simp [hgy]

/-- A pure state projection `P_φ` (`φ ≠ 0`) on `L²(X)` is `G`-invariant if and only if `φ` is a
joint eigenvector for a 1D character `χ : G →* ℂˣ` trivial on `G_x`. -/
theorem invariant_pureProj_iff_character (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] [Fintype X] (x : X) {φ : l2Space X} (hφ : φ ≠ 0) :
    pureProj φ ∈ invariantSubalgebra (frameRep (G := G) (X := X)) ⊤ ↔
      ∃ χ : G →* ℂˣ, (∀ h ∈ MulAction.stabilizer G x, χ h = 1) ∧
        ∀ g : G, (frameRep g).1 φ = (χ g : ℂ) • φ := by
  refine ⟨fun hinv => ?_, ?_⟩
  · have heig : ∀ g : G, ∃ c : ℂ, ‖c‖ = 1 ∧ (frameRep g).1 φ = c • φ := by
      intro g
      have hg := hinv g trivial
      rw [conjAction_apply_comp] at hg
      exact (conj_pureProj_eq_iff (frameRep g) hφ).mp hg
    choose c hc_norm hc_eq using heig
    have hc_ne : ∀ g : G, c g ≠ 0 := fun g =>
      norm_ne_zero_iff.mp (by rw [hc_norm g]; exact one_ne_zero)
    let χ : G →* ℂˣ :=
      { toFun := fun g => Units.mk0 (c g) (hc_ne g)
        map_one' := by
          ext; exact (smul_left_injective ℂ hφ (by simpa [one_smul] using hc_eq 1)).symm
        map_mul' := fun g k => by
          ext
          have hmul : (frameRep (g * k)).1 φ = (c g * c k) • φ := by
            rw [map_mul, Submonoid.coe_mul, ContinuousLinearMap.mul_def,
              ContinuousLinearMap.comp_apply, hc_eq k, map_smul, hc_eq g, smul_smul, mul_comm]
          exact smul_left_injective ℂ hφ ((hc_eq (g * k)).symm.trans hmul) }
    have hφx : φ x ≠ 0 := apply_ne_zero_of_eigenvector x hφ c hc_eq
    refine ⟨χ, fun h hh => ?_, hc_eq⟩
    have hhx := congr_fun (congr_arg (⇑) (hc_eq h⁻¹)) x
    have hhinv : (h⁻¹)⁻¹ • x = x := by rw [inv_inv]; exact hh
    simp only [frameRep_apply, hhinv, PiLp.smul_apply, smul_eq_mul] at hhx
    have hc1 : c h⁻¹ = 1 := mul_right_cancel₀ hφx (by simpa [mul_comm] using hhx.symm)
    have hχ1 : χ h⁻¹ = 1 := Units.ext hc1
    rw [map_inv] at hχ1
    exact inv_eq_one.mp hχ1
  · rintro ⟨χ, _, hχ⟩
    rw [mem_invariantSubalgebra_iff]
    intro g _
    rw [conjAction_apply_comp, conj_pureProj, hχ g, pureProj_smul (Units.ne_zero _)]

/-- Unit eigenvector in `L²(X)` associated to a 1D character `χ : G →* ℂˣ` trivial on `G_x`. -/
noncomputable def characterUnitVec (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] [Fintype X] (x : X) (χ : G →* ℂˣ)
    (hχ : ∀ h ∈ MulAction.stabilizer G x, χ h = 1) : l2Space X :=
  let S : Representation.IntertwiningMap
      ((Representation.ofLinearCharacter χ).comp (MulAction.stabilizer G x).subtype)
      (Representation.trivial ℂ (MulAction.stabilizer G x) ℂ) :=
    { toLinearMap := LinearMap.id
      isIntertwining' := fun h => LinearMap.ext fun _ => by simp [hχ h.1 h.2] }
  let ψ : l2Space X := (frobenius_character_equiv G x χ).symm S 1
  ((‖ψ‖ : ℝ)⁻¹ : ℂ) • ψ

private lemma frobenius_symm_apply_one (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] [Fintype X] (x : X) (χ : G →* ℂˣ)
    (S : Representation.IntertwiningMap
      ((Representation.ofLinearCharacter χ).comp (MulAction.stabilizer G x).subtype)
      (Representation.trivial ℂ (MulAction.stabilizer G x) ℂ)) :
    ((frobenius_character_equiv G x χ).symm S 1) x = S 1 :=
  DFunLike.congr_fun ((frobenius_character_equiv G x χ).apply_symm_apply S) 1

theorem characterUnitVec_norm (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] [Fintype X] (x : X) (χ : G →* ℂˣ)
    (hχ : ∀ h ∈ MulAction.stabilizer G x, χ h = 1) :
    ‖characterUnitVec G x χ hχ‖ = 1 := by
  let S : Representation.IntertwiningMap
      ((Representation.ofLinearCharacter χ).comp (MulAction.stabilizer G x).subtype)
      (Representation.trivial ℂ (MulAction.stabilizer G x) ℂ) :=
    { toLinearMap := LinearMap.id
      isIntertwining' := fun h => LinearMap.ext fun _ => by simp [hχ h.1 h.2] }
  let ψ : l2Space X := (frobenius_character_equiv G x χ).symm S 1
  have hψx : ψ x = 1 := frobenius_symm_apply_one G x χ S
  have hψ0 : ψ ≠ 0 := fun h0 => by
    have : ψ x = 0 := by rw [h0]; rfl
    exact one_ne_zero (hψx.symm.trans this)
  change ‖((‖ψ‖ : ℝ)⁻¹ : ℂ) • ψ‖ = 1
  simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hψ0)]

theorem characterUnitVec_eig (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] [Fintype X] (x : X) (χ : G →* ℂˣ)
    (hχ : ∀ h ∈ MulAction.stabilizer G x, χ h = 1) (g : G) :
    (frameRep g).1 (characterUnitVec G x χ hχ) = (χ g : ℂ) • characterUnitVec G x χ hχ := by
  let S : Representation.IntertwiningMap
      ((Representation.ofLinearCharacter χ).comp (MulAction.stabilizer G x).subtype)
      (Representation.trivial ℂ (MulAction.stabilizer G x) ℂ) :=
    { toLinearMap := LinearMap.id
      isIntertwining' := fun h => LinearMap.ext fun _ => by simp [hχ h.1 h.2] }
  let ψ : l2Space X := (frobenius_character_equiv G x χ).symm S 1
  have hψ_eig : (frameRep g).1 ψ = (χ g : ℂ) • ψ := by
    have hT := LinearMap.congr_fun (((frobenius_character_equiv G x χ).symm S).isIntertwining' g) 1
    have h1 : ((frobenius_character_equiv G x χ).symm S) ((χ g : ℂ) • (1 : ℂ)) =
        (frameRep g).1 ψ := by simpa [ψ] using hT
    rw [map_smul] at h1
    exact h1.symm
  change (frameRep g).1 (((‖ψ‖ : ℝ)⁻¹ : ℂ) • ψ) = (χ g : ℂ) • (((‖ψ‖ : ℝ)⁻¹ : ℂ) • ψ)
  rw [map_smul, hψ_eig, smul_comm]

private lemma pureProj_eq_of_eigenvector {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] [Fintype X] (x : X) (χ : G →* ℂˣ)
    {φ₁ φ₂ : l2Space X} (h₁ : φ₁ ≠ 0) (h₂ : φ₂ ≠ 0)
    (he₁ : ∀ g : G, (frameRep g).1 φ₁ = (χ g : ℂ) • φ₁)
    (he₂ : ∀ g : G, (frameRep g).1 φ₂ = (χ g : ℂ) • φ₂) :
    pureProj φ₁ = pureProj φ₂ := by
  have hφ₁x : φ₁ x ≠ 0 := apply_ne_zero_of_eigenvector x h₁ (fun g => χ g) he₁
  have hφ₂x : φ₂ x ≠ 0 := apply_ne_zero_of_eigenvector x h₂ (fun g => χ g) he₂
  have hcol : φ₁ = (φ₁ x * (φ₂ x)⁻¹) • φ₂ := by
    ext y
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
    have h1 := congr_fun (congr_arg (⇑) (he₁ g⁻¹)) x
    have h2 := congr_fun (congr_arg (⇑) (he₂ g⁻¹)) x
    simp only [frameRep_apply, inv_inv, PiLp.smul_apply, smul_eq_mul] at h1 h2
    rw [PiLp.smul_apply, smul_eq_mul, h1, h2]
    field_simp [hφ₂x]
  rw [hcol, pureProj_smul (mul_ne_zero hφ₁x (inv_ne_zero hφ₂x))]

/-- Bijection between `G`-invariant pure state projections on `L²(X)` and one-dimensional
characters `χ : G →* ℂˣ` trivial on `G_x`. -/
noncomputable def invariantPureProjEquivCharacter (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] [Fintype X] (x : X) :
    { P : l2Space X →L[ℂ] l2Space X //
      (∃ φ : l2Space X, ‖φ‖ = 1 ∧ P = pureProj φ) ∧
        P ∈ invariantSubalgebra (frameRep (G := G) (X := X)) ⊤ } ≃
    { χ : G →* ℂˣ // ∀ h ∈ MulAction.stabilizer G x, χ h = 1 } where
  toFun P :=
    let φ := P.2.1.choose
    have hφ0 : φ ≠ 0 := norm_ne_zero_iff.mp (by rw [P.2.1.choose_spec.1]; exact one_ne_zero)
    let hex := (invariant_pureProj_iff_character G x hφ0).mp (P.2.1.choose_spec.2 ▸ P.2.2)
    ⟨hex.choose, hex.choose_spec.1⟩
  invFun χ :=
    let φ := characterUnitVec G x χ.1 χ.2
    have hφ0 : φ ≠ 0 := norm_ne_zero_iff.mp
      (by rw [characterUnitVec_norm G x χ.1 χ.2]; exact one_ne_zero)
    ⟨pureProj φ, ⟨φ, characterUnitVec_norm G x χ.1 χ.2, rfl⟩,
      (invariant_pureProj_iff_character G x hφ0).mpr
        ⟨χ.1, χ.2, characterUnitVec_eig G x χ.1 χ.2⟩⟩
  left_inv P := by
    apply Subtype.ext; dsimp only
    set φ₁ := P.2.1.choose
    have hP_eq : P.1 = pureProj φ₁ := P.2.1.choose_spec.2
    have hφ₁0 : φ₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [P.2.1.choose_spec.1]; exact one_ne_zero)
    let hex := (invariant_pureProj_iff_character G x hφ₁0).mp (hP_eq ▸ P.2.2)
    set φ₂ := characterUnitVec G x hex.choose hex.choose_spec.1
    have hφ₂0 : φ₂ ≠ 0 := norm_ne_zero_iff.mp
      (by rw [characterUnitVec_norm G x hex.choose hex.choose_spec.1]; exact one_ne_zero)
    exact (pureProj_eq_of_eigenvector x hex.choose hφ₁0 hφ₂0 hex.choose_spec.2
      (characterUnitVec_eig G x hex.choose hex.choose_spec.1)).symm.trans hP_eq.symm
  right_inv χ := by
    apply Subtype.ext; ext g; dsimp only
    set φ := characterUnitVec G x χ.1 χ.2
    have hφ_norm : ‖φ‖ = 1 := characterUnitVec_norm G x χ.1 χ.2
    have hφ_eig : ∀ k : G, (frameRep k).1 φ = (χ.1 k : ℂ) • φ :=
      characterUnitVec_eig G x χ.1 χ.2
    have hφ0 : φ ≠ 0 := norm_ne_zero_iff.mp (by rw [hφ_norm]; exact one_ne_zero)
    have hinv : pureProj φ ∈ invariantSubalgebra (frameRep (G := G) (X := X)) ⊤ :=
      (invariant_pureProj_iff_character G x hφ0).mpr ⟨χ.1, χ.2, hφ_eig⟩
    set wit : ∃ ψ : l2Space X, ‖ψ‖ = 1 ∧ pureProj φ = pureProj ψ := ⟨φ, hφ_norm, rfl⟩
    set φ' := wit.choose
    have hφ'_eq : pureProj φ = pureProj φ' := wit.choose_spec.2
    have hφ'0 : φ' ≠ 0 := norm_ne_zero_iff.mp (by rw [wit.choose_spec.1]; exact one_ne_zero)
    let hex := (invariant_pureProj_iff_character G x hφ'0).mp (hφ'_eq ▸ hinv)
    have hcol : ∃ α : ℂ, α ≠ 0 ∧ φ' = α • φ := by
      have happly : pureProj φ' φ' = pureProj φ φ' := DFunLike.congr_fun hφ'_eq.symm φ'
      rw [pureProj_apply_self, pureProj_apply] at happly
      refine ⟨⟪φ, φ'⟫_ℂ / ((‖φ‖ ^ 2 : ℝ) : ℂ), fun h0 => ?_, happly⟩
      rw [h0, zero_smul] at happly
      exact hφ'0 happly
    obtain ⟨α, hα0, hφ'_smul⟩ := hcol
    have he1 : (frameRep g).1 φ' = ((hex.choose g : ℂ) * α) • φ := by
      calc
        (frameRep g).1 φ' = (hex.choose g : ℂ) • φ' := hex.choose_spec.2 g
        _ = (hex.choose g : ℂ) • (α • φ) := congr_arg _ hφ'_smul
        _ = ((hex.choose g : ℂ) * α) • φ := smul_smul _ _ _
    have he2 : (frameRep g).1 φ' = (α * (χ.1 g : ℂ)) • φ := by
      rw [hφ'_smul, map_smul, hφ_eig g, smul_smul]
    exact mul_right_cancel₀ hα0
      ((smul_left_injective ℂ hφ0 (he1.symm.trans he2)).trans (mul_comm _ _))

end InvariantVectorsAndCharacters

section StatesPOVMsAndProposition1

/-- The maximally mixed `G`-invariant state `n⁻¹ • 𝕀` on `L²(X)` (`n = |X|`). -/
noncomputable def maxMixedState (X : Type*) [Fintype X] : l2Space X →L[ℂ] l2Space X :=
  ((Fintype.card X : ℝ)⁻¹ : ℂ) • (1 : l2Space X →L[ℂ] l2Space X)

theorem maxMixedState_def (X : Type*) [Fintype X] :
    maxMixedState X = ((Fintype.card X : ℝ)⁻¹ : ℂ) • (1 : l2Space X →L[ℂ] l2Space X) := by
  unfold maxMixedState; rfl

theorem maxMixedState_nonneg (X : Type*) [Fintype X] : 0 ≤ maxMixedState X := by
  have hnonneg : (0 : ℂ) ≤ ((Fintype.card X : ℝ)⁻¹ : ℂ) := by
    exact_mod_cast inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card X))
  exact smul_nonneg hnonneg zero_le_one

@[simp]
theorem trace_maxMixedState (X : Type*) [Fintype X] [Nonempty X] :
    LinearMap.trace ℂ (l2Space X) (maxMixedState X).toLinearMap = 1 := by
  rw [maxMixedState_def, ContinuousLinearMap.toLinearMap_smul, map_smul,
    ContinuousLinearMap.toLinearMap_one, Module.End.one_eq_id, LinearMap.trace_id,
    finrank_l2Space, smul_eq_mul]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem maxMixedState_mem_invariantSubalgebra (G X : Type*) [Group G] [MulAction G X]
    [Fintype X] (H : Subgroup G) :
    maxMixedState X ∈ invariantSubalgebra (frameRep (G := G) (X := X)) H := by
  rw [mem_invariantSubalgebra_iff]; intro h _; rw [maxMixedState_def, map_smul, map_one]

section HilbertSpacePOVMs

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- A finite positive operator-valued measure (POVM) `E : X → B(K)` on a finite outcome set `X`:
each effect `E x` is positive and `∑ x, E x = 1`. -/
def IsPOVM {X : Type*} [Fintype X] (E : X → (K →L[ℂ] K)) : Prop :=
  (∀ x : X, 0 ≤ E x) ∧ ∑ x : X, E x = 1

theorem isPOVM_def {X : Type*} [Fintype X] (E : X → (K →L[ℂ] K)) :
    IsPOVM E ↔ (∀ x : X, 0 ≤ E x) ∧ ∑ x : X, E x = 1 := Iff.rfl

@[simp]
theorem isPOVM_iff {X : Type*} [Fintype X] (E : X → (K →L[ℂ] K)) :
    IsPOVM E ↔ (∀ x : X, 0 ≤ E x) ∧ ∑ x : X, E x = 1 := Iff.rfl

theorem IsPOVM.nonneg {X : Type*} [Fintype X] {E : X → (K →L[ℂ] K)} (hE : IsPOVM E) (x : X) :
    0 ≤ E x := hE.1 x

theorem IsPOVM.sum_eq_one {X : Type*} [Fintype X] {E : X → (K →L[ℂ] K)} (hE : IsPOVM E) :
    ∑ x : X, E x = 1 := hE.2

theorem IsPOVM.le_one {X : Type*} [Fintype X] {E : X → (K →L[ℂ] K)} (hE : IsPOVM E) (x : X) :
    E x ≤ 1 := by
  classical
  have hsum : E x + ∑ y ∈ Finset.univ.erase x, E y = 1 := by
    rw [Finset.add_sum_erase Finset.univ E (Finset.mem_univ x), hE.sum_eq_one]
  rw [ContinuousLinearMap.le_def, (eq_sub_of_add_eq' hsum).symm]
  exact ContinuousLinearMap.isPositive_sum _ fun y _ =>
    ContinuousLinearMap.nonneg_iff_isPositive.mp (hE.nonneg y)

theorem IsPOVM.opNorm_le_one [CompleteSpace K] {X : Type*} [Fintype X] {E : X → (K →L[ℂ] K)}
    (hE : IsPOVM E) (x : X) : ‖E x‖ ≤ 1 := by
  rw [CStarAlgebra.norm_le_iff_le_algebraMap (E x) zero_le_one (hE.nonneg x)]
  simpa using hE.le_one x

/-- A finite projection-valued measure (PVM) `E : X → B(K)` on a finite outcome set `X`:
each effect `E x` is an orthogonal projection and `∑ x, E x = 1`. -/
def IsPVM [CompleteSpace K] {X : Type*} [Fintype X] (E : X → (K →L[ℂ] K)) : Prop :=
  (∀ x : X, IsStarProjection (E x)) ∧ ∑ x : X, E x = 1

theorem isPVM_def [CompleteSpace K] {X : Type*} [Fintype X] (E : X → (K →L[ℂ] K)) :
    IsPVM E ↔ (∀ x : X, IsStarProjection (E x)) ∧ ∑ x : X, E x = 1 := Iff.rfl

@[simp]
theorem isPVM_iff [CompleteSpace K] {X : Type*} [Fintype X] (E : X → (K →L[ℂ] K)) :
    IsPVM E ↔ (∀ x : X, IsStarProjection (E x)) ∧ ∑ x : X, E x = 1 := Iff.rfl

theorem IsPVM.isStarProjection [CompleteSpace K] {X : Type*} [Fintype X] {E : X → (K →L[ℂ] K)}
    (hE : IsPVM E) (x : X) : IsStarProjection (E x) := hE.1 x

theorem IsPVM.sum_eq_one [CompleteSpace K] {X : Type*} [Fintype X] {E : X → (K →L[ℂ] K)}
    (hE : IsPVM E) : ∑ x : X, E x = 1 := hE.2

theorem IsPVM.isPOVM [CompleteSpace K] {X : Type*} [Fintype X] {E : X → (K →L[ℂ] K)}
    (hE : IsPVM E) : IsPOVM E :=
  ⟨fun x => ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (.of_isStarProjection (hE.isStarProjection x)), hE.sum_eq_one⟩

theorem IsPVM.mul_of_ne [CompleteSpace K] {X : Type*} [Fintype X] {E : X → (K →L[ℂ] K)}
    (hE : IsPVM E) {x y : X} (hxy : x ≠ y) :
    E x * E y = 0 := by
  classical
  ext w
  have hnorm_sum : ∑ z : X, ‖E z (E y w)‖ ^ 2 = ‖E y w‖ ^ 2 := by
    have hinner : ∑ z : X, ((‖E z (E y w)‖ ^ 2 : ℝ) : ℂ) = ((‖E y w‖ ^ 2 : ℝ) : ℂ) := by
      have hidem : ∀ z : X, ⟪E y w, E z (E y w)⟫_ℂ = ((‖E z (E y w)‖ ^ 2 : ℝ) : ℂ) := by
        intro z
        have hz := hE.isStarProjection z
        calc
          ⟪E y w, E z (E y w)⟫_ℂ = ⟪E y w, (E z * E z) (E y w)⟫_ℂ := by
            rw [hz.isIdempotentElem]
          _ = ⟪(star (E z)) (E y w), E z (E y w)⟫_ℂ := by
            rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.adjoint_inner_left]
          _ = ⟪E z (E y w), E z (E y w)⟫_ℂ := by rw [hz.isSelfAdjoint.star_eq]
          _ = ((‖E z (E y w)‖ ^ 2 : ℝ) : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), ← map_pow, Complex.coe_algebraMap]
      simp_rw [← hidem, ← inner_sum]
      have hsum_w : (∑ z : X, E z (E y w)) = E y w := by
        have h1 : (∑ z : X, E z) (E y w) = E y w := by rw [hE.sum_eq_one]; rfl
        simpa [sum_apply] using h1
      rw [hsum_w, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), ← map_pow, Complex.coe_algebraMap]
    exact_mod_cast hinner
  have herase : ‖E y (E y w)‖ ^ 2 + ∑ z ∈ Finset.univ.erase y, ‖E z (E y w)‖ ^ 2 =
      ‖E y w‖ ^ 2 := by
    rw [Finset.add_sum_erase Finset.univ (fun z => ‖E z (E y w)‖ ^ 2) (Finset.mem_univ y),
      hnorm_sum]
  have hyy : E y (E y w) = E y w := by
    simpa [ContinuousLinearMap.mul_def] using
      DFunLike.congr_fun (hE.isStarProjection y).isIdempotentElem w
  rw [hyy] at herase
  have hsum0 : ∑ z ∈ Finset.univ.erase y, ‖E z (E y w)‖ ^ 2 = 0 := by linarith
  have hx0 : ‖E x (E y w)‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 x
      (Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ x⟩)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx0)

theorem isPVM_canonicalProj {X : Type*} [Fintype X] [DecidableEq X] :
    IsPVM (canonicalProj (X := X)) :=
  ⟨fun x => isStarProjection_pureProj (basisVec x), sum_canonicalProj X⟩

/-- A density operator on a complex Hilbert space `K`: a positive operator `0 ≤ ρ` of unit trace
`tr(ρ) = 1`. -/
def IsDensityOp (ρ : K →L[ℂ] K) : Prop :=
  0 ≤ ρ ∧ LinearMap.trace ℂ K ρ.toLinearMap = 1

theorem isDensityOp_def (ρ : K →L[ℂ] K) :
    IsDensityOp ρ ↔ 0 ≤ ρ ∧ LinearMap.trace ℂ K ρ.toLinearMap = 1 := Iff.rfl

@[simp]
theorem isDensityOp_iff (ρ : K →L[ℂ] K) :
    IsDensityOp ρ ↔ 0 ≤ ρ ∧ LinearMap.trace ℂ K ρ.toLinearMap = 1 := Iff.rfl

theorem IsDensityOp.nonneg {ρ : K →L[ℂ] K} (hρ : IsDensityOp ρ) :
    0 ≤ ρ := hρ.1

theorem IsDensityOp.trace_eq_one {ρ : K →L[ℂ] K} (hρ : IsDensityOp ρ) :
    LinearMap.trace ℂ K ρ.toLinearMap = 1 := hρ.2

theorem isDensityOp_maxMixedState (X : Type*) [Fintype X] [Nonempty X] :
    IsDensityOp (maxMixedState X) :=
  ⟨maxMixedState_nonneg X, trace_maxMixedState X⟩

/-- A pure density operator on `K`: a rank-one orthogonal projection `P_φ` for a unit vector
`φ ∈ K` (`‖φ‖ = 1`). -/
def IsPureDensityOp (ρ : K →L[ℂ] K) : Prop :=
  ∃ φ : K, ‖φ‖ = 1 ∧ ρ = pureProj φ

theorem isPureDensityOp_def (ρ : K →L[ℂ] K) :
    IsPureDensityOp ρ ↔ ∃ φ : K, ‖φ‖ = 1 ∧ ρ = pureProj φ := Iff.rfl

@[simp]
theorem isPureDensityOp_iff (ρ : K →L[ℂ] K) :
    IsPureDensityOp ρ ↔ ∃ φ : K, ‖φ‖ = 1 ∧ ρ = pureProj φ := Iff.rfl

theorem isPureDensityOp_pureProj {φ : K} (hφ : ‖φ‖ = 1) :
    IsPureDensityOp (pureProj φ) := ⟨φ, hφ, rfl⟩

theorem IsPureDensityOp.isDensityOp [CompleteSpace K] [FiniteDimensional ℂ K] {ρ : K →L[ℂ] K}
    (hρ : IsPureDensityOp ρ) : IsDensityOp ρ := by
  obtain ⟨φ, hφ, rfl⟩ := hρ
  exact ⟨pureProj_nonneg φ, trace_pureProj (norm_ne_zero_iff.mp (by rw [hφ]; exact one_ne_zero))⟩

private lemma trace_comp_nonneg_of_nonneg [FiniteDimensional ℂ K] {A B : K →L[ℂ] K}
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ LinearMap.trace ℂ K (A ∘L B).toLinearMap := by
  have hApos : A.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
  have hBpos : B.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hB
  let b := hBpos.toLinearMap.isSymmetric.eigenvectorBasis (rfl : Module.finrank ℂ K = _)
  rw [LinearMap.trace_eq_sum_inner (A ∘L B).toLinearMap b]
  refine Finset.sum_nonneg fun i _ => ?_
  have hev_eq : (B : K →ₗ[ℂ] K) (b i) =
      (hBpos.toLinearMap.isSymmetric.eigenvalues rfl i : ℂ) • b i :=
    hBpos.toLinearMap.isSymmetric.apply_eigenvectorBasis rfl i
  have hcast : (0 : ℂ) ≤ (hBpos.toLinearMap.isSymmetric.eigenvalues rfl i : ℂ) := by
    exact_mod_cast hBpos.toLinearMap.nonneg_eigenvalues rfl i
  change 0 ≤ ⟪b i, A ((B : K →ₗ[ℂ] K) (b i))⟫_ℂ
  rw [hev_eq, map_smul, inner_smul_right]
  exact mul_nonneg hcast (hApos.inner_nonneg_right (b i))

private lemma ketBra_self_nonneg (u : K) : 0 ≤ ketBra u u := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · simp only [ContinuousLinearMap.coe_coe, ketBra_apply, inner_smul_left, inner_smul_right,
      inner_conj_symm]; ring
  · simp only [ketBra_apply, inner_smul_left, RCLike.conj_mul]
    rw [← map_pow, Complex.coe_algebraMap]
    exact_mod_cast sq_nonneg ‖⟪u, x⟫_ℂ‖

private lemma sum_ketBra_basis_apply
    (b : OrthonormalBasis (Fin (Module.finrank ℂ K)) ℂ K) (u v w : K) :
    (∑ i, ∑ j, (⟪b j, u⟫_ℂ * ⟪v, b i⟫_ℂ) • ketBra (b j) (b i)) w = ketBra u v w := by
  simp only [sum_apply, smul_apply, ketBra_apply, smul_smul]
  have hw : w = ∑ i, ⟪b i, w⟫_ℂ • b i := by
    simpa only [b.repr_apply_apply] using (b.sum_repr w).symm
  have h1 : ∀ j, (∑ i, (⟪b j, u⟫_ℂ * ⟪v, b i⟫_ℂ * ⟪b i, w⟫_ℂ) • b j) =
      (⟪b j, u⟫_ℂ * ⟪v, w⟫_ℂ) • b j := by
    intro j
    rw [← Finset.sum_smul]
    congr 1
    have hvw : ⟪v, w⟫_ℂ = ∑ i, ⟪v, b i⟫_ℂ * ⟪b i, w⟫_ℂ := by
      conv_lhs => rw [hw]
      simp only [inner_sum, inner_smul_right]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hvw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hu : ∑ j, ⟪b j, u⟫_ℂ • b j = u := by simpa only [b.repr_apply_apply] using b.sum_repr u
  rw [Finset.sum_comm]
  simp_rw [h1]
  calc
    ∑ j, (⟪b j, u⟫_ℂ * ⟪v, w⟫_ℂ) • b j
        = ∑ j, ⟪v, w⟫_ℂ • (⟪b j, u⟫_ℂ • b j) :=
          Finset.sum_congr rfl fun j _ => by rw [mul_comm, mul_smul]
    _ = ⟪v, w⟫_ℂ • ∑ j, ⟪b j, u⟫_ℂ • b j := (Finset.smul_sum).symm
    _ = ⟪v, w⟫_ℂ • u := by rw [hu]

private lemma operator_eq_sum_ketBra
    (b : OrthonormalBasis (Fin (Module.finrank ℂ K)) ℂ K) (A : K →L[ℂ] K) :
    A = ∑ i, ∑ j, ⟪b i, A (b j)⟫_ℂ • ketBra (b i) (b j) := by
  ext w
  simp only [sum_apply, smul_apply, ketBra_apply, smul_smul]
  have hw : w = ∑ j, ⟪b j, w⟫_ℂ • b j := by
    simpa only [b.repr_apply_apply] using (b.sum_repr w).symm
  have h1 : ∀ i, (∑ j, (⟪b i, A (b j)⟫_ℂ * ⟪b j, w⟫_ℂ) • b i) = ⟪b i, A w⟫_ℂ • b i := by
    intro i
    rw [← Finset.sum_smul]
    congr 1
    conv_rhs => rw [hw]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hAw : ∑ i, ⟪b i, A w⟫_ℂ • b i = A w := by
    simpa only [b.repr_apply_apply] using b.sum_repr (A w)
  simp_rw [h1, hAw]

/-- The continuous linear functional `A ↦ tr(ρ A)` on `B(K)`. -/
noncomputable def traceFunctional [FiniteDimensional ℂ K] (ρ : K →L[ℂ] K) :
    (K →L[ℂ] K) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => LinearMap.trace ℂ K (ρ ∘L A).toLinearMap
      map_add' := fun A B => by
        rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.toLinearMap_add, map_add]
      map_smul' := fun c A => by
        rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.toLinearMap_smul, map_smul,
          RingHom.id_apply] }

/-- The Riesz density operator `ρ_ω` on `K` representing a linear functional
`ω : WeakDual ℂ B(K)`. -/
noncomputable def rieszDensityOp [FiniteDimensional ℂ K]
    (ω : WeakDual ℂ (K →L[ℂ] K)) : K →L[ℂ] K :=
  let b := stdOrthonormalBasis ℂ K
  ∑ i, ∑ j, ω (ketBra (b j) (b i)) • ketBra (b i) (b j)

private lemma inner_rieszDensityOp [FiniteDimensional ℂ K]
    (ω : WeakDual ℂ (K →L[ℂ] K)) (u v : K) :
    ⟪v, rieszDensityOp ω u⟫_ℂ = ω (ketBra u v) := by
  let b := stdOrthonormalBasis ℂ K
  change ⟪v, (∑ i, ∑ j, ω (ketBra (b j) (b i)) • ketBra (b i) (b j)) u⟫_ℂ = ω (ketBra u v)
  simp only [sum_apply, smul_apply, ketBra_apply, inner_sum, inner_smul_right]
  have hω : ω (ketBra u v) =
      ω (∑ i, ∑ j, (⟪b j, u⟫_ℂ * ⟪v, b i⟫_ℂ) • ketBra (b j) (b i)) := by
    congr 1; ext w; exact (sum_ketBra_basis_apply b u v w).symm
  rw [hω, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]; ring

theorem traceFunctional_rieszDensityOp [FiniteDimensional ℂ K]
    (ω : WeakDual ℂ (K →L[ℂ] K)) :
    traceFunctional (rieszDensityOp ω) = ω := by
  ext A
  let b := stdOrthonormalBasis ℂ K
  have hA := operator_eq_sum_ketBra b A
  calc
    traceFunctional (rieszDensityOp ω) A
        = traceFunctional (rieszDensityOp ω)
            (∑ i, ∑ j, ⟪b i, A (b j)⟫_ℂ • ketBra (b i) (b j)) := by nth_rw 1 [hA]
    _ = ∑ i, ∑ j, ⟪b i, A (b j)⟫_ℂ *
          traceFunctional (rieszDensityOp ω) (ketBra (b i) (b j)) := by
          simp only [map_sum, map_smul, smul_eq_mul]
    _ = ∑ i, ∑ j, ⟪b i, A (b j)⟫_ℂ * ω (ketBra (b i) (b j)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          congr 1
          change LinearMap.trace ℂ K (rieszDensityOp ω ∘L ketBra (b i) (b j)).toLinearMap =
            ω (ketBra (b i) (b j))
          rw [trace_mul_ketBra, inner_rieszDensityOp]
    _ = ω A := by
          nth_rw 2 [hA]
          simp only [map_sum, map_smul, smul_eq_mul]

variable (K) in
/-- The trace-duality Riesz bijection identifying density operators `ρ` on a finite-dimensional
complex Hilbert space `K` with states `ω ∈ TauCeti.stateSpace (K →L[ℂ] K)` via
`ω(A) = tr(ρ A)`. -/
noncomputable def densityOpEquivStateSpace [CompleteSpace K] [FiniteDimensional ℂ K] :
    { ρ : K →L[ℂ] K // IsDensityOp ρ } ≃ TauCeti.stateSpace (K →L[ℂ] K) where
  toFun ρ :=
    ⟨StrongDual.toWeakDual (traceFunctional ρ.1), by
      rw [TauCeti.mem_stateSpace_iff_map_one]
      refine ⟨fun A hA => ?_, ?_⟩
      · change 0 ≤ LinearMap.trace ℂ K (ρ.1 ∘L A).toLinearMap
        exact trace_comp_nonneg_of_nonneg ρ.2.1 hA
      · have h1 : (ρ.1 ∘L (1 : K →L[ℂ] K)) = ρ.1 := by ext v; rfl
        change LinearMap.trace ℂ K (ρ.1 ∘L (1 : K →L[ℂ] K)).toLinearMap = 1
        rw [h1]; exact ρ.2.2⟩
  invFun ω :=
    ⟨rieszDensityOp ω.1, by
      have hpos : 0 ≤ rieszDensityOp ω.1 := by
        rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
        intro u
        have hωu : 0 ≤ ω.1 (ketBra u u) :=
          TauCeti.map_nonneg_of_mem_stateSpace ω.2 (ketBra_self_nonneg u)
        have hinner : 0 ≤ ⟪u, rieszDensityOp ω.1 u⟫_ℂ := by rwa [inner_rieszDensityOp]
        have hre_eq : ((⟪u, rieszDensityOp ω.1 u⟫_ℂ).re : ℂ) = ⟪u, rieszDensityOp ω.1 u⟫_ℂ :=
          Complex.ext rfl (Complex.le_def.mp hinner).2
        have hconj : ⟪rieszDensityOp ω.1 u, u⟫_ℂ = ⟪u, rieszDensityOp ω.1 u⟫_ℂ := by
          rw [← inner_conj_symm]
          exact RCLike.conj_eq_iff_re.mpr hre_eq
        rw [hconj]
        exact ⟨hre_eq, (Complex.le_def.mp hinner).1⟩
      have htr : LinearMap.trace ℂ K (rieszDensityOp ω.1).toLinearMap = 1 := by
        have h1 : traceFunctional (rieszDensityOp ω.1) 1 = ω.1 1 :=
          DFunLike.congr_fun (traceFunctional_rieszDensityOp ω.1) 1
        have hcomp : (rieszDensityOp ω.1 ∘L (1 : K →L[ℂ] K)) = rieszDensityOp ω.1 := by
          ext v; rfl
        change LinearMap.trace ℂ K (rieszDensityOp ω.1 ∘L (1 : K →L[ℂ] K)).toLinearMap = ω.1 1 at h1
        rw [hcomp] at h1
        exact h1.trans (TauCeti.map_one_of_mem_stateSpace ω.2)
      exact ⟨hpos, htr⟩⟩
  left_inv ρ := by
    ext v; apply ext_inner_left ℂ; intro u
    rw [inner_rieszDensityOp]
    change LinearMap.trace ℂ K (ρ.1 ∘L ketBra v u).toLinearMap = ⟪u, ρ.1 v⟫_ℂ
    exact trace_mul_ketBra ρ.1 v u
  right_inv ω :=
    Subtype.ext (DFunLike.ext _ _ fun A =>
      DFunLike.congr_fun (traceFunctional_rieszDensityOp ω.1) A)

variable (K) in
@[simp]
theorem densityOpEquivStateSpace_apply [CompleteSpace K] [FiniteDimensional ℂ K]
    (ρ : { ρ : K →L[ℂ] K // IsDensityOp ρ }) (A : K →L[ℂ] K) :
    (densityOpEquivStateSpace K ρ).1 A = LinearMap.trace ℂ K (ρ.1 ∘L A).toLinearMap := by
  unfold densityOpEquivStateSpace traceFunctional; rfl

/-- The Born rule probability `p^E_ρ(x) = Re tr(E(x) ρ)` of obtaining outcome `x` when measuring
POVM `E` in state `ρ`. -/
noncomputable def bornProb {X : Type*}
    (E : X → (K →L[ℂ] K)) (ρ : K →L[ℂ] K) (x : X) : ℝ :=
  RCLike.re (LinearMap.trace ℂ K (E x ∘L ρ).toLinearMap)

theorem bornProb_def {X : Type*}
    (E : X → (K →L[ℂ] K)) (ρ : K →L[ℂ] K) (x : X) :
    bornProb E ρ x = RCLike.re (LinearMap.trace ℂ K (E x ∘L ρ).toLinearMap) := by
  unfold bornProb; rfl

theorem bornProb_nonneg {X : Type*} [Fintype X] [FiniteDimensional ℂ K]
    {E : X → (K →L[ℂ] K)} {ρ : K →L[ℂ] K}
    (hE : IsPOVM E) (hρ : IsDensityOp ρ) (x : X) :
    0 ≤ bornProb E ρ x :=
  (Complex.le_def.mp (trace_comp_nonneg_of_nonneg (hE.nonneg x) hρ.1)).1

theorem sum_bornProb {X : Type*} [Fintype X]
    {E : X → (K →L[ℂ] K)} {ρ : K →L[ℂ] K}
    (hE : IsPOVM E) (hρ : IsDensityOp ρ) :
    ∑ x : X, bornProb E ρ x = 1 := by
  simp only [bornProb]
  rw [← map_sum, ← map_sum]
  have hsum : (∑ x : X, (E x ∘L ρ).toLinearMap) = ρ.toLinearMap := by
    have hcomp : (∑ x : X, E x ∘L ρ) = (∑ x : X, E x) ∘L ρ := by ext v; simp
    have hone : (1 : K →L[ℂ] K) ∘L ρ = ρ := by ext v; rfl
    rw [← ContinuousLinearMap.toLinearMap_sum, hcomp, hE.sum_eq_one, hone]
  rw [hsum, hρ.2]; simp

theorem bornProb_le_one {X : Type*} [Fintype X] [FiniteDimensional ℂ K]
    {E : X → (K →L[ℂ] K)} {ρ : K →L[ℂ] K}
    (hE : IsPOVM E) (hρ : IsDensityOp ρ) (x : X) :
    bornProb E ρ x ≤ 1 := by
  classical
  have hsum : bornProb E ρ x + ∑ y ∈ Finset.univ.erase x, bornProb E ρ y = 1 := by
    rw [Finset.add_sum_erase Finset.univ (bornProb E ρ) (Finset.mem_univ x), sum_bornProb hE hρ]
  have hrest : 0 ≤ ∑ y ∈ Finset.univ.erase x, bornProb E ρ y :=
    Finset.sum_nonneg fun y _ => bornProb_nonneg hE hρ y
  linarith

theorem bornProb_pureProj [FiniteDimensional ℂ K] {X : Type*}
    (E : X → (K →L[ℂ] K)) {φ : K} (hφ : ‖φ‖ = 1) (x : X) :
    bornProb E (pureProj φ) x = RCLike.re ⟪φ, E x φ⟫_ℂ := by
  rw [bornProb_def, trace_mul_pureProj (E x) hφ]

/-- A POVM `E : X → B(K)` satisfies the norm-1 property if `‖E(x)‖ = 1` whenever `E(x) ≠ 0`. -/
def HasNormOneProperty {X : Type*} (E : X → (K →L[ℂ] K)) : Prop :=
  ∀ x : X, E x ≠ 0 → ‖E x‖ = 1

theorem hasNormOneProperty_def {X : Type*} (E : X → (K →L[ℂ] K)) :
    HasNormOneProperty E ↔ ∀ x : X, E x ≠ 0 → ‖E x‖ = 1 := Iff.rfl

@[simp]
theorem hasNormOneProperty_iff {X : Type*} (E : X → (K →L[ℂ] K)) :
    HasNormOneProperty E ↔ ∀ x : X, E x ≠ 0 → ‖E x‖ = 1 := Iff.rfl

theorem IsPVM.hasNormOneProperty [CompleteSpace K] {X : Type*} [Fintype X]
    {E : X → (K →L[ℂ] K)} (hE : IsPVM E) :
    HasNormOneProperty E := by
  intro x hx
  have hproj := hE.isStarProjection x
  have hsq : ‖E x‖ * ‖E x‖ = ‖E x‖ := by
    calc
      ‖E x‖ * ‖E x‖ = ‖star (E x) * E x‖ := (CStarRing.norm_star_mul_self).symm
      _ = ‖E x * E x‖ := by rw [hproj.isSelfAdjoint.star_eq]
      _ = ‖E x‖ := by rw [hproj.isIdempotentElem]
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) (by linarith)

private lemma exists_ne_zero_apply_eq_zero_of_not_isUnit [FiniteDimensional ℂ K]
    {T : K →L[ℂ] K} (hT : ¬ IsUnit T) :
    ∃ φ : K, φ ≠ 0 ∧ T φ = 0 := by
  by_contra h
  push Not at h
  have hinj : Function.Injective T.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro φ hφ
    by_contra hφ0
    exact h φ hφ0 hφ
  have hsurj : Function.Surjective T.toLinearMap := LinearMap.injective_iff_surjective.mp hinj
  let e : K ≃ₗ[ℂ] K := LinearEquiv.ofBijective T.toLinearMap ⟨hinj, hsurj⟩
  let S : K →L[ℂ] K := e.symm.toLinearMap.toContinuousLinearMap
  exact hT ⟨⟨T, S, by ext v; exact e.apply_symm_apply v, by ext v; exact e.symm_apply_apply v⟩, rfl⟩

/-- For a finite POVM `E : X → B(K)` on a finite-dimensional complex Hilbert space `K`, the
following are equivalent:
1. `E` satisfies the norm-1 property (`‖E(x)‖ = 1` whenever `E(x) ≠ 0`);
2. For each `x` with `E(x) ≠ 0`, there exists a density operator `ρ` localised at `x`
   (`p^E_ρ(x) = 1`);
3. For each `x` with `E(x) ≠ 0`, there exists a pure state `P_φ` (`‖φ‖ = 1`) localised at `x`
   (`p^E_φ(x) = 1`). -/
theorem normOneProperty_tfae [CompleteSpace K] {X : Type*} [Fintype X] [FiniteDimensional ℂ K]
    {E : X → (K →L[ℂ] K)} (hE : IsPOVM E) :
    [HasNormOneProperty E,
      ∀ x : X, E x ≠ 0 → ∃ ρ : K →L[ℂ] K, IsDensityOp ρ ∧ bornProb E ρ x = 1,
      ∀ x : X, E x ≠ 0 → ∃ φ : K, ‖φ‖ = 1 ∧ bornProb E (pureProj φ) x = 1].TFAE := by
  tfae_have 3 → 2 := fun h3 x hx =>
    let ⟨φ, hφ, hprob⟩ := h3 x hx
    ⟨pureProj φ, (isPureDensityOp_pureProj hφ).isDensityOp, hprob⟩
  tfae_have 2 → 1 := by
    intro h2 x hx
    obtain ⟨ρ, hρ, hprob⟩ := h2 x hx
    have hge1 : 1 ≤ ‖E x‖ := by
      have hpos : 0 ≤ algebraMap ℝ (K →L[ℂ] K) ‖E x‖ - E x :=
        sub_nonneg.mpr (hE.nonneg x).isSelfAdjoint.le_algebraMap_norm_self
      have hre : 0 ≤ RCLike.re (LinearMap.trace ℂ K
          ((algebraMap ℝ (K →L[ℂ] K) ‖E x‖ - E x) ∘L ρ).toLinearMap) :=
        (Complex.le_def.mp (trace_comp_nonneg_of_nonneg hpos hρ.1)).1
      have halg : (algebraMap ℝ (K →L[ℂ] K) ‖E x‖ - E x) ∘L ρ =
          (‖E x‖ : ℂ) • ρ - E x ∘L ρ := by
        ext v; simp [Algebra.algebraMap_eq_smul_one]
      rw [halg, ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_smul,
        map_sub, map_smul, hρ.2, smul_eq_mul, mul_one, map_sub] at hre
      have hre_norm : RCLike.re (‖E x‖ : ℂ) = ‖E x‖ := Complex.ofReal_re _
      rw [hre_norm, ← bornProb_def, hprob] at hre
      linarith
    exact le_antisymm (hE.opNorm_le_one x) hge1
  tfae_have 1 → 3 := by
    intro h1 x hx
    have hnontriv : Nontrivial (K →L[ℂ] K) := nontrivial_of_ne (E x) 0 hx
    have hspec : (1 : ℝ) ∈ spectrum ℝ (E x) := by
      rw [← h1 x hx]
      exact CStarAlgebra.norm_mem_spectrum_of_nonneg (E x) (hE.nonneg x)
    obtain ⟨φ, hφ0, hfix⟩ := exists_ne_zero_apply_eq_zero_of_not_isUnit
      (by simpa [spectrum.mem_iff] using hspec)
    have hExφ : E x φ = φ := (sub_eq_zero.mp hfix).symm
    let ψ : K := ((‖φ‖ : ℝ)⁻¹ : ℂ) • φ
    have hψ : ‖ψ‖ = 1 := by simp [ψ, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hφ0)]
    refine ⟨ψ, hψ, ?_⟩
    rw [bornProb_pureProj E hψ x]
    have hExψ : E x ψ = ψ := by simp [ψ, map_smul, hExφ]
    rw [hExψ, inner_self_eq_norm_sq_to_K, hψ]
    simp
  tfae_finish

/-- For any finite PVM `Q : X → B(K)` on a finite-dimensional complex Hilbert space `K` and any
outcome `x` with `Q x ≠ 0`, there exists a unit vector `φ` in the range of `Q x` (`Q x φ = φ`)
whose pure state `P_φ` is localised at `x` (`p^Q_φ(x) = 1`). -/
theorem IsPVM.exists_pureState_bornProb_eq_one [CompleteSpace K] {X : Type*} [Fintype X]
    [FiniteDimensional ℂ K] {Q : X → (K →L[ℂ] K)} (hQ : IsPVM Q) {x : X} (hx : Q x ≠ 0) :
    ∃ φ : K, ‖φ‖ = 1 ∧ Q x φ = φ ∧ bornProb Q (pureProj φ) x = 1 := by
  have hex : ∃ w : K, Q x w ≠ 0 := by
    by_contra h; push Not at h; exact hx (ContinuousLinearMap.ext h)
  obtain ⟨w, hw⟩ := hex
  let v : K := Q x w
  have hQv : Q x v = v := by
    simpa [ContinuousLinearMap.mul_def, v] using
      DFunLike.congr_fun (hQ.isStarProjection x).isIdempotentElem w
  let φ : K := ((‖v‖ : ℝ)⁻¹ : ℂ) • v
  have hv0 : v ≠ 0 := hw
  have hφ : ‖φ‖ = 1 := by simp [φ, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  have hQφ : Q x φ = φ := by simp [φ, map_smul, hQv]
  refine ⟨φ, hφ, hQφ, ?_⟩
  rw [bornProb_pureProj Q hφ x, hQφ, inner_self_eq_norm_sq_to_K, hφ]
  simp

end HilbertSpacePOVMs

/-- Born-rule probability of the canonical PVM `P` on a pure state `P_φ` (`‖φ‖ = 1`) is
`|φ(x)|² = ‖φ(x)‖²`. -/
theorem bornProb_canonicalProj_pureProj {X : Type*} [Fintype X] [DecidableEq X]
    {φ : l2Space X} (hφ : ‖φ‖ = 1) (x : X) :
    bornProb canonicalProj (pureProj φ) x = ‖φ x‖ ^ 2 := by
  rw [bornProb_pureProj canonicalProj hφ x, canonicalProj_apply, inner_smul_right,
    inner_basisVec_right, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact Complex.ofReal_re (‖φ x‖ ^ 2)

/-- For any `G`-invariant density operator `ρ` on `L²(X)` (under a transitive `G`-action), the
Born-rule probability distribution of the canonical PVM `P` is uniform:
`p^P_ρ(x) = 1 / |X|`. -/
theorem bornProb_canonicalProj_of_invariant {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] [Fintype X] [DecidableEq X]
    {ρ : l2Space X →L[ℂ] l2Space X} (hρ : IsDensityOp ρ)
    (hinv : ρ ∈ invariantSubalgebra (frameRep (G := G) (X := X)) ⊤) (x : X) :
    bornProb canonicalProj ρ x = (Fintype.card X : ℝ)⁻¹ := by
  have hconst : ∀ y : X, bornProb canonicalProj ρ y = bornProb canonicalProj ρ x := by
    intro y
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
    rw [bornProb_def, bornProb_def]
    congr 1
    have hcov : canonicalProj (g • x) =
        (frameRep g).1 * canonicalProj x * star (frameRep g).1 :=
      (covariant_canonicalProj g x).symm
    have hstar : star (frameRep g).1 * ρ = ρ * star (frameRep g).1 := by
      have hc : (frameRep g⁻¹).1 * ρ = ρ * (frameRep g⁻¹).1 :=
        (mem_invariantSubalgebra_iff_commute.mp hinv g⁻¹ trivial).eq
      simpa [star_frameRep] using hc
    have hmul : (frameRep g).1 * canonicalProj x * star (frameRep g).1 * ρ =
        (frameRep g).1 * (canonicalProj x * ρ) * star (frameRep g).1 := by
      calc
        (frameRep g).1 * canonicalProj x * star (frameRep g).1 * ρ
            = (frameRep g).1 * canonicalProj x * (star (frameRep g).1 * ρ) := by
              simp only [mul_assoc]
        _ = (frameRep g).1 * canonicalProj x * (ρ * star (frameRep g).1) := by rw [hstar]
        _ = (frameRep g).1 * (canonicalProj x * ρ) * star (frameRep g).1 := by
              simp only [mul_assoc]
    change LinearMap.trace ℂ (l2Space X) (canonicalProj (g • x) * ρ).toLinearMap =
      LinearMap.trace ℂ (l2Space X) (canonicalProj x * ρ).toLinearMap
    rw [hcov, hmul, ContinuousLinearMap.toLinearMap_mul, ContinuousLinearMap.toLinearMap_mul,
      LinearMap.trace_mul_cycle, ← ContinuousLinearMap.toLinearMap_mul,
      Unitary.coe_star_mul_self, ContinuousLinearMap.toLinearMap_one, Module.End.one_eq_id,
      Module.End.mul_eq_comp, LinearMap.id_comp]
  have hsum : ∑ y : X, bornProb canonicalProj ρ y = 1 :=
    sum_bornProb isPVM_canonicalProj.isPOVM hρ
  simp_rw [hconst] at hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hne : (Fintype.card X : ℝ) ≠ 0 := by
    exact_mod_cast (@Fintype.card_ne_zero X _ ⟨x⟩)
  exact mul_left_cancel₀ hne (hsum.trans (mul_inv_cancel₀ hne).symm)

/-- For any `G`-invariant pure state `P_φ` (`‖φ‖ = 1`), the Born-rule distribution of the
canonical PVM `P` coincides with that of the maximally mixed state `n⁻¹ • 𝕀`. -/
theorem bornProb_canonicalProj_pureProj_eq_maxMixedState {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] [Fintype X] [DecidableEq X]
    {φ : l2Space X} (hφ : ‖φ‖ = 1)
    (hinv : pureProj φ ∈ invariantSubalgebra (frameRep (G := G) (X := X)) ⊤) :
    bornProb canonicalProj (pureProj φ) = bornProb canonicalProj (maxMixedState X) := by
  ext x
  have : Nonempty X := ⟨x⟩
  rw [bornProb_canonicalProj_of_invariant (isPureDensityOp_pureProj hφ).isDensityOp hinv x,
    bornProb_canonicalProj_of_invariant (isDensityOp_maxMixedState X)
      (maxMixedState_mem_invariantSubalgebra G X ⊤) x]

end StatesPOVMsAndProposition1

end Papers.arxiv_2302_05354
