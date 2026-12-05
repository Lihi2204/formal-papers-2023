module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Wong, "Edge modes, extended TQFT,
   and measurement based quantum computation", arXiv:2312.00605 (v1),
   https://arxiv.org/abs/2312.00605v1, DOI: https://doi.org/10.1007/JHEP06(2025)205. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Cobordism.HomotopyFieldTheory.TwistedFrobeniusCoproduct
public import PaperLib.RepresentationTheory.ProjectiveRepresentation.Abelian
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2312_00605.OpenClosedMPS
public import Papers.arxiv_2312_00605.TuraevAlgebra

/-!
# Section 5.1: Factorization via the Co-product and Lattice MPS Encoding

Formalization of Section 5.1 (`sec:local`, "Factorization via the co-product") of Gabriel Wong's
*"Edge modes, extended TQFT, and measurement based quantum computation"* (`arXiv:2312.00605v1`)
under standard Lean axioms:
1. **General-group isometric coproduct (`G`, `b`)**:
   - Normalized coproduct formulas `coproduct_capKet` (Eq. 1034), the e-brane shrinkability axiom
     `ebraneaxiom_coproduct` / `ebraneaxiom_mul_coproduct` (Eq. 1046), and matrix-coefficient
     contraction `coproduct_dualTensorMatrixCoeff_tmul` (Eq. 1057).
   - Euclidean Hilbert structure `tensorChainBasisEquiv` / `tensorChainInner` on the $(n+1)$-site
     chain `tensorChain ℂ G b n`.
   - The isometric discretization map `encodingMap b n = √|G|^n • iterCoproduct ℂ G b n`
     (`encodingLinearIsometry`), proving `i† i = 1` (`encodingMap_isometry`), shrinkability
     (`iterMul_comp_encodingMap`), and bulk bond-gauge invariance (`bondGaugeOp_comp_encodingMap`).
2. **`KleinFour` chain & circle MPS discretization (Eq. 1079–1091)**:
   - Chain cluster states `kleinChainAState N i j` and the matrix-product expansion
     `kleinChainAState_eq_sum_prod` (Eq. 1079 & Eq. 1085).
   - Periodic circle flux states `kleinChainFluxState N g`, the discretization theorem
     `kleinChainFluxState_eq_encodingMap` (Eq. 1091, Fig. `encode.pdf`), `kleinChainFluxState_one`,
     orthonormality `kleinChainFluxState_inner`, and bulk bond-gauge invariance
     `kleinChainAState_bondGaugeOp`.
-/

public section

namespace Papers.arxiv_2312_00605

open scoped TensorProduct Matrix InnerProductSpace

/-! ### General-Group Isometric Coproduct and Chain Hilbert Space -/

section GeneralEncoding
open TauCeti TauCeti.TwistedMonoidAlgebra PaperLib PaperLib.TwistedMonoidAlgebra

section BasisDefs
variable {G : Type*} [Group G] (b : G → G → ℂˣ) [IsFactorSet b]

/-- Product `Module.Basis` on the $(n+1)$-site tensor chain `tensorChain ℂ G b n` indexed by
group configurations `Fin (n + 1) → G`. -/
noncomputable def tensorChainBasis :
    ∀ (n : ℕ), Module.Basis (Fin (n + 1) → G) ℂ (tensorChain ℂ G b n)
  | 0 => (basis ℂ G b).reindex (Equiv.funUnique (Fin 1) G).symm
  | n + 1 => ((basis ℂ G b).tensorProduct (tensorChainBasis n)).reindex
      (Fin.consEquiv (fun _ : Fin (n + 2) ↦ G))

@[simp] theorem tensorChainBasis_apply :
    ∀ (n : ℕ) (gs : Fin (n + 1) → G),
      tensorChainBasis b n gs = pureTensorChain ℂ G b n (fun i ↦ of (gs i))
  | 0, gs => by
    rw [tensorChainBasis, Module.Basis.reindex_apply, Equiv.symm_symm, Equiv.funUnique_apply,
      basis_apply, pureTensorChain_zero]
    exact congrArg of (congrArg gs (Fin.ext (by omega)))
  | n + 1, gs => by
    rw [tensorChainBasis, Module.Basis.reindex_apply, Fin.consEquiv_symm_apply,
      Module.Basis.tensorProduct_apply, basis_apply, tensorChainBasis_apply,
      pureTensorChain_succ]
    rfl

end BasisDefs

section FintypeEncoding
variable {G : Type*} [Group G] [Fintype G] (b : G → G → ℂˣ) [IsFactorSet b]

/-- Canonical `ℂ`-linear identification between `tensorChain ℂ G b n` and
`EuclideanSpace ℂ (Fin (n + 1) → G)` sending pure basis chains to standard basis kets. -/
noncomputable def tensorChainBasisEquiv (n : ℕ) :
    tensorChain ℂ G b n ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (n + 1) → G) :=
  (tensorChainBasis b n).equivFun.trans
    (WithLp.linearEquiv 2 ℂ ((Fin (n + 1) → G) → ℂ)).symm

theorem tensorChainBasisEquiv_def (n : ℕ) :
    tensorChainBasisEquiv b n =
      (tensorChainBasis b n).equivFun.trans
        (WithLp.linearEquiv 2 ℂ ((Fin (n + 1) → G) → ℂ)).symm := by
  rfl

@[simp] theorem tensorChainBasisEquiv_apply (n : ℕ) (x : tensorChain ℂ G b n)
    (gs : Fin (n + 1) → G) :
    (tensorChainBasisEquiv b n x).ofLp gs = (tensorChainBasis b n).repr x gs := by
  rw [tensorChainBasisEquiv_def, LinearEquiv.trans_apply, WithLp.linearEquiv_symm_apply,
    WithLp.ofLp_toLp, Module.Basis.equivFun_apply]
  rfl

@[simp] theorem tensorChainBasisEquiv_pureTensorChain [DecidableEq G] (n : ℕ)
    (gs : Fin (n + 1) → G) :
    tensorChainBasisEquiv b n (pureTensorChain ℂ G b n (fun i ↦ of (gs i))) =
      EuclideanSpace.single gs 1 := by
  ext gs'
  rw [tensorChainBasisEquiv_apply, ← tensorChainBasis_apply, Module.Basis.repr_self,
    Finsupp.single_apply, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
  exact ite_congr (propext eq_comm) (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp] theorem tensorChainBasisEquiv_symm_single [DecidableEq G] (n : ℕ)
    (gs : Fin (n + 1) → G) :
    (tensorChainBasisEquiv b n).symm (EuclideanSpace.single gs 1) =
      pureTensorChain ℂ G b n (fun i ↦ of (gs i)) := by
  apply (tensorChainBasisEquiv b n).injective
  simp

/-- Hermitian inner product on the $(n+1)$-site lattice Hilbert space `tensorChain ℂ G b n`. -/
noncomputable def tensorChainInner (n : ℕ) (x y : tensorChain ℂ G b n) : ℂ :=
  ⟪tensorChainBasisEquiv b n x, tensorChainBasisEquiv b n y⟫_ℂ

theorem tensorChainInner_def (n : ℕ) (x y : tensorChain ℂ G b n) :
    tensorChainInner b n x y =
      ⟪tensorChainBasisEquiv b n x, tensorChainBasisEquiv b n y⟫_ℂ := by
  rfl

theorem tensorChainInner_add_left (n : ℕ) (x₁ x₂ y : tensorChain ℂ G b n) :
    tensorChainInner b n (x₁ + x₂) y =
      tensorChainInner b n x₁ y + tensorChainInner b n x₂ y := by
  simp [tensorChainInner_def, map_add, inner_add_left]

theorem tensorChainInner_add_right (n : ℕ) (x y₁ y₂ : tensorChain ℂ G b n) :
    tensorChainInner b n x (y₁ + y₂) =
      tensorChainInner b n x y₁ + tensorChainInner b n x y₂ := by
  simp [tensorChainInner_def, map_add, inner_add_right]

theorem tensorChainInner_smul_left (n : ℕ) (c : ℂ) (x y : tensorChain ℂ G b n) :
    tensorChainInner b n (c • x) y = starRingEnd ℂ c * tensorChainInner b n x y := by
  simp [tensorChainInner_def, map_smul, inner_smul_left]

theorem tensorChainInner_smul_right (n : ℕ) (c : ℂ) (x y : tensorChain ℂ G b n) :
    tensorChainInner b n x (c • y) = c * tensorChainInner b n x y := by
  simp [tensorChainInner_def, map_smul, inner_smul_right]

theorem tensorChainInner_sum_left {ι : Type*} (n : ℕ) (s : Finset ι)
    (f : ι → tensorChain ℂ G b n) (y : tensorChain ℂ G b n) :
    tensorChainInner b n (∑ i ∈ s, f i) y = ∑ i ∈ s, tensorChainInner b n (f i) y := by
  simp [tensorChainInner_def, map_sum, sum_inner]

theorem tensorChainInner_sum_right {ι : Type*} (n : ℕ) (x : tensorChain ℂ G b n)
    (s : Finset ι) (f : ι → tensorChain ℂ G b n) :
    tensorChainInner b n x (∑ i ∈ s, f i) = ∑ i ∈ s, tensorChainInner b n x (f i) := by
  simp [tensorChainInner_def, map_sum, inner_sum]

@[simp] theorem tensorChainInner_pureTensorChain [DecidableEq G] (n : ℕ)
    (gs₁ gs₂ : Fin (n + 1) → G) :
    tensorChainInner b n (pureTensorChain ℂ G b n (fun i ↦ of (gs₁ i)))
        (pureTensorChain ℂ G b n (fun i ↦ of (gs₂ i))) =
      if gs₁ = gs₂ then 1 else 0 := by
  rw [tensorChainInner_def, tensorChainBasisEquiv_pureTensorChain,
    tensorChainBasisEquiv_pureTensorChain, PiLp.inner_apply]
  have hsingle : ∀ a c : Fin (n + 1) → G,
      (EuclideanSpace.single a (1 : ℂ)).ofLp c = if c = a then 1 else 0 := fun a c ↦ by
    rw [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
  simp_rw [hsingle]
  by_cases h : gs₁ = gs₂
  · subst h
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single gs₁]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk1 : k = gs₁
    · subst hk1; simp [h]
    · simp [hk1]

theorem tensorChainInner_zero (x y : tensorChain ℂ G b 0) :
    tensorChainInner b 0 x y = turaevInner x y := by
  rw [tensorChainInner_def, PiLp.inner_apply, turaevInner_def]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) G) _ _ fun gs ↦ ?_
  rw [tensorChainBasisEquiv_apply, tensorChainBasisEquiv_apply]
  have hrepr : ∀ z : twistedMonoidAlgebra ℂ G b,
      (tensorChainBasis b 0).repr z gs = coeff z (gs 0) := fun z ↦ by
    rw [tensorChainBasis, Module.Basis.repr_reindex, Finsupp.equivMapDomain_apply,
      Equiv.symm_symm, Equiv.funUnique_apply, ← coeff_def]
    exact congrArg (coeff z) (congrArg gs (Subsingleton.elim _ _))
  rw [hrepr x, hrepr y, RCLike.inner_apply]
  change (coeff y (gs 0)) * starRingEnd ℂ (coeff x (gs 0)) =
    starRingEnd ℂ (coeff x ((Equiv.funUnique (Fin 1) G) gs)) *
      coeff y ((Equiv.funUnique (Fin 1) G) gs)
  rw [mul_comm]
  exact congrArg₂ (· * ·)
    (congrArg (starRingEnd ℂ) (congrArg (coeff x) (congrArg gs (Subsingleton.elim _ _))))
    (congrArg (coeff y) (congrArg gs (Subsingleton.elim _ _)))

/-- Normalized coproduct formula $\Delta |g\rangle = \frac{1}{|G|} \sum_{g_1 g_2 = g}
b^{-1}(g_1, g_2) |g_1\rangle |g_2\rangle$ (Eq. 1034). -/
theorem coproduct_capKet [DecidableEq G] [Invertible (Fintype.card G : ℂ)] (g : G) :
    coproduct ℂ G b (capKet b g) = (Fintype.card G : ℂ)⁻¹ •
      ∑ p ∈ Finset.univ.filter (fun p : G × G ↦ p.1 * p.2 = g),
        (((b p.1 p.2)⁻¹ : ℂˣ) : ℂ) • (capKet b p.1 ⊗ₜ[ℂ] capKet b p.2) := by
  rw [capKet_def, coproduct_apply, rawCoproduct_of_eq_sum_filter, invOf_eq_inv]
  rfl

/-- Entanglement-boundary shrinkability axiom on the identity state: $\Delta |1\rangle$ equals
$|G|^{-1} \sum_g |g\rangle \otimes |g^*\rangle$ (Eq. 1046). -/
theorem ebraneaxiom_coproduct [Invertible (Fintype.card G : ℂ)] :
    coproduct ℂ G b (capKet b 1) = (Fintype.card G : ℂ)⁻¹ • dualCopair b := by
  rw [capKet_one, coproduct_apply, rawCoproduct_one, invOf_eq_inv, casimirElem_def]
  rfl

/-- Shrinkability identity $\mu(\Delta(|1\rangle)) = |1\rangle$ (Eq. 1042, 1046). -/
theorem ebraneaxiom_mul_coproduct [Invertible (Fintype.card G : ℂ)] :
    LinearMap.mul' ℂ (twistedMonoidAlgebra ℂ G b) (coproduct ℂ G b (capKet b 1)) = capKet b 1 :=
  mul'_comp_coproduct_apply ℂ G b (capKet b 1)

/-- Normalized coproduct expansion on matrix-coefficient MPS states, introducing the contracted
entanglement edge mode $i$ (Eq. 1057). -/
theorem coproduct_dualTensorMatrixCoeff_tmul {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    [Fintype ι] {ρ : G → V ≃ₗ[ℂ] V} (hρ : IsProjectiveRep ρ b)
    (e : Module.Basis ι ℂ V) (φ : Module.Dual ℂ V) (v : V)
    [Invertible (Fintype.card G : ℂ)] :
    coproduct ℂ G b (PaperLib.IsProjectiveRep.dualTensorMatrixCoeff hρ (φ ⊗ₜ[ℂ] v)) =
      (Fintype.card G : ℂ)⁻¹ • ∑ i : ι,
        PaperLib.IsProjectiveRep.dualTensorMatrixCoeff hρ (e.coord i ⊗ₜ[ℂ] v) ⊗ₜ[ℂ]
          PaperLib.IsProjectiveRep.dualTensorMatrixCoeff hρ (φ ⊗ₜ[ℂ] e i) := by
  rw [coproduct_apply, invOf_eq_inv,
    PaperLib.IsProjectiveRep.rawCoproduct_dualTensorMatrixCoeff_tmul hρ e φ v]

/-- Isometric $(n+1)$-site lattice encoding map
$i_n = |G|^{n/2} \Delta^{(n)} : \mathbb{C}_b[G] \to \mathbb{C}_b[G]^{\otimes (n+1)}$
(Sec. 5.1, Eq. 1071). -/
noncomputable def encodingMap (n : ℕ) :
    twistedMonoidAlgebra ℂ G b →ₗ[ℂ] tensorChain ℂ G b n :=
  let _ : Invertible (Fintype.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := G)))
  (Real.sqrt (Fintype.card G : ℝ) ^ n : ℂ) • iterCoproduct ℂ G b n

theorem encodingMap_eq_smul_iterRawCoproduct (n : ℕ) :
    encodingMap b n =
      ((Real.sqrt (Fintype.card G : ℝ) ^ n : ℂ) * ((Fintype.card G : ℂ)⁻¹) ^ n) •
        iterRawCoproduct ℂ G b n := by
  let _ : Invertible (Fintype.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := G)))
  change (Real.sqrt (Fintype.card G : ℝ) ^ n : ℂ) • iterCoproduct ℂ G b n = _
  rw [iterCoproduct_eq_smul_iterRawCoproduct, smul_smul, invOf_eq_inv]

theorem encodingMap_def (n : ℕ) [Invertible (Fintype.card G : ℂ)] :
    encodingMap b n =
      (Real.sqrt (Fintype.card G : ℝ) ^ n : ℂ) • iterCoproduct ℂ G b n := by
  rw [encodingMap_eq_smul_iterRawCoproduct, iterCoproduct_eq_smul_iterRawCoproduct, smul_smul,
    invOf_eq_inv]

theorem encodingMap_of [DecidableEq G] (n : ℕ) (g : G) :
    encodingMap b n (of g) =
      ((Real.sqrt (Fintype.card G : ℝ) ^ n : ℂ) * ((Fintype.card G : ℂ)⁻¹) ^ n) •
        ∑ gs ∈ Finset.univ.filter (fun gs : Fin (n + 1) → G ↦ chainProd gs = g),
          (((chainCocycle b gs)⁻¹ : ℂˣ) : ℂ) •
            pureTensorChain ℂ G b n (fun i ↦ of (gs i)) := by
  rw [encodingMap_eq_smul_iterRawCoproduct, LinearMap.smul_apply, iterRawCoproduct_of]

private lemma star_chainCocycle_mul_self {H : Type*} [Group H] (c : H → H → ℂˣ)
    (hc : ∀ u v : H, star (c u v : ℂ) * (c u v : ℂ) = 1) :
    ∀ (n : ℕ) (gs : Fin (n + 1) → H),
      star (chainCocycle c gs : ℂ) * (chainCocycle c gs : ℂ) = 1
  | 0, gs => by simp
  | n + 1, gs => by
    rw [chainCocycle_succ, Units.val_mul, star_mul]
    calc star (chainCocycle c (fun i ↦ gs i.succ) : ℂ) * star (c (gs 0) _ : ℂ) *
          ((c (gs 0) _ : ℂ) * (chainCocycle c (fun i ↦ gs i.succ) : ℂ))
        = (star (c (gs 0) _ : ℂ) * (c (gs 0) _ : ℂ)) *
            (star (chainCocycle c (fun i ↦ gs i.succ) : ℂ) *
              (chainCocycle c (fun i ↦ gs i.succ) : ℂ)) := by ring
      _ = 1 := by
        rw [hc, star_chainCocycle_mul_self c hc n (fun i ↦ gs i.succ), mul_one]

omit [Fintype G] [IsFactorSet b] in
private lemma star_chainCocycle_inv_mul_self
    (hb : ∀ u v : G, star (b u v : ℂ) * (b u v : ℂ) = 1) (n : ℕ) (gs : Fin (n + 1) → G) :
    star (((chainCocycle b gs)⁻¹ : ℂˣ) : ℂ) * (((chainCocycle b gs)⁻¹ : ℂˣ) : ℂ) = 1 := by
  have hbase := star_chainCocycle_mul_self b hb n gs
  have hinv : (((chainCocycle b gs)⁻¹ : ℂˣ) : ℂ) = star (chainCocycle b gs : ℂ) := by
    simpa using inv_eq_of_mul_eq_one_left hbase
  rw [hinv, star_star, mul_comm, hbase]

private lemma sum_one_filter_chainProd [DecidableEq G] : ∀ (n : ℕ) (g : G),
    (∑ _gs ∈ Finset.univ.filter (fun gs : Fin (n + 1) → G ↦ chainProd gs = g), (1 : ℂ)) =
      (Fintype.card G : ℂ) ^ n
  | 0, g => by
    rw [Finset.sum_filter, Finset.sum_eq_single (fun _ ↦ g)]
    · simp
    · intro gs _ hne
      simp only [chainProd_zero]
      exact ite_eq_right_iff.mpr fun heq ↦
        (hne (funext fun i ↦ by rw [Fin.eq_zero i, heq])).elim
    · simp
  | n + 1, g => by
    rw [Finset.sum_filter]
    have heq := (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 2) ↦ G))
      (fun p : G × (Fin (n + 1) → G) ↦
        if chainProd (Fin.cons p.1 p.2 : Fin (n + 2) → G) = g then (1 : ℂ) else 0)
      (fun gs : Fin (n + 2) → G ↦ if chainProd gs = g then (1 : ℂ) else 0)
      fun _ ↦ rfl).symm
    rw [heq, Fintype.sum_prod_type]
    simp_rw [chainProd_cons]
    have hsub : ∀ u : G, (∑ gs' : Fin (n + 1) → G,
        if u * chainProd gs' = g then (1 : ℂ) else 0) = (Fintype.card G : ℂ) ^ n := fun u ↦ by
      have hiff : ∀ gs' : Fin (n + 1) → G, u * chainProd gs' = g ↔ chainProd gs' = u⁻¹ * g :=
        fun gs' ↦ ⟨eq_inv_mul_of_mul_eq, mul_eq_of_eq_inv_mul⟩
      simp_rw [hiff, ← Finset.sum_filter]
      exact sum_one_filter_chainProd n (u⁻¹ * g)
    simp_rw [hsub, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ']

private lemma tensorChainInner_encodingMap_of [DecidableEq G]
    (hb : ∀ u v : G, star (b u v : ℂ) * (b u v : ℂ) = 1) (n : ℕ) (g₁ g₂ : G) :
    tensorChainInner b n (encodingMap b n (of g₁)) (encodingMap b n (of g₂)) =
      if g₁ = g₂ then 1 else 0 := by
  rw [encodingMap_of, encodingMap_of, tensorChainInner_smul_left, tensorChainInner_smul_right,
    tensorChainInner_sum_left]
  simp_rw [tensorChainInner_sum_right, tensorChainInner_smul_left, tensorChainInner_smul_right,
    tensorChainInner_pureTensorChain, mul_ite, mul_one, mul_zero]
  have hc : starRingEnd ℂ
        ((Real.sqrt (Fintype.card G : ℝ) ^ n : ℂ) * ((Fintype.card G : ℂ)⁻¹) ^ n) *
      ((Real.sqrt (Fintype.card G : ℝ) ^ n : ℂ) * ((Fintype.card G : ℂ)⁻¹) ^ n) =
      ((Fintype.card G : ℂ) ^ n)⁻¹ := by
    have hcard : (Fintype.card G : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := G))
    have hconj : starRingEnd ℂ
        ((Real.sqrt (Fintype.card G : ℝ) ^ n : ℂ) * ((Fintype.card G : ℂ)⁻¹) ^ n) =
        (Real.sqrt (Fintype.card G : ℝ) ^ n : ℂ) * ((Fintype.card G : ℂ)⁻¹) ^ n := by
      rw [map_mul, map_pow, map_pow, map_inv₀, Complex.conj_ofReal, Complex.conj_natCast]
    have hsq : (Real.sqrt (Fintype.card G : ℝ) : ℂ) ^ 2 = (Fintype.card G : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    rw [hconj]
    calc ((Real.sqrt (Fintype.card G : ℝ) ^ n : ℂ) * ((Fintype.card G : ℂ)⁻¹) ^ n) *
          ((Real.sqrt (Fintype.card G : ℝ) ^ n : ℂ) * ((Fintype.card G : ℂ)⁻¹) ^ n)
        = (((Real.sqrt (Fintype.card G : ℝ) : ℂ) ^ 2) ^ n) *
            (((Fintype.card G : ℂ)⁻¹) ^ n * ((Fintype.card G : ℂ)⁻¹) ^ n) := by
          ring
      _ = (Fintype.card G : ℂ) ^ n * ((Fintype.card G : ℂ)⁻¹) ^ n *
            ((Fintype.card G : ℂ)⁻¹) ^ n := by
          rw [hsq, mul_assoc]
      _ = ((Fintype.card G : ℂ) ^ n)⁻¹ := by
          rw [← mul_pow, mul_inv_cancel₀ hcard, one_pow, one_mul, inv_pow]
  by_cases hg : g₁ = g₂
  · subst hg
    simp only [↓reduceIte]
    have hinner : ∀ gs₁ ∈ Finset.univ.filter (fun gs : Fin (n + 1) → G ↦ chainProd gs = g₁),
        (∑ gs₂ ∈ Finset.univ.filter (fun gs : Fin (n + 1) → G ↦ chainProd gs = g₁),
          if gs₁ = gs₂ then
            starRingEnd ℂ (((chainCocycle b gs₁)⁻¹ : ℂˣ) : ℂ) *
              (((chainCocycle b gs₂)⁻¹ : ℂˣ) : ℂ)
          else 0) = 1 := fun gs₁ hgs₁ ↦ by
      simp only [Finset.sum_ite_eq, hgs₁, ↓reduceIte]
      exact star_chainCocycle_inv_mul_self b hb n gs₁
    rw [Finset.sum_congr rfl hinner, sum_one_filter_chainProd, ← mul_assoc, hc]
    exact inv_mul_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := G))))
  · simp only [hg, ↓reduceIte]
    have hzero : (∑ gs₁ ∈ Finset.univ.filter (fun gs : Fin (n + 1) → G ↦ chainProd gs = g₁),
        ∑ gs₂ ∈ Finset.univ.filter (fun gs : Fin (n + 1) → G ↦ chainProd gs = g₂),
          if gs₁ = gs₂ then
            starRingEnd ℂ (((chainCocycle b gs₁)⁻¹ : ℂˣ) : ℂ) *
              (((chainCocycle b gs₂)⁻¹ : ℂˣ) : ℂ)
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun gs₁ hgs₁ ↦ Finset.sum_eq_zero fun gs₂ hgs₂ ↦ ?_
      have hne : gs₁ ≠ gs₂ := fun heq ↦ hg <| by
        rw [← (Finset.mem_filter.mp hgs₁).2, heq, (Finset.mem_filter.mp hgs₂).2]
      simp [hne]
    rw [hzero, mul_zero, mul_zero]

theorem tensorChainInner_encodingMap
    (hb : ∀ u v : G, star (b u v : ℂ) * (b u v : ℂ) = 1) (n : ℕ)
    (x y : twistedMonoidAlgebra ℂ G b) :
    tensorChainInner b n (encodingMap b n x) (encodingMap b n y) = turaevInner x y := by
  classical
  have hsum : ∀ z : twistedMonoidAlgebra ℂ G b,
      z = ∑ g : G, coeff z g • of g := fun z ↦ by
    conv_lhs => rw [← (basis ℂ G b).sum_repr z]
    exact Finset.sum_congr rfl fun g _ ↦ by simp [← coeff_def, basis_apply]
  conv_lhs => rw [hsum x, hsum y]
  simp only [map_sum, map_smul, tensorChainInner_sum_left, tensorChainInner_sum_right,
    tensorChainInner_smul_left, tensorChainInner_smul_right,
    tensorChainInner_encodingMap_of b hb n, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, turaevInner_def]
  exact Finset.sum_congr rfl fun g _ ↦ mul_comm _ _

/-- Lattice encoding as a `LinearIsometry`
`EuclideanSpace ℂ G →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1) → G)` for unitary factor sets `b`
(Sec. 5.1, Eq. 395, line 1049). -/
noncomputable def encodingLinearIsometry
    (hb : ∀ u v : G, star (b u v : ℂ) * (b u v : ℂ) = 1) (n : ℕ) :
    EuclideanSpace ℂ G →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1) → G) where
  toLinearMap := (tensorChainBasisEquiv b n).toLinearMap ∘ₗ
    encodingMap b n ∘ₗ (turaevEuclideanEquiv b).symm.toLinearMap
  norm_map' ψ := by
    change ‖tensorChainBasisEquiv b n (encodingMap b n ((turaevEuclideanEquiv b).symm ψ))‖ = ‖ψ‖
    have hsq : ‖tensorChainBasisEquiv b n (encodingMap b n ((turaevEuclideanEquiv b).symm ψ))‖ ^ 2 =
        ‖ψ‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
      congr 1
      change tensorChainInner b n (encodingMap b n ((turaevEuclideanEquiv b).symm ψ))
          (encodingMap b n ((turaevEuclideanEquiv b).symm ψ)) = ⟪ψ, ψ⟫_ℂ
      rw [tensorChainInner_encodingMap b hb n, turaevInner_eq_inner, LinearEquiv.apply_symm_apply]
    nlinarith [norm_nonneg (tensorChainBasisEquiv b n
      (encodingMap b n ((turaevEuclideanEquiv b).symm ψ))), norm_nonneg ψ]

@[simp] theorem encodingLinearIsometry_apply
    (hb : ∀ u v : G, star (b u v : ℂ) * (b u v : ℂ) = 1) (n : ℕ) (ψ : EuclideanSpace ℂ G) :
    encodingLinearIsometry b hb n ψ =
      tensorChainBasisEquiv b n (encodingMap b n ((turaevEuclideanEquiv b).symm ψ)) := by
  rfl

theorem encodingLinearIsometry_adjoint_comp
    (hb : ∀ u v : G, star (b u v : ℂ) * (b u v : ℂ) = 1) (n : ℕ) :
    (encodingLinearIsometry b hb n).toLinearMap.adjoint ∘ₗ
        (encodingLinearIsometry b hb n).toLinearMap =
      LinearMap.id := by
  refine LinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearMap.id_apply,
    LinearIsometry.coe_toLinearMap, LinearIsometry.inner_map_map]

/-- Shrinkability isometric embedding theorem `i† i = 1` (Eq. 395, Sec. 5.1 line 1049): both in
terms of `tensorChainInner` and as a Hilbert-space adjoint identity on `encodingLinearIsometry`. -/
theorem encodingMap_isometry (hb : ∀ u v : G, star (b u v : ℂ) * (b u v : ℂ) = 1) (n : ℕ) :
    (∀ x y : twistedMonoidAlgebra ℂ G b,
        tensorChainInner b n (encodingMap b n x) (encodingMap b n y) = turaevInner x y) ∧
      (encodingLinearIsometry b hb n).toLinearMap.adjoint ∘ₗ
          (encodingLinearIsometry b hb n).toLinearMap =
        LinearMap.id :=
  ⟨tensorChainInner_encodingMap b hb n, encodingLinearIsometry_adjoint_comp b hb n⟩

/-- Iterated shrinkability: $\mu^{(n)} \circ i_n = |G|^{n/2} \mathrm{id}$ (Eq. 1042, 1071). -/
theorem iterMul_comp_encodingMap (n : ℕ) :
    iterMul ℂ G b n ∘ₗ encodingMap b n =
      (Real.sqrt (Fintype.card G : ℝ) ^ n : ℂ) • LinearMap.id := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := G))
  rw [encodingMap_eq_smul_iterRawCoproduct, LinearMap.comp_smul, iterMul_comp_iterRawCoproduct,
    smul_smul, mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero n hcard), mul_one]

/-- Intertwining of `leftMul` on site $0$ with `encodingMap`. -/
theorem site0LeftMul_comp_encodingMap (h : G) (n : ℕ) :
    site0LeftMul ℂ G b h n ∘ₗ encodingMap b n = encodingMap b n ∘ₗ leftMul ℂ G b h := by
  rw [encodingMap_eq_smul_iterRawCoproduct, LinearMap.comp_smul, LinearMap.smul_comp,
    site0LeftMul_comp_iterRawCoproduct]

/-- Bulk bond-gauge invariance of `encodingMap`: every bond operator $r(h)_i \otimes \ell(h)_{i+1}$
fixes the image of `encodingMap b n` (Eq. 1197). -/
theorem bondGaugeOp_comp_encodingMap (n : ℕ) (i : Fin n) (h : G) :
    bondGaugeOp ℂ G b n i h ∘ₗ encodingMap b n = encodingMap b n := by
  rw [encodingMap_eq_smul_iterRawCoproduct, LinearMap.comp_smul, bondGaugeOp_comp_iterRawCoproduct]

end FintypeEncoding

end GeneralEncoding

/-! ### `KleinFour` Chain & Circle MPS Discretization (Eq. 1079–1091) -/

section KleinFourChainEncoding
open TauCeti TauCeti.TwistedMonoidAlgebra PaperLib PaperLib.TwistedMonoidAlgebra

private def chainRevEquiv (N : ℕ) [NeZero N] :
    (Fin N → KleinFour) ≃ (Fin ((N - 1) + 1) → KleinFour) where
  toFun hs k := hs (Fin.rev (k.cast (Nat.sub_add_cancel (NeZero.pos N))))
  invFun gs j := gs ((Fin.rev j).cast (Nat.sub_add_cancel (NeZero.pos N)).symm)
  left_inv hs := funext fun j ↦ by simp
  right_inv gs := funext fun k ↦ by simp

private lemma list_ofFn_prod_cast {α : Type*} [Monoid α] {n m : ℕ} (h : n = m)
    (f : Fin n → α) :
    (List.ofFn f).prod = (List.ofFn fun k : Fin m ↦ f (k.cast h.symm)).prod := by
  subst h; rfl

private lemma list_ofFn_prod_mpsMat : ∀ (n : ℕ) (gs : Fin (n + 1) → KleinFour),
    (List.ofFn fun k : Fin (n + 1) ↦ mpsMat (gs k)).prod =
      ((1 / 2 : ℂ) ^ (n + 1) * (chainCocycle (kleinFourCocycle ℂ) gs : ℂ)) •
        pauliBasisMat (chainProd gs)
  | 0, gs => by simp [mpsMat_def]
  | n + 1, gs => by
    rw [List.ofFn_succ, List.prod_cons, list_ofFn_prod_mpsMat n (fun i ↦ gs i.succ),
      mpsMat_def, Matrix.smul_mul, Matrix.mul_smul, pauliBasisMat_mul, smul_smul, smul_smul,
      chainCocycle_succ, chainProd_succ, Units.val_mul, pow_succ']
    congr 1; ring

private lemma kleinFour_chainCocycle_sq : ∀ (n : ℕ) (gs : Fin (n + 1) → KleinFour),
    chainCocycle (kleinFourCocycle ℂ) gs ^ 2 = 1
  | 0, _ => by simp
  | n + 1, gs => by
    rw [chainCocycle_succ, mul_pow, kleinFourCocycle_sq,
      kleinFour_chainCocycle_sq n (fun i ↦ gs i.succ), one_mul]

private lemma inv_kleinFour_chainCocycle (n : ℕ) (gs : Fin (n + 1) → KleinFour) :
    (((chainCocycle (kleinFourCocycle ℂ) gs)⁻¹ : ℂˣ) : ℂ) =
      (chainCocycle (kleinFourCocycle ℂ) gs : ℂ) :=
  congrArg Units.val (inv_eq_of_mul_eq_one_left (by rw [← sq, kleinFour_chainCocycle_sq]))

private lemma star_kleinFourCocycle_mul_self (u v : KleinFour) :
    star (kleinFourCocycle ℂ u v : ℂ) * (kleinFourCocycle ℂ u v : ℂ) = 1 := by
  have hstar : star (kleinFourCocycle ℂ u v : ℂ) = (kleinFourCocycle ℂ u v : ℂ) := by
    obtain ⟨⟨a₁, b₁⟩, rfl⟩ := Multiplicative.ofAdd.surjective u
    obtain ⟨⟨a₂, b₂⟩, rfl⟩ := Multiplicative.ofAdd.surjective v
    rw [kleinFourCocycle_ofAdd]
    split_ifs <;> simp
  rw [hstar, ← Units.val_mul, ← sq, kleinFourCocycle_sq, Units.val_one]

private lemma kleinFour_encodingScale (n : ℕ) :
    (Real.sqrt (Fintype.card KleinFour : ℝ) ^ n : ℂ) *
        ((Fintype.card KleinFour : ℂ)⁻¹) ^ n =
      (1 / 2 : ℂ) ^ n := by
  have hcard : Fintype.card KleinFour = 4 := by decide
  have hcardR : (Fintype.card KleinFour : ℝ) = 4 := by rw [hcard]; norm_num
  have hcardC : (Fintype.card KleinFour : ℂ) = 4 := by rw [hcard]; norm_num
  have hsqrt : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hcardR, hcardC, hsqrt]
  push_cast
  rw [← mul_pow]
  congr 1
  norm_num

/-- Discretized $N$-site `KleinFour` cluster state on a chain $|A_{ij}\rangle_{\mathrm{lat}}$
obtained by applying `encodingMap` to `mpsTensorKet i j` (Eq. 1079, 1085). -/
noncomputable def kleinChainAState (N : ℕ) (i j : Fin 2) :
    tensorChain ℂ KleinFour (kleinFourCocycle ℂ) (N - 1) :=
  encodingMap (kleinFourCocycle ℂ) (N - 1) (mpsTensorKet i j)

theorem kleinChainAState_def (N : ℕ) (i j : Fin 2) :
    kleinChainAState N i j =
      encodingMap (kleinFourCocycle ℂ) (N - 1) (mpsTensorKet i j) := by
  rfl

/-- Matrix-product expansion of the discretized $N$-site chain cluster state (Eq. 1079 & 1085):
$|A_{ij}\rangle_{\mathrm{lat}} = \sum_{h_1,\dots,h_N} (A_{h_N} \cdots A_{h_1})_{ij}
|h_N\rangle \otimes \cdots \otimes |h_1\rangle$. -/
theorem kleinChainAState_eq_sum_prod (N : ℕ) [NeZero N] (i j : Fin 2) :
    kleinChainAState N i j = ∑ hs : Fin N → KleinFour,
      (List.ofFn fun k : Fin N ↦ mpsMat (hs (Fin.rev k))).prod i j •
        pureTensorChain ℂ KleinFour (kleinFourCocycle ℂ) (N - 1)
          (fun k ↦ of (hs (Fin.rev (k.cast (Nat.sub_add_cancel (NeZero.pos N)))))) := by
  have hN : N = (N - 1) + 1 := (Nat.sub_add_cancel (NeZero.pos N)).symm
  have hsplit : kleinChainAState N i j = ∑ gs : Fin ((N - 1) + 1) → KleinFour,
      (List.ofFn fun k : Fin ((N - 1) + 1) ↦ mpsMat (gs k)).prod i j •
        pureTensorChain ℂ KleinFour (kleinFourCocycle ℂ) (N - 1) (fun k ↦ of (gs k)) := by
    rw [kleinChainAState_def, mpsTensorKet_def, map_sum]
    have hg : ∀ g : KleinFour,
        encodingMap (kleinFourCocycle ℂ) (N - 1)
            (mpsMat g i j • capKet (kleinFourCocycle ℂ) g) =
          ∑ gs ∈ Finset.univ.filter (fun gs : Fin ((N - 1) + 1) → KleinFour ↦ chainProd gs = g),
            (List.ofFn fun k : Fin ((N - 1) + 1) ↦ mpsMat (gs k)).prod i j •
              pureTensorChain ℂ KleinFour (kleinFourCocycle ℂ) (N - 1) (fun k ↦ of (gs k)) := by
      intro g
      rw [map_smul, capKet_def, encodingMap_of, kleinFour_encodingScale, Finset.smul_sum,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun gs hgs ↦ ?_
      have hprod : chainProd gs = g := (Finset.mem_filter.mp hgs).2
      rw [smul_smul, smul_smul, inv_kleinFour_chainCocycle, list_ofFn_prod_mpsMat,
        Matrix.smul_apply, smul_eq_mul, hprod, mpsMat_apply]
      congr 1
      rw [pow_succ']
      ring
    rw [Finset.sum_congr rfl fun g _ ↦ hg g]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun gs _ ↦ ?_
    simp
  rw [hsplit]
  refine (Fintype.sum_equiv (chainRevEquiv N) _ _ fun hs ↦ ?_).symm
  dsimp only [chainRevEquiv]
  congr 1
  rw [list_ofFn_prod_cast hN]
  rfl

/-- Discretized $N$-site periodic circle cluster / flux state $|V_g\rangle_{\mathrm{lat}}$
with $V_g$ twist inserted along the bond closure (Eq. 1091, Fig. `encode.pdf`). -/
noncomputable def kleinChainFluxState (N : ℕ) [NeZero N] (g : KleinFour) :
    tensorChain ℂ KleinFour (kleinFourCocycle ℂ) (N - 1) :=
  ∑ hs : Fin N → KleinFour,
    (pauliBasisMat g * (List.ofFn fun k : Fin N ↦ mpsMat (hs (Fin.rev k))).prod).trace •
      pureTensorChain ℂ KleinFour (kleinFourCocycle ℂ) (N - 1)
        (fun k ↦ of (hs (Fin.rev (k.cast (Nat.sub_add_cancel (NeZero.pos N))))))

theorem kleinChainFluxState_def (N : ℕ) [NeZero N] (g : KleinFour) :
    kleinChainFluxState N g = ∑ hs : Fin N → KleinFour,
      (pauliBasisMat g * (List.ofFn fun k : Fin N ↦ mpsMat (hs (Fin.rev k))).prod).trace •
        pureTensorChain ℂ KleinFour (kleinFourCocycle ℂ) (N - 1)
          (fun k ↦ of (hs (Fin.rev (k.cast (Nat.sub_add_cancel (NeZero.pos N)))))) := by
  rfl

/-- Circle MPS discretization theorem (Eq. 1091, Fig. `encode.pdf`): the trace MPS state
`kleinChainFluxState N g` equals
`(b(g, g) : ℂ) • encodingMap (kleinFourCocycle ℂ) (N - 1) |V_g⟩`. -/
theorem kleinChainFluxState_eq_encodingMap (N : ℕ) [NeZero N] (g : KleinFour) :
    kleinChainFluxState N g =
      (kleinFourCocycle ℂ g g : ℂ) •
        encodingMap (kleinFourCocycle ℂ) (N - 1) (capKet (kleinFourCocycle ℂ) g) := by
  have hN : N = (N - 1) + 1 := (Nat.sub_add_cancel (NeZero.pos N)).symm
  have hre : kleinChainFluxState N g = ∑ gs : Fin ((N - 1) + 1) → KleinFour,
      (pauliBasisMat g * (List.ofFn fun k : Fin ((N - 1) + 1) ↦ mpsMat (gs k)).prod).trace •
        pureTensorChain ℂ KleinFour (kleinFourCocycle ℂ) (N - 1) (fun k ↦ of (gs k)) := by
    rw [kleinChainFluxState_def]
    refine Fintype.sum_equiv (chainRevEquiv N) _ _ fun hs ↦ ?_
    dsimp only [chainRevEquiv]
    congr 1
    rw [list_ofFn_prod_cast hN]
    rfl
  have hconj : pauliBasisMat g = (kleinFourCocycle ℂ g g : ℂ) • (pauliBasisMat g)ᴴ := by
    rw [pauliBasisMat_conjTranspose, smul_smul, ← Units.val_mul, ← sq, kleinFourCocycle_sq,
      Units.val_one, one_smul]
  rw [hre, capKet_def, encodingMap_of, kleinFour_encodingScale, Finset.smul_sum, Finset.smul_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun gs _ ↦ ?_
  rw [list_ofFn_prod_mpsMat, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  nth_rw 1 [hconj]
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, pauliBasisMat_trace_conjTranspose_mul]
  by_cases hgs : chainProd gs = g
  · simp only [hgs, ↓reduceIte, inv_kleinFour_chainCocycle, smul_smul]
    congr 1; rw [pow_succ]; ring
  · simp only [hgs, Ne.symm hgs, ↓reduceIte, mul_zero, zero_smul]

/-- Discretization of the untwisted identity state $|1\rangle$ on the circle (Fig. `encode.pdf`). -/
theorem kleinChainFluxState_one (N : ℕ) [NeZero N] :
    kleinChainFluxState N 1 = encodingMap (kleinFourCocycle ℂ) (N - 1) 1 := by
  rw [kleinChainFluxState_eq_encodingMap, IsFactorSet.one_left (α := kleinFourCocycle ℂ),
    Units.val_one, one_smul, capKet_one]

/-- Orthonormality of the discretized circle flux states `kleinChainFluxState N g` on the
$N$-site lattice Hilbert space. -/
theorem kleinChainFluxState_inner (N : ℕ) [NeZero N] (g₁ g₂ : KleinFour) :
    tensorChainInner (kleinFourCocycle ℂ) (N - 1)
        (kleinChainFluxState N g₁) (kleinChainFluxState N g₂) =
      if g₁ = g₂ then 1 else 0 := by
  rw [kleinChainFluxState_eq_encodingMap, kleinChainFluxState_eq_encodingMap,
    tensorChainInner_smul_left, tensorChainInner_smul_right,
    tensorChainInner_encodingMap _ star_kleinFourCocycle_mul_self, capKet_def, capKet_def,
    turaevInner_of_left, coeff_of]
  by_cases hg : g₁ = g₂
  · subst hg
    simp only [↓reduceIte, mul_one]
    exact star_kleinFourCocycle_mul_self g₁ g₁
  · simp only [hg, Ne.symm hg, ↓reduceIte, mul_zero]

/-- Trace expansion of the discretized circle state `kleinChainFluxState` as a contraction of the
open-boundary cluster states `kleinChainAState`. -/
theorem kleinChainFluxState_eq_sum_kleinChainAState (N : ℕ) [NeZero N] (g : KleinFour) :
    kleinChainFluxState N g =
      ∑ i : Fin 2, ∑ j : Fin 2, pauliBasisMat g j i • kleinChainAState N i j := by
  simp_rw [kleinChainAState_eq_sum_prod, Finset.smul_sum]
  conv_rhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun hs _ ↦ ?_
  rw [Finset.sum_comm]
  simp_rw [smul_smul, ← Finset.sum_smul]
  congr 1

/-- Bulk bond-gauge invariance of the chain cluster state `kleinChainAState N i j` at every
interior bond `k : Fin (N - 1)` for all chain lengths `N ≥ 2` (Eq. 1197). -/
theorem kleinChainAState_bondGaugeOp (N : ℕ) (k : Fin (N - 1)) (h : KleinFour)
    (i j : Fin 2) :
    bondGaugeOp ℂ KleinFour (kleinFourCocycle ℂ) (N - 1) k h (kleinChainAState N i j) =
      kleinChainAState N i j := by
  rw [kleinChainAState_def]
  exact LinearMap.congr_fun
    (bondGaugeOp_comp_encodingMap (kleinFourCocycle ℂ) (N - 1) k h) (mpsTensorKet i j)

/-- Bulk bond-gauge invariance of the periodic circle flux state `kleinChainFluxState N g` at
every interior bond `k : Fin (N - 1)` (Eq. 1197). -/
theorem kleinChainFluxState_bondGaugeOp (N : ℕ) [NeZero N] (k : Fin (N - 1))
    (h g : KleinFour) :
    bondGaugeOp ℂ KleinFour (kleinFourCocycle ℂ) (N - 1) k h (kleinChainFluxState N g) =
      kleinChainFluxState N g := by
  rw [kleinChainFluxState_eq_encodingMap, map_smul]
  congr 1
  exact LinearMap.congr_fun
    (bondGaugeOp_comp_encodingMap (kleinFourCocycle ℂ) (N - 1) k h)
    (capKet (kleinFourCocycle ℂ) g)

end KleinFourChainEncoding

end Papers.arxiv_2312_00605
