module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Koymans, Jesse Thorner, "Bounds for
   moments of $\ell$-torsion in class groups", arXiv:2309.07204v1,
   https://arxiv.org/abs/2309.07204v1, DOI: https://doi.org/10.1007/s00208-024-02839-3. Original
   paper copyright © 2023–2024 Peter Koymans, Jesse Thorner, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07204.DihedralFiberBound
public import Papers.arxiv_2309_07204.DihedralStructure

import Mathlib.Algebra.Module.Rat
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import TauCeti.FieldTheory.Normal.Closure
import TauCeti.NumberTheory.NumberField.WorkedExamples.Cubic23.Invariants
import TauCeti.NumberTheory.NumberField.WorkedExamples.Cubic23.Reciprocal

/-!
# Counting $D_p$ and $D_p(2p)$ Extensions of $\mathbb{Q}$ (Corollary 1.2)

This module proves Corollary 1.2 of Peter Koymans and Jesse Thorner, *Bounds for moments of
$\ell$-torsion in class groups* (`TorsionV7.tex`, Section 1,
lines 268–283), together with a joint intended-domain non-vacuity witness:

1. **Regular dihedral extensions $D_p(2p)$ (`exists_ncard_dihedral_regular_cumulative_le`,
   `exists_ncard_dihedral_regular_le`)**: for every odd prime $p$, ambient field $\Omega /
   \mathbb{Q}$, and $\varepsilon > 0$ (via `NumberField.lemkeOliverThornerZaman_primeCount`),
   $$|\{L \in \mathscr{F}_{\mathbb{Q}}^{2p, D_p(2p)} : |d_L| \le Q\}|
     \ll_{p, \varepsilon} Q^{\frac{3}{2p} - \frac{1}{p(p+1)} + \varepsilon},$$
   and hence the same bound holds on the dyadic discriminant window
   `NumberField.dyadicDiscrWindow`.
2. **Degree-$p$ dihedral extensions $D_p$ (`exists_ncard_dihedral_perm_cumulative_le`,
   `exists_ncard_dihedral_perm_le`)**: for every odd prime $p$, ambient field $\Omega /
   \mathbb{Q}$, and $\varepsilon > 0$ (via `NumberField.lemkeOliverThornerZaman_primeCount`),
   $$|\{K \in \mathscr{F}_{\mathbb{Q}}^{p, D_p} : |d_K| \le Q\}|
     \ll_{p, \varepsilon} Q^{\frac{3}{p-1} - \frac{2}{(p+1)(p-1)} + \varepsilon},$$
   and hence the same bound holds on `NumberField.dyadicDiscrWindow`.
3. **Joint non-vacuity witness (`dihedral_cubic23_joint_witness`)**: the cubic field
   $K = \mathbb{Q}[x]/(x^3 - x + 1) \subset \mathbb{C}$ ($d_K = -23$) and its normal closure
   $L = \widetilde{K} \subset \mathbb{C}$ ($|d_L| = 23^3 = 12167$, $\mathrm{Gal}(L/\mathbb{Q})
   \cong D_3 = S_3$) simultaneously inhabit the $p = 3$ dyadic windows for $D_3$ (at $Q = 16$)
   and $D_3(6)$ (at $Q = 8192$).

## Main declarations

- `Papers.arxiv_2309_07204.exists_ncard_dihedral_regular_cumulative_le`,
  `Papers.arxiv_2309_07204.exists_ncard_dihedral_regular_le`.
- `Papers.arxiv_2309_07204.exists_ncard_dihedral_perm_cumulative_le`,
  `Papers.arxiv_2309_07204.exists_ncard_dihedral_perm_le`.
- `Papers.arxiv_2309_07204.dihedral_cubic23_joint_witness`.

## Source correspondence

- `TorsionV7.tex`, Section 1 (lines 268–283): Corollary 1.2
  (both $D_p$ and $D_p(2p)$ upper bounds).

## Formalization notes

None.
-/

public section

open Ideal IntermediateField Module NumberField
open scoped NumberField

namespace Papers.arxiv_2309_07204

/-! ### 1. Local `ℚ`-Algebra Transport and Subfield Embedding Helpers -/

section LocalHelpers

/-- Any two `Algebra ℚ E` instances on a field `E` are equal. -/
private lemma rat_algebra_eq {E : Type*} [Field E] (a₁ a₂ : Algebra ℚ E) : a₁ = a₂ :=
  Algebra.algebra_ext a₁ a₂ (RingHom.congr_fun (Subsingleton.elim _ _))

/-- Any ring equivalence between characteristic-zero fields is `ℚ`-linear. -/
private def ratLinearEquivOfRingEquiv {E₁ E₂ : Type*} [Field E₁] [Field E₂]
    [CharZero E₁] [CharZero E₂] (e : E₁ ≃+* E₂) : E₁ ≃ₗ[ℚ] E₂ where
  toEquiv := e.toEquiv
  map_add' := e.map_add
  map_smul' q x := by
    change e (q • x) = q • e x
    rw [Algebra.smul_def, Algebra.smul_def, eq_ratCast (algebraMap ℚ E₁) q,
      eq_ratCast (algebraMap ℚ E₂) q, map_mul, map_ratCast]

/-- Transport `Module.finrank ℚ` across any ring equivalence between fields for arbitrary
`Module ℚ` instances. -/
private lemma finrank_rat_eq_of_ringEquiv {E₁ E₂ : Type*} [Field E₁] [Field E₂]
    [CharZero E₁] [CharZero E₂] {m₁ : Module ℚ E₁} {m₂ : Module ℚ E₂} (e : E₁ ≃+* E₂) :
    @Module.finrank ℚ E₁ _ _ m₁ = @Module.finrank ℚ E₂ _ _ m₂ := by
  obtain rfl : m₁ = Algebra.toModule := Subsingleton.elim _ _
  obtain rfl : m₂ = Algebra.toModule := Subsingleton.elim _ _
  exact (ratLinearEquivOfRingEquiv e).finrank_eq

/-- Conjugation isomorphism between `R`-algebra automorphism groups induced by `e : E₁ ≃ₐ[R] E₂`,
preserving arbitrary `CommSemiring R`, `Semiring Eᵢ`, and `Algebra R Eᵢ` instances. -/
private def galConjMulEquiv {R E₁ E₂ : Type*} [CommSemiring R] [Semiring E₁] [Semiring E₂]
    [Algebra R E₁] [Algebra R E₂] (e : E₁ ≃ₐ[R] E₂) :
    (E₂ ≃ₐ[R] E₂) ≃* (E₁ ≃ₐ[R] E₁) where
  toFun σ := (e.trans σ).trans e.symm
  invFun τ := (e.symm.trans τ).trans e
  left_inv σ := by ext x; simp
  right_inv τ := by ext x; simp
  map_mul' σ₁ σ₂ := by ext x; simp

/-- Any ring equivalence between `ℚ`-algebras is a `ℚ`-algebra equivalence for arbitrary `Algebra ℚ`
instances on domain and codomain. -/
private def ratAlgEquivOfRingEquiv {E₁ E₂ : Type*} [Field E₁] [Field E₂]
    {a₁ : Algebra ℚ E₁} {a₂ : Algebra ℚ E₂} (e : E₁ ≃+* E₂) :
    @AlgEquiv ℚ E₁ E₂ _ _ _ a₁ a₂ where
  toRingEquiv := e
  commutes' q := by
    change e (@algebraMap ℚ E₁ _ _ a₁ q) = @algebraMap ℚ E₂ _ _ a₂ q
    rw [eq_ratCast (@algebraMap ℚ E₁ _ _ a₁) q, eq_ratCast (@algebraMap ℚ E₂ _ _ a₂) q, map_ratCast]

/-- Transport the `ℚ`-algebra automorphism group of `M : IntermediateField ℚ Ω` between its
`IntermediateField`-synthesized algebra instances (used by `galoisGroupFamily`) and its standard
`M ≃ₐ[ℚ] M` instances (`DivisionRing.toRatAlgebra`). -/
private def algAutIntermediateFieldEquiv {Ω : Type*} [Field Ω] [Algebra ℚ Ω]
    (M : IntermediateField ℚ Ω) :
    (@AlgEquiv ℚ M M Field.toSemifield.toCommSemiring
      (SubsemiringClass.toCommSemiring M).toSemiring
      (SubsemiringClass.toCommSemiring M).toSemiring M.algebra' M.algebra') ≃* (M ≃ₐ[ℚ] M) where
  toFun σ :=
    let cM := Field.toSemifield.toCommSemiring (K := ℚ)
    let sM := (SubsemiringClass.toCommSemiring M).toSemiring
    let aM := M.algebra'
    let e : M ≃ M := @AlgEquiv.toEquiv ℚ M M cM sM sM aM aM σ
    let er : M ≃+* M :=
      { toEquiv := e
        map_mul' := fun x y ↦ @MulHom.map_mul' M M sM.toMul sM.toMul
          (@AlgEquiv.toMulEquiv ℚ M M cM sM sM aM aM σ).toMulHom x y
        map_add' := fun x y ↦ @AddHom.map_add' M M sM.toAdd sM.toAdd
          (@AlgEquiv.toAddEquiv ℚ M M cM sM sM aM aM σ).toAddHom x y }
    ratAlgEquivOfRingEquiv er
  invFun τ :=
    let cM := Field.toSemifield.toCommSemiring (K := ℚ)
    let sM := (SubsemiringClass.toCommSemiring M).toSemiring
    let aM := M.algebra'
    let er : M ≃+* M :=
      { toEquiv := @AlgEquiv.toEquiv ℚ M M Rat.commSemiring Field.toSemifield.toSemiring
          Field.toSemifield.toSemiring DivisionRing.toRatAlgebra DivisionRing.toRatAlgebra τ
        map_mul' := fun x y ↦ @MulHom.map_mul' M M Field.toSemifield.toSemiring.toMul
          Field.toSemifield.toSemiring.toMul
          (@AlgEquiv.toMulEquiv ℚ M M Rat.commSemiring Field.toSemifield.toSemiring
            Field.toSemifield.toSemiring DivisionRing.toRatAlgebra DivisionRing.toRatAlgebra
            τ).toMulHom x y
        map_add' := fun x y ↦ @AddHom.map_add' M M Field.toSemifield.toSemiring.toAdd
          Field.toSemifield.toSemiring.toAdd
          (@AlgEquiv.toAddEquiv ℚ M M Rat.commSemiring Field.toSemifield.toSemiring
            Field.toSemifield.toSemiring DivisionRing.toRatAlgebra DivisionRing.toRatAlgebra
            τ).toAddHom x y }
    @AlgEquiv.mk ℚ M M cM sM sM aM aM er.toEquiv er.map_mul' er.map_add' (fun q ↦ by
      change er (@algebraMap ℚ M cM sM aM q) = @algebraMap ℚ M cM sM aM q
      rw [eq_ratCast (@algebraMap ℚ M cM sM aM) q, map_ratCast])
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Ring equivalence between equal intermediate fields `E₁ = E₂`, defined without `Algebra ℚ`
instance assumptions. -/
private def intermediateFieldRingEquivOfEq {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {E₁ E₂ : IntermediateField k Ω} (h : E₁ = E₂) : E₁ ≃+* E₂ :=
  h ▸ RingEquiv.refl E₁

/-- Normal closure of an intermediate field `K` inside `Ω / k`, elaborated with polymorphic `k`
so the inner `[Algebra k K]` instance is `K.algebra'` (matching `NumberField.galoisGroupFamily`
and `IntermediateField.le_normalClosure` when `k = ℚ`). -/
private noncomputable abbrev ncField {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (K : IntermediateField k Ω) : IntermediateField k Ω :=
  IntermediateField.normalClosure k K Ω

/-- Finite-dimensionality of `ncField K.1` with respect to `(ncField K.1).module'`. -/
private lemma finiteDimensional_ncField_of_finiteDimensional {k Ω : Type*} [Field k] [Field Ω]
    [Algebra k Ω] (K : {E : IntermediateField k Ω // FiniteDimensional k E}) :
    @FiniteDimensional k (ncField K.1) _ _ (ncField K.1).module' := by
  have _ : FiniteDimensional k K.1 := K.2
  exact inferInstance

/-- Finite-dimensionality of `ncField K.1` over `ℚ` with respect to `DivisionRing.toRatAlgebra`. -/
private lemma finiteDimensional_ncField_rat {Ω : Type*} [Field Ω] [Algebra ℚ Ω]
    (K : {E : IntermediateField ℚ Ω // FiniteDimensional ℚ E}) :
    @FiniteDimensional ℚ (ncField K.1) _ _
      (@Algebra.toModule ℚ (ncField K.1) _ _ DivisionRing.toRatAlgebra) := by
  have h := finiteDimensional_ncField_of_finiteDimensional K
  have heq : (ncField K.1).module' =
      @Algebra.toModule ℚ (ncField K.1) _ _ DivisionRing.toRatAlgebra :=
    Subsingleton.elim _ _
  exact heq ▸ h

/-- View `K` inside `L` (for intermediate fields of `Ω / ℚ`) as an `IntermediateField ℚ L`,
avoiding `ℚ`-algebra instance diamonds on `K` and `L`. -/
private def subIntermediateField {Ω : Type*} [Field Ω] [Algebra ℚ Ω]
    (K L : IntermediateField ℚ Ω) : IntermediateField ℚ L where
  carrier := {x : L | (x : Ω) ∈ K}
  mul_mem' hx hy := K.mul_mem hx hy
  one_mem' := K.one_mem
  add_mem' hx hy := K.add_mem hx hy
  zero_mem' := K.zero_mem
  inv_mem' _ hx := K.inv_mem hx
  algebraMap_mem' q := by
    change ((@algebraMap ℚ L _ _ DivisionRing.toRatAlgebra q : L) : Ω) ∈ K
    rw [eq_ratCast, SubfieldClass.coe_ratCast, ← eq_ratCast (algebraMap ℚ Ω) q]
    exact K.algebraMap_mem q

/-- Ring equivalence `K ≃+* subIntermediateField K L` when `K ≤ L`. -/
private def subIntermediateFieldRingEquiv {Ω : Type*} [Field Ω] [Algebra ℚ Ω]
    {K L : IntermediateField ℚ Ω} (h : K ≤ L) : K ≃+* subIntermediateField K L where
  toFun x := ⟨⟨x.1, h x.2⟩, x.2⟩
  invFun y := ⟨y.1.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Transport `IsGalois ℚ (ncField K.1)` from `(ncField K.1).algebra'` to
`DivisionRing.toRatAlgebra`. -/
private lemma isGalois_ncField {Ω : Type*} [Field Ω] [Algebra ℚ Ω]
    {d : ℕ} {G : Subgroup (Equiv.Perm (Fin d))}
    {K : {E : IntermediateField ℚ Ω // FiniteDimensional ℚ E}}
    (hK : K ∈ NumberField.galoisGroupFamily ℚ Ω d G) :
    IsGalois ℚ (ncField K.1) := by
  have h := isGalois_normalClosure_of_mem_galoisGroupFamily hK
  rw [← rat_algebra_eq (ncField K.1).algebra' DivisionRing.toRatAlgebra]
  exact h

/-- Any `k`-algebra endomorphism of a finite-dimensional intermediate field `E / k` is
bijective. -/
private lemma intermediateField_algHom_bijective {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (E : IntermediateField k Ω) [FiniteDimensional k E] (f : E →ₐ[k] E) :
    Function.Bijective f :=
  ⟨f.injective, (LinearMap.injective_iff_surjective (f := f.toLinearMap)).mp f.injective⟩

end LocalHelpers

/-! ### 2. Corollary 1.2: Counting $D_p(2p)$ and $D_p$ Extensions of $\mathbb{Q}$ -/

section Corollary12

universe v

/-- **Corollary 1.2 (regular representation $D_p(2p)$, cumulative bound)**: for any odd prime `p`,
ambient field `Ω / ℚ`, and `ε > 0`, there exists `C > 0` such that for every `Q ≥ 1`, the set of
Galois `D_p`-extensions in `galoisGroupFamily ℚ Ω (2 * p) (dihedralRegularSubgroup p)` with
`|d_L| ≤ Q` is finite and has cardinality at most
$$C \, Q^{\frac{3}{2p} - \frac{1}{p(p + 1)} + \varepsilon}.$$ -/
theorem exists_ncard_dihedral_regular_cumulative_le
    (Ω : Type v) [Field Ω] [Algebra ℚ Ω]
    {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ {Q : ℝ}, 1 ≤ Q →
      let S_Q := {L ∈ NumberField.galoisGroupFamily ℚ Ω (2 * p) (dihedralRegularSubgroup p) |
        |(NumberField.discr L.1 : ℝ)| ≤ Q}
      S_Q.Finite ∧
        (S_Q.ncard : ℝ) ≤
          C * Q ^ ((3 : ℝ) / (2 * (p : ℝ)) - 1 / ((p : ℝ) * ((p : ℝ) + 1)) + ε) := by
  classical
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    linarith
  let γ : ℝ := (p : ℝ) / (2 * ((p : ℝ) - 1))
  have hγ0 : 0 ≤ γ := by dsimp only [γ]; positivity
  have hγ_lt : γ < (3 : ℝ) / 2 - 1 / ((p : ℝ) + 1) := by
    have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have h1 : γ ≤ (3 : ℝ) / 4 := by
      dsimp only [γ]; rw [div_le_iff₀ (by linarith)]; linarith
    have h2 : 1 / ((p : ℝ) + 1) ≤ (1 : ℝ) / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  let δ : ℝ := ε / 2
  let ε₁ : ℝ := ε / 2
  obtain ⟨C_fib, hC_fib, hfib⟩ := exists_ncard_galoisDihedralOver_le.{v} hp hp2 (δ := δ)
    (by dsimp only [δ]; positivity)
  obtain ⟨C_wt, hC_wt, hwt⟩ := exists_weighted_sum_classGroupTorsionCard_quadratic_rat_le Ω
    hp.two_le hγ0 hγ_lt (ε := ε₁) (by dsimp only [ε₁]; positivity)
  refine ⟨C_fib * C_wt, by positivity, fun {Q} hQ ↦ ?_⟩
  intro S_Q
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  let X_F : ℝ := Q ^ ((1 : ℝ) / (p : ℝ))
  have hXF_ge1 : 1 ≤ X_F := Real.one_le_rpow hQ (by positivity)
  let Q_set := {F ∈ NumberField.extFamily ℚ Ω 2 | |(NumberField.discr F.1 : ℝ)| ≤ X_F}
  obtain ⟨hQset_fin, hwt_bd⟩ := hwt hXF_ge1
  let M_of : {F : IntermediateField ℚ Ω // FiniteDimensional ℚ F} → ℝ := fun F ↦
    Q ^ ((1 : ℝ) / (2 * ((p : ℝ) - 1))) * |(NumberField.discr F.1 : ℝ)| ^ (-γ)
  have hM_ge1 : ∀ F ∈ Q_set, 1 ≤ M_of F := by
    intro F hF
    have hd_pos : 0 < |(NumberField.discr F.1 : ℝ)| := by
      have := NumberField.three_le_abs_discr_of_mem_extFamily (by norm_num) hF.1; linarith
    have h1 : |(NumberField.discr F.1 : ℝ)| ^ (p : ℝ) ≤ Q := by
      have hle := Real.rpow_le_rpow hd_pos.le hF.2 hp_pos.le
      rwa [← Real.rpow_mul hQ_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hle
    have h2 : |(NumberField.discr F.1 : ℝ)| ^ γ ≤ Q ^ ((1 : ℝ) / (2 * ((p : ℝ) - 1))) := by
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hd_pos.le _) h1
        (show 0 ≤ (1 : ℝ) / (2 * ((p : ℝ) - 1)) by positivity)
      rwa [← Real.rpow_mul hd_pos.le, mul_one_div] at hpow
    calc (1 : ℝ) = |(NumberField.discr F.1 : ℝ)| ^ γ * |(NumberField.discr F.1 : ℝ)| ^ (-γ) := by
            rw [← Real.rpow_add hd_pos, add_neg_cancel, Real.rpow_zero]
      _ ≤ M_of F := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hd_pos.le _)
  have hcov : S_Q ⊆ ⋃ F ∈ hQset_fin.toFinset, galoisDihedralOver F p (M_of F) := by
    intro L ⟨hL_gal, hL_discr⟩
    obtain ⟨hL_deg, _, φ_G, _⟩ := NumberField.mem_galoisGroupFamily_iff.mp hL_gal
    have _ : @FiniteDimensional ℚ (ncField L.1) _ _
        (@Algebra.toModule ℚ (ncField L.1) _ _ DivisionRing.toRatAlgebra) :=
      finiteDimensional_ncField_rat L
    have _ : IsGalois ℚ (ncField L.1) := isGalois_ncField hL_gal
    let φ_nc : (ncField L.1 ≃ₐ[ℚ] ncField L.1) ≃* DihedralGroup p :=
      (algAutIntermediateFieldEquiv (ncField L.1)).symm.trans
        (φ_G.trans (dihedralGroupMulEquivRegular p).symm)
    have hnorm_deg_gal : @Module.finrank ℚ (ncField L.1) _ _ Algebra.toModule = 2 * p := by
      have h1 := IsGalois.card_aut_eq_finrank (F := ℚ) (E := ncField L.1)
      rw [Nat.card_congr φ_nc.toEquiv, Nat.card_eq_fintype_card, DihedralGroup.card] at h1
      exact h1.symm
    have hnorm_deg : Module.finrank ℚ (ncField L.1) = 2 * p :=
      (finrank_rat_eq_of_ringEquiv (m₁ := (ncField L.1).module')
        (m₂ := Algebra.toModule) (RingEquiv.refl _)).trans hnorm_deg_gal
    have hL_eq_nc : L.1 = ncField L.1 :=
      @intermediateField_eq_of_le_of_finrank_eq ℚ Ω _ _ _ L.1 (ncField L.1)
        L.2 (finiteDimensional_ncField_of_finiteDimensional L)
        (IntermediateField.le_normalClosure L.1) (hL_deg.trans hnorm_deg.symm)
    have _ : IsGalois ℚ L.1 := by
      have hgal : IsGalois ℚ (ncField L.1) := inferInstance
      rw [← hL_eq_nc] at hgal
      exact hgal
    let eEq : L.1 ≃ₐ[ℚ] ncField L.1 :=
      ratAlgEquivOfRingEquiv (intermediateFieldRingEquivOfEq hL_eq_nc)
    let φ : (L.1 ≃ₐ[ℚ] L.1) ≃* DihedralGroup p := (galConjMulEquiv eEq.symm).trans φ_nc
    obtain ⟨F, hF_ext, hFL, _, hFp_le_L⟩ :=
      exists_quadratic_subfield_of_galois_dihedral (L := L) hp hp2 φ
    have hF_abs_eq : |(NumberField.discr F.1 : ℝ)| = ((NumberField.discr F.1).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hL_abs_eq : |(NumberField.discr L.1 : ℝ)| = ((NumberField.discr L.1).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hF_le_XF : |(NumberField.discr F.1 : ℝ)| ≤ X_F := by
      have h1 : |(NumberField.discr F.1 : ℝ)| ^ (p : ℝ) ≤ Q := by
        rw [Real.rpow_natCast, hF_abs_eq]
        have hnatR : ((NumberField.discr F.1).natAbs : ℝ) ^ p ≤
            ((NumberField.discr L.1).natAbs : ℝ) := by exact_mod_cast hFp_le_L
        exact hnatR.trans (hL_abs_eq ▸ hL_discr)
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) h1
        (show 0 ≤ (1 : ℝ) / (p : ℝ) by positivity)
      rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h2
    have hF_mem : F ∈ hQset_fin.toFinset := hQset_fin.mem_toFinset.mpr ⟨hF_ext, hF_le_XF⟩
    have hL_mem_fib : L ∈ galoisDihedralOver F p (M_of F) := by
      refine mem_galoisDihedralOver_iff.mpr ⟨hFL, inferInstance, ⟨φ⟩, ?_⟩
      have hd_pos : 0 < |(NumberField.discr F.1 : ℝ)| := by
        have := NumberField.three_le_abs_discr_of_mem_extFamily (by norm_num) hF_ext; linarith
      have hM_id : ((NumberField.discr F.1).natAbs : ℝ) ^ p * (M_of F ^ 2) ^ (p - 1) = Q := by
        rw [← hF_abs_eq, ← Real.rpow_natCast _ p, ← pow_mul, ← Real.rpow_natCast (M_of F)]
        dsimp only [M_of]
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hQ_pos.le,
          ← Real.rpow_mul hd_pos.le, ← mul_assoc,
          mul_comm (|(NumberField.discr F.1 : ℝ)| ^ (p : ℝ)),
          mul_assoc, ← Real.rpow_add hd_pos]
        have hcast : ((2 * (p - 1) : ℕ) : ℝ) = 2 * ((p : ℝ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hp.one_le, Nat.cast_one]
        rw [hcast]
        have he1 : (1 : ℝ) / (2 * ((p : ℝ) - 1)) * (2 * ((p : ℝ) - 1)) = 1 :=
          one_div_mul_cancel (by positivity)
        have he2 : (p : ℝ) + (-γ) * (2 * ((p : ℝ) - 1)) = 0 := by
          dsimp only [γ]; field_simp [hp1_pos.ne']; ring
        rw [he1, he2, Real.rpow_one, Real.rpow_zero, mul_one]
      rw [hM_id, ← hL_abs_eq]
      exact hL_discr
    exact Set.mem_iUnion₂.mpr ⟨F, hF_mem, hL_mem_fib⟩
  have hSQ_fin : S_Q.Finite :=
    (hQset_fin.toFinset.finite_toSet.biUnion fun F hF ↦
      (hfib Ω F (hQset_fin.mem_toFinset.mp hF).1
        (hM_ge1 F (hQset_fin.mem_toFinset.mp hF))).1).subset hcov
  refine ⟨hSQ_fin, ?_⟩
  have hsum_card : (S_Q.ncard : ℝ) ≤
      ∑ F ∈ hQset_fin.toFinset, ((galoisDihedralOver F p (M_of F)).ncard : ℝ) := by
    have hsub : hSQ_fin.toFinset ⊆
        hQset_fin.toFinset.biUnion fun F ↦
          if hF : F ∈ Q_set then (hfib Ω F hF.1 (hM_ge1 F hF)).1.toFinset else ∅ := by
      intro L hL
      obtain ⟨F, hF, hLF⟩ := Set.mem_iUnion₂.mp (hcov (hSQ_fin.mem_toFinset.mp hL))
      refine Finset.mem_biUnion.mpr ⟨F, hF, ?_⟩
      have hFQ : F ∈ Q_set := hQset_fin.mem_toFinset.mp hF
      rw [dite_eq_left hFQ]
      exact (hfib Ω F hFQ.1 (hM_ge1 F hFQ)).1.mem_toFinset.mpr hLF
    have hnat : hSQ_fin.toFinset.card ≤
        ∑ F ∈ hQset_fin.toFinset, (galoisDihedralOver F p (M_of F)).ncard := by
      calc hSQ_fin.toFinset.card
          ≤ (hQset_fin.toFinset.biUnion fun F ↦
              if hF : F ∈ Q_set then (hfib Ω F hF.1 (hM_ge1 F hF)).1.toFinset else ∅).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ F ∈ hQset_fin.toFinset,
              (if hF : F ∈ Q_set then (hfib Ω F hF.1 (hM_ge1 F hF)).1.toFinset else ∅).card :=
            Finset.card_biUnion_le
        _ = ∑ F ∈ hQset_fin.toFinset, (galoisDihedralOver F p (M_of F)).ncard := by
            refine Finset.sum_congr rfl fun F hF ↦ ?_
            have hFQ : F ∈ Q_set := hQset_fin.mem_toFinset.mp hF
            rw [dite_eq_left hFQ]
            exact (Set.ncard_eq_toFinset_card _ (hfib Ω F hFQ.1 (hM_ge1 F hFQ)).1).symm
    rw [Set.ncard_eq_toFinset_card _ hSQ_fin]
    exact_mod_cast hnat
  have hterm : ∀ F ∈ hQset_fin.toFinset,
      ((galoisDihedralOver F p (M_of F)).ncard : ℝ) ≤
        C_fib * Q ^ ((1 + δ) / (2 * ((p : ℝ) - 1))) *
          ((classGroupTorsionCard F.1 p : ℝ) * |(NumberField.discr F.1 : ℝ)| ^ (-γ)) := by
    intro F hF
    have hFQ : F ∈ Q_set := hQset_fin.mem_toFinset.mp hF
    have hbd := (hfib Ω F hFQ.1 (hM_ge1 F hFQ)).2
    have hd_ge1 : (1 : ℝ) ≤ |(NumberField.discr F.1 : ℝ)| := by
      have := NumberField.three_le_abs_discr_of_mem_extFamily (by norm_num) hFQ.1; linarith
    have hd_pos : 0 < |(NumberField.discr F.1 : ℝ)| := by linarith
    have hM_le : M_of F ^ (1 + δ) ≤
        Q ^ ((1 + δ) / (2 * ((p : ℝ) - 1))) * |(NumberField.discr F.1 : ℝ)| ^ (-γ) := by
      dsimp only [M_of]
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hQ_pos.le,
        ← Real.rpow_mul hd_pos.le, one_div_mul_eq_div]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le hd_ge1
        (by nlinarith [hγ0, show 0 < δ by dsimp [δ]; positivity])
    calc ((galoisDihedralOver F p (M_of F)).ncard : ℝ)
        ≤ C_fib * (classGroupTorsionCard F.1 p : ℝ) * M_of F ^ (1 + δ) := hbd
      _ ≤ C_fib * (classGroupTorsionCard F.1 p : ℝ) *
            (Q ^ ((1 + δ) / (2 * ((p : ℝ) - 1))) * |(NumberField.discr F.1 : ℝ)| ^ (-γ)) :=
          mul_le_mul_of_nonneg_left hM_le (by positivity)
      _ = C_fib * Q ^ ((1 + δ) / (2 * ((p : ℝ) - 1))) *
            ((classGroupTorsionCard F.1 p : ℝ) * |(NumberField.discr F.1 : ℝ)| ^ (-γ)) := by ring
  have hexp_le : (1 + δ) / (2 * ((p : ℝ) - 1)) +
      (1 / (p : ℝ)) * ((3 : ℝ) / 2 - 1 / ((p : ℝ) + 1) - γ + ε₁) ≤
      (3 : ℝ) / (2 * (p : ℝ)) - 1 / ((p : ℝ) * ((p : ℝ) + 1)) + ε := by
    have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hcancel : (1 : ℝ) / (2 * ((p : ℝ) - 1)) +
        (1 / (p : ℝ)) * ((3 : ℝ) / 2 - 1 / ((p : ℝ) + 1) - γ) =
        (3 : ℝ) / (2 * (p : ℝ)) - 1 / ((p : ℝ) * ((p : ℝ) + 1)) := by
      dsimp only [γ]
      field_simp [hp_pos.ne', hp1_pos.ne', (show (p : ℝ) + 1 ≠ 0 by linarith)]
      ring
    have herr1 : δ / (2 * ((p : ℝ) - 1)) ≤ δ :=
      div_le_self (by dsimp only [δ]; positivity) (by linarith)
    have herr2 : (1 / (p : ℝ)) * ε₁ ≤ ε₁ := by
      rw [one_div_mul_eq_div]; exact div_le_self (by dsimp only [ε₁]; positivity) (by linarith)
    have hsplit : (1 + δ) / (2 * ((p : ℝ) - 1)) +
        (1 / (p : ℝ)) * ((3 : ℝ) / 2 - 1 / ((p : ℝ) + 1) - γ + ε₁) =
        ((1 : ℝ) / (2 * ((p : ℝ) - 1)) +
          (1 / (p : ℝ)) * ((3 : ℝ) / 2 - 1 / ((p : ℝ) + 1) - γ)) +
        δ / (2 * ((p : ℝ) - 1)) + (1 / (p : ℝ)) * ε₁ := by ring
    rw [hsplit, hcancel]
    dsimp only [δ, ε₁] at herr1 herr2 ⊢
    linarith
  calc (S_Q.ncard : ℝ)
      ≤ ∑ F ∈ hQset_fin.toFinset, ((galoisDihedralOver F p (M_of F)).ncard : ℝ) := hsum_card
    _ ≤ ∑ F ∈ hQset_fin.toFinset,
          C_fib * Q ^ ((1 + δ) / (2 * ((p : ℝ) - 1))) *
            ((classGroupTorsionCard F.1 p : ℝ) * |(NumberField.discr F.1 : ℝ)| ^ (-γ)) :=
        Finset.sum_le_sum hterm
    _ = C_fib * Q ^ ((1 + δ) / (2 * ((p : ℝ) - 1))) *
          (∑ᶠ F ∈ Q_set, (classGroupTorsionCard F.1 p : ℝ) *
            |(NumberField.discr F.1 : ℝ)| ^ (-γ)) := by
        rw [← Finset.mul_sum, finsum_mem_eq_finite_toFinset_sum _ hQset_fin]
    _ ≤ C_fib * Q ^ ((1 + δ) / (2 * ((p : ℝ) - 1))) *
          (C_wt * X_F ^ ((3 : ℝ) / 2 - 1 / ((p : ℝ) + 1) - γ + ε₁)) :=
        mul_le_mul_of_nonneg_left hwt_bd (by positivity)
    _ = (C_fib * C_wt) * (Q ^ ((1 + δ) / (2 * ((p : ℝ) - 1))) *
          Q ^ ((1 / (p : ℝ)) * ((3 : ℝ) / 2 - 1 / ((p : ℝ) + 1) - γ + ε₁))) := by
        dsimp only [X_F]; rw [← Real.rpow_mul hQ_pos.le]; ring
    _ = (C_fib * C_wt) * Q ^ ((1 + δ) / (2 * ((p : ℝ) - 1)) +
          (1 / (p : ℝ)) * ((3 : ℝ) / 2 - 1 / ((p : ℝ) + 1) - γ + ε₁)) := by
        rw [← Real.rpow_add hQ_pos]
    _ ≤ (C_fib * C_wt) *
          Q ^ ((3 : ℝ) / (2 * (p : ℝ)) - 1 / ((p : ℝ) * ((p : ℝ) + 1)) + ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ hexp_le) (by positivity)

/-- **Corollary 1.2 (regular representation $D_p(2p)$, dyadic window)**: for any odd prime `p`,
ambient field `Ω / ℚ`, and `ε > 0`,
$$|\mathscr{F}_{\mathbb{Q}}^{2p, D_p(2p)}(Q)| \ll_{p, \varepsilon}
  Q^{\frac{3}{2p} - \frac{1}{p(p + 1)} + \varepsilon}$$
for all `Q ≥ 1`. -/
theorem exists_ncard_dihedral_regular_le
    (Ω : Type v) [Field Ω] [Algebra ℚ Ω]
    {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ {Q : ℝ}, 1 ≤ Q →
      ((NumberField.dyadicDiscrWindow
        (NumberField.galoisGroupFamily ℚ Ω (2 * p) (dihedralRegularSubgroup p)) Q).ncard : ℝ) ≤
        C * Q ^ ((3 : ℝ) / (2 * (p : ℝ)) - 1 / ((p : ℝ) * ((p : ℝ) + 1)) + ε) := by
  let α : ℝ := (3 : ℝ) / (2 * (p : ℝ)) - 1 / ((p : ℝ) * ((p : ℝ) + 1)) + ε
  obtain ⟨C₀, hC₀, hcum⟩ := exists_ncard_dihedral_regular_cumulative_le Ω hp hp2 hε
  refine ⟨C₀ * (2 : ℝ) ^ α, by positivity, fun {Q} hQ ↦ ?_⟩
  obtain ⟨hfin, hbd⟩ := hcum (Q := 2 * Q) (by linarith)
  have hsub : NumberField.dyadicDiscrWindow
      (NumberField.galoisGroupFamily ℚ Ω (2 * p) (dihedralRegularSubgroup p)) Q ⊆
      {L ∈ NumberField.galoisGroupFamily ℚ Ω (2 * p) (dihedralRegularSubgroup p) |
        |(NumberField.discr L.1 : ℝ)| ≤ 2 * Q} :=
    fun _ hL ↦ ⟨(NumberField.mem_dyadicDiscrWindow_iff.mp hL).1,
      (NumberField.mem_dyadicDiscrWindow_iff.mp hL).2.2⟩
  have hle : ((NumberField.dyadicDiscrWindow
      (NumberField.galoisGroupFamily ℚ Ω (2 * p) (dihedralRegularSubgroup p)) Q).ncard : ℝ) ≤
      ({L ∈ NumberField.galoisGroupFamily ℚ Ω (2 * p) (dihedralRegularSubgroup p) |
        |(NumberField.discr L.1 : ℝ)| ≤ 2 * Q}.ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  calc ((NumberField.dyadicDiscrWindow
        (NumberField.galoisGroupFamily ℚ Ω (2 * p) (dihedralRegularSubgroup p)) Q).ncard : ℝ)
      ≤ C₀ * (2 * Q) ^ α := hle.trans hbd
    _ = C₀ * (2 : ℝ) ^ α * Q ^ α := by
        rw [Real.mul_rpow (by norm_num) (by linarith)]; ring

/-- **Corollary 1.2 (degree-$p$ dihedral extensions $D_p$, cumulative bound)**: for any odd prime
`p`, ambient field `Ω / ℚ`, and `ε > 0`, there exists `C > 0` such that for every `Q ≥ 1`, the set
of degree-`p` dihedral extensions in `galoisGroupFamily ℚ Ω p (dihedralPermSubgroup p)` with
`|d_K| ≤ Q` is finite and has cardinality at most
$$C \, Q^{\frac{3}{p - 1} - \frac{2}{(p + 1)(p - 1)} + \varepsilon}.$$ -/
theorem exists_ncard_dihedral_perm_cumulative_le
    (Ω : Type v) [Field Ω] [Algebra ℚ Ω]
    {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ {Q : ℝ}, 1 ≤ Q →
      let S_Q := {K ∈ NumberField.galoisGroupFamily ℚ Ω p (dihedralPermSubgroup p) |
        |(NumberField.discr K.1 : ℝ)| ≤ Q}
      S_Q.Finite ∧
        (S_Q.ncard : ℝ) ≤
          C * Q ^ ((3 : ℝ) / ((p : ℝ) - 1) - 2 / (((p : ℝ) + 1) * ((p : ℝ) - 1)) + ε) := by
  classical
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    linarith
  have hhalf_lt : ((1 : ℝ) / 2) < (3 : ℝ) / 2 - 1 / ((p : ℝ) + 1) := by
    have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have : 1 / ((p : ℝ) + 1) ≤ (1 : ℝ) / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  let δ : ℝ := ε / 2
  let ε₁ : ℝ := ε / 2
  obtain ⟨C_fib, hC_fib, hfib⟩ := exists_ncard_galoisDihedralOver_le.{v} hp hp2 (δ := δ)
    (by dsimp only [δ]; positivity)
  obtain ⟨C_wt, hC_wt, hwt⟩ := exists_weighted_sum_classGroupTorsionCard_quadratic_rat_le Ω
    hp.two_le (γ := (1 : ℝ) / 2) (by norm_num) hhalf_lt (ε := ε₁) (by dsimp only [ε₁]; positivity)
  refine ⟨(p : ℝ) * C_fib * C_wt, by positivity, fun {Q} hQ ↦ ?_⟩
  intro S_Q
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  let X_F : ℝ := Q ^ ((2 : ℝ) / ((p : ℝ) - 1))
  have hXF_ge1 : 1 ≤ X_F := Real.one_le_rpow hQ (by positivity)
  let Q_set := {F ∈ NumberField.extFamily ℚ Ω 2 | |(NumberField.discr F.1 : ℝ)| ≤ X_F}
  obtain ⟨hQset_fin, hwt_bd⟩ := hwt hXF_ge1
  let M_of : {F : IntermediateField ℚ Ω // FiniteDimensional ℚ F} → ℝ := fun F ↦
    Q ^ ((1 : ℝ) / ((p : ℝ) - 1)) * |(NumberField.discr F.1 : ℝ)| ^ (-(1 : ℝ) / 2)
  have hM_ge1 : ∀ F ∈ Q_set, 1 ≤ M_of F := by
    intro F hF
    have hd_pos : 0 < |(NumberField.discr F.1 : ℝ)| := by
      have := NumberField.three_le_abs_discr_of_mem_extFamily (by norm_num) hF.1; linarith
    have h1 : |(NumberField.discr F.1 : ℝ)| ^ ((1 : ℝ) / 2) ≤ Q ^ ((1 : ℝ) / ((p : ℝ) - 1)) := by
      have hpow := Real.rpow_le_rpow hd_pos.le hF.2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← Real.rpow_mul hQ_pos.le,
        show (2 : ℝ) / ((p : ℝ) - 1) * ((1 : ℝ) / 2) = 1 / ((p : ℝ) - 1) by ring] at hpow
    calc (1 : ℝ) = |(NumberField.discr F.1 : ℝ)| ^ ((1 : ℝ) / 2) *
            |(NumberField.discr F.1 : ℝ)| ^ (-(1 : ℝ) / 2) := by
          rw [← Real.rpow_add hd_pos]; ring_nf; exact (Real.rpow_zero _).symm
      _ ≤ M_of F := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hd_pos.le _)
  let L_set : Set {E : IntermediateField ℚ Ω // FiniteDimensional ℚ E} :=
    ⋃ F ∈ hQset_fin.toFinset, galoisDihedralOver F p (M_of F)
  have hLset_fin : L_set.Finite :=
    hQset_fin.toFinset.finite_toSet.biUnion fun F hF ↦
      (hfib Ω F (hQset_fin.mem_toFinset.mp hF).1 (hM_ge1 F (hQset_fin.mem_toFinset.mp hF))).1
  let ncMap : {E : IntermediateField ℚ Ω // FiniteDimensional ℚ E} →
      {E : IntermediateField ℚ Ω // FiniteDimensional ℚ E} :=
    fun K ↦ ⟨ncField K.1, finiteDimensional_ncField_of_finiteDimensional K⟩
  have hmaps : Set.MapsTo ncMap S_Q L_set := by
    intro K ⟨hK_gal, hK_discr⟩
    obtain ⟨hK_deg, _, φ_G, _⟩ := NumberField.mem_galoisGroupFamily_iff.mp hK_gal
    have _ : @FiniteDimensional ℚ (ncMap K).1 _ _
        (@Algebra.toModule ℚ (ncMap K).1 _ _ DivisionRing.toRatAlgebra) :=
      finiteDimensional_ncField_rat K
    have _ : NumberField (ncMap K).1 := NumberField.of_module_finite (K := ℚ) (L := (ncMap K).1)
    have _ : IsGalois ℚ (ncMap K).1 := isGalois_ncField hK_gal
    let φ : ((ncMap K).1 ≃ₐ[ℚ] (ncMap K).1) ≃* DihedralGroup p :=
      (algAutIntermediateFieldEquiv (ncMap K).1).symm.trans
        (φ_G.trans (dihedralGroupMulEquivPerm hp hp2).symm)
    have hL_deg : @Module.finrank ℚ (ncMap K).1 _ _ Algebra.toModule = 2 * p := by
      have h1 := IsGalois.card_aut_eq_finrank (F := ℚ) (E := (ncMap K).1)
      rw [Nat.card_congr φ.toEquiv, Nat.card_eq_fintype_card, DihedralGroup.card] at h1
      exact h1.symm
    have hK_le : K.1 ≤ (ncMap K).1 := IntermediateField.le_normalClosure K.1
    let K_in : IntermediateField ℚ (ncMap K).1 := subIntermediateField K.1 (ncMap K).1
    let eK_in : K.1 ≃+* K_in := subIntermediateFieldRingEquiv hK_le
    have hKin_deg : Module.finrank ℚ K_in = p :=
      (finrank_rat_eq_of_ringEquiv (m₁ := _) (m₂ := K.1.module') eK_in.symm).trans hK_deg
    let H_K : Subgroup ((ncMap K).1 ≃ₐ[ℚ] (ncMap K).1) := K_in.fixingSubgroup
    have hHK_card : Nat.card H_K = 2 := by
      have htower := Module.finrank_mul_finrank ℚ (fixedField H_K) (ncMap K).1
      have hL_eq : Module.finrank ℚ (ncMap K).1 = 2 * p :=
        (finrank_rat_eq_of_ringEquiv (m₂ := Algebra.toModule) (RingEquiv.refl _)).trans hL_deg
      rw [IntermediateField.finrank_fixedField_eq_card H_K,
        (IntermediateField.equivOfEq
          (IsGalois.fixedField_fixingSubgroup K_in)).toLinearEquiv.finrank_eq,
        hKin_deg, hL_eq, mul_comm 2 p] at htower
      exact Nat.mul_left_cancel hp.pos htower
    have hHK_map_card : Nat.card (H_K.map φ.toMonoidHom) = 2 :=
      (Nat.card_congr (Subgroup.equivMapOfInjective _ φ.toMonoidHom φ.injective).toEquiv).symm.trans
        hHK_card
    obtain ⟨i, hi⟩ := exists_sr_of_card_eq_two hp hp2 hHK_map_card
    have hHK_eq : H_K = (Subgroup.zpowers (DihedralGroup.sr i)).comap φ.toMonoidHom := by
      rw [← hi, Subgroup.comap_map_eq_self_of_injective (f := φ.toMonoidHom) φ.injective]
    obtain ⟨F, hF_ext, hFL, hF_discr_fix, hFp_le_L⟩ :=
      exists_quadratic_subfield_of_galois_dihedral (L := ncMap K) hp hp2 φ
    have hdiscr_mul : (NumberField.discr (ncMap K).1).natAbs =
        (NumberField.discr F.1).natAbs * (NumberField.discr K.1).natAbs ^ 2 := by
      have h1 := natAbs_discr_eq_mul_sq_of_dihedral (L := (ncMap K).1) hp hp2 φ i
      have hK_eq_fix : fixedField ((Subgroup.zpowers (DihedralGroup.sr i)).comap φ.toMonoidHom) =
          K_in := by
        rw [← hHK_eq]; exact IsGalois.fixedField_fixingSubgroup K_in
      have hK_d : (NumberField.discr
          (fixedField ((Subgroup.zpowers (DihedralGroup.sr i)).comap φ.toMonoidHom))).natAbs =
          (NumberField.discr K.1).natAbs :=
        congrArg Int.natAbs (NumberField.discr_eq_discr_of_ringEquiv
          (K := fixedField ((Subgroup.zpowers (DihedralGroup.sr i)).comap φ.toMonoidHom))
          (L := K.1) ((IntermediateField.equivOfEq hK_eq_fix).toRingEquiv.trans eK_in.symm))
      dsimp only at h1
      rw [h1, ← hF_discr_fix, hK_d]
    have hF_abs_eq : |(NumberField.discr F.1 : ℝ)| = ((NumberField.discr F.1).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hK_abs_eq : |(NumberField.discr K.1 : ℝ)| = ((NumberField.discr K.1).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hF_le_XF : |(NumberField.discr F.1 : ℝ)| ≤ X_F := by
      have hposF : 0 < (NumberField.discr F.1).natAbs :=
        Int.natAbs_pos.mpr (NumberField.discr_ne_zero F.1)
      have hpow_nat : (NumberField.discr F.1).natAbs ^ (p - 1) ≤
          (NumberField.discr K.1).natAbs ^ 2 := by
        have h1 : (NumberField.discr F.1).natAbs * (NumberField.discr F.1).natAbs ^ (p - 1) ≤
            (NumberField.discr F.1).natAbs * (NumberField.discr K.1).natAbs ^ 2 := by
          rw [← pow_succ', Nat.sub_add_cancel hp.one_le, ← hdiscr_mul]; exact hFp_le_L
        exact Nat.le_of_mul_le_mul_left h1 hposF
      have hpow_R : |(NumberField.discr F.1 : ℝ)| ^ ((p : ℝ) - 1) ≤ Q ^ (2 : ℝ) := by
        have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub hp.one_le, Nat.cast_one]
        rw [← hcast, Real.rpow_natCast, hF_abs_eq, Real.rpow_two]
        have hnatR : ((NumberField.discr F.1).natAbs : ℝ) ^ (p - 1) ≤
            ((NumberField.discr K.1).natAbs : ℝ) ^ 2 := by exact_mod_cast hpow_nat
        exact hnatR.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (hK_abs_eq ▸ hK_discr) 2)
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hpow_R
        (show 0 ≤ (1 : ℝ) / ((p : ℝ) - 1) by positivity)
      rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp1_pos.ne', Real.rpow_one,
        ← Real.rpow_mul hQ_pos.le, mul_one_div] at h2
      exact h2
    have hF_mem : F ∈ hQset_fin.toFinset := hQset_fin.mem_toFinset.mpr ⟨hF_ext, hF_le_XF⟩
    have hL_mem_fib : ncMap K ∈ galoisDihedralOver F p (M_of F) := by
      refine mem_galoisDihedralOver_iff.mpr ⟨hFL, inferInstance, ⟨φ⟩, ?_⟩
      have hd_pos : 0 < |(NumberField.discr F.1 : ℝ)| := by
        have := NumberField.three_le_abs_discr_of_mem_extFamily (by norm_num) hF_ext; linarith
      have hM_id : ((NumberField.discr F.1).natAbs : ℝ) ^ p * (M_of F ^ 2) ^ (p - 1) =
          ((NumberField.discr F.1).natAbs : ℝ) * Q ^ 2 := by
        rw [← hF_abs_eq, ← Real.rpow_natCast _ p, ← pow_mul, ← Real.rpow_natCast (M_of F)]
        dsimp only [M_of]
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hQ_pos.le,
          ← Real.rpow_mul hd_pos.le, ← mul_assoc,
          mul_comm (|(NumberField.discr F.1 : ℝ)| ^ (p : ℝ)),
          mul_assoc, ← Real.rpow_add hd_pos]
        have hcast : ((2 * (p - 1) : ℕ) : ℝ) = 2 * ((p : ℝ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hp.one_le, Nat.cast_one]
        rw [hcast]
        have he1 : (1 : ℝ) / ((p : ℝ) - 1) * (2 * ((p : ℝ) - 1)) = 2 := by
          field_simp [hp1_pos.ne']
        have he2 : (p : ℝ) + (-(1 : ℝ) / 2) * (2 * ((p : ℝ) - 1)) = 1 := by ring
        rw [he1, he2, Real.rpow_two, Real.rpow_one, mul_comm]
      rw [hM_id, hdiscr_mul]
      push_cast
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (hK_abs_eq ▸ hK_discr) 2) (Nat.cast_nonneg _)
    exact Set.mem_iUnion₂.mpr ⟨F, hF_mem, hL_mem_fib⟩
  have hfiber_card : ∀ L ∈ L_set,
      ({K ∈ S_Q | ncMap K = L}.Finite ∧ {K ∈ S_Q | ncMap K = L}.ncard ≤ p) := by
    intro L hL
    obtain ⟨F, _, hLF⟩ := Set.mem_iUnion₂.mp hL
    obtain ⟨_, hGalL, ⟨φ⟩, _⟩ := mem_galoisDihedralOver_iff.mp hLF
    have _ : @FiniteDimensional ℚ L.1 _ _
        (@Algebra.toModule ℚ L.1 _ _ DivisionRing.toRatAlgebra) := by
      have hfd := L.2
      have heq : L.1.module' = @Algebra.toModule ℚ L.1 _ _ DivisionRing.toRatAlgebra :=
        Subsingleton.elim _ _
      exact heq ▸ hfd
    have _ : IsGalois ℚ L.1 := hGalL
    have hL_deg : @Module.finrank ℚ L.1 _ _ Algebra.toModule = 2 * p := by
      have h1 := IsGalois.card_aut_eq_finrank (F := ℚ) (E := L.1)
      rw [Nat.card_congr φ.toEquiv, Nat.card_eq_fintype_card, DihedralGroup.card] at h1
      exact h1.symm
    let Fib := {K ∈ S_Q | ncMap K = L}
    let Sub2 : Set (Subgroup (DihedralGroup p)) := {H | Nat.card H = 2}
    have hle_of : ∀ K : Fib, K.1.1 ≤ L.1 := fun K ↦
      (congrArg Subtype.val K.2.2) ▸ IntermediateField.le_normalClosure K.1.1
    let toSub : Fib → Sub2 := fun K ↦
      let K_in : IntermediateField ℚ L.1 := subIntermediateField K.1.1 L.1
      have hKin_deg : Module.finrank ℚ K_in = p :=
        (finrank_rat_eq_of_ringEquiv (m₁ := _) (m₂ := K.1.1.module')
          (subIntermediateFieldRingEquiv (hle_of K)).symm).trans
          (NumberField.mem_galoisGroupFamily_iff.mp K.2.1.1).1
      have hcard : Nat.card K_in.fixingSubgroup = 2 := by
        have htower := Module.finrank_mul_finrank ℚ (fixedField K_in.fixingSubgroup) L.1
        have hL_eq : Module.finrank ℚ L.1 = 2 * p :=
          (finrank_rat_eq_of_ringEquiv (m₂ := Algebra.toModule) (RingEquiv.refl _)).trans hL_deg
        rw [IntermediateField.finrank_fixedField_eq_card K_in.fixingSubgroup,
          (IntermediateField.equivOfEq
            (IsGalois.fixedField_fixingSubgroup K_in)).toLinearEquiv.finrank_eq,
          hKin_deg, hL_eq, mul_comm 2 p] at htower
        exact Nat.mul_left_cancel hp.pos htower
      ⟨K_in.fixingSubgroup.map φ.toMonoidHom,
        (Nat.card_congr (Subgroup.equivMapOfInjective _ φ.toMonoidHom
          φ.injective).toEquiv).symm.trans hcard⟩
    have htoSub_inj : Function.Injective toSub := by
      intro K₁ K₂ hEq
      have hmap : (subIntermediateField K₁.1.1 L.1).fixingSubgroup.map φ.toMonoidHom =
          (subIntermediateField K₂.1.1 L.1).fixingSubgroup.map φ.toMonoidHom :=
        congrArg Subtype.val hEq
      have hfix_eq : (subIntermediateField K₁.1.1 L.1).fixingSubgroup =
          (subIntermediateField K₂.1.1 L.1).fixingSubgroup := by
        have hcomap := congrArg (Subgroup.comap φ.toMonoidHom) hmap
        rwa [Subgroup.comap_map_eq_self_of_injective φ.injective,
          Subgroup.comap_map_eq_self_of_injective φ.injective] at hcomap
      have hKin_eq : subIntermediateField K₁.1.1 L.1 = subIntermediateField K₂.1.1 L.1 := by
        rw [← IsGalois.fixedField_fixingSubgroup (subIntermediateField K₁.1.1 L.1), hfix_eq,
          IsGalois.fixedField_fixingSubgroup (subIntermediateField K₂.1.1 L.1)]
      apply Subtype.ext; apply Subtype.ext; ext x
      constructor
      · intro hx
        have h1 : (⟨x, hle_of K₁ hx⟩ : L.1) ∈ subIntermediateField K₁.1.1 L.1 := hx
        rw [hKin_eq] at h1; exact h1
      · intro hx
        have h1 : (⟨x, hle_of K₂ hx⟩ : L.1) ∈ subIntermediateField K₂.1.1 L.1 := hx
        rw [← hKin_eq] at h1; exact h1
    have _ : Finite (Subgroup (DihedralGroup p)) :=
      Finite.of_injective (SetLike.coe : Subgroup _ → Set _) SetLike.coe_injective
    have hSub2_fin : Sub2.Finite := Set.toFinite _
    have hFib_fin : Fib.Finite := Set.finite_coe_iff.mp (Finite.of_injective toSub htoSub_inj)
    have _ := hFib_fin.fintype
    have _ := hSub2_fin.fintype
    refine ⟨hFib_fin, ?_⟩
    calc Fib.ncard = Fintype.card Fib := by
            rw [Set.ncard_eq_toFinset_card _ hFib_fin, ← Fintype.card_coe]
            exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ hFib_fin.mem_toFinset)
      _ ≤ Fintype.card Sub2 := Fintype.card_le_of_injective toSub htoSub_inj
      _ = Sub2.ncard := by
            rw [Set.ncard_eq_toFinset_card _ hSub2_fin, ← Fintype.card_coe]
            exact (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ hSub2_fin.mem_toFinset)).symm
      _ ≤ p := ncard_subgroup_card_eq_two_le hp hp2
  have hSQ_eq : S_Q = ⋃ L ∈ hLset_fin.toFinset, {K ∈ S_Q | ncMap K = L} := by
    ext K
    simp only [Set.mem_iUnion, Set.mem_sep_iff, exists_prop]
    exact ⟨fun hK ↦ ⟨ncMap K, hLset_fin.mem_toFinset.mpr (hmaps hK), hK, rfl⟩,
      fun ⟨_, _, hK, _⟩ ↦ hK⟩
  have hSQ_fin : S_Q.Finite := by
    rw [hSQ_eq]
    exact hLset_fin.toFinset.finite_toSet.biUnion fun L hL ↦
      (hfiber_card L (hLset_fin.mem_toFinset.mp hL)).1
  refine ⟨hSQ_fin, ?_⟩
  have hSQ_le_pL : (S_Q.ncard : ℝ) ≤ (p : ℝ) * (L_set.ncard : ℝ) := by
    have hsub : hSQ_fin.toFinset ⊆
        hLset_fin.toFinset.biUnion fun L ↦
          if hL : L ∈ L_set then (hfiber_card L hL).1.toFinset else ∅ := by
      intro K hK
      have hKS : K ∈ S_Q := hSQ_fin.mem_toFinset.mp hK
      have hKL : ncMap K ∈ L_set := hmaps hKS
      refine Finset.mem_biUnion.mpr ⟨ncMap K, hLset_fin.mem_toFinset.mpr hKL, ?_⟩
      rw [dite_eq_left hKL]
      exact (hfiber_card (ncMap K) hKL).1.mem_toFinset.mpr ⟨hKS, rfl⟩
    have hnat : hSQ_fin.toFinset.card ≤ p * hLset_fin.toFinset.card := by
      calc hSQ_fin.toFinset.card
          ≤ (hLset_fin.toFinset.biUnion fun L ↦
              if hL : L ∈ L_set then (hfiber_card L hL).1.toFinset else ∅).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ L ∈ hLset_fin.toFinset,
              (if hL : L ∈ L_set then (hfiber_card L hL).1.toFinset else ∅).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _L ∈ hLset_fin.toFinset, p := Finset.sum_le_sum fun L hL ↦ by
            have hLL : L ∈ L_set := hLset_fin.mem_toFinset.mp hL
            rw [dite_eq_left hLL]
            rw [← Set.ncard_eq_toFinset_card _ (hfiber_card L hLL).1]
            exact (hfiber_card L hLL).2
        _ = p * hLset_fin.toFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [Set.ncard_eq_toFinset_card _ hSQ_fin, Set.ncard_eq_toFinset_card _ hLset_fin]
    exact_mod_cast hnat
  have hLset_le : (L_set.ncard : ℝ) ≤
      C_fib * C_wt * Q ^ ((3 : ℝ) / ((p : ℝ) - 1) - 2 / (((p : ℝ) + 1) * ((p : ℝ) - 1)) + ε) := by
    have hsum_card : (L_set.ncard : ℝ) ≤
        ∑ F ∈ hQset_fin.toFinset, ((galoisDihedralOver F p (M_of F)).ncard : ℝ) := by
      have hsub : hLset_fin.toFinset ⊆
          hQset_fin.toFinset.biUnion fun F ↦
            if hF : F ∈ Q_set then (hfib Ω F hF.1 (hM_ge1 F hF)).1.toFinset else ∅ := by
        intro L hL
        obtain ⟨F, hF, hLF⟩ := Set.mem_iUnion₂.mp (hLset_fin.mem_toFinset.mp hL)
        refine Finset.mem_biUnion.mpr ⟨F, hF, ?_⟩
        have hFQ : F ∈ Q_set := hQset_fin.mem_toFinset.mp hF
        rw [dite_eq_left hFQ]
        exact (hfib Ω F hFQ.1 (hM_ge1 F hFQ)).1.mem_toFinset.mpr hLF
      have hnat : hLset_fin.toFinset.card ≤
          ∑ F ∈ hQset_fin.toFinset, (galoisDihedralOver F p (M_of F)).ncard := by
        calc hLset_fin.toFinset.card
            ≤ (hQset_fin.toFinset.biUnion fun F ↦
                if hF : F ∈ Q_set then (hfib Ω F hF.1 (hM_ge1 F hF)).1.toFinset else ∅).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ F ∈ hQset_fin.toFinset,
                (if hF : F ∈ Q_set then (hfib Ω F hF.1 (hM_ge1 F hF)).1.toFinset else ∅).card :=
              Finset.card_biUnion_le
          _ = ∑ F ∈ hQset_fin.toFinset, (galoisDihedralOver F p (M_of F)).ncard := by
              refine Finset.sum_congr rfl fun F hF ↦ ?_
              have hFQ : F ∈ Q_set := hQset_fin.mem_toFinset.mp hF
              rw [dite_eq_left hFQ]
              exact (Set.ncard_eq_toFinset_card _ (hfib Ω F hFQ.1 (hM_ge1 F hFQ)).1).symm
      rw [Set.ncard_eq_toFinset_card _ hLset_fin]
      exact_mod_cast hnat
    have hterm : ∀ F ∈ hQset_fin.toFinset,
        ((galoisDihedralOver F p (M_of F)).ncard : ℝ) ≤
          C_fib * Q ^ ((1 + δ) / ((p : ℝ) - 1)) *
            ((classGroupTorsionCard F.1 p : ℝ) *
              |(NumberField.discr F.1 : ℝ)| ^ (-((1 : ℝ) / 2))) := by
      intro F hF
      have hFQ : F ∈ Q_set := hQset_fin.mem_toFinset.mp hF
      have hbd := (hfib Ω F hFQ.1 (hM_ge1 F hFQ)).2
      have hd_ge1 : (1 : ℝ) ≤ |(NumberField.discr F.1 : ℝ)| := by
        have := NumberField.three_le_abs_discr_of_mem_extFamily (by norm_num) hFQ.1; linarith
      have hd_pos : 0 < |(NumberField.discr F.1 : ℝ)| := by linarith
      have hM_le : M_of F ^ (1 + δ) ≤
          Q ^ ((1 + δ) / ((p : ℝ) - 1)) * |(NumberField.discr F.1 : ℝ)| ^ (-((1 : ℝ) / 2)) := by
        dsimp only [M_of]
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hQ_pos.le,
          ← Real.rpow_mul hd_pos.le, one_div_mul_eq_div]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hd_ge1
          (by nlinarith [show 0 < δ by dsimp [δ]; positivity])
      calc ((galoisDihedralOver F p (M_of F)).ncard : ℝ)
          ≤ C_fib * (classGroupTorsionCard F.1 p : ℝ) * M_of F ^ (1 + δ) := hbd
        _ ≤ C_fib * (classGroupTorsionCard F.1 p : ℝ) *
              (Q ^ ((1 + δ) / ((p : ℝ) - 1)) *
                |(NumberField.discr F.1 : ℝ)| ^ (-((1 : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_left hM_le (by positivity)
        _ = C_fib * Q ^ ((1 + δ) / ((p : ℝ) - 1)) *
              ((classGroupTorsionCard F.1 p : ℝ) *
                |(NumberField.discr F.1 : ℝ)| ^ (-((1 : ℝ) / 2))) := by ring
    have hexp_le : (1 + δ) / ((p : ℝ) - 1) +
        (2 / ((p : ℝ) - 1)) * ((3 : ℝ) / 2 - 1 / ((p : ℝ) + 1) - (1 : ℝ) / 2 + ε₁) ≤
        (3 : ℝ) / ((p : ℝ) - 1) - 2 / (((p : ℝ) + 1) * ((p : ℝ) - 1)) + ε := by
      have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      have hcancel : (1 : ℝ) / ((p : ℝ) - 1) +
          (2 / ((p : ℝ) - 1)) * ((3 : ℝ) / 2 - 1 / ((p : ℝ) + 1) - (1 : ℝ) / 2) =
          (3 : ℝ) / ((p : ℝ) - 1) - 2 / (((p : ℝ) + 1) * ((p : ℝ) - 1)) := by
        field_simp [hp1_pos.ne', (show (p : ℝ) + 1 ≠ 0 by linarith)]; ring
      have herr1 : δ / ((p : ℝ) - 1) ≤ δ :=
        div_le_self (by dsimp only [δ]; positivity) (by linarith)
      have herr2 : (2 / ((p : ℝ) - 1)) * ε₁ ≤ ε₁ := by
        have hle1 : (2 : ℝ) / ((p : ℝ) - 1) ≤ 1 := (div_le_one hp1_pos).mpr (by linarith)
        nlinarith [show 0 < ε₁ by dsimp [ε₁]; positivity]
      have hsplit : (1 + δ) / ((p : ℝ) - 1) +
          (2 / ((p : ℝ) - 1)) * ((3 : ℝ) / 2 - 1 / ((p : ℝ) + 1) - (1 : ℝ) / 2 + ε₁) =
          ((1 : ℝ) / ((p : ℝ) - 1) +
            (2 / ((p : ℝ) - 1)) * ((3 : ℝ) / 2 - 1 / ((p : ℝ) + 1) - (1 : ℝ) / 2)) +
          δ / ((p : ℝ) - 1) + (2 / ((p : ℝ) - 1)) * ε₁ := by ring
      rw [hsplit, hcancel]
      dsimp only [δ, ε₁] at herr1 herr2 ⊢
      linarith
    calc (L_set.ncard : ℝ)
        ≤ ∑ F ∈ hQset_fin.toFinset, ((galoisDihedralOver F p (M_of F)).ncard : ℝ) := hsum_card
      _ ≤ ∑ F ∈ hQset_fin.toFinset,
            C_fib * Q ^ ((1 + δ) / ((p : ℝ) - 1)) *
              ((classGroupTorsionCard F.1 p : ℝ) *
                |(NumberField.discr F.1 : ℝ)| ^ (-((1 : ℝ) / 2))) :=
          Finset.sum_le_sum hterm
      _ = C_fib * Q ^ ((1 + δ) / ((p : ℝ) - 1)) *
            (∑ᶠ F ∈ Q_set, (classGroupTorsionCard F.1 p : ℝ) *
              |(NumberField.discr F.1 : ℝ)| ^ (-((1 : ℝ) / 2))) := by
          rw [← Finset.mul_sum, finsum_mem_eq_finite_toFinset_sum _ hQset_fin]
      _ ≤ C_fib * Q ^ ((1 + δ) / ((p : ℝ) - 1)) *
            (C_wt * X_F ^ ((3 : ℝ) / 2 - 1 / ((p : ℝ) + 1) - (1 : ℝ) / 2 + ε₁)) :=
          mul_le_mul_of_nonneg_left hwt_bd (by positivity)
      _ = C_fib * C_wt * (Q ^ ((1 + δ) / ((p : ℝ) - 1)) *
            Q ^ ((2 / ((p : ℝ) - 1)) *
              ((3 : ℝ) / 2 - 1 / ((p : ℝ) + 1) - (1 : ℝ) / 2 + ε₁))) := by
          dsimp only [X_F]; rw [← Real.rpow_mul hQ_pos.le]; ring
      _ = C_fib * C_wt * Q ^ ((1 + δ) / ((p : ℝ) - 1) +
            (2 / ((p : ℝ) - 1)) * ((3 : ℝ) / 2 - 1 / ((p : ℝ) + 1) - (1 : ℝ) / 2 + ε₁)) := by
          rw [← Real.rpow_add hQ_pos]
      _ ≤ C_fib * C_wt *
            Q ^ ((3 : ℝ) / ((p : ℝ) - 1) - 2 / (((p : ℝ) + 1) * ((p : ℝ) - 1)) + ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ hexp_le) (by positivity)
  calc (S_Q.ncard : ℝ)
      ≤ (p : ℝ) * (L_set.ncard : ℝ) := hSQ_le_pL
    _ ≤ (p : ℝ) * (C_fib * C_wt *
          Q ^ ((3 : ℝ) / ((p : ℝ) - 1) - 2 / (((p : ℝ) + 1) * ((p : ℝ) - 1)) + ε)) :=
        mul_le_mul_of_nonneg_left hLset_le hp_pos.le
    _ = (p : ℝ) * C_fib * C_wt *
          Q ^ ((3 : ℝ) / ((p : ℝ) - 1) - 2 / (((p : ℝ) + 1) * ((p : ℝ) - 1)) + ε) := by ring

/-- **Corollary 1.2 (degree-$p$ dihedral extensions $D_p$, dyadic window)**: for any odd prime `p`,
ambient field `Ω / ℚ`, and `ε > 0`,
$$|\mathscr{F}_{\mathbb{Q}}^{p, D_p}(Q)| \ll_{p, \varepsilon}
  Q^{\frac{3}{p - 1} - \frac{2}{(p + 1)(p - 1)} + \varepsilon}$$
for all `Q ≥ 1`. -/
theorem exists_ncard_dihedral_perm_le
    (Ω : Type v) [Field Ω] [Algebra ℚ Ω]
    {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ {Q : ℝ}, 1 ≤ Q →
      ((NumberField.dyadicDiscrWindow
        (NumberField.galoisGroupFamily ℚ Ω p (dihedralPermSubgroup p)) Q).ncard : ℝ) ≤
        C * Q ^ ((3 : ℝ) / ((p : ℝ) - 1) - 2 / (((p : ℝ) + 1) * ((p : ℝ) - 1)) + ε) := by
  let α : ℝ := (3 : ℝ) / ((p : ℝ) - 1) - 2 / (((p : ℝ) + 1) * ((p : ℝ) - 1)) + ε
  obtain ⟨C₀, hC₀, hcum⟩ := exists_ncard_dihedral_perm_cumulative_le Ω hp hp2 hε
  refine ⟨C₀ * (2 : ℝ) ^ α, by positivity, fun {Q} hQ ↦ ?_⟩
  obtain ⟨hfin, hbd⟩ := hcum (Q := 2 * Q) (by linarith)
  have hsub : NumberField.dyadicDiscrWindow
      (NumberField.galoisGroupFamily ℚ Ω p (dihedralPermSubgroup p)) Q ⊆
      {K ∈ NumberField.galoisGroupFamily ℚ Ω p (dihedralPermSubgroup p) |
        |(NumberField.discr K.1 : ℝ)| ≤ 2 * Q} :=
    fun _ hK ↦ ⟨(NumberField.mem_dyadicDiscrWindow_iff.mp hK).1,
      (NumberField.mem_dyadicDiscrWindow_iff.mp hK).2.2⟩
  have hle : ((NumberField.dyadicDiscrWindow
      (NumberField.galoisGroupFamily ℚ Ω p (dihedralPermSubgroup p)) Q).ncard : ℝ) ≤
      ({K ∈ NumberField.galoisGroupFamily ℚ Ω p (dihedralPermSubgroup p) |
        |(NumberField.discr K.1 : ℝ)| ≤ 2 * Q}.ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  calc ((NumberField.dyadicDiscrWindow
        (NumberField.galoisGroupFamily ℚ Ω p (dihedralPermSubgroup p)) Q).ncard : ℝ)
      ≤ C₀ * (2 * Q) ^ α := hle.trans hbd
    _ = C₀ * (2 : ℝ) ^ α * Q ^ α := by
        rw [Real.mul_rpow (by norm_num) (by linarith)]; ring

end Corollary12

/-! ### 3. Joint Non-Vacuity Witness ($K = \mathbb{Q}[x]/(x^3 - x + 1)$, $D_3$ and $D_3(6)$) -/

section Witness

/-- Discriminant computation `|d_L| = 23^3 = 12167` for a Galois `D_3`-closure `L` of a
non-Galois cubic field `K` of discriminant `-23`. -/
private theorem cubic23_discr_normalClosure_eq
    (K L : {E : IntermediateField ℚ ℂ // FiniteDimensional ℚ E})
    [NumberField L.1] [IsGalois ℚ L.1]
    (hK_deg : Module.finrank ℚ K.1 = 3)
    (hK_discr : NumberField.discr K.1 = -23)
    (hL_deg : @Module.finrank ℚ L.1 _ _ Algebra.toModule = 6)
    (hK_le : K.1 ≤ L.1)
    (φ_D3 : (L.1 ≃ₐ[ℚ] L.1) ≃* DihedralGroup 3) :
    (NumberField.discr L.1).natAbs = 12167 := by
  let K_in : IntermediateField ℚ L.1 := subIntermediateField K.1 L.1
  let eK_in : K.1 ≃+* K_in := subIntermediateFieldRingEquiv hK_le
  have hKin_deg : Module.finrank ℚ K_in = 3 :=
    (finrank_rat_eq_of_ringEquiv (m₁ := _) (m₂ := K.1.module') eK_in.symm).trans hK_deg
  have hHK_card : Nat.card K_in.fixingSubgroup = 2 := by
    have htower := Module.finrank_mul_finrank ℚ (fixedField K_in.fixingSubgroup) L.1
    rw [IntermediateField.finrank_fixedField_eq_card K_in.fixingSubgroup,
      (IntermediateField.equivOfEq
        (IsGalois.fixedField_fixingSubgroup K_in)).toLinearEquiv.finrank_eq,
      hKin_deg, hL_deg] at htower
    omega
  have hHK_map : Nat.card (K_in.fixingSubgroup.map φ_D3.toMonoidHom) = 2 :=
    (Nat.card_congr (Subgroup.equivMapOfInjective _ φ_D3.toMonoidHom
      φ_D3.injective).toEquiv).symm.trans hHK_card
  obtain ⟨i, hi⟩ := exists_sr_of_card_eq_two Nat.prime_three (by norm_num) hHK_map
  have hHK_eq : K_in.fixingSubgroup =
      (Subgroup.zpowers (DihedralGroup.sr i)).comap φ_D3.toMonoidHom := by
    rw [← hi, Subgroup.comap_map_eq_self_of_injective (f := φ_D3.toMonoidHom) φ_D3.injective]
  obtain ⟨F, hF_ext, _, hF_discr_fix, _⟩ :=
    exists_quadratic_subfield_of_galois_dihedral (L := L) Nat.prime_three (by norm_num) φ_D3
  have hmul := natAbs_discr_eq_mul_sq_of_dihedral (L := L.1) Nat.prime_three (by norm_num) φ_D3 i
  dsimp only at hmul
  have hK_eq_fix : fixedField ((Subgroup.zpowers (DihedralGroup.sr i)).comap φ_D3.toMonoidHom) =
      K_in := by
    rw [← hHK_eq]; exact IsGalois.fixedField_fixingSubgroup K_in
  have hK_d : (NumberField.discr
      (fixedField ((Subgroup.zpowers (DihedralGroup.sr i)).comap φ_D3.toMonoidHom))).natAbs =
      23 := by
    have h1 := congrArg Int.natAbs (NumberField.discr_eq_discr_of_ringEquiv
      (K := fixedField ((Subgroup.zpowers (DihedralGroup.sr i)).comap φ_D3.toMonoidHom))
      (L := K.1) ((IntermediateField.equivOfEq hK_eq_fix).toRingEquiv.trans eK_in.symm))
    rw [h1, hK_discr]; decide
  rw [← hF_discr_fix, hK_d] at hmul
  have hdF_ge3 : 3 ≤ (NumberField.discr F.1).natAbs := by
    have h3 := NumberField.three_le_abs_discr_of_mem_extFamily (by norm_num) hF_ext
    have hcast : ((NumberField.discr F.1).natAbs : ℝ) = |(NumberField.discr F.1 : ℝ)| := by
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
    exact_mod_cast (hcast.symm ▸ h3)
  let H_F := (TauCeti.dihedralRotations 3).comap φ_D3.toMonoidHom
  let F_in := fixedField H_F
  have hcardHF : Nat.card H_F = 3 := by
    have eH : H_F ≃ TauCeti.dihedralRotations 3 :=
      { toFun := fun ⟨g, hg⟩ ↦ ⟨φ_D3 g, hg⟩
        invFun := fun ⟨h, hh⟩ ↦ ⟨φ_D3.symm h, by simpa [H_F] using hh⟩
        left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (φ_D3.symm_apply_apply g)
        right_inv := fun ⟨h, _⟩ ↦ Subtype.ext (φ_D3.apply_symm_apply h) }
    rw [Nat.card_congr eH, TauCeti.card_dihedralRotations 3]
  have hFin_deg : Module.finrank ℚ F_in = 2 := by
    have htower := Module.finrank_mul_finrank ℚ F_in L.1
    rw [IntermediateField.finrank_fixedField_eq_card, hcardHF, hL_deg] at htower
    omega
  have _ : IsGalois F_in L.1 := IsGalois.tower_top_of_isGalois ℚ F_in L.1
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have _ : IsCyclic (L.1 ≃ₐ[F_in] L.1) :=
    isCyclic_of_prime_card (by
      rw [IsGalois.card_aut_eq_finrank, IntermediateField.finrank_fixedField_eq_card, hcardHF])
  have _ : IsAbelianGalois F_in L.1 := IsAbelianGalois.of_isCyclic F_in L.1
  obtain ⟨a_3, m, _, _, _, _, _, _, _, hcond_eq⟩ :=
    exists_conductor_decomposition_of_dihedral (F := F_in) (L := L.1) hFin_deg
      Nat.prime_three (by norm_num) φ_D3
  have hsq_eq : 23 ^ 2 = ((NumberField.discr F.1).natAbs * (Ideal.absNorm a_3 * m ^ 2)) ^ 2 := by
    have h1 : (NumberField.discr F.1).natAbs * 23 ^ 2 =
        (NumberField.discr F.1).natAbs *
          ((NumberField.discr F.1).natAbs * (Ideal.absNorm a_3 * m ^ 2)) ^ 2 := by
      calc (NumberField.discr F.1).natAbs * 23 ^ 2
          = (NumberField.discr L.1).natAbs := hmul.symm
        _ = (NumberField.discr F_in).natAbs ^ 3 * (Ideal.absNorm a_3 * m ^ 2) ^ 2 := hcond_eq
        _ = (NumberField.discr F.1).natAbs *
              ((NumberField.discr F.1).natAbs * (Ideal.absNorm a_3 * m ^ 2)) ^ 2 := by
            rw [← hF_discr_fix]; ring
    exact Nat.mul_left_cancel (by omega) h1
  have hprod23 : (NumberField.discr F.1).natAbs * (Ideal.absNorm a_3 * m ^ 2) = 23 :=
    Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq_eq.symm
  have hdF_eq23 : (NumberField.discr F.1).natAbs = 23 := by
    have hdvd : (NumberField.discr F.1).natAbs ∣ 23 :=
      ⟨Ideal.absNorm a_3 * m ^ 2, hprod23.symm⟩
    exact ((Nat.dvd_prime (by decide : Nat.Prime 23)).mp hdvd).resolve_left (by omega)
  rw [hmul, hdF_eq23]; norm_num

/-- **Joint intended-domain non-vacuity witness for Corollary 1.2**:
the cubic field $K = \mathbb{Q}[x]/(x^3 - x + 1) \subset \mathbb{C}$ (discriminant $-23$,
non-Galois with Galois closure $L = \widetilde{K}$ of degree $6$, Galois group $D_3 = S_3$, and
$|d_L| = 23^3 = 12167$) witnesses simultaneously:
1. $K \in \mathscr{F}_{\mathbb{Q}}^{3, D_3}(16)$, so the degree-$3$ dihedral window is nonempty;
2. $L \in \mathscr{F}_{\mathbb{Q}}^{6, D_3(6)}(8192)$, so the regular $D_3(6)$ window is nonempty;
3. Both Corollary 1.2 bounds hold simultaneously on these windows. -/
theorem dihedral_cubic23_joint_witness :
    1 ≤ (NumberField.dyadicDiscrWindow
        (NumberField.galoisGroupFamily ℚ ℂ 3 (dihedralPermSubgroup 3)) 16).ncard ∧
      1 ≤ (NumberField.dyadicDiscrWindow
        (NumberField.galoisGroupFamily ℚ ℂ (2 * 3) (dihedralRegularSubgroup 3)) 8192).ncard ∧
      (∃ C₁ > (0 : ℝ),
        ((NumberField.dyadicDiscrWindow
          (NumberField.galoisGroupFamily ℚ ℂ 3 (dihedralPermSubgroup 3)) 16).ncard : ℝ) ≤
          C₁ * (16 : ℝ) ^ ((3 : ℝ) / ((3 : ℝ) - 1) -
            2 / (((3 : ℝ) + 1) * ((3 : ℝ) - 1)) + (1 / 4 : ℝ))) ∧
      (∃ C₂ > (0 : ℝ),
        ((NumberField.dyadicDiscrWindow
          (NumberField.galoisGroupFamily ℚ ℂ (2 * 3) (dihedralRegularSubgroup 3)) 8192).ncard :
            ℝ) ≤
          C₂ * (8192 : ℝ) ^ ((3 : ℝ) / (2 * (3 : ℝ)) -
            1 / ((3 : ℝ) * ((3 : ℝ) + 1)) + (1 / 4 : ℝ))) := by
  classical
  let f : Polynomial ℚ := Polynomial.X ^ 3 - Polynomial.X + 1
  have hf_irred : Irreducible f := TauCeti.NumberField.Cubic23.irreducible_X_pow_three_sub_X_add_one
  have hf_deg : f.natDegree = 3 := by dsimp only [f]; compute_degree!
  have hfc_deg : 0 < (f.map (algebraMap ℚ ℂ)).degree := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero hf_irred.ne_zero),
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective, hf_deg]
    exact WithBot.coe_pos.mpr (by norm_num)
  obtain ⟨r, hr_root⟩ := Complex.exists_root hfc_deg
  have hr_eq : r ^ 3 - r + 1 = 0 := by
    simpa [f, Polynomial.IsRoot.def, Polynomial.eval_map] using hr_root
  have hr_int : IsIntegral ℚ r := ⟨f, by dsimp only [f]; monicity!, by simpa [f] using hr_eq⟩
  let K_field : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {r}
  have hK_fd_m : @FiniteDimensional ℚ K_field _ _ K_field.module' :=
    IntermediateField.adjoin.finiteDimensional hr_int
  have _ : @FiniteDimensional ℚ K_field _ _ Algebra.toModule := by
    obtain hEq : K_field.module' = @Algebra.toModule ℚ K_field _ _ DivisionRing.toRatAlgebra :=
      Subsingleton.elim _ _
    exact hEq ▸ hK_fd_m
  have _ : NumberField K_field := NumberField.of_module_finite (K := ℚ) (L := K_field)
  let K : {E : IntermediateField ℚ ℂ // FiniteDimensional ℚ E} := ⟨K_field, hK_fd_m⟩
  let rK : K.1 := ⟨r, IntermediateField.subset_adjoin ℚ {r} rfl⟩
  have hrK_eq : rK ^ 3 - rK + 1 = 0 := Subtype.ext hr_eq
  have hrK_gen : Algebra.adjoin ℚ {rK} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x.1 ∈ (IntermediateField.adjoin ℚ {r}).toSubalgebra := x.2
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hr_int.isAlgebraic] at hx
    have hmap : (Algebra.adjoin ℚ {rK}).map K.1.val = Algebra.adjoin ℚ {r} := by
      rw [AlgHom.map_adjoin, Set.image_singleton]; rfl
    rw [← hmap] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    exact (Subtype.ext hyx) ▸ hy
  obtain ⟨θ, hθ_min, hθ_gen⟩ :=
    TauCeti.NumberField.Cubic23.exists_minpoly_eq_and_adjoin_eq_top_of_root hrK_eq hrK_gen
  have hK_deg : Module.finrank ℚ K.1 = 3 :=
    TauCeti.NumberField.Cubic23.finrank_eq_three hθ_min hθ_gen
  have hK_discr : NumberField.discr K.1 = -23 :=
    TauCeti.NumberField.Cubic23.discr_eq_neg_twenty_three hθ_min hθ_gen
  have hK_notGal : ¬ IsGalois ℚ K.1 :=
    TauCeti.NumberField.Cubic23.not_isGalois hθ_min hθ_gen
  let L_field : IntermediateField ℚ ℂ := ncField K.1
  have hL_fd_m : @FiniteDimensional ℚ L_field _ _ L_field.module' :=
    finiteDimensional_ncField_of_finiteDimensional K
  have _ : @FiniteDimensional ℚ L_field _ _
      (@Algebra.toModule ℚ L_field _ _ DivisionRing.toRatAlgebra) :=
    finiteDimensional_ncField_rat K
  have _ : NumberField L_field := NumberField.of_module_finite (K := ℚ) (L := L_field)
  let L : {E : IntermediateField ℚ ℂ // FiniteDimensional ℚ E} := ⟨L_field, hL_fd_m⟩
  have _ : IsGalois ℚ L.1 := by
    have hsplits : ∀ s ∈ ({r} : Set ℂ),
        IsSeparable ℚ s ∧ ((minpoly ℚ s).map (algebraMap ℚ ℂ)).Splits := by
      intro s hs
      rw [Set.mem_singleton_iff.mp hs]
      exact ⟨(minpoly.irreducible hr_int).separable, IsAlgClosed.splits _⟩
    have hgal := TauCeti.isGalois_normalClosure_adjoin hsplits
    rw [← rat_algebra_eq L_field.algebra' DivisionRing.toRatAlgebra]
    exact hgal
  have hL_norm_alg : @Normal ℚ L.1 _ _ L.1.algebra' := by
    rw [rat_algebra_eq L.1.algebra' DivisionRing.toRatAlgebra]
    exact inferInstance
  have hcard_emb : Nat.card (@AlgHom ℚ K.1 L.1 Field.toSemifield.toCommSemiring
      (SubsemiringClass.toCommSemiring K.1).toSemiring
      (SubsemiringClass.toCommSemiring L.1).toSemiring K.1.algebra' L.1.algebra') = 3 := by
    have hK_sep : @Algebra.IsSeparable ℚ K.1 _ _ K.1.algebra' := by
      rw [rat_algebra_eq K.1.algebra' DivisionRing.toRatAlgebra]; exact inferInstance
    have hle : K.1 ≤ L.1 := IntermediateField.le_normalClosure K.1
    have hne : Nonempty (@AlgHom ℚ K.1 L.1 Field.toSemifield.toCommSemiring
        (SubsemiringClass.toCommSemiring K.1).toSemiring
        (SubsemiringClass.toCommSemiring L.1).toSemiring K.1.algebra' L.1.algebra') :=
      ⟨@IntermediateField.inclusion ℚ ℂ _ _ _ K.1 L.1 hle⟩
    have h1 : Fintype.card (@AlgHom ℚ K.1 L.1 Field.toSemifield.toCommSemiring
        (SubsemiringClass.toCommSemiring K.1).toSemiring
        (SubsemiringClass.toCommSemiring L.1).toSemiring K.1.algebra' L.1.algebra') =
        @Module.finrank ℚ K.1 _ _ K.1.module' :=
      @AlgHom.card_of_normal ℚ K.1 L.1 _ _ _ K.1.algebra' L.1.algebra' K.2 hK_sep hL_norm_alg hne
    rw [Nat.card_eq_fintype_card, h1]
    exact (finrank_rat_eq_of_ringEquiv (RingEquiv.refl K.1)).trans hK_deg
  have eK : (@AlgHom ℚ K.1 L.1 Field.toSemifield.toCommSemiring
      (SubsemiringClass.toCommSemiring K.1).toSemiring
      (SubsemiringClass.toCommSemiring L.1).toSemiring K.1.algebra' L.1.algebra') ≃ Fin 3 :=
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, hcard_emb])
  let permHom := NumberField.normalClosurePermHom K eK
  have hperm_inj : Function.Injective permHom := NumberField.normalClosurePermHom_injective K eK
  let eGal_alg : (L.1 ≃ₐ[ℚ] L.1) ≃*
      (@AlgEquiv ℚ L.1 L.1 Field.toSemifield.toCommSemiring
        (SubsemiringClass.toCommSemiring L.1).toSemiring
        (SubsemiringClass.toCommSemiring L.1).toSemiring L.1.algebra' L.1.algebra') :=
    (algAutIntermediateFieldEquiv L.1).symm
  have hcard_gal_eq : Nat.card (L.1 ≃ₐ[ℚ] L.1) = Nat.card permHom.range := by
    let ePerm : (@AlgEquiv ℚ L.1 L.1 Field.toSemifield.toCommSemiring
        (SubsemiringClass.toCommSemiring L.1).toSemiring
        (SubsemiringClass.toCommSemiring L.1).toSemiring L.1.algebra' L.1.algebra') ≃
        permHom.range :=
      Equiv.ofBijective permHom.rangeRestrict
        ⟨fun _ _ h ↦ hperm_inj (Subtype.ext_iff.mp h), permHom.rangeRestrict_surjective⟩
    exact Nat.card_congr (eGal_alg.toEquiv.trans ePerm)
  have hcard_gal_dvd6 : Nat.card (L.1 ≃ₐ[ℚ] L.1) ∣ 6 := by
    have h1 : Nat.card permHom.range ∣ Nat.card (Equiv.Perm (Fin 3)) :=
      Subgroup.card_subgroup_dvd_card _
    simp only [← hcard_gal_eq, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at h1
    simpa [Nat.factorial] using h1
  have hK_le : K.1 ≤ L.1 := IntermediateField.le_normalClosure K.1
  have h3_dvd_L : 3 ∣ @Module.finrank ℚ L.1 _ _ Algebra.toModule := by
    let K_in : IntermediateField ℚ L.1 := subIntermediateField K.1 L.1
    let eK_in : K.1 ≃+* K_in := subIntermediateFieldRingEquiv hK_le
    have hKin_deg : Module.finrank ℚ K_in = 3 :=
      (finrank_rat_eq_of_ringEquiv (m₁ := _) (m₂ := K.1.module') eK_in.symm).trans hK_deg
    have htower := Module.finrank_mul_finrank ℚ K_in L.1
    rw [hKin_deg] at htower
    exact ⟨Module.finrank K_in L.1, htower.symm⟩
  have hL_ne3 : @Module.finrank ℚ L.1 _ _ Algebra.toModule ≠ 3 := by
    intro h3
    have hL_3 : Module.finrank ℚ L.1 = 3 :=
      (finrank_rat_eq_of_ringEquiv (m₁ := L.1.module') (m₂ := Algebra.toModule)
        (RingEquiv.refl L.1)).trans h3
    have hKL : K.1 = L.1 := intermediateField_eq_of_le_of_finrank_eq hK_le (hK_deg.trans hL_3.symm)
    exact hK_notGal (hKL ▸ inferInstance)
  have hL_deg_alg : @Module.finrank ℚ L.1 _ _ Algebra.toModule = 6 := by
    rw [IsGalois.card_aut_eq_finrank] at hcard_gal_dvd6
    have hle6 : @Module.finrank ℚ L.1 _ _ Algebra.toModule ≤ 6 :=
      Nat.le_of_dvd (by norm_num) hcard_gal_dvd6
    have hL_pos : 0 < @Module.finrank ℚ L.1 _ _ Algebra.toModule := Module.finrank_pos
    obtain ⟨m, hm⟩ := h3_dvd_L
    have : m = 2 := by omega
    omega
  have hL_deg : Module.finrank ℚ L.1 = 6 :=
    (finrank_rat_eq_of_ringEquiv (m₁ := L.1.module') (m₂ := Algebra.toModule)
      (RingEquiv.refl L.1)).trans hL_deg_alg
  have hperm_range : permHom.range = dihedralPermSubgroup 3 := by
    rw [dihedralPermSubgroup_three_eq_top]
    refine Subgroup.eq_top_of_card_eq _ ?_
    rw [← hcard_gal_eq, IsGalois.card_aut_eq_finrank, hL_deg_alg,
      Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hK_mem_D3 : K ∈ NumberField.dyadicDiscrWindow
      (NumberField.galoisGroupFamily ℚ ℂ 3 (dihedralPermSubgroup 3)) 16 := by
    refine NumberField.mem_dyadicDiscrWindow_iff.mpr
      ⟨(NumberField.mem_galoisGroupFamily_iff_permRange (k := ℚ) (Ω := ℂ) (d := 3)
        (G := dihedralPermSubgroup 3)).mpr
        ⟨NumberField.mem_extFamily_iff.mpr hK_deg, eK, hperm_range⟩, ?_, ?_⟩ <;>
      · rw [hK_discr]; norm_num
  have hL_nc : ncField L.1 = L.1 :=
    @IntermediateField.normalClosure_of_normal ℚ ℂ _ _ _ L.1 hL_norm_alg
  let eNC : @AlgEquiv ℚ L.1 (ncField L.1) Field.toSemifield.toCommSemiring
      (SubsemiringClass.toCommSemiring L.1).toSemiring
      (SubsemiringClass.toCommSemiring (ncField L.1)).toSemiring
      L.1.algebra' (ncField L.1).algebra' :=
    @IntermediateField.equivOfEq ℚ _ ℂ _ _ L.1 (ncField L.1) hL_nc.symm
  let φ_D3_alg : (@AlgEquiv ℚ L.1 L.1 Field.toSemifield.toCommSemiring
      (SubsemiringClass.toCommSemiring L.1).toSemiring
      (SubsemiringClass.toCommSemiring L.1).toSemiring L.1.algebra' L.1.algebra') ≃*
      DihedralGroup 3 :=
    ((MulEquiv.ofBijective permHom.rangeRestrict ⟨fun _ _ h ↦ hperm_inj (Subtype.ext_iff.mp h),
        permHom.rangeRestrict_surjective⟩).trans
      (MulEquiv.subgroupCongr hperm_range)).trans
      (dihedralGroupMulEquivPerm Nat.prime_three (by norm_num)).symm
  let φ_D3 : (L.1 ≃ₐ[ℚ] L.1) ≃* DihedralGroup 3 := eGal_alg.trans φ_D3_alg
  have hL_mem_reg : L ∈ NumberField.galoisGroupFamily ℚ ℂ (2 * 3) (dihedralRegularSubgroup 3) := by
    let embToGal :
        (@AlgHom ℚ L.1 (ncField L.1) Field.toSemifield.toCommSemiring
          (SubsemiringClass.toCommSemiring L.1).toSemiring
          (SubsemiringClass.toCommSemiring (ncField L.1)).toSemiring
          L.1.algebra' (ncField L.1).algebra') ≃
          (@AlgEquiv ℚ L.1 L.1 Field.toSemifield.toCommSemiring
            (SubsemiringClass.toCommSemiring L.1).toSemiring
            (SubsemiringClass.toCommSemiring L.1).toSemiring L.1.algebra' L.1.algebra') :=
      { toFun := fun τ ↦
          @AlgEquiv.ofBijective ℚ L.1 L.1 Field.toSemifield.toCommSemiring
            (SubsemiringClass.toCommSemiring L.1).toSemiring
            (SubsemiringClass.toCommSemiring L.1).toSemiring L.1.algebra' L.1.algebra'
            (eNC.symm.toAlgHom.comp τ)
            (@intermediateField_algHom_bijective ℚ ℂ _ _ _ L.1 L.2 (eNC.symm.toAlgHom.comp τ))
        invFun := fun σ ↦ eNC.toAlgHom.comp σ.toAlgHom
        left_inv := fun τ ↦ by ext x; simp
        right_inv := fun σ ↦ by ext x; simp }
    let eL : (@AlgHom ℚ L.1 (ncField L.1) Field.toSemifield.toCommSemiring
        (SubsemiringClass.toCommSemiring L.1).toSemiring
        (SubsemiringClass.toCommSemiring (ncField L.1)).toSemiring
        L.1.algebra' (ncField L.1).algebra') ≃ Fin (2 * 3) :=
      (embToGal.trans φ_D3_alg.toEquiv).trans (dihedralRegularEquiv 3)
    let φL : (@AlgEquiv ℚ (ncField L.1) (ncField L.1) Field.toSemifield.toCommSemiring
        (SubsemiringClass.toCommSemiring (ncField L.1)).toSemiring
        (SubsemiringClass.toCommSemiring (ncField L.1)).toSemiring
        (ncField L.1).algebra' (ncField L.1).algebra') ≃* dihedralRegularSubgroup 3 :=
      ((galConjMulEquiv eNC).trans φ_D3_alg).trans (dihedralGroupMulEquivRegular 3)
    have hL_deg_m : @Module.finrank ℚ L.1 _ _ L.1.module' = 2 * 3 := hL_deg
    refine NumberField.mem_galoisGroupFamily_iff.mpr ⟨hL_deg_m, eL, φL, fun σ τ ↦ ?_⟩
    have hmul : embToGal (σ.toAlgHom.comp τ) =
        ((eNC.trans σ).trans eNC.symm) * embToGal τ := by
      ext x; rfl
    have hlhs : eL (σ.toAlgHom.comp τ) =
        dihedralRegularEquiv 3 (φ_D3_alg (embToGal (σ.toAlgHom.comp τ))) := rfl
    have hrhs : (φL σ : Equiv.Perm (Fin (2 * 3))) (eL τ) =
        dihedralRegularEquiv 3 (φ_D3_alg ((eNC.trans σ).trans eNC.symm) *
          φ_D3_alg (embToGal τ)) := by
      change ((dihedralGroupMulEquivRegular 3 (φ_D3_alg ((eNC.trans σ).trans eNC.symm)) :
        Equiv.Perm (Fin (2 * 3))) (dihedralRegularEquiv 3 (φ_D3_alg (embToGal τ)))) = _
      rw [dihedralGroupMulEquivRegular_coe_apply, Equiv.symm_apply_apply]
    rw [hlhs, hrhs, hmul, map_mul]
  have hL_discr_nat : (NumberField.discr L.1).natAbs = 12167 :=
    cubic23_discr_normalClosure_eq K L hK_deg hK_discr hL_deg_alg hK_le φ_D3
  have hL_mem_win : L ∈ NumberField.dyadicDiscrWindow
      (NumberField.galoisGroupFamily ℚ ℂ (2 * 3) (dihedralRegularSubgroup 3)) 8192 := by
    refine NumberField.mem_dyadicDiscrWindow_iff.mpr ⟨hL_mem_reg, ?_, ?_⟩ <;>
      · rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, hL_discr_nat]; norm_num
  have h1_pos : 1 ≤ (NumberField.dyadicDiscrWindow
      (NumberField.galoisGroupFamily ℚ ℂ 3 (dihedralPermSubgroup 3)) 16).ncard :=
    (Set.ncard_pos (NumberField.finite_dyadicDiscrWindow _ _)).mpr ⟨K, hK_mem_D3⟩
  have h2_pos : 1 ≤ (NumberField.dyadicDiscrWindow
      (NumberField.galoisGroupFamily ℚ ℂ (2 * 3) (dihedralRegularSubgroup 3)) 8192).ncard :=
    (Set.ncard_pos (NumberField.finite_dyadicDiscrWindow _ _)).mpr ⟨L, hL_mem_win⟩
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_ncard_dihedral_perm_le ℂ Nat.prime_three (by norm_num)
    (ε := (1 / 4 : ℝ)) (by norm_num)
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_ncard_dihedral_regular_le ℂ Nat.prime_three (by norm_num)
    (ε := (1 / 4 : ℝ)) (by norm_num)
  exact ⟨h1_pos, h2_pos,
    ⟨C₁, hC₁, by simpa using hbd₁ (by norm_num : (1 : ℝ) ≤ 16)⟩,
    ⟨C₂, hC₂, by simpa using hbd₂ (by norm_num : (1 : ℝ) ≤ 8192)⟩⟩

end Witness

end Papers.arxiv_2309_07204
