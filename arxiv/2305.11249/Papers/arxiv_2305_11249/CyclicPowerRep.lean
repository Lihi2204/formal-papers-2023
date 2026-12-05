module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernat Bassols-Cornudella, Francesco
   Viganò, "Binomial Cayley Graphs and Applications to Dynamics on Finite Spaces",
   arXiv:2305.11249, https://arxiv.org/abs/2305.11249, DOI: https://doi.org/10.5802/alco.361.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11249.CyclicPowerSpectrum
public import TauCeti.RepresentationTheory.Tensor.Pi.Basic
public import TauCeti.RepresentationTheory.Tensor.Power

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.RepresentationTheory.Maschke
import TauCeti.RepresentationTheory.Irreducible

/-!
# Tensor-Power Representations on $(\mathbb{Z}_m)^n$ and Equal-Order Group Products

Formalization of Section 4.3 (`\label{section.binomial_weight_function_Zm^n_representation}`) and
Remark 4.1 (`accepted_arxiv.tex`, lines 555–557) of Bernat Bassols-Cornudella and Francesco Viganò,
*Binomial Cayley Graphs and Applications to Dynamics on Finite Spaces*
(`accepted_arxiv.tex`), over Mathlib, `TauCeti`, and
`Papers.«arxiv-2305.11249».CyclicPowerSpectrum`.

## Main declarations

- Section 4.3 tensor-power representation for $\mathsf{Z}_k$ on $(\mathbb{Z}_m)^n$:
  `cyclicShiftRep`, `cyclicShiftRep_apply`, `cyclicShiftRep_single`, `character_cyclicShiftRep`,
  `cyclicDirectPowerRep`, `cyclicDirectPowerRep_apply`, `cyclicDirectPowerRep_single`,
  `character_cyclicDirectPowerRep`, `orderedCyclicBasisTensor`,
  `tensorPower_cyclicDirectPowerRep_orderedCyclicBasisTensor`,
  `linearIndependent_orderedCyclicBasisTensor`, `orderedCyclicTensorSubrep`,
  `orderedCyclicTensorBasis`, `finrank_orderedCyclicTensorSubrep`,
  `orderedCyclicTensorSubrep_toRepresentation_basis`, `character_orderedCyclicTensorSubrep`,
  `binomialWeight_zeroCoordWeight_eq_character_div_pow`,
  `cayleyEigenvalue_zeroCoordWeight_eq_intertwining`,
  `cyclicBinomialEigenvalue_re_nonneg_of_intertwining`,
  `exists_int_eq_cyclicBinomialEigenvalue_of_intertwining`,
  `exists_nat_eq_cyclicBinomialEigenvalue_of_intertwining`.
- Remark 4.1 extension to products $G = G_1 \times \dots \times G_n$ of finite groups of equal
  order $m$: `prodIdentityWeight`, `prodIdentityWeight_one`, `prodIdentityWeight_le`,
  `prodIdentityWeight_inv`, `prodIdentityWeight_conj`, `instIsNormalWeightProdIdentityWeight`,
  `card_prodIdentityWeight_eq`, `weightedDegree_binomial_prodIdentityWeight`, `prodPiRep`,
  `finrank_piTensorProduct`, `character_prodPiRep`, `isIrreducible_prodPiRep`,
  `finrank_eq_one_of_nonempty_equiv_trivial`, `sum_erase_one_character_of_nonempty_equiv_trivial`,
  `sum_erase_one_character_of_isEmpty_equiv_trivial`, `prodTrivialFactorCount`,
  `sum_character_prodPiRep_prodIdentityWeight_eq`, `cayleyEigenvalue_prodIdentityWeight_binomial`,
  `hasEigenvalue_rightWalkMatrix_prodIdentityWeight`,
  `hasEigenvalue_realRightWalkMatrix_prodIdentityWeight`,
  `finrank_sq_le_finrank_eigenspace_realRightWalkMatrix_prodIdentityWeight`.
- Non-vacuity witness on $S_3 \times \mathbb{Z}_6$ and $(\mathbb{Z}_3)^2$:
  `witness_nonabelian_equalOrderProd_and_cyclicTensorRep`.

## Source correspondence

- `accepted_arxiv.tex`:
  - Section 4.3 (`\label{section.binomial_weight_function_Zm^n_representation}`, lines 721–739):
    `cyclicShiftRep`, `cyclicShiftRep_single`, `cyclicDirectPowerRep`,
    `cyclicDirectPowerRep_single`, `orderedCyclicBasisTensor`,
    `tensorPower_cyclicDirectPowerRep_orderedCyclicBasisTensor`,
    `linearIndependent_orderedCyclicBasisTensor`, `orderedCyclicTensorSubrep`,
    `orderedCyclicTensorBasis`, `finrank_orderedCyclicTensorSubrep`,
    `character_orderedCyclicTensorSubrep`, `binomialWeight_zeroCoordWeight_eq_character_div_pow`,
    `cayleyEigenvalue_zeroCoordWeight_eq_intertwining`,
    `cyclicBinomialEigenvalue_re_nonneg_of_intertwining`,
    `exists_int_eq_cyclicBinomialEigenvalue_of_intertwining`,
    `exists_nat_eq_cyclicBinomialEigenvalue_of_intertwining`.
  - Section 4 Remark 4.1 (lines 555–557): `prodIdentityWeight`,
    `instIsNormalWeightProdIdentityWeight`, `weightedDegree_binomial_prodIdentityWeight`,
    `prodPiRep`, `finrank_piTensorProduct`, `character_prodPiRep`, `isIrreducible_prodPiRep`,
    `sum_erase_one_character_of_nonempty_equiv_trivial`,
    `sum_erase_one_character_of_isEmpty_equiv_trivial`, `prodTrivialFactorCount`,
    `sum_character_prodPiRep_prodIdentityWeight_eq`, `cayleyEigenvalue_prodIdentityWeight_binomial`,
    `hasEigenvalue_rightWalkMatrix_prodIdentityWeight`,
    `hasEigenvalue_realRightWalkMatrix_prodIdentityWeight`,
    `finrank_sq_le_finrank_eigenspace_realRightWalkMatrix_prodIdentityWeight`.
-/

@[expose] public section

open scoped BigOperators Matrix TensorProduct

namespace Papers.arxiv_2305_11249

open RepresentationTheory

/-! ### 1. Section 4.3: Tensor-Power Subrepresentation and Character Formula for `Z_k` -/

section OrderedCyclicTensorRep

/-- Single-factor shift representation of `Multiplicative (ZMod m)` on `ZMod m → ℂ` acting on
standard basis vectors by `x • e_j = e_{j + x}`. -/
def cyclicShiftRep (m : ℕ) [NeZero m] :
    Representation ℂ (Multiplicative (ZMod m)) (ZMod m → ℂ) where
  toFun x :=
    { toFun v j := v (j - Multiplicative.toAdd x)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by ext v j; simp
  map_mul' x y := by ext v j; simp [toAdd_mul, sub_sub]

@[simp, grind =]
theorem cyclicShiftRep_apply (m : ℕ) [NeZero m] (x : Multiplicative (ZMod m))
    (v : ZMod m → ℂ) (j : ZMod m) :
    cyclicShiftRep m x v j = v (j - Multiplicative.toAdd x) :=
  (rfl)

/-- `cyclicShiftRep m x` shifts the `j`-th standard basis vector to `j + Multiplicative.toAdd x`. -/
@[simp, grind =]
theorem cyclicShiftRep_single (m : ℕ) [NeZero m] (x : Multiplicative (ZMod m)) (j : ZMod m) :
    cyclicShiftRep m x (Pi.single j (1 : ℂ)) =
      Pi.single (j + Multiplicative.toAdd x) (1 : ℂ) := by
  ext l
  rw [cyclicShiftRep_apply]
  by_cases hl : l - Multiplicative.toAdd x = j
  · have hl' : l = j + Multiplicative.toAdd x := sub_eq_iff_eq_add.mp hl
    rw [Pi.single_apply, Pi.single_apply, ite_eq_left hl, ite_eq_left hl']
  · have hl' : l ≠ j + Multiplicative.toAdd x := fun h ↦ hl (sub_eq_iff_eq_add.mpr h)
    rw [Pi.single_apply, Pi.single_apply, ite_eq_right hl, ite_eq_right hl']

/-- The character of `cyclicShiftRep m` equals `m` at `1` and `0` elsewhere. -/
theorem character_cyclicShiftRep (m : ℕ) [NeZero m] (x : Multiplicative (ZMod m)) :
    (cyclicShiftRep m).character x = if x = 1 then (m : ℂ) else 0 := by
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (ZMod m)),
    Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
    cyclicShiftRep_single]
  by_cases hx : x = 1
  · subst hx
    simp [ZMod.card]
  · rw [ite_eq_right hx]
    have hx0 : Multiplicative.toAdd x ≠ 0 := fun h ↦ hx (Multiplicative.toAdd.injective h)
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : j ≠ j + Multiplicative.toAdd x := fun h ↦ hx0 (add_eq_left.mp h.symm)
    rw [Pi.single_apply, ite_eq_right hne]

/-- Direct-power representation of `Multiplicative (Fin n → ZMod m)` on `Fin n × ZMod m → ℂ`
($V^n$) acting on basis vectors by `x • e_{i, j} = e_{i, j + x_i}`. -/
def cyclicDirectPowerRep (n m : ℕ) [NeZero m] :
    Representation ℂ (Multiplicative (Fin n → ZMod m)) (Fin n × ZMod m → ℂ) where
  toFun x :=
    { toFun v p := v (p.1, p.2 - Multiplicative.toAdd x p.1)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by ext v ⟨i, j⟩; simp
  map_mul' x y := by ext v ⟨i, j⟩; simp [toAdd_mul, sub_sub]

@[simp, grind =]
theorem cyclicDirectPowerRep_apply (n m : ℕ) [NeZero m]
    (x : Multiplicative (Fin n → ZMod m)) (v : Fin n × ZMod m → ℂ) (i : Fin n) (j : ZMod m) :
    cyclicDirectPowerRep n m x v (i, j) = v (i, j - Multiplicative.toAdd x i) :=
  (rfl)

/-- `cyclicDirectPowerRep n m x` maps the standard basis vector `e_{i, j}` to `e_{i, j + x_i}`. -/
@[simp, grind =]
theorem cyclicDirectPowerRep_single (n m : ℕ) [NeZero m]
    (x : Multiplicative (Fin n → ZMod m)) (i : Fin n) (j : ZMod m) :
    cyclicDirectPowerRep n m x (Pi.single (i, j) (1 : ℂ)) =
      Pi.single (i, j + Multiplicative.toAdd x i) (1 : ℂ) := by
  ext ⟨i', j'⟩
  rw [cyclicDirectPowerRep_apply]
  by_cases hp : (i', j' - Multiplicative.toAdd x i') = (i, j)
  · rcases Prod.mk.inj hp with ⟨rfl, hj⟩
    have hj' : j' = j + Multiplicative.toAdd x i' := sub_eq_iff_eq_add.mp hj
    have hp' : (i', j') = (i', j + Multiplicative.toAdd x i') := Prod.ext rfl hj'
    rw [Pi.single_apply, Pi.single_apply, ite_eq_left hp, ite_eq_left hp']
  · have hp' : (i', j') ≠ (i, j + Multiplicative.toAdd x i) := fun h ↦ by
      rcases Prod.mk.inj h with ⟨rfl, hj'⟩
      exact hp (Prod.ext rfl (sub_eq_iff_eq_add.mpr hj'))
    rw [Pi.single_apply, Pi.single_apply, ite_eq_right hp, ite_eq_right hp']

/-- The character of `cyclicDirectPowerRep n m` at `x` equals `zeroCoordWeight n m x * m`. -/
theorem character_cyclicDirectPowerRep (n m : ℕ) [NeZero m]
    (x : Multiplicative (Fin n → ZMod m)) :
    (cyclicDirectPowerRep n m).character x = ((zeroCoordWeight n m x * m : ℕ) : ℂ) := by
  rw [Representation.character,
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n × ZMod m)), Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
  have hdiag : ∀ p : Fin n × ZMod m,
      (cyclicDirectPowerRep n m x (Pi.single p (1 : ℂ))) p =
        if Multiplicative.toAdd x p.1 = 0 then 1 else 0 := fun ⟨i, j⟩ ↦ by
    rw [cyclicDirectPowerRep_single, Pi.single_apply]
    by_cases hx : Multiplicative.toAdd x i = 0
    · have hp : (i, j) = (i, j + Multiplicative.toAdd x i) := by simp [hx]
      rw [ite_eq_left hp, ite_eq_left hx]
    · have hp : (i, j) ≠ (i, j + Multiplicative.toAdd x i) := fun h ↦
        hx (add_eq_left.mp (Prod.mk.inj h).2.symm)
      rw [ite_eq_right hp, ite_eq_right hx]
  simp_rw [hdiag, Fintype.sum_prod_type]
  have hrow : ∀ i : Fin n,
      (∑ _j : ZMod m, if Multiplicative.toAdd x i = 0 then (1 : ℂ) else 0) =
        if Multiplicative.toAdd x i = 0 then (m : ℂ) else 0 := fun i ↦ by
    by_cases hx : Multiplicative.toAdd x i = 0 <;> simp [hx, ZMod.card]
  simp_rw [hrow, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    ← zeroCoordWeight_def, Nat.cast_mul]

/-- Ordered pure basis tensor $e_{f(0), j_0} \otimes \dots \otimes e_{f(k-1), j_{k-1}}$ in
`⨂[ℂ]^k (Fin n × ZMod m → ℂ)` indexed by `f : Fin k ↪o Fin n` ($i_1 < \dots < i_k$) and
`j : Fin k → ZMod m`. -/
noncomputable def orderedCyclicBasisTensor (n m k : ℕ) (f : Fin k ↪o Fin n)
    (j : Fin k → ZMod m) : ⨂[ℂ]^k (Fin n × ZMod m → ℂ) :=
  PiTensorProduct.tprod ℂ (fun r ↦ Pi.single (f r, j r) (1 : ℂ))

theorem orderedCyclicBasisTensor_def (n m k : ℕ) (f : Fin k ↪o Fin n) (j : Fin k → ZMod m) :
    orderedCyclicBasisTensor n m k f j =
      PiTensorProduct.tprod ℂ (fun r ↦ Pi.single (f r, j r) (1 : ℂ)) :=
  (rfl)

/-- `(cyclicDirectPowerRep n m).tensorPower k x` shifts the box indices `j` of
`orderedCyclicBasisTensor n m k f j` by `r ↦ j r + Multiplicative.toAdd x (f r)` while preserving
`f`. -/
theorem tensorPower_cyclicDirectPowerRep_orderedCyclicBasisTensor (n m k : ℕ) [NeZero m]
    (x : Multiplicative (Fin n → ZMod m)) (f : Fin k ↪o Fin n) (j : Fin k → ZMod m) :
    (cyclicDirectPowerRep n m).tensorPower k x (orderedCyclicBasisTensor n m k f j) =
      orderedCyclicBasisTensor n m k f (fun r ↦ j r + Multiplicative.toAdd x (f r)) := by
  rw [orderedCyclicBasisTensor_def, orderedCyclicBasisTensor_def,
    Representation.tensorPower_apply, PiTensorProduct.map_tprod]
  congr 1
  funext r
  exact cyclicDirectPowerRep_single n m x (f r) (j r)

/-- Linear independence over `ℂ` of the ordered pure-tensor family `orderedCyclicBasisTensor n m k`
indexed by `(Fin k ↪o Fin n) × (Fin k → ZMod m)`. -/
theorem linearIndependent_orderedCyclicBasisTensor (n m k : ℕ) [NeZero m] :
    LinearIndependent ℂ (fun p : (Fin k ↪o Fin n) × (Fin k → ZMod m) ↦
      orderedCyclicBasisTensor n m k p.1 p.2) := by
  let b : Module.Basis (Fin k → Fin n × ZMod m) ℂ (⨂[ℂ]^k (Fin n × ZMod m → ℂ)) :=
    Basis.piTensorProduct (fun _ : Fin k ↦ Pi.basisFun ℂ (Fin n × ZMod m))
  let emb : (Fin k ↪o Fin n) × (Fin k → ZMod m) → (Fin k → Fin n × ZMod m) :=
    fun p r ↦ (p.1 r, p.2 r)
  have hemb : Function.Injective emb := fun ⟨f₁, j₁⟩ ⟨f₂, j₂⟩ h ↦ by
    have hf : f₁ = f₂ := DFunLike.ext f₁ f₂ fun r ↦ (Prod.mk.inj (congrFun h r)).1
    have hj : j₁ = j₂ := funext fun r ↦ (Prod.mk.inj (congrFun h r)).2
    exact Prod.ext hf hj
  have hb : (fun p : (Fin k ↪o Fin n) × (Fin k → ZMod m) ↦ b (emb p)) =
      fun p ↦ orderedCyclicBasisTensor n m k p.1 p.2 := by
    funext ⟨f, j⟩
    simp only [b, emb, Basis.piTensorProduct_apply, Pi.basisFun_apply, orderedCyclicBasisTensor_def]
  rw [← hb]
  exact b.linearIndependent.comp emb hemb

/-- The `$(\mathbb{Z}_m)^n$`-invariant subrepresentation $W \le (V^n)^{\otimes k}$ spanned by
`orderedCyclicBasisTensor n m k`. -/
noncomputable def orderedCyclicTensorSubrep (n m k : ℕ) [NeZero m] :
    Subrepresentation ((cyclicDirectPowerRep n m).tensorPower k) where
  toSubmodule := Submodule.span ℂ
    (Set.range fun p : (Fin k ↪o Fin n) × (Fin k → ZMod m) ↦
      orderedCyclicBasisTensor n m k p.1 p.2)
  apply_mem_toSubmodule x v hv := by
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ ?_)
      (fun c _ _ ha ↦ ?_) hv
    · rintro _ ⟨⟨f, j⟩, rfl⟩
      rw [tensorPower_cyclicDirectPowerRep_orderedCyclicBasisTensor]
      exact Submodule.subset_span ⟨(f, fun r ↦ j r + Multiplicative.toAdd x (f r)), rfl⟩
    · rw [map_add]
      exact Submodule.add_mem _ ha hb
    · rw [map_smul]
      exact Submodule.smul_mem _ c ha

theorem orderedCyclicTensorSubrep_toSubmodule (n m k : ℕ) [NeZero m] :
    (orderedCyclicTensorSubrep n m k).toSubmodule =
      Submodule.span ℂ (Set.range fun p : (Fin k ↪o Fin n) × (Fin k → ZMod m) ↦
        orderedCyclicBasisTensor n m k p.1 p.2) :=
  (rfl)

/-- The canonical basis $\mathcal{B}$ of `(orderedCyclicTensorSubrep n m k).toSubmodule` indexed by
`(Fin k ↪o Fin n) × (Fin k → ZMod m)`. -/
noncomputable def orderedCyclicTensorBasis (n m k : ℕ) [NeZero m] :
    Module.Basis ((Fin k ↪o Fin n) × (Fin k → ZMod m)) ℂ
      (orderedCyclicTensorSubrep n m k).toSubmodule :=
  Module.Basis.span (linearIndependent_orderedCyclicBasisTensor n m k)

theorem orderedCyclicTensorBasis_apply (n m k : ℕ) [NeZero m]
    (p : (Fin k ↪o Fin n) × (Fin k → ZMod m)) :
    orderedCyclicTensorBasis n m k p =
      ⟨orderedCyclicBasisTensor n m k p.1 p.2,
        Submodule.subset_span (Set.mem_range_self p)⟩ :=
  Module.Basis.span_apply (linearIndependent_orderedCyclicBasisTensor n m k) p

@[simp, grind =]
theorem coe_orderedCyclicTensorBasis_apply (n m k : ℕ) [NeZero m]
    (p : (Fin k ↪o Fin n) × (Fin k → ZMod m)) :
    (orderedCyclicTensorBasis n m k p : ⨂[ℂ]^k (Fin n × ZMod m → ℂ)) =
      orderedCyclicBasisTensor n m k p.1 p.2 :=
  Module.Basis.coe_span_apply (linearIndependent_orderedCyclicBasisTensor n m k) p

/-- `$(\mathbb{Z}_m)^n$` acts on `orderedCyclicTensorBasis n m k` by translating the second tuple
component at the coordinates selected by `p.1`. -/
@[simp, grind =]
theorem orderedCyclicTensorSubrep_toRepresentation_basis (n m k : ℕ) [NeZero m]
    (x : Multiplicative (Fin n → ZMod m)) (p : (Fin k ↪o Fin n) × (Fin k → ZMod m)) :
    (orderedCyclicTensorSubrep n m k).toRepresentation x (orderedCyclicTensorBasis n m k p) =
      orderedCyclicTensorBasis n m k (p.1, fun r ↦ p.2 r + Multiplicative.toAdd x (p.1 r)) := by
  apply Subtype.ext
  change (cyclicDirectPowerRep n m).tensorPower k x
      (orderedCyclicTensorBasis n m k p : ⨂[ℂ]^k (Fin n × ZMod m → ℂ)) =
    (orderedCyclicTensorBasis n m k (p.1, fun r ↦ p.2 r + Multiplicative.toAdd x (p.1 r)) :
      ⨂[ℂ]^k (Fin n × ZMod m → ℂ))
  rw [coe_orderedCyclicTensorBasis_apply, coe_orderedCyclicTensorBasis_apply,
    tensorPower_cyclicDirectPowerRep_orderedCyclicBasisTensor]

/-- Order embeddings `Fin k ↪o Fin n` with image in `S : Finset (Fin n)` biject with
`S.powersetCard k`. -/
private def orderEmbSubtypeEquivPowersetCard {n k : ℕ} (S : Finset (Fin n)) :
    {f : Fin k ↪o Fin n // ∀ r, f r ∈ S} ≃ {s : Finset (Fin n) // s ∈ S.powersetCard k} where
  toFun f :=
    ⟨Finset.map f.1.toEmbedding Finset.univ, Finset.mem_powersetCard.mpr
      ⟨fun a ha ↦ by
        rcases Finset.mem_map.mp ha with ⟨r, _, rfl⟩
        exact f.2 r,
       by rw [Finset.card_map, Finset.card_fin]⟩⟩
  invFun s :=
    ⟨s.1.orderEmbOfFin (Finset.mem_powersetCard.mp s.2).2,
     fun r ↦ (Finset.mem_powersetCard.mp s.2).1 (Finset.orderEmbOfFin_mem _ _ r)⟩
  left_inv f := Subtype.ext
    (Finset.orderEmbOfFin_unique' (by rw [Finset.card_map, Finset.card_fin])
      (fun r ↦ Finset.mem_map.mpr ⟨r, Finset.mem_univ r, rfl⟩)).symm
  right_inv s := Subtype.ext (Finset.map_orderEmbOfFin_univ s.1 _)

private def orderEmbEquivPowersetCardUniv (n k : ℕ) :
    (Fin k ↪o Fin n) ≃ {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard k} :=
  (Equiv.subtypeUnivEquiv (fun _ : Fin k ↪o Fin n ↦ fun _ ↦ Finset.mem_univ _)).symm.trans
    (orderEmbSubtypeEquivPowersetCard Finset.univ)

private theorem finite_orderEmb_fin (n k : ℕ) : Finite (Fin k ↪o Fin n) :=
  Finite.of_equiv _ (orderEmbEquivPowersetCardUniv n k).symm

private theorem natCard_orderEmb_fin (n k : ℕ) :
    Nat.card (Fin k ↪o Fin n) = n.choose k := by
  rw [Nat.card_congr (orderEmbEquivPowersetCardUniv n k), Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The complex dimension of `orderedCyclicTensorSubrep n m k` equals `m ^ k * n.choose k`. -/
theorem finrank_orderedCyclicTensorSubrep (n m k : ℕ) [NeZero m] :
    Module.finrank ℂ (orderedCyclicTensorSubrep n m k).toSubmodule = m ^ k * n.choose k := by
  let _ : Finite (Fin k ↪o Fin n) := finite_orderEmb_fin n k
  let _ : Fintype (Fin k ↪o Fin n) := Fintype.ofFinite (Fin k ↪o Fin n)
  rw [Module.finrank_eq_card_basis (orderedCyclicTensorBasis n m k), Fintype.card_prod,
    ← Nat.card_eq_fintype_card (α := Fin k ↪o Fin n), natCard_orderEmb_fin, Fintype.card_fun,
    ZMod.card, Fintype.card_fin, mul_comm]

/-- The character $\chi_k(\mathbf{x})$ of `orderedCyclicTensorSubrep n m k` equals
$\binom{\mathsf{Z}(\mathbf{x})}{k} \cdot m^k = \mathsf{Z}_k(\mathbf{x}) \cdot m^k$. -/
theorem character_orderedCyclicTensorSubrep (n m k : ℕ) [NeZero m]
    (x : Multiplicative (Fin n → ZMod m)) :
    Representation.character (V := (orderedCyclicTensorSubrep n m k).toSubmodule)
        (orderedCyclicTensorSubrep n m k).toRepresentation x =
      ((binomialWeight (zeroCoordWeight n m) k x * m ^ k : ℕ) : ℂ) := by
  classical
  let _ : Finite (Fin k ↪o Fin n) := finite_orderEmb_fin n k
  let _ : Fintype (Fin k ↪o Fin n) := Fintype.ofFinite (Fin k ↪o Fin n)
  rw [Representation.character,
    LinearMap.trace_eq_matrix_trace ℂ (orderedCyclicTensorBasis n m k), Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply,
    orderedCyclicTensorSubrep_toRepresentation_basis, Module.Basis.repr_self, Finsupp.single_apply]
  have hfix : ∀ p : (Fin k ↪o Fin n) × (Fin k → ZMod m),
      ((p.1, fun r ↦ p.2 r + Multiplicative.toAdd x (p.1 r)) = p) ↔
        (∀ r : Fin k, Multiplicative.toAdd x (p.1 r) = 0) := fun ⟨f, j⟩ ↦ by
    simp only [Prod.mk.injEq, true_and, funext_iff, add_eq_left]
  simp_rw [hfix, Fintype.sum_prod_type]
  have hinner : ∀ f : Fin k ↪o Fin n,
      (∑ _j : Fin k → ZMod m,
        if ∀ r : Fin k, Multiplicative.toAdd x (f r) = 0 then (1 : ℂ) else 0) =
        if ∀ r : Fin k, Multiplicative.toAdd x (f r) = 0 then ((m ^ k : ℕ) : ℂ) else 0 := fun f ↦ by
    by_cases hf : ∀ r : Fin k, Multiplicative.toAdd x (f r) = 0
    · simp [hf, ZMod.card]
    · simp [hf]
  simp_rw [hinner]
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ Multiplicative.toAdd x i = 0
  have hcard :
      (Finset.univ.filter fun f : Fin k ↪o Fin n ↦
          ∀ r : Fin k, Multiplicative.toAdd x (f r) = 0).card =
        binomialWeight (zeroCoordWeight n m) k x := by
    rw [← Fintype.card_coe]
    let e₁ : {f : Fin k ↪o Fin n // f ∈ Finset.univ.filter fun f : Fin k ↪o Fin n ↦
          ∀ r : Fin k, Multiplicative.toAdd x (f r) = 0} ≃
        {f : Fin k ↪o Fin n // ∀ r : Fin k, f r ∈ S} :=
      { toFun f := ⟨f.1, fun r ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp f.2).2 r⟩⟩
        invFun f := ⟨f.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun r ↦ (Finset.mem_filter.mp (f.2 r)).2⟩⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    rw [Fintype.card_congr (e₁.trans (orderEmbSubtypeEquivPowersetCard S)), Fintype.card_coe,
      Finset.card_powersetCard, binomialWeight_apply, zeroCoordWeight_def]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcard,
    Nat.cast_mul]

/-- Representation-character formula $\mathsf{Z}_k = \frac{1}{m^k} \chi_k$ expressing the binomial
zero-coordinate weight via `orderedCyclicTensorSubrep n m k`. -/
theorem binomialWeight_zeroCoordWeight_eq_character_div_pow (n m k : ℕ) [NeZero m]
    (x : Multiplicative (Fin n → ZMod m)) :
    ((binomialWeight (zeroCoordWeight n m) k x : ℕ) : ℂ) =
      Representation.character (V := (orderedCyclicTensorSubrep n m k).toSubmodule)
        (orderedCyclicTensorSubrep n m k).toRepresentation x / ((m : ℂ) ^ k) := by
  have hm0 : (m : ℂ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (NeZero.ne m))
  rw [character_orderedCyclicTensorSubrep, Nat.cast_mul, Nat.cast_pow, mul_div_cancel_right₀ _ hm0]

/-- Intertwining-dimension formula for the Cayley eigenvalue of
`binomialWeight (zeroCoordWeight n m) k` on `cyclicPowerRep n m y` via
`orderedCyclicTensorSubrep n m k`. -/
theorem cayleyEigenvalue_zeroCoordWeight_eq_intertwining (n m k : ℕ) [NeZero m]
    (y : Fin n → ZMod m) :
    cayleyEigenvalue (fun x ↦ (binomialWeight (zeroCoordWeight n m) k x : ℂ))
        (cyclicPowerRep n m y) =
      ((m : ℂ) ^ n / (m : ℂ) ^ k) *
        (Module.finrank ℂ (Representation.IntertwiningMap
          (Representation.dual (cyclicPowerRep n m y))
          (orderedCyclicTensorSubrep n m k).toRepresentation) : ℂ) := by
  let _ : Finite (Fin k ↪o Fin n) := finite_orderEmb_fin n k
  let _ : Fintype (Fin k ↪o Fin n) := Fintype.ofFinite (Fin k ↪o Fin n)
  have hinv : Invertible (Nat.card (Multiplicative (Fin n → ZMod m)) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hfinW : FiniteDimensional ℂ (orderedCyclicTensorSubrep n m k).toSubmodule :=
    Module.Finite.of_basis (orderedCyclicTensorBasis n m k)
  let ρ := (orderedCyclicTensorSubrep n m k).toRepresentation
  let π := cyclicPowerRep n m y
  have hfun : (fun x : Multiplicative (Fin n → ZMod m) ↦
        (binomialWeight (zeroCoordWeight n m) k x : ℂ)) =
      ((m : ℂ) ^ k)⁻¹ •
        Representation.character (V := (orderedCyclicTensorSubrep n m k).toSubmodule) ρ := by
    funext x
    rw [Pi.smul_apply, smul_eq_mul, binomialWeight_zeroCoordWeight_eq_character_div_pow,
      div_eq_inv_mul]
  have hpair :
      cayleyInner (Representation.character (V := (orderedCyclicTensorSubrep n m k).toSubmodule) ρ)
          (fun x ↦ star (π.character x)) =
        (Module.finrank ℂ (Representation.IntertwiningMap π.dual ρ) : ℂ) := by
    rw [← TauCeti.ClassFunction.characterPairing_ofCharacter_eq_finrank
        (V := (orderedCyclicTensorSubrep n m k).toSubmodule) ρ π.dual,
      TauCeti.ClassFunction.characterPairing_ofCharacter, cayleyInner_def,
      Nat.card_eq_fintype_card]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [star_star, Representation.char_dual, inv_inv]
  have hcardG : Fintype.card (Multiplicative (Fin n → ZMod m)) = m ^ n := by
    rw [Fintype.card_of_bijective Multiplicative.toAdd.bijective, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
  rw [cayleyEigenvalue_eq_card_div_finrank_mul_cayleyInner, hcardG, Module.finrank_self,
    Nat.cast_one, div_one, Nat.cast_pow, hfun, cayleyInner_smul_left, hpair, div_eq_mul_inv]
  ring

/-- Representation-theoretic proof via `orderedCyclicTensorSubrep n m k` that every Cayley
eigenvalue of `binomialWeight (zeroCoordWeight n m) k` on `cyclicPowerRep n m y` has non-negative
real part. -/
theorem cyclicBinomialEigenvalue_re_nonneg_of_intertwining (n m k : ℕ) [NeZero m]
    (y : Fin n → ZMod m) :
    0 ≤ (cayleyEigenvalue (fun x ↦ (binomialWeight (zeroCoordWeight n m) k x : ℂ))
      (cyclicPowerRep n m y)).re := by
  rw [cayleyEigenvalue_zeroCoordWeight_eq_intertwining]
  let dInter : ℕ := Module.finrank ℂ (Representation.IntertwiningMap
    (Representation.dual (cyclicPowerRep n m y))
    (orderedCyclicTensorSubrep n m k).toRepresentation)
  have hcast :
      ((m : ℂ) ^ n / (m : ℂ) ^ k) * (dInter : ℂ) =
        ((((m : ℝ) ^ n / (m : ℝ) ^ k) * (dInter : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  change 0 ≤ (((m : ℂ) ^ n / (m : ℂ) ^ k) * (dInter : ℂ)).re
  rw [hcast, Complex.ofReal_re]
  exact mul_nonneg (div_nonneg (pow_nonneg (Nat.cast_nonneg m) n)
    (pow_nonneg (Nat.cast_nonneg m) k)) (Nat.cast_nonneg dInter)

/-- Representation-theoretic proof via `orderedCyclicTensorSubrep n m k` and
`exists_int_eq_cayleyEigenvalue_int_of_rat` that every Cayley eigenvalue of
`binomialWeight (zeroCoordWeight n m) k` on `cyclicPowerRep n m y` is an integer. -/
theorem exists_int_eq_cyclicBinomialEigenvalue_of_intertwining (n m k : ℕ) [NeZero m]
    (y : Fin n → ZMod m) :
    ∃ z : ℤ, (z : ℂ) = cayleyEigenvalue
      (fun x ↦ (binomialWeight (zeroCoordWeight n m) k x : ℂ)) (cyclicPowerRep n m y) := by
  let ω : Multiplicative (Fin n → ZMod m) → ℤ :=
    fun x ↦ (binomialWeight (zeroCoordWeight n m) k x : ℤ)
  have hconj : ∀ s t : Multiplicative (Fin n → ZMod m), ω (t * s * t⁻¹) = ω s := fun s t ↦ by
    dsimp only [ω]
    congr 1
    exact (IsNormalWeight.binomialWeight (instIsNormalWeightZeroCoordWeight n m) k).conj_eq s t
  let dInter : ℕ := Module.finrank ℂ (Representation.IntertwiningMap
    (Representation.dual (cyclicPowerRep n m y))
    (orderedCyclicTensorSubrep n m k).toRepresentation)
  let q : ℚ := ((m : ℚ) ^ n / (m : ℚ) ^ k) * (dInter : ℚ)
  have hq : cayleyEigenvalue (fun x ↦ (ω x : ℂ)) (cyclicPowerRep n m y) ∈
      Set.range ((↑) : ℚ → ℂ) := by
    refine ⟨q, ?_⟩
    have hω : (fun x : Multiplicative (Fin n → ZMod m) ↦ (ω x : ℂ)) =
        fun x ↦ (binomialWeight (zeroCoordWeight n m) k x : ℂ) := by
      funext x; simp [ω]
    rw [hω, cayleyEigenvalue_zeroCoordWeight_eq_intertwining]
    simp only [q, dInter]
    push_cast
    rfl
  simpa only [ω, Int.cast_natCast] using
    exists_int_eq_cayleyEigenvalue_int_of_rat hconj (cyclicPowerRep n m y) hq

/-- Representation-theoretic deduction via `orderedCyclicTensorSubrep n m k` that every Cayley
eigenvalue of `binomialWeight (zeroCoordWeight n m) k` on `cyclicPowerRep n m y` is a non-negative
integer (represented as a natural number). -/
theorem exists_nat_eq_cyclicBinomialEigenvalue_of_intertwining (n m k : ℕ) [NeZero m]
    (y : Fin n → ZMod m) :
    ∃ l : ℕ, (l : ℂ) = cayleyEigenvalue
      (fun x ↦ (binomialWeight (zeroCoordWeight n m) k x : ℂ)) (cyclicPowerRep n m y) := by
  obtain ⟨z, hz⟩ := exists_int_eq_cyclicBinomialEigenvalue_of_intertwining n m k y
  have hre := cyclicBinomialEigenvalue_re_nonneg_of_intertwining n m k y
  rw [← hz, Complex.intCast_re] at hre
  have hz0 : 0 ≤ z := Int.cast_nonneg_iff.mp hre
  refine ⟨z.toNat, ?_⟩
  rw [← hz, ← Int.cast_natCast, Int.toNat_of_nonneg hz0]

end OrderedCyclicTensorRep

/-! ### 2. Remark 4.1: Products $G = G_1 \times \dots \times G_n$ of Finite Groups of Order $m$ -/

section EqualOrderGroupProducts

/-- Identity-coordinate weight on a finite product `∀ i : Fin n, G i` counting coordinates equal
to `1`. -/
def prodIdentityWeight {n : ℕ} {G : Fin n → Type*} [∀ i, One (G i)] [∀ i, DecidableEq (G i)]
    (g : ∀ i, G i) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ g i = 1).card

theorem prodIdentityWeight_def {n : ℕ} {G : Fin n → Type*} [∀ i, One (G i)]
    [∀ i, DecidableEq (G i)] (g : ∀ i, G i) :
    prodIdentityWeight g = (Finset.univ.filter fun i : Fin n ↦ g i = 1).card :=
  (rfl)

@[simp, grind =]
theorem prodIdentityWeight_one {n : ℕ} {G : Fin n → Type*} [∀ i, One (G i)]
    [∀ i, DecidableEq (G i)] :
    prodIdentityWeight (1 : ∀ i, G i) = n := by
  simp [prodIdentityWeight_def]

/-- `prodIdentityWeight g` is bounded above by `n`. -/
theorem prodIdentityWeight_le {n : ℕ} {G : Fin n → Type*} [∀ i, One (G i)]
    [∀ i, DecidableEq (G i)] (g : ∀ i, G i) :
    prodIdentityWeight g ≤ n := by
  simpa [prodIdentityWeight_def] using
    Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ g i = 1)

@[simp, grind =]
theorem prodIdentityWeight_inv {n : ℕ} {G : Fin n → Type*} [∀ i, Group (G i)]
    [∀ i, DecidableEq (G i)] (g : ∀ i, G i) :
    prodIdentityWeight g⁻¹ = prodIdentityWeight g := by
  simp only [prodIdentityWeight_def, Pi.inv_apply, inv_eq_one]

@[simp, grind =]
theorem prodIdentityWeight_conj {n : ℕ} {G : Fin n → Type*} [∀ i, Group (G i)]
    [∀ i, DecidableEq (G i)] (g h : ∀ i, G i) :
    prodIdentityWeight (h * g * h⁻¹) = prodIdentityWeight g := by
  rw [prodIdentityWeight_def, prodIdentityWeight_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.mul_apply, Pi.inv_apply,
    mul_inv_eq_one, mul_eq_left]

/-- `prodIdentityWeight` is a normal weight on `∀ i : Fin n, G i` for arbitrary (possibly
non-abelian) groups `G i`. -/
instance instIsNormalWeightProdIdentityWeight {n : ℕ} {G : Fin n → Type*} [∀ i, Group (G i)]
    [∀ i, DecidableEq (G i)] :
    IsNormalWeight (prodIdentityWeight (G := G)) where
  inv_eq := prodIdentityWeight_inv
  conj_eq := prodIdentityWeight_conj

private lemma filter_idSet_eq_piFinset {n : ℕ} {G : Fin n → Type*} [∀ i, One (G i)]
    [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)] {z : ℕ} {Z : Finset (Fin n)}
    (hZcard : Z.card = z) :
    (Finset.univ.filter (fun g : ∀ i, G i ↦ prodIdentityWeight g = z)).filter
        (fun g ↦ (Finset.univ.filter fun i : Fin n ↦ g i = 1) = Z) =
      Fintype.piFinset (fun i : Fin n ↦
        if i ∈ Z then {(1 : G i)} else Finset.univ.erase (1 : G i)) := by
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
    prodIdentityWeight_def]
  constructor
  · rintro ⟨_, rfl⟩ i
    by_cases hi : i ∈ Finset.univ.filter (fun i : Fin n ↦ g i = 1)
    · rw [ite_eq_left hi, Finset.mem_singleton]
      exact (Finset.mem_filter.mp hi).2
    · rw [ite_eq_right hi, Finset.mem_erase]
      exact ⟨fun h1 ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩), Finset.mem_univ _⟩
  · intro hg
    have hzg : (Finset.univ.filter fun i : Fin n ↦ g i = 1) = Z := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hgi := hg i
      by_cases hi : i ∈ Z
      · rw [ite_eq_left hi, Finset.mem_singleton] at hgi; exact iff_of_true hgi hi
      · rw [ite_eq_right hi, Finset.mem_erase] at hgi; exact iff_of_false hgi.1 hi
    exact ⟨hzg ▸ hZcard, hzg⟩

/-- Cardinality of the weight slice `{g : ∀ i, G i | prodIdentityWeight g = z}` when every factor
`G i` has cardinality `m`: equals `n.choose z * (m - 1) ^ (n - z)`. -/
theorem card_prodIdentityWeight_eq {n m : ℕ} {G : Fin n → Type*} [∀ i, Group (G i)]
    [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)] (hm : ∀ i, Fintype.card (G i) = m) (z : ℕ) :
    (Finset.univ.filter fun g : ∀ i, G i ↦ prodIdentityWeight g = z).card =
      n.choose z * (m - 1) ^ (n - z) := by
  by_cases hzn : z ≤ n
  · let idSet (g : ∀ i, G i) : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ g i = 1
    have hmaps : ∀ g ∈ Finset.univ.filter (fun g : ∀ i, G i ↦ prodIdentityWeight g = z),
        idSet g ∈ Finset.powersetCard z (Finset.univ : Finset (Fin n)) := fun g hg ↦
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hg).2⟩
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfiber : ∀ Z ∈ Finset.powersetCard z (Finset.univ : Finset (Fin n)),
        ∑ _g ∈ (Finset.univ.filter (fun g : ∀ i, G i ↦ prodIdentityWeight g = z)).filter
            (fun g ↦ idSet g = Z), 1 =
          (m - 1) ^ (n - z) := fun Z hZ ↦ by
      have hZcard : Z.card = z := (Finset.mem_powersetCard.mp hZ).2
      rw [← Finset.card_eq_sum_ones, filter_idSet_eq_piFinset hZcard, Fintype.card_piFinset]
      have hfac : ∀ i : Fin n,
          (if i ∈ Z then {(1 : G i)} else Finset.univ.erase (1 : G i)).card =
            if i ∈ Z then 1 else m - 1 := fun i ↦ by
        by_cases hi : i ∈ Z
        · rw [ite_eq_left hi, ite_eq_left hi, Finset.card_singleton]
        · rw [ite_eq_right hi, ite_eq_right hi, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, hm i]
      rw [Finset.prod_congr rfl fun i _ ↦ hfac i, Finset.prod_ite, Finset.prod_const_one, one_mul,
        Finset.prod_const]
      have hcomp : (Finset.univ.filter fun i : Fin n ↦ i ∉ Z) = Zᶜ := by ext i; simp
      rw [hcomp, Finset.card_compl, Fintype.card_fin, hZcard]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  · have hlt : n < z := not_le.mp hzn
    have hemp : (Finset.univ.filter fun g : ∀ i, G i ↦ prodIdentityWeight g = z) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro g _ hgz
      have hle := prodIdentityWeight_le g
      omega
    rw [hemp, Finset.card_empty, Nat.choose_eq_zero_of_lt hlt, zero_mul]

/-- The weighted degree of `binomialWeight (prodIdentityWeight (G := G)) k` equals
`m ^ (n - k) * n.choose k` whenever `k ≤ n` and every `G i` has cardinality `m`. -/
theorem weightedDegree_binomial_prodIdentityWeight {n m : ℕ} [NeZero m] {G : Fin n → Type*}
    [∀ i, Group (G i)] [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)]
    (hm : ∀ i, Fintype.card (G i) = m) {k : ℕ} (hk : k ≤ n) :
    weightedDegree (binomialWeight (prodIdentityWeight (G := G)) k) =
      m ^ (n - k) * n.choose k := by
  rw [weightedDegree_def,
    ← Finset.sum_fiberwise_of_maps_to (g := prodIdentityWeight (G := G)) (t := Finset.Icc 0 n)
      (fun g _ ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, prodIdentityWeight_le g⟩)]
  have hsplit : Finset.Icc 0 n = Finset.Ico 0 k ∪ Finset.Icc k n := by
    ext z; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico 0 k) (Finset.Icc k n) := by
    rw [Finset.disjoint_left]; intro z h1 h2; simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2
    omega
  have hlow : ∑ z ∈ Finset.Ico 0 k,
      ∑ g ∈ Finset.univ.filter (fun g : ∀ i, G i ↦ prodIdentityWeight g = z),
        binomialWeight prodIdentityWeight k g = 0 :=
    Finset.sum_eq_zero fun z hz ↦ Finset.sum_eq_zero fun g hg ↦ by
      rw [binomialWeight_apply, (Finset.mem_filter.mp hg).2,
        Nat.choose_eq_zero_of_lt (Finset.mem_Ico.mp hz).2]
  rw [hsplit, Finset.sum_union hdisj, hlow, zero_add]
  have hhigh :
      ∑ z ∈ Finset.Icc k n,
          ∑ g ∈ Finset.univ.filter (fun g : ∀ i, G i ↦ prodIdentityWeight g = z),
            binomialWeight prodIdentityWeight k g =
        ∑ r ∈ Finset.range (n - k + 1),
          n.choose k * ((m - 1) ^ r * 1 ^ (n - k - r) * (n - k).choose r) := by
    have hconst :
        ∑ z ∈ Finset.Icc k n,
            ∑ g ∈ Finset.univ.filter (fun g : ∀ i, G i ↦ prodIdentityWeight g = z),
              binomialWeight prodIdentityWeight k g =
          ∑ z ∈ Finset.Icc k n, z.choose k * (n.choose z * (m - 1) ^ (n - z)) :=
      Finset.sum_congr rfl fun z _ ↦ by
        rw [Finset.sum_congr rfl fun g hg ↦ by
              rw [binomialWeight_apply, (Finset.mem_filter.mp hg).2],
          Finset.sum_const, smul_eq_mul, mul_comm, card_prodIdentityWeight_eq hm z]
    rw [hconst]
    refine Finset.sum_bij (fun z _ ↦ n - z) (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ hz₂ h ↦ ?_)
      (fun r hr ↦ ?_) (fun z hz ↦ ?_)
    · rw [Finset.mem_Icc] at hz; rw [Finset.mem_range]; omega
    · rw [Finset.mem_Icc] at hz₁ hz₂; omega
    · rw [Finset.mem_range] at hr
      exact ⟨n - r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Icc] at hz
      have hcm := Nat.choose_mul (n := n) (k := n - k) (s := n - z) (by omega)
      rw [Nat.choose_symm hk, Nat.choose_symm hz.2, show n - (n - z) = z by omega,
        show n - k - (n - z) = z - k by omega, Nat.choose_symm hz.1] at hcm
      rw [one_pow, mul_one]
      calc z.choose k * (n.choose z * (m - 1) ^ (n - z))
          = (n.choose z * z.choose k) * (m - 1) ^ (n - z) := by ring
        _ = (n.choose k * (n - k).choose (n - z)) * (m - 1) ^ (n - z) := by rw [← hcm]
        _ = n.choose k * ((m - 1) ^ (n - z) * (n - k).choose (n - z)) := by ring
  have hpow : ∑ r ∈ Finset.range (n - k + 1),
      (m - 1) ^ r * 1 ^ (n - k - r) * (n - k).choose r = m ^ (n - k) := by
    have hp := (add_pow (m - 1) 1 (n - k)).symm
    rw [Nat.sub_add_cancel (NeZero.pos m)] at hp
    simpa only [Nat.cast_id] using hp
  rw [hhigh, ← Finset.mul_sum, hpow, mul_comm]

/-- External tensor product representation $\rho_1 \boxtimes \dots \boxtimes \rho_n$ of
`∀ i : Fin n, G i` on `⨂[ℂ] i, V i`. -/
noncomputable def prodPiRep {n : ℕ} {G : Fin n → Type*} [∀ i, Group (G i)]
    {V : Fin n → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ (G i) (V i)) :
    Representation ℂ (∀ i, G i) (⨂[ℂ] i, V i) :=
  Representation.piTensorProduct (fun i ↦ (ρ i).comp (Pi.evalMonoidHom G i))

theorem prodPiRep_def {n : ℕ} {G : Fin n → Type*} [∀ i, Group (G i)]
    {V : Fin n → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ (G i) (V i)) :
    prodPiRep ρ = Representation.piTensorProduct (fun i ↦ (ρ i).comp (Pi.evalMonoidHom G i)) :=
  (rfl)

@[simp, grind =]
theorem prodPiRep_apply_tprod {n : ℕ} {G : Fin n → Type*} [∀ i, Group (G i)]
    {V : Fin n → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ (G i) (V i)) (g : ∀ i, G i) (v : ∀ i, V i) :
    prodPiRep ρ g (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ (fun i ↦ ρ i (g i) (v i)) :=
  Representation.piTensorProduct_apply_tprod (fun i ↦ (ρ i).comp (Pi.evalMonoidHom G i)) g v

/-- The dimension of `⨂[ℂ] i : Fin n, V i` equals the product `∏ i, Module.finrank ℂ (V i)`. -/
theorem finrank_piTensorProduct {n : ℕ} {V : Fin n → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)] :
    Module.finrank ℂ (⨂[ℂ] i, V i) = ∏ i, Module.finrank ℂ (V i) := by
  let b : ∀ i, Module.Basis (Fin (Module.finrank ℂ (V i))) ℂ (V i) :=
    fun i ↦ Module.finBasis ℂ (V i)
  rw [Module.finrank_eq_card_basis (Basis.piTensorProduct b), Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ ↦ Fintype.card_fin _

private lemma finiteDimensional_piTensorProduct {n : ℕ} {V : Fin n → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)] :
    FiniteDimensional ℂ (⨂[ℂ] i, V i) :=
  Module.Finite.of_basis (Basis.piTensorProduct fun i ↦ Module.finBasis ℂ (V i))

/-- The character of `prodPiRep ρ` at `g` factors as `∏ i, (ρ i).character (g i)`. -/
theorem character_prodPiRep {n : ℕ} {G : Fin n → Type*} [∀ i, Group (G i)]
    {V : Fin n → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ (G i) (V i)) (g : ∀ i, G i) :
    (prodPiRep ρ).character g = ∏ i, (ρ i).character (g i) := by
  classical
  let b : ∀ i, Module.Basis (Fin (Module.finrank ℂ (V i))) ℂ (V i) :=
    fun i ↦ Module.finBasis ℂ (V i)
  let B := Basis.piTensorProduct b
  have hrhs :
      ∏ i : Fin n, (ρ i).character (g i) =
        ∑ p : ∀ i : Fin n, Fin (Module.finrank ℂ (V i)),
          ∏ i : Fin n, LinearMap.toMatrix (b i) (b i) (ρ i (g i)) (p i) (p i) := by
    have htr : ∀ i : Fin n,
        (ρ i).character (g i) =
          ∑ k : Fin (Module.finrank ℂ (V i)),
            LinearMap.toMatrix (b i) (b i) (ρ i (g i)) k k := fun i ↦ by
      rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (b i), Matrix.trace]
      rfl
    simp_rw [htr]
    exact Fintype.prod_sum fun i k ↦ LinearMap.toMatrix (b i) (b i) (ρ i (g i)) k k
  rw [hrhs, Representation.character, LinearMap.trace_eq_matrix_trace ℂ B, Matrix.trace]
  exact Finset.sum_congr rfl fun p _ ↦ by
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, B, Basis.piTensorProduct_apply,
      prodPiRep_apply_tprod, Basis.piTensorProduct_repr_tprod_apply]

/-- An external tensor product `prodPiRep ρ` of finite-dimensional irreducible complex
representations of finite groups is irreducible. -/
theorem isIrreducible_prodPiRep {n : ℕ} {G : Fin n → Type*} [∀ i, Group (G i)]
    [∀ i, Finite (G i)] {V : Fin n → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (ρ : ∀ i, Representation ℂ (G i) (V i))
    [∀ i, (ρ i).IsIrreducible] :
    (prodPiRep ρ).IsIrreducible := by
  let _ : ∀ i, Fintype (G i) := fun i ↦ Fintype.ofFinite (G i)
  let _ : FiniteDimensional ℂ (⨂[ℂ] i, V i) := finiteDimensional_piTensorProduct
  have hinvG : Invertible (Nat.card (∀ i, G i) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hpair :
      TauCeti.ClassFunction.characterPairing (TauCeti.ClassFunction.ofCharacter (prodPiRep ρ))
          (TauCeti.ClassFunction.ofCharacter (prodPiRep ρ)) = 1 := by
    have hcoe : (TauCeti.ClassFunction.ofCharacter (prodPiRep ρ)).1 = (prodPiRep ρ).character :=
      funext fun g ↦ TauCeti.ClassFunction.ofCharacter_apply (prodPiRep ρ) g
    have hcp := cayleyInner_eq_characterPairing_ofCharacter
      (TauCeti.ClassFunction.ofCharacter (prodPiRep ρ)) (prodPiRep ρ)
    rw [hcoe] at hcp
    rw [← hcp, cayleyInner_def]
    have hcard : (Fintype.card (∀ i, G i) : ℂ)⁻¹ = ∏ i : Fin n, (Fintype.card (G i) : ℂ)⁻¹ := by
      rw [Fintype.card_pi, Nat.cast_prod, ← Finset.prod_inv_distrib]
    have hsum :
        ∑ g : ∀ i, G i, (prodPiRep ρ).character g * star ((prodPiRep ρ).character g) =
          ∏ i : Fin n, ∑ x : G i, (ρ i).character x * star ((ρ i).character x) := by
      rw [Fintype.prod_sum]
      exact Finset.sum_congr rfl fun g _ ↦ by
        rw [character_prodPiRep, star_prod, ← Finset.prod_mul_distrib]
    rw [hcard, hsum, ← Finset.prod_mul_distrib]
    have hfac : ∀ i : Fin n,
        (Fintype.card (G i) : ℂ)⁻¹ * ∑ x : G i, (ρ i).character x * star ((ρ i).character x) =
          1 := fun i ↦ by
      rw [← cayleyInner_def, cayleyInner_character_self (ρ i)]
    rw [Finset.prod_congr rfl fun i _ ↦ hfac i, Finset.prod_const_one]
  rw [TauCeti.ClassFunction.characterPairing_ofCharacter_eq_finrank] at hpair
  have hfin1 :
      Module.finrank ℂ (Representation.IntertwiningMap (prodPiRep ρ) (prodPiRep ρ)) = 1 := by
    exact_mod_cast hpair
  exact Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one hfin1

/-- If `ρ` is equivalent to `Representation.trivial ℂ H ℂ`, then `Module.finrank ℂ W = 1`. -/
theorem finrank_eq_one_of_nonempty_equiv_trivial {H W : Type*} [Group H] [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ H W}
    (h : Nonempty (ρ.Equiv (Representation.trivial ℂ H ℂ))) :
    Module.finrank ℂ W = 1 := by
  obtain ⟨e⟩ := h
  exact e.toLinearEquiv.finrank_eq.trans (Module.finrank_self ℂ)

/-- Single-factor punctured character sum for the trivial-equivalent case: if `Fintype.card H = m`
and `Nonempty (ρ.Equiv (Representation.trivial ℂ H ℂ))`, then
$\sum_{x \in H \setminus \{1\}} \chi_\rho(x) = m - 1$. -/
theorem sum_erase_one_character_of_nonempty_equiv_trivial {m : ℕ} {H W : Type*} [Group H]
    [Fintype H] [DecidableEq H] [AddCommGroup W] [Module ℂ W] (hm : Fintype.card H = m)
    {ρ : Representation ℂ H W} (h : Nonempty (ρ.Equiv (Representation.trivial ℂ H ℂ))) :
    ∑ x ∈ Finset.univ.erase (1 : H), ρ.character x = ((m - 1 : ℕ) : ℂ) := by
  obtain ⟨e⟩ := h
  have hchar : ∀ x : H, ρ.character x = 1 := fun x ↦ by
    rw [congrFun (Representation.char_iso e) x]
    have h1 : Representation.trivial ℂ H ℂ x = LinearMap.id := LinearMap.ext fun _ ↦ rfl
    simp [Representation.character, h1]
  rw [Finset.sum_congr rfl fun x _ ↦ hchar x, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hm]

/-- Single-factor punctured character sum for a non-trivial irreducible representation: if
`IsEmpty (ρ.Equiv (Representation.trivial ℂ H ℂ))`, then
$\sum_{x \in H \setminus \{1\}} \chi_\rho(x) = -\dim_{\mathbb{C}} W$. -/
theorem sum_erase_one_character_of_isEmpty_equiv_trivial {H W : Type*} [Group H] [Fintype H]
    [DecidableEq H] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ H W) [ρ.IsIrreducible]
    (h : IsEmpty (ρ.Equiv (Representation.trivial ℂ H ℂ))) :
    ∑ x ∈ Finset.univ.erase (1 : H), ρ.character x = -(Module.finrank ℂ W : ℂ) := by
  have hFT := TauCeti.fourierTransform_uniform_eq_zero_of_isEmpty_equiv_trivial ρ h
  have htr := congrArg (LinearMap.trace ℂ W) hFT
  rw [LinearMap.map_zero, TauCeti.fourierTransform_def, map_sum] at htr
  have hterm : ∀ x : H,
      LinearMap.trace ℂ W ((Fintype.card H : ℂ)⁻¹ • ρ x) =
        (Fintype.card H : ℂ)⁻¹ * ρ.character x := fun x ↦ by
    rw [LinearMap.map_smul, smul_eq_mul]; rfl
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x, ← Finset.mul_sum] at htr
  have hcard0 : (Fintype.card H : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hsum0 : ∑ x : H, ρ.character x = 0 := (mul_eq_zero.mp htr).resolve_left hcard0
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset H) ρ.character
    (Finset.mem_univ (1 : H))
  rw [Representation.char_one, hsum0] at hsplit
  linear_combination hsplit

/-- Number of factors `i : Fin n` at which `ρ i` is equivalent to the trivial representation
`Representation.trivial ℂ (G i) ℂ`. -/
noncomputable def prodTrivialFactorCount {n : ℕ} {G : Fin n → Type*} [∀ i, Group (G i)]
    {V : Fin n → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ (G i) (V i)) : ℕ :=
  (@Finset.filter (Fin n)
    (fun i ↦ Nonempty ((ρ i).Equiv (Representation.trivial ℂ (G i) ℂ)))
    (Classical.decPred _) Finset.univ).card

theorem prodTrivialFactorCount_eq_card_filter {n : ℕ} {G : Fin n → Type*} [∀ i, Group (G i)]
    {V : Fin n → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ (G i) (V i))
    [DecidablePred fun i : Fin n ↦
      Nonempty ((ρ i).Equiv (Representation.trivial ℂ (G i) ℂ))] :
    prodTrivialFactorCount ρ =
      (Finset.univ.filter fun i : Fin n ↦
        Nonempty ((ρ i).Equiv (Representation.trivial ℂ (G i) ℂ))).card := by
  unfold prodTrivialFactorCount
  congr

/-- `prodTrivialFactorCount ρ` is at most `n`. -/
theorem prodTrivialFactorCount_le {n : ℕ} {G : Fin n → Type*} [∀ i, Group (G i)]
    {V : Fin n → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ (G i) (V i)) :
    prodTrivialFactorCount ρ ≤ n := by
  let _ : DecidablePred fun i : Fin n ↦
    Nonempty ((ρ i).Equiv (Representation.trivial ℂ (G i) ℂ)) := Classical.decPred _
  rw [prodTrivialFactorCount_eq_card_filter]
  exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])

/-- Normalized fixed-weight character sum on `∀ i : Fin n, G i`: when every `G i` has order `m`,
every `ρ i` is irreducible, and `z ≤ n`, dividing the weight-`z` character sum of `prodPiRep ρ`
by `∏ i, dim V_i` cancels all representation dimensions and yields
$\sum_{\ell=0}^{n-z} (m-1)^\ell (-1)^{n-z-\ell} \binom{t}{\ell} \binom{n-t}{n-z-\ell}$ with
`t = prodTrivialFactorCount ρ`. -/
theorem sum_character_prodPiRep_prodIdentityWeight_eq {n m : ℕ} {G : Fin n → Type*}
    [∀ i, Group (G i)] [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)]
    {V : Fin n → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (hm : ∀ i, Fintype.card (G i) = m)
    (ρ : ∀ i, Representation ℂ (G i) (V i)) [hρ : ∀ i, (ρ i).IsIrreducible] {z : ℕ}
    (hz : z ≤ n) :
    (∏ i : Fin n, (Module.finrank ℂ (V i) : ℂ))⁻¹ *
        ∑ g ∈ Finset.univ.filter (fun g : ∀ i, G i ↦ prodIdentityWeight g = z),
          (prodPiRep ρ).character g =
      ∑ l ∈ Finset.range (n - z + 1),
        (((m - 1 : ℕ) : ℂ) ^ l * (-1 : ℂ) ^ (n - z - l) *
          ((prodTrivialFactorCount ρ).choose l : ℂ) *
          ((n - prodTrivialFactorCount ρ).choose (n - z - l) : ℂ)) := by
  classical
  let idSet (g : ∀ i, G i) : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ g i = 1
  let trivSet : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    Nonempty ((ρ i).Equiv (Representation.trivial ℂ (G i) ℂ))
  let normChar (i : Fin n) (x : G i) : ℂ :=
    (Module.finrank ℂ (V i) : ℂ)⁻¹ * (ρ i).character x
  have hd_ne : ∀ i : Fin n, (Module.finrank ℂ (V i) : ℂ) ≠ 0 := fun i ↦
    Representation.IsIrreducible.natCast_finrank_ne_zero (hρ i)
  have hnorm_prod : ∀ g : ∀ i, G i,
      (∏ i : Fin n, (Module.finrank ℂ (V i) : ℂ))⁻¹ * (prodPiRep ρ).character g =
        ∏ i : Fin n, normChar i (g i) := fun g ↦ by
    rw [character_prodPiRep, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  rw [Finset.mul_sum, Finset.sum_congr rfl fun g _ ↦ hnorm_prod g]
  have hmaps : ∀ g ∈ Finset.univ.filter (fun g : ∀ i, G i ↦ prodIdentityWeight g = z),
      idSet g ∈ Finset.powersetCard z (Finset.univ : Finset (Fin n)) := fun g hg ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hg).2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ Z ∈ Finset.powersetCard z (Finset.univ : Finset (Fin n)),
      ∑ g ∈ (Finset.univ.filter (fun g : ∀ i, G i ↦ prodIdentityWeight g = z)).filter
          (fun g ↦ idSet g = Z), ∏ i : Fin n, normChar i (g i) =
        ((m - 1 : ℕ) : ℂ) ^ (Zᶜ ∩ trivSet).card *
          (-1 : ℂ) ^ ((n - z) - (Zᶜ ∩ trivSet).card) := fun Z hZ ↦ by
    have hZcard : Z.card = z := (Finset.mem_powersetCard.mp hZ).2
    let dom (i : Fin n) : Finset (G i) :=
      if i ∈ Z then {(1 : G i)} else Finset.univ.erase (1 : G i)
    rw [filter_idSet_eq_piFinset hZcard, ← Finset.prod_univ_sum]
    have hfactor : ∀ i : Fin n,
        ∑ x ∈ dom i, normChar i x =
          if i ∈ Z then 1
          else if Nonempty ((ρ i).Equiv (Representation.trivial ℂ (G i) ℂ)) then
            ((m - 1 : ℕ) : ℂ)
          else -1 := fun i ↦ by
      dsimp only [dom, normChar]
      by_cases hi : i ∈ Z
      · rw [ite_eq_left hi, ite_eq_left hi, Finset.sum_singleton, Representation.char_one,
          inv_mul_cancel₀ (hd_ne i)]
      · rw [ite_eq_right hi, ite_eq_right hi, ← Finset.mul_sum]
        by_cases htriv : Nonempty ((ρ i).Equiv (Representation.trivial ℂ (G i) ℂ))
        · rw [ite_eq_left htriv, sum_erase_one_character_of_nonempty_equiv_trivial (hm i) htriv,
            finrank_eq_one_of_nonempty_equiv_trivial htriv, Nat.cast_one, inv_one, one_mul]
        · have hempty : IsEmpty ((ρ i).Equiv (Representation.trivial ℂ (G i) ℂ)) :=
            not_nonempty_iff.mp htriv
          rw [ite_eq_right htriv, sum_erase_one_character_of_isEmpty_equiv_trivial (ρ i) hempty,
            mul_neg, inv_mul_cancel₀ (hd_ne i)]
    rw [Finset.prod_congr rfl fun i _ ↦ hfactor i, Finset.prod_ite, Finset.prod_const_one, one_mul]
    have hcomp_eq : Finset.univ.filter (fun i : Fin n ↦ i ∉ Z) = Zᶜ := by ext i; simp
    rw [hcomp_eq, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h1 : (Zᶜ.filter fun i : Fin n ↦
          Nonempty ((ρ i).Equiv (Representation.trivial ℂ (G i) ℂ))) = Zᶜ ∩ trivSet := by
      ext i; simp [trivSet]
    have h2 : (Zᶜ.filter fun i : Fin n ↦
          ¬ Nonempty ((ρ i).Equiv (Representation.trivial ℂ (G i) ℂ))).card =
        (n - z) - (Zᶜ ∩ trivSet).card := by
      have hsdiff : (Zᶜ.filter fun i : Fin n ↦
            ¬ Nonempty ((ρ i).Equiv (Representation.trivial ℂ (G i) ℂ))) =
          Zᶜ \ (Zᶜ ∩ trivSet) := by
        ext i; simp [trivSet]
      rw [hsdiff, Finset.card_sdiff_of_subset Finset.inter_subset_left, Finset.card_compl,
        Fintype.card_fin, hZcard]
    rw [h1, h2]
  rw [Finset.sum_congr rfl hfiber]
  have hcompl_sum :
      ∑ Z ∈ Finset.powersetCard z (Finset.univ : Finset (Fin n)),
          ((m - 1 : ℕ) : ℂ) ^ (Zᶜ ∩ trivSet).card *
            (-1 : ℂ) ^ ((n - z) - (Zᶜ ∩ trivSet).card) =
        ∑ C ∈ Finset.powersetCard (n - z) (Finset.univ : Finset (Fin n)),
          ((m - 1 : ℕ) : ℂ) ^ (C ∩ trivSet).card *
            (-1 : ℂ) ^ ((n - z) - (C ∩ trivSet).card) := by
    refine Finset.sum_bij (fun Z _ ↦ Zᶜ) (fun Z hZ ↦ ?_) (fun _ _ _ _ h ↦ compl_injective h)
      (fun C hC ↦ ⟨Cᶜ, ?_, compl_compl C⟩) (fun _ _ ↦ rfl)
    · rw [Finset.mem_powersetCard] at hZ ⊢
      exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, Fintype.card_fin, hZ.2]⟩
    · rw [Finset.mem_powersetCard] at hC ⊢
      exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, Fintype.card_fin, hC.2]; omega⟩
  rw [hcompl_sum, sum_powersetCard_pow_inter_card trivSet (n - z), Fintype.card_fin,
    ← prodTrivialFactorCount_eq_card_filter ρ]

/-- **Equal-order product eigenvalue theorem**: for any product `∀ i : Fin n, G i` of finite groups
`G i` of equal order `m` (`[NeZero m]`), any family of finite-dimensional irreducible
representations `ρ i` of `G i`, and `k ≤ n`, the Cayley eigenvalue of
`binomialWeight prodIdentityWeight k` on `prodPiRep ρ` equals $m^{n-k} \binom{t}{n-k}$ where
`t = prodTrivialFactorCount ρ`. -/
theorem cayleyEigenvalue_prodIdentityWeight_binomial {n m : ℕ} [NeZero m] {G : Fin n → Type*}
    [∀ i, Group (G i)] [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)]
    {V : Fin n → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (hm : ∀ i, Fintype.card (G i) = m)
    (ρ : ∀ i, Representation ℂ (G i) (V i)) [∀ i, (ρ i).IsIrreducible] {k : ℕ} (hk : k ≤ n) :
    cayleyEigenvalue (fun g ↦ (binomialWeight (prodIdentityWeight (G := G)) k g : ℂ))
        (prodPiRep ρ) =
      ((m ^ (n - k) * (prodTrivialFactorCount ρ).choose (n - k) : ℕ) : ℂ) := by
  rw [cayleyEigenvalue_def, finrank_piTensorProduct, Nat.cast_prod, div_eq_inv_mul]
  have hfiber :
      ∑ g : ∀ i, G i,
          ((binomialWeight (prodIdentityWeight (G := G)) k g : ℕ) : ℂ) *
            (prodPiRep ρ).character g =
        ∑ z ∈ Finset.Icc 0 n,
          ∑ g ∈ Finset.univ.filter (fun g : ∀ i, G i ↦ prodIdentityWeight g = z),
            (z.choose k : ℂ) * (prodPiRep ρ).character g := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := prodIdentityWeight (G := G)) (t := Finset.Icc 0 n)
      (fun g _ ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, prodIdentityWeight_le g⟩)]
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun g hg ↦ ?_
    rw [binomialWeight_apply, (Finset.mem_filter.mp hg).2]
  have hsplit : Finset.Icc 0 n = Finset.Ico 0 k ∪ Finset.Icc k n := by
    ext z; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Ico 0 k) (Finset.Icc k n) := by
    rw [Finset.disjoint_left]; intro z h1 h2; simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2
    omega
  have hlow :
      ∑ z ∈ Finset.Ico 0 k,
          ∑ g ∈ Finset.univ.filter (fun g : ∀ i, G i ↦ prodIdentityWeight g = z),
            (z.choose k : ℂ) * (prodPiRep ρ).character g = 0 := by
    refine Finset.sum_eq_zero fun z hz ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_Ico.mp hz).2]; simp
  rw [hfiber, hsplit, Finset.sum_union hdisj, hlow, zero_add, Finset.mul_sum]
  have hhigh :
      ∑ z ∈ Finset.Icc k n,
          (∏ i : Fin n, (Module.finrank ℂ (V i) : ℂ))⁻¹ *
            ∑ g ∈ Finset.univ.filter (fun g : ∀ i, G i ↦ prodIdentityWeight g = z),
              (z.choose k : ℂ) * (prodPiRep ρ).character g =
        ∑ z ∈ Finset.Icc k n, (z.choose k : ℂ) *
          ∑ l ∈ Finset.range (n - z + 1),
            (((m - 1 : ℕ) : ℂ) ^ l * (-1 : ℂ) ^ (n - z - l) *
              ((prodTrivialFactorCount ρ).choose l : ℂ) *
              ((n - prodTrivialFactorCount ρ).choose (n - z - l) : ℂ)) := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    rw [← Finset.mul_sum, mul_left_comm,
      sum_character_prodPiRep_prodIdentityWeight_eq hm ρ (Finset.mem_Icc.mp hz).2]
  rw [hhigh]
  exact sum_binomial_character_eval hk (prodTrivialFactorCount_le ρ)

/-- Complex eigenvalue theorem on equal-order group products: `m ^ (n - k) * t.choose (n - k)` is
an eigenvalue of `TauCeti.rightWalkMatrix` on `∀ i : Fin n, G i`. -/
theorem hasEigenvalue_rightWalkMatrix_prodIdentityWeight {n m : ℕ} [NeZero m] {G : Fin n → Type*}
    [∀ i, Group (G i)] [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)]
    {V : Fin n → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (hm : ∀ i, Fintype.card (G i) = m)
    (ρ : ∀ i, Representation ℂ (G i) (V i)) [∀ i, (ρ i).IsIrreducible] {k : ℕ} (hk : k ≤ n) :
    Module.End.HasEigenvalue
      (Matrix.toLin' (TauCeti.rightWalkMatrix
        (fun g : ∀ i, G i ↦ (binomialWeight prodIdentityWeight k g : ℂ))))
      ((m ^ (n - k) * (prodTrivialFactorCount ρ).choose (n - k) : ℕ) : ℂ) := by
  let _ : FiniteDimensional ℂ (⨂[ℂ] i, V i) := finiteDimensional_piTensorProduct
  let _ : (prodPiRep ρ).IsIrreducible := isIrreducible_prodPiRep ρ
  rw [← cayleyEigenvalue_prodIdentityWeight_binomial hm ρ hk]
  exact hasEigenvalue_rightWalkMatrix_of_isNormalWeight
    (binomialWeight (prodIdentityWeight (G := G)) k) (prodPiRep ρ)

/-- Real eigenvalue theorem on equal-order group products: `m ^ (n - k) * t.choose (n - k)` is an
eigenvalue of `realRightWalkMatrix` on `∀ i : Fin n, G i`. -/
theorem hasEigenvalue_realRightWalkMatrix_prodIdentityWeight {n m : ℕ} [NeZero m]
    {G : Fin n → Type*} [∀ i, Group (G i)] [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)]
    {V : Fin n → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (hm : ∀ i, Fintype.card (G i) = m)
    (ρ : ∀ i, Representation ℂ (G i) (V i)) [∀ i, (ρ i).IsIrreducible] {k : ℕ} (hk : k ≤ n) :
    Module.End.HasEigenvalue
      (Matrix.toLin' (realRightWalkMatrix
        (fun g : ∀ i, G i ↦ (binomialWeight prodIdentityWeight k g : ℝ))))
      ((m ^ (n - k) * (prodTrivialFactorCount ρ).choose (n - k) : ℕ) : ℝ) := by
  let _ : FiniteDimensional ℂ (⨂[ℂ] i, V i) := finiteDimensional_piTensorProduct
  let _ : (prodPiRep ρ).IsIrreducible := isIrreducible_prodPiRep ρ
  have hre : (cayleyEigenvalue (fun g ↦ (binomialWeight (prodIdentityWeight (G := G)) k g : ℂ))
      (prodPiRep ρ)).re =
      ((m ^ (n - k) * (prodTrivialFactorCount ρ).choose (n - k) : ℕ) : ℝ) := by
    rw [cayleyEigenvalue_prodIdentityWeight_binomial hm ρ hk, Complex.natCast_re]
  rw [← hre]
  exact hasEigenvalue_realRightWalkMatrix_of_isNormalWeight
    (binomialWeight (prodIdentityWeight (G := G)) k) (prodPiRep ρ)

/-- Multiplicity lower bound on equal-order group products: each irreducible product representation
`prodPiRep ρ` contributes at least `(∏ i, Module.finrank ℂ (V i)) ^ 2` to the real eigenspace
dimension of `m ^ (n - k) * (prodTrivialFactorCount ρ).choose (n - k)`. -/
theorem finrank_sq_le_finrank_eigenspace_realRightWalkMatrix_prodIdentityWeight {n m : ℕ}
    [NeZero m] {G : Fin n → Type*} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
    [∀ i, DecidableEq (G i)] {V : Fin n → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (hm : ∀ i, Fintype.card (G i) = m)
    (ρ : ∀ i, Representation ℂ (G i) (V i)) [∀ i, (ρ i).IsIrreducible] {k : ℕ} (hk : k ≤ n) :
    (∏ i : Fin n, Module.finrank ℂ (V i)) ^ 2 ≤
      Module.finrank ℝ (Module.End.eigenspace
        (Matrix.toLin' (realRightWalkMatrix
          (fun g : ∀ i, G i ↦ (binomialWeight prodIdentityWeight k g : ℝ))))
        ((m ^ (n - k) * (prodTrivialFactorCount ρ).choose (n - k) : ℕ) : ℝ)) := by
  let _ : FiniteDimensional ℂ (⨂[ℂ] i, V i) := finiteDimensional_piTensorProduct
  let _ : (prodPiRep ρ).IsIrreducible := isIrreducible_prodPiRep ρ
  have hre : (cayleyEigenvalue (fun g ↦ (binomialWeight (prodIdentityWeight (G := G)) k g : ℂ))
      (prodPiRep ρ)).re =
      ((m ^ (n - k) * (prodTrivialFactorCount ρ).choose (n - k) : ℕ) : ℝ) := by
    rw [cayleyEigenvalue_prodIdentityWeight_binomial hm ρ hk, Complex.natCast_re]
  rw [← finrank_piTensorProduct, ← hre]
  exact finrank_sq_le_finrank_eigenspace_realRightWalkMatrix_of_isNormalWeight
    (binomialWeight (prodIdentityWeight (G := G)) k) (prodPiRep ρ)

end EqualOrderGroupProducts

/-! ### 3. Concrete Non-Vacuity Witness on $S_3 \times \mathbb{Z}_6$ and $(\mathbb{Z}_3)^2$ -/

section NonAbelianProductWitness

/-- Heterogeneous equal-order ($m = 6$) factor family with `G 0 = S_3` (non-abelian) and
`G 1 = Multiplicative (ZMod 6)` (cyclic). -/
abbrev s3TimesZ6Factor : Fin 2 → Type
  | ⟨0, _⟩ => Equiv.Perm (Fin 3)
  | ⟨1, _⟩ => Multiplicative (ZMod 6)

/-- Group structure on each factor of `s3TimesZ6Factor`. -/
instance instGroupS3TimesZ6Factor (i : Fin 2) : Group (s3TimesZ6Factor i) :=
  match i with | ⟨0, _⟩ => inferInstance | ⟨1, _⟩ => inferInstance

/-- Finite type instance on each factor of `s3TimesZ6Factor`. -/
instance instFintypeS3TimesZ6Factor (i : Fin 2) : Fintype (s3TimesZ6Factor i) :=
  match i with | ⟨0, _⟩ => inferInstance | ⟨1, _⟩ => inferInstance

/-- Decidable equality on each factor of `s3TimesZ6Factor`. -/
instance instDecidableEqS3TimesZ6Factor (i : Fin 2) : DecidableEq (s3TimesZ6Factor i) :=
  match i with | ⟨0, _⟩ => inferInstance | ⟨1, _⟩ => inferInstance

/-- Carrier spaces for the irreducible representations `permFinThreeStdRep` (2-dimensional) on
`S_3` and `Representation.trivial` (1-dimensional) on `Multiplicative (ZMod 6)`. -/
abbrev s3TimesZ6Carrier : Fin 2 → Type
  | ⟨0, _⟩ => permFinThreeZeroSumSubmodule
  | ⟨1, _⟩ => ℂ

/-- Additive group structure on each carrier space of `s3TimesZ6Carrier`. -/
instance instAddCommGroupS3TimesZ6Carrier (i : Fin 2) : AddCommGroup (s3TimesZ6Carrier i) :=
  match i with | ⟨0, _⟩ => inferInstance | ⟨1, _⟩ => inferInstance

/-- Complex module structure on each carrier space of `s3TimesZ6Carrier`. -/
instance instModuleS3TimesZ6Carrier (i : Fin 2) : Module ℂ (s3TimesZ6Carrier i) :=
  match i with | ⟨0, _⟩ => inferInstance | ⟨1, _⟩ => inferInstance

/-- Finite-dimensionality over `ℂ` of each carrier space of `s3TimesZ6Carrier`. -/
instance instFiniteDimensionalS3TimesZ6Carrier (i : Fin 2) :
    FiniteDimensional ℂ (s3TimesZ6Carrier i) :=
  match i with | ⟨0, _⟩ => inferInstance | ⟨1, _⟩ => inferInstance

/-- Irreducible representation family `(permFinThreeStdRep, trivial)` on
`(Equiv.Perm (Fin 3), Multiplicative (ZMod 6))`. -/
def s3TimesZ6StdTrivRep : ∀ i : Fin 2, Representation ℂ (s3TimesZ6Factor i) (s3TimesZ6Carrier i)
  | ⟨0, _⟩ => permFinThreeStdRep
  | ⟨1, _⟩ => Representation.trivial ℂ (Multiplicative (ZMod 6)) ℂ

/-- Irreducibility of each factor representation in `s3TimesZ6StdTrivRep`. -/
instance instIsIrreducibleS3TimesZ6StdTrivRep (i : Fin 2) :
    (s3TimesZ6StdTrivRep i).IsIrreducible := by
  rcases i with ⟨_ | _ | k, hk⟩
  · exact isIrreducible_permFinThreeStdRep
  · exact Representation.isIrreducible_trivial_self
  · omega

private lemma card_s3TimesZ6Factor (i : Fin 2) : Fintype.card (s3TimesZ6Factor i) = 6 := by
  rcases i with ⟨_ | _ | k, hk⟩
  · exact (by decide : Fintype.card (Equiv.Perm (Fin 3)) = 6)
  · change Fintype.card (Multiplicative (ZMod 6)) = 6
    rw [Fintype.card_of_bijective Multiplicative.toAdd.bijective, ZMod.card]
  · omega

private lemma prodTrivialFactorCount_s3TimesZ6StdTrivRep :
    prodTrivialFactorCount s3TimesZ6StdTrivRep = 1 := by
  classical
  rw [prodTrivialFactorCount_eq_card_filter]
  have h0 : ¬ Nonempty ((s3TimesZ6StdTrivRep 0).Equiv
      (Representation.trivial ℂ (s3TimesZ6Factor 0) ℂ)) := fun h ↦ by
    have hdim := finrank_eq_one_of_nonempty_equiv_trivial h
    dsimp [s3TimesZ6Carrier] at hdim
    rw [finrank_permFinThreeZeroSumSubmodule] at hdim
    omega
  have h1 : Nonempty ((s3TimesZ6StdTrivRep 1).Equiv
      (Representation.trivial ℂ (s3TimesZ6Factor 1) ℂ)) :=
    ⟨Representation.Equiv.refl _⟩
  have hfilt : (Finset.univ.filter fun i : Fin 2 ↦
      Nonempty ((s3TimesZ6StdTrivRep i).Equiv
        (Representation.trivial ℂ (s3TimesZ6Factor i) ℂ))) = {1} := by
    ext i
    fin_cases i <;> simp [h0, h1]
  rw [hfilt, Finset.card_singleton]

/-- Concrete non-vacuity witness verifying:
1. $S_3 \times \mathbb{Z}_6$ is genuinely non-abelian with both factors of equal order $m = 6$;
2. on the 2-dimensional irreducible external tensor product `permFinThreeStdRep ⊠ trivial`, the
   $k = 1$ binomial Cayley eigenvalue equals $6$, is a genuine real eigenvalue with multiplicity
   contribution $\ge 4$, and the weighted degree equals $12$;
3. `orderedCyclicTensorSubrep 2 3 k` on $(\mathbb{Z}_3)^2$ has complex dimensions $6$ ($k = 1$)
   and $9$ ($k = 2$). -/
theorem witness_nonabelian_equalOrderProd_and_cyclicTensorRep :
    (∀ i : Fin 2, Fintype.card (s3TimesZ6Factor i) = 6) ∧
      (∃ g h : ∀ i : Fin 2, s3TimesZ6Factor i, g * h ≠ h * g) ∧
      Module.finrank ℂ (⨂[ℂ] i : Fin 2, s3TimesZ6Carrier i) = 2 ∧
      cayleyEigenvalue
        (fun g ↦ (binomialWeight (prodIdentityWeight (G := s3TimesZ6Factor)) 1 g : ℂ))
        (prodPiRep s3TimesZ6StdTrivRep) = 6 ∧
      Module.End.HasEigenvalue
        (Matrix.toLin' (realRightWalkMatrix
          (fun g : ∀ i, s3TimesZ6Factor i ↦ (binomialWeight prodIdentityWeight 1 g : ℝ)))) 6 ∧
      4 ≤ Module.finrank ℝ (Module.End.eigenspace
        (Matrix.toLin' (realRightWalkMatrix
          (fun g : ∀ i, s3TimesZ6Factor i ↦ (binomialWeight prodIdentityWeight 1 g : ℝ)))) 6) ∧
      weightedDegree (binomialWeight (prodIdentityWeight (G := s3TimesZ6Factor)) 1) = 12 ∧
      Module.finrank ℂ (orderedCyclicTensorSubrep 2 3 1).toSubmodule = 6 ∧
      Module.finrank ℂ (orderedCyclicTensorSubrep 2 3 2).toSubmodule = 9 := by
  have hnoncomm : ∃ g h : ∀ i : Fin 2, s3TimesZ6Factor i, g * h ≠ h * g := by
    let g : ∀ i : Fin 2, s3TimesZ6Factor i
      | ⟨0, _⟩ => Equiv.swap 0 1
      | ⟨1, _⟩ => 1
    let h : ∀ i : Fin 2, s3TimesZ6Factor i
      | ⟨0, _⟩ => Equiv.swap 1 2
      | ⟨1, _⟩ => 1
    refine ⟨g, h, fun heq ↦ ?_⟩
    have h0 : (g * h) 0 = (h * g) 0 := congrFun heq 0
    have hswap :
        ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 : Equiv.Perm (Fin 3)) 0) ≠
          ((Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) 0) := by
      decide
    exact hswap (congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) h0)
  have hdim : Module.finrank ℂ (⨂[ℂ] i : Fin 2, s3TimesZ6Carrier i) = 2 := by
    rw [finrank_piTensorProduct, Fin.prod_univ_two]
    dsimp [s3TimesZ6Carrier]
    rw [finrank_permFinThreeZeroSumSubmodule, Module.finrank_self, mul_one]
  have hev := cayleyEigenvalue_prodIdentityWeight_binomial card_s3TimesZ6Factor
    s3TimesZ6StdTrivRep (k := 1) (by decide)
  rw [prodTrivialFactorCount_s3TimesZ6StdTrivRep] at hev
  have hev6 : ((6 ^ (2 - 1) * Nat.choose 1 (2 - 1) : ℕ) : ℂ) = 6 := by norm_num
  rw [hev6] at hev
  have hhas := hasEigenvalue_realRightWalkMatrix_prodIdentityWeight card_s3TimesZ6Factor
    s3TimesZ6StdTrivRep (k := 1) (by decide)
  have hev6R : ((6 ^ (2 - 1) * Nat.choose 1 (2 - 1) : ℕ) : ℝ) = 6 := by norm_num
  rw [prodTrivialFactorCount_s3TimesZ6StdTrivRep, hev6R] at hhas
  have hmult := finrank_sq_le_finrank_eigenspace_realRightWalkMatrix_prodIdentityWeight
    card_s3TimesZ6Factor s3TimesZ6StdTrivRep (k := 1) (by decide)
  rw [prodTrivialFactorCount_s3TimesZ6StdTrivRep, hev6R, Fin.prod_univ_two] at hmult
  dsimp [s3TimesZ6Carrier] at hmult
  rw [finrank_permFinThreeZeroSumSubmodule, Module.finrank_self] at hmult
  have h4 : (2 * 1) ^ 2 = 4 := by norm_num
  rw [h4] at hmult
  have hdeg := weightedDegree_binomial_prodIdentityWeight card_s3TimesZ6Factor (k := 1) (by decide)
  have h12 : 6 ^ (2 - 1) * Nat.choose 2 1 = 12 := by norm_num
  rw [h12] at hdeg
  refine ⟨card_s3TimesZ6Factor, hnoncomm, hdim, hev, hhas, hmult, hdeg, ?_, ?_⟩
  · rw [finrank_orderedCyclicTensorSubrep]; norm_num
  · rw [finrank_orderedCyclicTensorSubrep]; norm_num

end NonAbelianProductWitness

end Papers.arxiv_2305_11249
