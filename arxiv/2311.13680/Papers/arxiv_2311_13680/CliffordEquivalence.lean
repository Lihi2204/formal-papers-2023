module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Buican, Rajath Radhakrishnan,
   "Qudit Stabilizer Codes, CFTs, and Topological Surfaces", arXiv:2311.13680 (v1),
   https://arxiv.org/abs/2311.13680v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13680.CliffordGates
public import Papers.arxiv_2311_13680.CFTCodeMap

import Mathlib.Data.ZMod.Units
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clifford Equivalence of Invertible-Surface Codes, Coprime Reductions, and Footnote 15

Formalization of Section 5.2 (`Qudit_codes_and_CFTs_arXiv.tex`, lines 1474–1688, including
Footnote 15 and the L1685 conjecture) of Matthew Buican and Rajath Radhakrishnan, *Qudit
Stabilizer Codes, CFTs, and Topological Surfaces* (`arXiv:2311.13680v1`), proved from standard
Lean axioms.
-/

public section

universe u

namespace Papers.arxiv_2311_13680

open TauCeti
open scoped Matrix Kronecker

/-! ### 1. Symplectic invariance, `pureZSubgroup`, and subsystem Clifford lifts -/

section SymplecticInvariance

theorem symplecticPairing_cliffordSymplecticEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) [∀ i, NeZero (d i)] (U : cliffordGroup d) (u v : AbelianPauli d) :
    symplecticPairing d (cliffordSymplecticEquiv d U u) (cliffordSymplecticEquiv d U v) =
      symplecticPairing d u v := by
  let g₁ := mkPauli d 1 (one_mem _) u.1 u.2; let g₂ := mkPauli d 1 (one_mem _) v.1 v.2
  let h₁ := cliffordConjMulAut d U g₁; let h₂ := cliffordConjMulAut d U g₂
  have hU2 : (U.1.1)ᴴ * U.1.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.1.2
  have hcoe : ∀ x : pauliGroup d, (cliffordConjMulAut d U x).1.1 = U.1.1 * x.1.1 * (U.1.1)ᴴ :=
    fun x ↦ by simp [coe_cliffordConjMulAut_apply, Matrix.star_eq_conjTranspose]
  have hconj_mul : ∀ a b : pauliGroup d, (cliffordConjMulAut d U a).1.1 *
      (cliffordConjMulAut d U b).1.1 = U.1.1 * (a.1.1 * b.1.1) * (U.1.1)ᴴ := fun a b ↦ by
    rw [hcoe a, hcoe b]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U.1.1)ᴴ, hU2, Matrix.one_mul]
  have hcomm1 : g₁.1.1 * g₂.1.1 =
      TauCeti.expCircle (symplecticPairing d u v) • (g₂.1.1 * g₁.1.1) := by
    simpa [g₁, g₂] using pauliGroup_mul_comm d g₁ g₂
  have hconj : h₁.1.1 * h₂.1.1 =
      TauCeti.expCircle (symplecticPairing d u v) • (h₂.1.1 * h₁.1.1) := by
    rw [hconj_mul g₁ g₂, hcomm1, Matrix.mul_smul, Matrix.smul_mul, ← hconj_mul g₂ g₁]
  have hcomm2 := pauliGroup_mul_comm d h₁ h₂
  rw [pauliProj_cliffordConjMulAut, pauliProj_cliffordConjMulAut] at hcomm2
  simp only [g₁, g₂, pauliProj_mkPauli, toAdd_ofAdd] at hcomm2
  have htr := congrArg (fun M ↦ ((h₂.1.1 * h₁.1.1)ᴴ * M).trace) (hcomm2.symm.trans hconj)
  have hu21 : (h₂.1.1 * h₁.1.1)ᴴ * (h₂.1.1 * h₁.1.1) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (h₂ * h₁).1.2
  simp only [Matrix.mul_smul, hu21, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at htr
  have hcard : (Fintype.card (QuditBasis d) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact (AddChar.injective_iff.2 fun _ ↦ TauCeti.expCircle_eq_one_iff.mp)
    (mul_right_cancel₀ hcard (by simpa using htr))

@[simp]
theorem isSymplecticIsotropic_map_cliffordSymplecticEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) [∀ i, NeZero (d i)] (U : cliffordGroup d) (W : AddSubgroup (AbelianPauli d)) :
    IsSymplecticIsotropic d (W.map ↑(cliffordSymplecticEquiv d U)) ↔
      IsSymplecticIsotropic d W := by
  rw [isSymplecticIsotropic_def, isSymplecticIsotropic_def]
  exact ⟨fun h u hu v hv ↦ (symplecticPairing_cliffordSymplecticEquiv d U u v).symm.trans
      (h _ (AddSubgroup.mem_map_of_mem _ hu) _ (AddSubgroup.mem_map_of_mem _ hv)),
    fun h ↦ by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      exact (symplecticPairing_cliffordSymplecticEquiv d U u v).trans (h u hu v hv)⟩

private lemma isSymplecticLagrangian_map_of_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {d' : ι' → ℕ} {d : ι → ℕ} [∀ i', NeZero (d' i')] [∀ i, NeZero (d i)]
    (f : AbelianPauli d' ≃+ AbelianPauli d)
    (hf : ∀ u v, symplecticPairing d (f u) (f v) = symplecticPairing d' u v)
    (hprod : ∏ i', d' i' = ∏ i, d i) (W : AddSubgroup (AbelianPauli d')) :
    IsSymplecticLagrangian d (W.map f.toAddMonoidHom) ↔ IsSymplecticLagrangian d' W := by
  rw [isSymplecticLagrangian_iff_card, isSymplecticLagrangian_iff_card, isSymplecticIsotropic_def,
    isSymplecticIsotropic_def, hprod,
    (Nat.card_congr (W.equivMapOfInjective _ f.injective).toEquiv).symm]
  exact and_congr
    ⟨fun h u hu v hv ↦ (hf u v).symm.trans
        (h _ (AddSubgroup.mem_map_of_mem _ hu) _ (AddSubgroup.mem_map_of_mem _ hv)),
      fun h ↦ by
        rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩; exact (hf u v).trans (h u hu v hv)⟩ Iff.rfl

@[simp]
theorem isSymplecticLagrangian_map_cliffordSymplecticEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) [∀ i, NeZero (d i)] (U : cliffordGroup d) (W : AddSubgroup (AbelianPauli d)) :
    IsSymplecticLagrangian d (W.map ↑(cliffordSymplecticEquiv d U)) ↔
      IsSymplecticLagrangian d W :=
  isSymplecticLagrangian_map_of_equiv _ (symplecticPairing_cliffordSymplecticEquiv d U) rfl W

theorem codeEquivalent_of_symplectic_map {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) [∀ i, NeZero (d i)] {W₁ W₂ : AddSubgroup (AbelianPauli d)}
    {S₁ S₂ : Subgroup (pauliGroup d)} (hS₁ : IsStabilizerSubgroup d S₁)
    (hS₂ : IsStabilizerSubgroup d S₂) (hSab₁ : stabilizerAbelianSubgroup d S₁ = W₁)
    (hSab₂ : stabilizerAbelianSubgroup d S₂ = W₂) (U : cliffordGroup d)
    (hmap : W₁.map (cliffordSymplecticEquiv d U).toAddMonoidHom = W₂) :
    CodeEquivalent d S₁ S₂ :=
  codeEquivalent_of_clifford_abelian_eq d hS₁ hS₂ U (by rw [hSab₁, hSab₂, hmap])

theorem codeEquivalent_of_ab_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) [∀ i, NeZero (d i)] {W₁ W₂ : AddSubgroup (AbelianPauli d)}
    {S₁ S₂ : Subgroup (pauliGroup d)} (hS₁ : IsStabilizerSubgroup d S₁)
    (hS₂ : IsStabilizerSubgroup d S₂) (hSab₁ : stabilizerAbelianSubgroup d S₁ = W₁)
    (hSab₂ : stabilizerAbelianSubgroup d S₂ = W₂) (hW : W₁ = W₂) :
    CodeEquivalent d S₁ S₂ :=
  codeEquivalent_of_clifford_abelian_eq d hS₁ hS₂ 1 (by
    rw [hSab₁, hSab₂, hW]; ext v; simp [AddSubgroup.mem_map])

/-- Pure-`Z` Lagrangian subgroup `{v : AbelianPauli d | v.1 = 0}` corresponding to the Cardy
code. -/
def pureZSubgroup {ι : Type*} (d : ι → ℕ) : AddSubgroup (AbelianPauli d) where
  carrier := {v | v.1 = 0}; zero_mem' := rfl
  add_mem' hx hy := by change _ + _ = 0; rw [hx, hy, add_zero]
  neg_mem' hx := by change -_ = 0; rw [hx, neg_zero]

theorem pureZSubgroup_def {ι : Type*} (d : ι → ℕ) :
    (pureZSubgroup d : Set (AbelianPauli d)) = {v | v.1 = 0} := by rfl

@[simp]
theorem mem_pureZSubgroup_iff {ι : Type*} (d : ι → ℕ) (v : AbelianPauli d) :
    v ∈ pureZSubgroup d ↔ v.1 = 0 := by rfl

theorem isSymplecticLagrangian_pureZSubgroup {ι : Type*} [Fintype ι]
    (d : ι → ℕ) [∀ i, NeZero (d i)] : IsSymplecticLagrangian d (pureZSubgroup d) := by
  rw [isSymplecticLagrangian_iff_card, isSymplecticIsotropic_def]; refine ⟨?_, ?_⟩
  · intro u hu v hv; rw [mem_pureZSubgroup_iff] at hu hv
    rw [symplecticPairing_apply]; exact Finset.sum_eq_zero fun i _ ↦ by simp [hu, hv]
  · let e : pureZSubgroup d ≃+ (∀ i, ZMod (d i)) :=
      { toFun := fun v ↦ v.1.2, invFun := fun β ↦ ⟨(0, β), rfl⟩
        left_inv := fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext h.symm rfl)
        right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    rw [Nat.card_congr e.toEquiv, Nat.card_pi]; simp [ZMod.card]

theorem codeMapSubgroup_cardyGauging (β : MTCDecomposition) :
    codeMapSubgroup β (orbifoldSubgroup (cardyGauging β.toModule)) = pureZSubgroup β.quditDims := by
  ext v; rw [mem_codeMapSubgroup_iff, mem_orbifoldSubgroup_cardyGauging_iff, mem_pureZSubgroup_iff,
    foldedCodeEquiv_symm_apply]
  refine ⟨fun h ↦ (AddEquiv.map_eq_zero_iff β.carrierEquiv.symm).mp ?_, fun h ↦ by simp [h]⟩
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private lemma map_cliffordSymplecticEquiv_eq_pureZ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) [∀ i, NeZero (d i)] (U : cliffordGroup d) (W : AddSubgroup (AbelianPauli d))
    (hLag : IsSymplecticLagrangian d W)
    (hle : ∀ w ∈ W, (cliffordSymplecticEquiv d U w).1 = 0) :
    W.map (cliffordSymplecticEquiv d U).toAddMonoidHom = pureZSubgroup d := by
  refine AddSubgroup.eq_of_le_of_card_ge (fun _ ⟨w, hw, h⟩ ↦ h ▸ hle w hw) ?_
  rw [Nat.card_congr ((W.equivMapOfInjective _
    (cliffordSymplecticEquiv d U).injective).toEquiv.symm),
    ((isSymplecticLagrangian_iff_card d W).mp hLag).2,
    ((isSymplecticLagrangian_iff_card d (pureZSubgroup d)).mp
      (isSymplecticLagrangian_pureZSubgroup d)).2]

end SymplecticInvariance

section SubsystemLifts

private lemma castZMod_heq {m n : ℕ} (h : m = n) (x : ZMod m) : HEq (castZMod h x) x := by
  subst h; rw [castZMod_rfl]

private lemma toRatAddCircle_castZMod {m n : ℕ} (h : m = n) (x : ZMod m) :
    ZMod.toRatAddCircle n (castZMod h x) = ZMod.toRatAddCircle m x := by subst h; rw [castZMod_rfl]

private lemma weylHeisenberg_castZMod {m n : ℕ} [NeZero m] [NeZero n] (h : m = n)
    (a b : ZMod m) (x y : ZMod n) :
    Matrix.weylHeisenberg a b (castZMod h.symm x) (castZMod h.symm y) =
      Matrix.weylHeisenberg (castZMod h a) (castZMod h b) x y := by
  subst h; simp only [castZMod_rfl]

private lemma submatrix_conjTranspose_eq {α β : Type*} (e : α → β) (M : Matrix β β ℂ) :
    (M.submatrix e e)ᴴ = Mᴴ.submatrix e e := by ext _ _; rfl

private lemma submatrix_mul_submatrix {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix β β ℂ) :
    A.submatrix e e * B.submatrix e e = (A * B).submatrix e e := by
  classical
  exact (map_mul (Matrix.reindexAlgEquiv ℂ ℂ e.symm) A B).symm

private lemma pauliScalarSubgroup_le_of_map {ι ι' : Type*} {d' : ι' → ℕ} {d : ι → ℕ}
    (f : ι' → ι) (hf : ∀ i', d' i' = d (f i')) :
    pauliScalarSubgroup d' ≤ pauliScalarSubgroup d := by
  rw [pauliScalarSubgroup_def, Subgroup.closure_le]
  rintro u ⟨i', hu⟩; rw [pauliScalarSubgroup_def]
  exact Subgroup.subset_closure ⟨f i', by rwa [← hf i']⟩

/-- Additive isomorphism `QuditBasis d' ≃+ QuditBasis d` induced by `e : ι' ≃ ι` and `hd`. -/
def quditBasisAddEquiv {ι ι' : Type*} {d' : ι' → ℕ} {d : ι → ℕ}
    (e : ι' ≃ ι) (hd : ∀ i', d' i' = d (e i')) : QuditBasis d' ≃+ QuditBasis d where
  toFun σ i := castZMod ((hd (e.symm i)).trans (congrArg d (e.apply_symm_apply i))) (σ (e.symm i))
  invFun τ i' := castZMod (hd i').symm (τ (e i'))
  left_inv σ := funext fun i' ↦ eq_of_heq <|
    (castZMod_heq _ _).trans ((castZMod_heq _ _).trans (by rw [e.symm_apply_apply]))
  right_inv τ := funext fun i ↦ eq_of_heq <|
    (castZMod_heq _ _).trans ((castZMod_heq _ _).trans (by rw [e.apply_symm_apply]))
  map_add' _ _ := funext fun _ ↦ map_add _ _ _

theorem quditBasisAddEquiv_apply_eq {ι ι' : Type*} {d' : ι' → ℕ} {d : ι → ℕ}
    (e : ι' ≃ ι) (hd : ∀ i', d' i' = d (e i')) (σ : QuditBasis d') (i' : ι') :
    quditBasisAddEquiv e hd σ (e i') = castZMod (hd i') (σ i') :=
  eq_of_heq ((castZMod_heq _ _).trans (by rw [e.symm_apply_apply]; exact (castZMod_heq _ _).symm))

@[simp]
theorem quditBasisAddEquiv_symm_apply {ι ι' : Type*} {d' : ι' → ℕ} {d : ι → ℕ}
    (e : ι' ≃ ι) (hd : ∀ i', d' i' = d (e i')) (τ : QuditBasis d) (i' : ι') :
    (quditBasisAddEquiv e hd).symm τ i' = castZMod (hd i').symm (τ (e i')) := by rfl

/-- Additive isomorphism `AbelianPauli d' ≃+ AbelianPauli d` induced by `e : ι' ≃ ι` and `hd`. -/
def abelianPauliAddEquiv {ι ι' : Type*} {d' : ι' → ℕ} {d : ι → ℕ}
    (e : ι' ≃ ι) (hd : ∀ i', d' i' = d (e i')) : AbelianPauli d' ≃+ AbelianPauli d where
  toFun u := (quditBasisAddEquiv e hd u.1, quditBasisAddEquiv e hd u.2)
  invFun v := ((quditBasisAddEquiv e hd).symm v.1, (quditBasisAddEquiv e hd).symm v.2)
  left_inv u := Prod.ext ((quditBasisAddEquiv e hd).symm_apply_apply u.1)
    ((quditBasisAddEquiv e hd).symm_apply_apply u.2)
  right_inv v := Prod.ext ((quditBasisAddEquiv e hd).apply_symm_apply v.1)
    ((quditBasisAddEquiv e hd).apply_symm_apply v.2)
  map_add' _ _ := Prod.ext (map_add _ _ _) (map_add _ _ _)

@[simp]
theorem abelianPauliAddEquiv_apply {ι ι' : Type*} {d' : ι' → ℕ} {d : ι → ℕ}
    (e : ι' ≃ ι) (hd : ∀ i', d' i' = d (e i')) (u : AbelianPauli d') :
    abelianPauliAddEquiv e hd u =
      (quditBasisAddEquiv e hd u.1, quditBasisAddEquiv e hd u.2) := by rfl

private lemma abelianPauliAddEquiv_symm_eq {ι ι' : Type*} {d : ι → ℕ} {d' : ι' → ℕ}
    (e : ι ≃ ι') (hd : ∀ i, d i = d' (e i)) (hd' : ∀ i', d' i' = d (e.symm i'))
    (v : AbelianPauli d) : (abelianPauliAddEquiv e.symm hd').symm v = abelianPauliAddEquiv e hd v :=
  Prod.ext (funext fun _ ↦ eq_of_heq ((castZMod_heq _ _).trans (castZMod_heq _ _).symm))
    (funext fun _ ↦ eq_of_heq ((castZMod_heq _ _).trans (castZMod_heq _ _).symm))

theorem symplecticPairing_abelianPauliAddEquiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {d' : ι' → ℕ} {d : ι → ℕ} (e : ι' ≃ ι) (hd : ∀ i', d' i' = d (e i'))
    (u v : AbelianPauli d') :
    symplecticPairing d (abelianPauliAddEquiv e hd u) (abelianPauliAddEquiv e hd v) =
      symplecticPairing d' u v := by
  rw [symplecticPairing_apply, symplecticPairing_apply]
  refine (Fintype.sum_equiv e _ _ fun i' ↦ ?_).symm
  simp only [abelianPauliAddEquiv_apply, quditBasisAddEquiv_apply_eq,
    ← map_mul (castZMod (hd i')), ← map_sub (castZMod (hd i')), toRatAddCircle_castZMod]

theorem isSymplecticLagrangian_map_abelianPauliAddEquiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {d' : ι' → ℕ} {d : ι → ℕ} [∀ i', NeZero (d' i')] [∀ i, NeZero (d i)]
    (e : ι' ≃ ι) (hd : ∀ i', d' i' = d (e i')) (W : AddSubgroup (AbelianPauli d')) :
    IsSymplecticLagrangian d (W.map (abelianPauliAddEquiv e hd).toAddMonoidHom) ↔
      IsSymplecticLagrangian d' W :=
  isSymplecticLagrangian_map_of_equiv _ (symplecticPairing_abelianPauliAddEquiv e hd)
    ((Fintype.prod_equiv e (fun i' ↦ d (e i')) d fun _ ↦ rfl).symm.trans
      (Finset.prod_congr rfl fun i' _ ↦ (hd i').symm)).symm W

private lemma reindex_multiWeyl {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {d' : ι' → ℕ} {d : ι → ℕ} [∀ i', NeZero (d' i')] [∀ i, NeZero (d i)]
    (e : ι' ≃ ι) (hd : ∀ i', d' i' = d (e i')) (α' β' : ∀ i', ZMod (d' i')) :
    Matrix.reindex (quditBasisAddEquiv e hd).toEquiv (quditBasisAddEquiv e hd).toEquiv
        (multiWeyl d' α' β') =
      multiWeyl d (quditBasisAddEquiv e hd α') (quditBasisAddEquiv e hd β') := by
  ext σ τ; rw [Matrix.reindex_apply, Matrix.submatrix_apply, multiWeyl_apply, multiWeyl_apply]
  refine Fintype.prod_equiv e _ _ fun i' ↦ ?_
  change Matrix.weylHeisenberg (α' i') (β' i')
    ((quditBasisAddEquiv e hd).symm σ i') ((quditBasisAddEquiv e hd).symm τ i') = _
  rw [quditBasisAddEquiv_symm_apply, quditBasisAddEquiv_symm_apply,
    quditBasisAddEquiv_apply_eq, quditBasisAddEquiv_apply_eq]
  exact weylHeisenberg_castZMod (hd i') _ _ _ _

private lemma reindex_conj_multiWeyl {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] {d' : ι' → ℕ} {d : ι → ℕ}
    [∀ i', NeZero (d' i')] [∀ i, NeZero (d i)] (e : ι' ≃ ι) (hd : ∀ i', d' i' = d (e i'))
    (U : cliffordGroup d') (α β : ∀ i, ZMod (d i)) :
    let R := Matrix.reindexAlgEquiv ℂ ℂ (quditBasisAddEquiv e hd).toEquiv
    let r := cliffordSymplecticEquiv d' U ((abelianPauliAddEquiv e hd).symm (α, β))
    ∃ c ∈ pauliScalarSubgroup d, R U.1.1 * multiWeyl d α β * (R U.1.1)ᴴ =
      (c : ℂ) • multiWeyl d (quditBasisAddEquiv e hd r.1) (quditBasisAddEquiv e hd r.2) := by
  intro R r
  obtain ⟨c, hc, hconj⟩ := cliffordConj_multiWeyl_of_symplectic d' U
    ((quditBasisAddEquiv e hd).symm α) ((quditBasisAddEquiv e hd).symm β)
  have hm : multiWeyl d α β = R (multiWeyl d' ((quditBasisAddEquiv e hd).symm α)
      ((quditBasisAddEquiv e hd).symm β)) := by
    change _ = Matrix.reindex (quditBasisAddEquiv e hd).toEquiv _ (multiWeyl d' _ _)
    rw [reindex_multiWeyl, (quditBasisAddEquiv e hd).apply_symm_apply,
      (quditBasisAddEquiv e hd).apply_symm_apply]
  have hRconj := congrArg R hconj; simp only [map_mul, map_smul] at hRconj
  refine ⟨c, pauliScalarSubgroup_le_of_map e hd hc, ?_⟩
  rw [show (R U.1.1)ᴴ = R (U.1.1)ᴴ from rfl, hm, hRconj]
  exact (reindex_multiWeyl e hd r.1 r.2).subst (motive := fun M ↦ _ = (c : ℂ) • M) rfl

/-- Reindex a Clifford group element along a site bijection `e : ι' ≃ ι` preserving dims. -/
noncomputable def reindexClifford {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] {d' : ι' → ℕ} {d : ι → ℕ}
    [∀ i', NeZero (d' i')] [∀ i, NeZero (d i)] (e : ι' ≃ ι) (hd : ∀ i', d' i' = d (e i')) :
    cliffordGroup d' →* cliffordGroup d where
  toFun U :=
    let R := Matrix.reindexAlgEquiv ℂ ℂ (quditBasisAddEquiv e hd).toEquiv
    let U' : Matrix.unitaryGroup (QuditBasis d) ℂ :=
      ⟨R U.1.1, Matrix.mem_unitaryGroup_iff.mpr <| by
        change R U.1.1 * R (star U.1.1) = 1
        rw [← map_mul, Matrix.mem_unitaryGroup_iff.mp U.1.2, map_one]⟩
    ⟨U', mem_cliffordGroup_of_conj_multiWeyl d U' fun α β ↦ by
      obtain ⟨c, hc, hconj⟩ := reindex_conj_multiWeyl e hd U α β; exact ⟨c, hc, _, _, hconj⟩⟩
  map_one' := Subtype.ext (Subtype.ext (map_one _))
  map_mul' U V := Subtype.ext (Subtype.ext (map_mul _ U.1.1 V.1.1))

theorem coe_reindexClifford {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] {d' : ι' → ℕ} {d : ι → ℕ}
    [∀ i', NeZero (d' i')] [∀ i, NeZero (d i)] (e : ι' ≃ ι) (hd : ∀ i', d' i' = d (e i'))
    (U : cliffordGroup d') : (reindexClifford e hd U).1.1 =
      Matrix.reindex (quditBasisAddEquiv e hd).toEquiv (quditBasisAddEquiv e hd).toEquiv U.1.1 :=
  by rfl

theorem cliffordSymplecticEquiv_reindexClifford {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] {d' : ι' → ℕ} {d : ι → ℕ}
    [∀ i', NeZero (d' i')] [∀ i, NeZero (d i)] (e : ι' ≃ ι) (hd : ∀ i', d' i' = d (e i'))
    (U : cliffordGroup d') (u : AbelianPauli d) :
    cliffordSymplecticEquiv d (reindexClifford e hd U) u =
      abelianPauliAddEquiv e hd
        (cliffordSymplecticEquiv d' U ((abelianPauliAddEquiv e hd).symm u)) := by
  obtain ⟨_, _, hconj⟩ := reindex_conj_multiWeyl e hd U u.1 u.2
  exact cliffordSymplecticEquiv_apply_eq_of_conj d (reindexClifford e hd U) hconj

private lemma multiWeyl_submatrix_piSubtype {ι : Type*} [Fintype ι]
    (d : ι → ℕ) [∀ i, NeZero (d i)] (p : ι → Prop) [DecidablePred p] (α β : ∀ i, ZMod (d i)) :
    let e := Equiv.piEquivPiSubtypeProd p (fun i ↦ ZMod (d i))
    multiWeyl d α β =
      (multiWeyl (fun j : {i // p i} ↦ d j.1) (fun j ↦ α j.1) (fun j ↦ β j.1) ⊗ₖ
       multiWeyl (fun j : {i // ¬ p i} ↦ d j.1) (fun j ↦ α j.1) (fun j ↦ β j.1)).submatrix
        e e := by
  classical
  intro e; ext σ τ
  rw [multiWeyl_apply, Matrix.submatrix_apply, Matrix.kronecker_apply, multiWeyl_apply,
    multiWeyl_apply]
  simp only [e, Equiv.piEquivPiSubtypeProd_apply]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ p
    (fun i ↦ Matrix.weylHeisenberg (α i) (β i) (σ i) (τ i)),
    Finset.prod_subtype (Finset.univ.filter p) (p := p) (fun _ ↦ by simp),
    Finset.prod_subtype (Finset.univ.filter fun i ↦ ¬ p i) (p := fun i ↦ ¬ p i) (fun _ ↦ by simp)]

private lemma liftPred_conj_multiWeyl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) [∀ i, NeZero (d i)] (p : ι → Prop) [DecidablePred p]
    (U₀ : cliffordGroup (fun j : {i // p i} ↦ d j.1)) (α β : ∀ i, ZMod (d i)) :
    let e := Equiv.piEquivPiSubtypeProd p (fun i ↦ ZMod (d i))
    let res := cliffordSymplecticEquiv (fun j : {i // p i} ↦ d j.1) U₀
      (fun j ↦ α j.1, fun j ↦ β j.1)
    let Icomp : Matrix (QuditBasis fun j : {i // ¬ p i} ↦ d j.1)
        (QuditBasis fun j : {i // ¬ p i} ↦ d j.1) ℂ := 1
    ∃ c ∈ pauliScalarSubgroup d,
      (U₀.1.1 ⊗ₖ Icomp).submatrix e e * multiWeyl d α β * ((U₀.1.1 ⊗ₖ Icomp).submatrix e e)ᴴ =
        (c : ℂ) • multiWeyl d (fun i ↦ if h : p i then res.1 ⟨i, h⟩ else α i)
          (fun i ↦ if h : p i then res.2 ⟨i, h⟩ else β i) := by
  intro e res Icomp
  obtain ⟨c, hc, hconj⟩ := cliffordConj_multiWeyl_of_symplectic
    (fun j : {i // p i} ↦ d j.1) U₀ (fun j ↦ α j.1) (fun j ↦ β j.1)
  refine ⟨c, pauliScalarSubgroup_le_of_map Subtype.val (fun _ ↦ rfl) hc, ?_⟩
  let α' : ∀ i, ZMod (d i) := fun i ↦ if h : p i then res.1 ⟨i, h⟩ else α i
  let β' : ∀ i, ZMod (d i) := fun i ↦ if h : p i then res.2 ⟨i, h⟩ else β i
  rw [multiWeyl_submatrix_piSubtype d p α β, multiWeyl_submatrix_piSubtype d p α' β',
    submatrix_conjTranspose_eq, Matrix.conjTranspose_kronecker, submatrix_mul_submatrix,
    submatrix_mul_submatrix, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hconj,
    show Icompᴴ = 1 by simp [Icomp], Matrix.one_mul, Matrix.mul_one, Matrix.smul_kronecker,
    Matrix.submatrix_smul, show (fun j : {i // p i} ↦ α' j.1) = res.1 from
      funext fun j ↦ by simp [α', j.2],
    show (fun j : {i // p i} ↦ β' j.1) = res.2 from funext fun j ↦ by simp [β', j.2],
    show (fun j : {i // ¬ p i} ↦ α' j.1) = (fun j : {i // ¬ p i} ↦ α j.1) from
      funext fun j ↦ by simp [α', j.2],
    show (fun j : {i // ¬ p i} ↦ β' j.1) = (fun j : {i // ¬ p i} ↦ β j.1) from
      funext fun j ↦ by simp [β', j.2]]
  rfl

/-- Lift a Clifford unitary on subsystem `{i // p i}` by tensoring with the identity on
`{i // ¬ p i}`. -/
noncomputable def liftPredClifford {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) [∀ i, NeZero (d i)] (p : ι → Prop) [DecidablePred p] :
    cliffordGroup (fun j : {i // p i} ↦ d j.1) →* cliffordGroup d where
  toFun U₀ :=
    let e := Equiv.piEquivPiSubtypeProd p (fun i ↦ ZMod (d i))
    let Icomp : Matrix (QuditBasis fun j : {i // ¬ p i} ↦ d j.1)
        (QuditBasis fun j : {i // ¬ p i} ↦ d j.1) ℂ := 1
    let U' : Matrix.unitaryGroup (QuditBasis d) ℂ :=
      ⟨(U₀.1.1 ⊗ₖ Icomp).submatrix e e, Matrix.mem_unitaryGroup_iff.mpr <| by
        have hU0 : U₀.1.1 * (U₀.1.1)ᴴ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U₀.1.2
        change (U₀.1.1 ⊗ₖ Icomp).submatrix e e * ((U₀.1.1 ⊗ₖ Icomp).submatrix e e)ᴴ = 1
        rw [submatrix_conjTranspose_eq, Matrix.conjTranspose_kronecker, submatrix_mul_submatrix,
          ← Matrix.mul_kronecker_mul, hU0, show Icomp * Icompᴴ = 1 by simp [Icomp],
          Matrix.one_kronecker_one]
        exact map_one (Matrix.reindexAlgEquiv ℂ ℂ e.symm)⟩
    ⟨U', mem_cliffordGroup_of_conj_multiWeyl d U' fun α β ↦ by
      obtain ⟨c, hc, hconj⟩ := liftPred_conj_multiWeyl d p U₀ α β; exact ⟨c, hc, _, _, hconj⟩⟩
  map_one' := Subtype.ext <| Subtype.ext <| by
    let e := Equiv.piEquivPiSubtypeProd p (fun i ↦ ZMod (d i))
    change ((1 : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix _ _ ℂ)).submatrix e e = 1
    rw [Matrix.one_kronecker_one]; exact map_one (Matrix.reindexAlgEquiv ℂ ℂ e.symm)
  map_mul' U V := Subtype.ext <| Subtype.ext <| by
    let e := Equiv.piEquivPiSubtypeProd p (fun i ↦ ZMod (d i))
    change ((U.1.1 * V.1.1) ⊗ₖ (1 : Matrix _ _ ℂ)).submatrix e e =
      (U.1.1 ⊗ₖ 1).submatrix e e * (V.1.1 ⊗ₖ 1).submatrix e e
    rw [submatrix_mul_submatrix, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

theorem cliffordSymplecticEquiv_liftPredClifford {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) [∀ i, NeZero (d i)] (p : ι → Prop) [DecidablePred p]
    (U₀ : cliffordGroup (fun j : {i // p i} ↦ d j.1)) (α β : ∀ i, ZMod (d i)) :
    let res := cliffordSymplecticEquiv (fun j : {i // p i} ↦ d j.1) U₀
      (fun j ↦ α j.1, fun j ↦ β j.1)
    cliffordSymplecticEquiv d (liftPredClifford d p U₀) (α, β) =
      (fun i ↦ if h : p i then res.1 ⟨i, h⟩ else α i,
       fun i ↦ if h : p i then res.2 ⟨i, h⟩ else β i) := by
  obtain ⟨_, _, hconj⟩ := liftPred_conj_multiWeyl d p U₀ α β
  exact cliffordSymplecticEquiv_apply_eq_of_conj d (liftPredClifford d p U₀) hconj

private lemma cliffordSymplecticEquiv_liftPred_reindex {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (d : ι → ℕ) [∀ i, NeZero (d i)] (d' : ι' → ℕ)
    [∀ i', NeZero (d' i')] (p : ι → Prop) [DecidablePred p]
    (e : ι' ≃ {i : ι // p i}) (hd : ∀ i', d' i' = d (e i').1)
    (U : cliffordGroup d') (w : AbelianPauli d) :
    let res := cliffordSymplecticEquiv d' U
      (fun i' ↦ castZMod (hd i').symm (w.1 (e i').1),
       fun i' ↦ castZMod (hd i').symm (w.2 (e i').1))
    let out := cliffordSymplecticEquiv d (liftPredClifford d p (reindexClifford e hd U)) w
    (∀ i' : ι', out.1 (e i').1 = castZMod (hd i') (res.1 i') ∧
      out.2 (e i').1 = castZMod (hd i') (res.2 i')) ∧
    (∀ i : ι, ¬ p i → out.1 i = w.1 i ∧ out.2 i = w.2 i) := by
  intro res out
  have h1 := cliffordSymplecticEquiv_liftPredClifford d p (reindexClifford e hd U) w.1 w.2
  have h2 := cliffordSymplecticEquiv_reindexClifford e hd U (fun j ↦ w.1 j.1, fun j ↦ w.2 j.1)
  refine ⟨fun i' ↦ ?_, fun i hpi ↦ ⟨(congrFun (congrArg Prod.fst h1) i).trans (by simp [hpi]),
      (congrFun (congrArg Prod.snd h1) i).trans (by simp [hpi])⟩⟩
  have h1f := congrFun (congrArg Prod.fst h1) (e i').1
  have h1s := congrFun (congrArg Prod.snd h1) (e i').1
  simp only [(e i').2, ↓reduceDIte, h2] at h1f h1s
  exact ⟨h1f.trans (quditBasisAddEquiv_apply_eq e hd res.1 i'),
    h1s.trans (quditBasisAddEquiv_apply_eq e hd res.2 i')⟩

private def finPredEquiv (m : ℕ) : Fin m ≃ {j : Fin (m + 1) // j.1 < m} where
  toFun i := ⟨i.castSucc, i.isLt⟩; invFun j := ⟨j.1.1, j.2⟩
  left_inv _ := rfl; right_inv _ := Subtype.ext (Fin.ext rfl)

/-- Lift an `m`-qudit Clifford gate onto the first `m` sites of `Fin (m + 1)`, fixing
`Fin.last m`. -/
noncomputable def snocLiftClifford (m d₀ : ℕ) [NeZero d₀] :
    cliffordGroup (fun _ : Fin m ↦ d₀) →* cliffordGroup (fun _ : Fin (m + 1) ↦ d₀) :=
  (liftPredClifford (fun _ : Fin (m + 1) ↦ d₀) (fun j ↦ j.1 < m)).comp
    (reindexClifford (finPredEquiv m) (fun _ ↦ rfl))

theorem cliffordSymplecticEquiv_snocLiftClifford_castSucc (m d₀ : ℕ) [NeZero d₀]
    (U : cliffordGroup (fun _ : Fin m ↦ d₀)) (α β : Fin (m + 1) → ZMod d₀) (i : Fin m) :
    let res := cliffordSymplecticEquiv (fun _ : Fin m ↦ d₀) U
      (fun k ↦ α k.castSucc, fun k ↦ β k.castSucc)
    (cliffordSymplecticEquiv (fun _ : Fin (m + 1) ↦ d₀) (snocLiftClifford m d₀ U)
        (α, β)).1 i.castSucc = res.1 i ∧
    (cliffordSymplecticEquiv (fun _ : Fin (m + 1) ↦ d₀) (snocLiftClifford m d₀ U)
        (α, β)).2 i.castSucc = res.2 i := by
  simpa [snocLiftClifford, finPredEquiv, castZMod_rfl] using
    (cliffordSymplecticEquiv_liftPred_reindex (fun _ : Fin (m + 1) ↦ d₀) (fun _ : Fin m ↦ d₀)
      (fun j ↦ j.1 < m) (finPredEquiv m) (fun _ ↦ rfl) U (α, β)).1 i

theorem cliffordSymplecticEquiv_snocLiftClifford_last (m d₀ : ℕ) [NeZero d₀]
    (U : cliffordGroup (fun _ : Fin m ↦ d₀)) (α β : Fin (m + 1) → ZMod d₀) :
    (cliffordSymplecticEquiv (fun _ : Fin (m + 1) ↦ d₀) (snocLiftClifford m d₀ U)
        (α, β)).1 (Fin.last m) = α (Fin.last m) ∧
    (cliffordSymplecticEquiv (fun _ : Fin (m + 1) ↦ d₀) (snocLiftClifford m d₀ U)
        (α, β)).2 (Fin.last m) = β (Fin.last m) :=
  (cliffordSymplecticEquiv_liftPred_reindex (fun _ : Fin (m + 1) ↦ d₀) (fun _ : Fin m ↦ d₀)
    (fun j ↦ j.1 < m) (finPredEquiv m) (fun _ ↦ rfl) U (α, β)).2 (Fin.last m) (by simp)

end SubsystemLifts

/-! ### 2. Cyclic `PrimeBlock` predicate and single- and uniform-qudit reductions -/

namespace PrimeBlock

/-- Predicate selecting single-qudit cyclic prime Chern-Simons blocks (`dyadicA/B/C/D`, `odd`). -/
def IsCyclic : PrimeBlock → Prop
  | .dyadicA _ | .dyadicB _ | .dyadicC _ | .dyadicD _ => True
  | .dyadicE _ | .dyadicF _ => False
  | .odd _ _ _ _ _ => True

theorem isCyclic_def (b : PrimeBlock) :
    b.IsCyclic = match b with
      | .dyadicA _ | .dyadicB _ | .dyadicC _ | .dyadicD _ => True
      | .dyadicE _ | .dyadicF _ => False
      | .odd _ _ _ _ _ => True := by rfl

@[simp] theorem isCyclic_dyadicA (k : ℕ) : (dyadicA k).IsCyclic ↔ True := Iff.rfl
@[simp] theorem isCyclic_dyadicB (k : ℕ) : (dyadicB k).IsCyclic ↔ True := Iff.rfl
@[simp] theorem isCyclic_dyadicC (k : ℕ) : (dyadicC k).IsCyclic ↔ True := Iff.rfl
@[simp] theorem isCyclic_dyadicD (k : ℕ) : (dyadicD k).IsCyclic ↔ True := Iff.rfl
@[simp] theorem isCyclic_dyadicE (k : ℕ) : (dyadicE k).IsCyclic ↔ False := Iff.rfl
@[simp] theorem isCyclic_dyadicF (k : ℕ) : (dyadicF k).IsCyclic ↔ False := Iff.rfl
@[simp] theorem isCyclic_odd (p r : ℕ) (hp : Odd p) (θ : ℤ)
    (hθ : IsCoprime ((p ^ (r + 1) : ℕ) : ℤ) θ) : (odd p r hp θ hθ).IsCyclic ↔ True := Iff.rfl

theorem quditIdx_eq_unit_of_isCyclic {b : PrimeBlock} (hb : b.IsCyclic) : b.quditIdx = Unit := by
  cases b <;> first | exact absurd hb id | rfl

end PrimeBlock

section PrimeBlockCyclic

private lemma subsingleton_quditIdx_of_isCyclic {b : PrimeBlock} (hb : b.IsCyclic) :
    Subsingleton b.quditIdx := by
  cases b <;> first | exact absurd hb id | exact inferInstance

private lemma subsingleton_fin1_quditIdx {b : PrimeBlock} (hb : b.IsCyclic) :
    Subsingleton (⟨1, fun _ ↦ b⟩ : MTCDecomposition).quditIdx :=
  have hsubB := subsingleton_quditIdx_of_isCyclic hb
  ⟨fun ⟨i, x⟩ ⟨j, y⟩ ↦ by
    cases Fin.eq_zero i; cases Fin.eq_zero j; exact congrArg _ (hsubB.elim x y)⟩

private noncomputable def cyclicBlockCoordEquiv {b : PrimeBlock} (hb : b.IsCyclic) :
    let jB : b.quditIdx := cast (b.quditIdx_eq_unit_of_isCyclic hb).symm ()
    (∀ j : b.quditIdx, ZMod (b.quditDims j)) ≃+ ZMod (b.quditDims jB) :=
  let hsub := subsingleton_quditIdx_of_isCyclic hb
  let jB : b.quditIdx := cast (b.quditIdx_eq_unit_of_isCyclic hb).symm ()
  { toFun := fun v ↦ v jB
    invFun := fun x j ↦ castZMod (congrArg b.quditDims (hsub.elim jB j)) x
    left_inv := fun _ ↦ funext fun j ↦
      eq_of_heq <| (castZMod_heq _ _).trans (by rw [hsub.elim jB j])
    right_inv := fun _ ↦ eq_of_heq (castZMod_heq _ _)
    map_add' := fun _ _ ↦ rfl }

private noncomputable def cyclicBlockUnitEquiv {b : PrimeBlock} (hb : b.IsCyclic) :
    b.toModule ≃+ ZMod (b.quditDims (cast (b.quditIdx_eq_unit_of_isCyclic hb).symm ())) :=
  b.carrierEquiv.trans (cyclicBlockCoordEquiv hb)

private noncomputable def codeMapEquiv (β : MTCDecomposition)
    (L : AddSubgroup (foldedBulk β.toModule)) : L ≃+ codeMapSubgroup β L :=
  (L.equivMapOfInjective (foldedCodeEquiv β).toAddMonoidHom
    (foldedCodeEquiv β).injective).trans (AddEquiv.addSubgroupCongr (codeMapSubgroup_def β L).symm)

end PrimeBlockCyclic

section SingleAndUniformReduction

private lemma exists_clifford_map_eq_pureZ_of_equiv {ι ι' : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] {d : ι → ℕ} {d' : ι' → ℕ} [∀ i, NeZero (d i)]
    [∀ i', NeZero (d' i')] (e : ι ≃ ι') (hd : ∀ i, d i = d' (e i))
    (W : AddSubgroup (AbelianPauli d)) (hLag : IsSymplecticLagrangian d W)
    (hU' : ∃ U' : cliffordGroup d',
      (W.map (abelianPauliAddEquiv e hd).toAddMonoidHom).map
        (cliffordSymplecticEquiv d' U').toAddMonoidHom = pureZSubgroup d') :
    ∃ U : cliffordGroup d,
      W.map (cliffordSymplecticEquiv d U).toAddMonoidHom = pureZSubgroup d := by
  obtain ⟨U', hU'⟩ := hU'
  have hd' : ∀ i', d' i' = d (e.symm i') := fun i' ↦ by
    have := hd (e.symm i'); rw [e.apply_symm_apply] at this; exact this.symm
  refine ⟨reindexClifford e.symm hd' U',
    map_cliffordSymplecticEquiv_eq_pureZ d _ W hLag fun v hv ↦ funext fun i ↦ ?_⟩
  have hmem := hU' ▸ AddSubgroup.mem_map_of_mem (cliffordSymplecticEquiv d' U').toAddMonoidHom
    (AddSubgroup.mem_map_of_mem (abelianPauliAddEquiv e hd).toAddMonoidHom hv)
  rw [mem_pureZSubgroup_iff] at hmem
  have h0 : (cliffordSymplecticEquiv d' U' (abelianPauliAddEquiv e hd v)).1 (e i) = 0 :=
    congrFun hmem (e i)
  rw [cliffordSymplecticEquiv_reindexClifford, abelianPauliAddEquiv_symm_eq e hd hd']
  change quditBasisAddEquiv e.symm hd' _ i = 0
  rw [show i = e.symm (e i) from (e.symm_apply_apply i).symm,
    quditBasisAddEquiv_apply_eq, h0, map_zero]

private lemma codeEquivalent_cardy_of_equiv (β : MTCDecomposition)
    {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (d' : ι' → ℕ) [∀ i', NeZero (d' i')]
    (eIdx : β.quditIdx ≃ ι') (hdim : ∀ j, β.quditDims j = d' (eIdx j))
    (D : HigherGauging β.toModule) (hD : IsInvertibleSurface D)
    {S₁ S₂ : Subgroup (pauliGroup β.quditDims)} (hS₁ : IsStabilizerSubgroup β.quditDims S₁)
    (hSab₁ : stabilizerAbelianSubgroup β.quditDims S₁ = codeMapSubgroup β (orbifoldSubgroup D))
    (hS₂ : IsStabilizerSubgroup β.quditDims S₂)
    (hSab₂ : stabilizerAbelianSubgroup β.quditDims S₂ =
      codeMapSubgroup β (orbifoldSubgroup (cardyGauging β.toModule)))
    (hred : ∀ W' : AddSubgroup (AbelianPauli d'), IsSymplecticLagrangian d' W' →
      Nonempty (W' ≃+ (∀ i', ZMod (d' i'))) → ∃ U' : cliffordGroup d',
        W'.map (cliffordSymplecticEquiv d' U').toAddMonoidHom = pureZSubgroup d') :
    CodeEquivalent β.quditDims S₁ S₂ := by
  have hLag : IsSymplecticLagrangian β.quditDims (codeMapSubgroup β (orbifoldSubgroup D)) :=
    (isSymplecticLagrangian_codeMapSubgroup_iff β D).mpr
      ((isSymplecticIsotropic_codeMapSubgroup_iff β D).mp (hSab₁ ▸ hS₁.isSymplecticIsotropic))
  let W' := (codeMapSubgroup β (orbifoldSubgroup D)).map
    (abelianPauliAddEquiv (d' := β.quditDims) (d := d') eIdx hdim).toAddMonoidHom
  have hLag' : IsSymplecticLagrangian d' W' :=
    (isSymplecticLagrangian_map_abelianPauliAddEquiv eIdx hdim _).mpr hLag
  obtain ⟨eD⟩ := hD.equiv_carrier
  let eW' : W' ≃+ (∀ i', ZMod (d' i')) :=
    ((codeMapSubgroup β (orbifoldSubgroup D)).equivMapOfInjective _
      (abelianPauliAddEquiv eIdx hdim).injective).symm.trans
      ((codeMapEquiv β (orbifoldSubgroup D)).symm.trans
        (eD.trans (β.carrierEquiv.trans (quditBasisAddEquiv eIdx hdim))))
  obtain ⟨U, hU⟩ := exists_clifford_map_eq_pureZ_of_equiv eIdx hdim
    (codeMapSubgroup β (orbifoldSubgroup D)) hLag (hred W' hLag' ⟨eW'⟩)
  exact codeEquivalent_of_symplectic_map β.quditDims hS₁ hS₂ hSab₁ hSab₂ U
    (hU.trans (codeMapSubgroup_cardyGauging β).symm)

private lemma addOrderOf_piSingle_one {ι : Type*} [DecidableEq ι] (d₀ : ℕ) [NeZero d₀]
    (i₀ : ι) : addOrderOf (Pi.single i₀ (1 : ZMod d₀) : ι → ZMod d₀) = d₀ := by
  refine (addOrderOf_eq_iff (NeZero.pos d₀)).mpr ⟨?_, fun m hm hpos h0 ↦ ?_⟩
  · ext j; by_cases hj : j = i₀ <;> simp [hj]
  · have hm0 := congrFun h0 i₀
    simp only [Pi.smul_apply, Pi.single_eq_same, nsmul_one, Pi.zero_apply,
      ZMod.natCast_eq_zero_iff] at hm0
    exact Nat.not_dvd_of_pos_of_lt hpos hm hm0

private def restAbelianPauli (m d₀ : ℕ) :
    AbelianPauli (fun _ : Fin (m + 1) ↦ d₀) →+ AbelianPauli (fun _ : Fin m ↦ d₀) where
  toFun u := (fun i ↦ u.1 i.castSucc, fun i ↦ u.2 i.castSucc)
  map_zero' := rfl; map_add' _ _ := rfl

private def snocZeroAbelianPauli (m d₀ : ℕ) :
    AbelianPauli (fun _ : Fin m ↦ d₀) →+ AbelianPauli (fun _ : Fin (m + 1) ↦ d₀) where
  toFun u := (Fin.snoc u.1 0, Fin.snoc u.2 0)
  map_zero' := by refine Prod.ext ?_ ?_ <;> (ext j; cases j using Fin.lastCases <;> simp)
  map_add' _ _ := by refine Prod.ext ?_ ?_ <;> (ext j; cases j using Fin.lastCases <;> simp)

/-- Uniform-`d₀` `n`-qudit Lagrangian reduction (L1523–1675) by induction on `n`. -/
theorem exists_clifford_map_eq_pureZ_of_uniform (n d₀ : ℕ) [NeZero d₀]
    (W : AddSubgroup (AbelianPauli (fun _ : Fin n ↦ d₀)))
    (hLag : IsSymplecticLagrangian (fun _ : Fin n ↦ d₀) W)
    (hEquiv : Nonempty (W ≃+ (Fin n → ZMod d₀))) :
    ∃ U : cliffordGroup (fun _ : Fin n ↦ d₀),
      W.map (cliffordSymplecticEquiv (fun _ : Fin n ↦ d₀) U).toAddMonoidHom =
        pureZSubgroup (fun _ : Fin n ↦ d₀) := by
  induction n with
  | zero =>
    refine ⟨1, map_cliffordSymplecticEquiv_eq_pureZ _ 1 W hLag fun _ _ ↦ ?_⟩
    ext i; exact Fin.elim0 i
  | succ m ih =>
    obtain ⟨e0⟩ := hEquiv
    let e : (Fin (m + 1) → ZMod d₀) ≃+ W := e0.symm; let w₀ : W := e (Pi.single (Fin.last m) 1)
    have hord : addOrderOf w₀.1 = d₀ :=
      (addOrderOf_eq_addOrderOf_iff.mpr fun k ↦ by
        rw [← AddSubgroup.coe_nsmul, ZeroMemClass.coe_eq_zero,
          ← map_nsmul, e.map_eq_zero_iff]).trans (addOrderOf_piSingle_one d₀ (Fin.last m))
    obtain ⟨U₀, hU₀, _⟩ :=
      generalized_peg_normalized_of_addOrderOf d₀ w₀.1.1 w₀.1.2 (Fin.last m) hord
    let W' := W.map (cliffordSymplecticEquiv (fun _ : Fin (m + 1) ↦ d₀) U₀).toAddMonoidHom
    have hLag' : IsSymplecticLagrangian (fun _ : Fin (m + 1) ↦ d₀) W' :=
      (isSymplecticLagrangian_map_cliffordSymplecticEquiv _ U₀ W).mpr hLag
    have hIso' := (isSymplecticIsotropic_def _ _).mp hLag'.isSymplecticIsotropic
    let e' : (Fin (m + 1) → ZMod d₀) ≃+ W' := e.trans (W.equivMapOfInjective
      (cliffordSymplecticEquiv _ U₀).toAddMonoidHom (cliffordSymplecticEquiv _ U₀).injective)
    have he'_last : ∀ z : ZMod d₀,
        (e' (Pi.single (Fin.last m) z)).1 = (0, Pi.single (Fin.last m) z) := fun z ↦ by
      have hz : z.val • (Pi.single (Fin.last m) (1 : ZMod d₀) : Fin (m + 1) → ZMod d₀) =
          Pi.single (Fin.last m) z := funext fun j ↦ by by_cases hj : j = Fin.last m <;> simp [hj]
      have h := congrArg (fun a : W' ↦ a.1) (map_nsmul e' z.val (Pi.single (Fin.last m) 1))
      rw [hz, AddSubgroup.coe_nsmul,
        show (e' (Pi.single (Fin.last m) 1)).1 = (0, Pi.single (Fin.last m) 1) from hU₀] at h
      exact h.trans (Prod.ext (by simp) hz)
    have hXlast : ∀ w ∈ W', w.1 (Fin.last m) = 0 := fun w hw ↦ by
      have hp := hIso' (0, Pi.single (Fin.last m) 1) (he'_last 1 ▸ (e' _).2) w hw
      rw [symplecticPairing_apply, Finset.sum_eq_single (Fin.last m)] at hp
      · simpa [ZMod.toRatAddCircle_eq_zero] using hp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    let W'' := W'.comap (snocZeroAbelianPauli m d₀)
    have hIso'' : IsSymplecticIsotropic (fun _ : Fin m ↦ d₀) W'' := by
      rw [isSymplecticIsotropic_def]; intro u hu v hv
      have hp := hIso' (snocZeroAbelianPauli m d₀ u) hu (snocZeroAbelianPauli m d₀ v) hv
      rw [symplecticPairing_apply, Fin.sum_univ_castSucc] at hp
      simpa [snocZeroAbelianPauli, symplecticPairing_apply] using hp
    have hsnoc_rest : ∀ w ∈ W', snocZeroAbelianPauli m d₀ (restAbelianPauli m d₀ w) =
        w - (0, Pi.single (Fin.last m) (w.2 (Fin.last m))) := fun w hw ↦
      Prod.ext (funext <| Fin.lastCases (by simp [snocZeroAbelianPauli, hXlast w hw])
          fun _ ↦ by simp [snocZeroAbelianPauli, restAbelianPauli])
        (funext <| Fin.lastCases (by simp [snocZeroAbelianPauli])
          fun _ ↦ by simp [snocZeroAbelianPauli, restAbelianPauli, Fin.castSucc_ne_last])
    have hrest_snoc : ∀ u, restAbelianPauli m d₀ (snocZeroAbelianPauli m d₀ u) = u := fun _ ↦ by
      refine Prod.ext ?_ ?_ <;> (ext; simp [restAbelianPauli, snocZeroAbelianPauli])
    let clearLast : W' →+ W'' :=
      AddMonoidHom.mk' (fun w ↦ ⟨restAbelianPauli m d₀ w.1, by
          change snocZeroAbelianPauli m d₀ (restAbelianPauli m d₀ w.1) ∈ W'
          rw [hsnoc_rest w.1 w.2]; exact W'.sub_mem w.2 (he'_last _ ▸ (e' _).2)⟩)
        (fun _ _ ↦ Subtype.ext (map_add (restAbelianPauli m d₀) _ _))
    let toW'' : (Fin m → ZMod d₀) →+ W'' := clearLast.comp (e'.toAddMonoidHom.comp
      (AddMonoidHom.mk' (fun x ↦ Fin.snoc x 0)
        (fun _ _ ↦ funext fun j ↦ by cases j using Fin.lastCases <;> simp)))
    let equivW'' : (Fin m → ZMod d₀) ≃+ W'' :=
      { toFun := toW'', map_add' := toW''.map_add
        invFun := fun u i ↦ (e'.symm ⟨snocZeroAbelianPauli m d₀ u.1, u.2⟩) i.castSucc
        left_inv := fun x ↦ funext fun i ↦ by
          have hsub : (⟨snocZeroAbelianPauli m d₀ (toW'' x).1, (toW'' x).2⟩ : W') = e' (Fin.snoc
              x 0 - Pi.single (Fin.last m) ((e' (Fin.snoc x 0)).1.2 (Fin.last m))) :=
            Subtype.ext <| (hsnoc_rest _ (e' (Fin.snoc x 0)).2).trans <| by
              rw [map_sub, AddSubgroup.coe_sub, he'_last]
          change (e'.symm ⟨snocZeroAbelianPauli m d₀ (toW'' x).1, (toW'' x).2⟩) i.castSucc = x i
          rw [hsub, e'.symm_apply_apply]; simp
        right_inv := fun u ↦ Subtype.ext <| by
          let y := e'.symm ⟨snocZeroAbelianPauli m d₀ u.1, u.2⟩
          have hy : y = Fin.snoc (fun i ↦ y i.castSucc) 0 +
              Pi.single (Fin.last m) (y (Fin.last m)) :=
            funext <| Fin.lastCases (by simp [y]) fun _ ↦ by simp [Fin.castSucc_ne_last]
          have hey : restAbelianPauli m d₀ (e' y).1 = u.1 :=
            (congrArg (fun a : W' ↦ restAbelianPauli m d₀ a.1)
              (e'.apply_symm_apply ⟨snocZeroAbelianPauli m d₀ u.1, u.2⟩)).trans (hrest_snoc u.1)
          rw [hy, map_add, AddSubgroup.coe_add, he'_last, map_add,
            show restAbelianPauli m d₀ (0, Pi.single (Fin.last m) (y (Fin.last m))) = 0 from
              Prod.ext rfl (funext fun _ ↦ by simp [restAbelianPauli, Fin.castSucc_ne_last]),
            add_zero] at hey
          exact hey }
    have hLag'' : IsSymplecticLagrangian (fun _ : Fin m ↦ d₀) W'' := by
      rw [isSymplecticLagrangian_iff_card, Nat.card_congr equivW''.symm.toEquiv, Nat.card_pi]
      exact ⟨hIso'', by simp [ZMod.card]⟩
    obtain ⟨U₁, hU₁⟩ := ih W'' hLag'' ⟨equivW''.symm⟩
    refine ⟨snocLiftClifford m d₀ U₁ * U₀,
      map_cliffordSymplecticEquiv_eq_pureZ _ _ W hLag fun w hw ↦ ?_⟩
    rw [cliffordSymplecticEquiv_mul]
    let w' := cliffordSymplecticEquiv (fun _ : Fin (m + 1) ↦ d₀) U₀ w
    have hw' : w' ∈ W' := AddSubgroup.mem_map_of_mem _ hw
    have hsub0 : (cliffordSymplecticEquiv _ U₁ (clearLast ⟨w', hw'⟩).1).1 = 0 := by
      have hm := hU₁ ▸ AddSubgroup.mem_map_of_mem
        (cliffordSymplecticEquiv (fun _ : Fin m ↦ d₀) U₁).toAddMonoidHom (clearLast ⟨w', hw'⟩).2
      rwa [mem_pureZSubgroup_iff] at hm
    let wFlat := snocZeroAbelianPauli m d₀ (clearLast ⟨w', hw'⟩).1
    have hsplit : w' = wFlat + (0, Pi.single (Fin.last m) (w'.2 (Fin.last m))) :=
      eq_add_of_sub_eq (hsnoc_rest w' hw').symm
    rw [show cliffordSymplecticEquiv _ U₀ w = w' from rfl, hsplit, map_add]
    funext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [Prod.fst_add, Pi.add_apply,
        (cliffordSymplecticEquiv_snocLiftClifford_last m d₀ U₁ wFlat.1 wFlat.2).1,
        (cliffordSymplecticEquiv_snocLiftClifford_last m d₀ U₁ 0 _).1]
      simp [wFlat, snocZeroAbelianPauli]
    · have hflat : (fun k : Fin m ↦ wFlat.1 k.castSucc, fun k : Fin m ↦ wFlat.2 k.castSucc) =
          (clearLast ⟨w', hw'⟩).1 := hrest_snoc _
      have hzero : (fun k : Fin m ↦ (0 : Fin (m + 1) → ZMod d₀) k.castSucc, fun k : Fin m ↦
          (Pi.single (Fin.last m) (w'.2 (Fin.last m)) : Fin (m + 1) → ZMod d₀) k.castSucc) = 0 :=
        Prod.ext rfl (funext fun k ↦ by simp [Fin.castSucc_ne_last])
      rw [Prod.fst_add, Pi.add_apply,
        (cliffordSymplecticEquiv_snocLiftClifford_castSucc m d₀ U₁ wFlat.1 wFlat.2 i).1,
        (cliffordSymplecticEquiv_snocLiftClifford_castSucc m d₀ U₁ 0 _ i).1,
        hflat, hzero, hsub0, map_zero]; simp

/-- Single-qudit reduction (L1474–1503): any Lagrangian cyclic subgroup of order `d₀` is
Clifford-equivalent to `pureZSubgroup`. -/
theorem exists_clifford_map_eq_pureZ_of_single_qudit (d₀ : ℕ) [NeZero d₀]
    (W : AddSubgroup (AbelianPauli (fun _ : Unit ↦ d₀)))
    (hLag : IsSymplecticLagrangian (fun _ : Unit ↦ d₀) W)
    (hEquiv : Nonempty (W ≃+ ZMod d₀)) :
    ∃ U : cliffordGroup (fun _ : Unit ↦ d₀),
      W.map (cliffordSymplecticEquiv (fun _ : Unit ↦ d₀) U).toAddMonoidHom =
        pureZSubgroup (fun _ : Unit ↦ d₀) := by
  obtain ⟨e0⟩ := hEquiv
  let e : Unit ≃ Fin 1 := ⟨fun _ ↦ 0, fun _ ↦ (), fun _ ↦ rfl, fun i ↦ (Fin.eq_zero i).symm⟩
  let eFin : ZMod d₀ ≃+ (Fin 1 → ZMod d₀) :=
    ⟨⟨fun x _ ↦ x, (· 0), fun _ ↦ rfl, fun _ ↦ funext fun i ↦ by rw [Fin.eq_zero i]⟩,
      fun _ _ ↦ rfl⟩
  let f := abelianPauliAddEquiv (d' := fun _ : Unit ↦ d₀) (d := fun _ : Fin 1 ↦ d₀) e (fun _ ↦ rfl)
  let W' := W.map f.toAddMonoidHom
  have hLag' : IsSymplecticLagrangian (fun _ : Fin 1 ↦ d₀) W' :=
    (isSymplecticLagrangian_map_abelianPauliAddEquiv (d' := fun _ : Unit ↦ d₀)
      (d := fun _ : Fin 1 ↦ d₀) e (fun _ ↦ rfl) W).mpr hLag
  let eW' : W' ≃+ (Fin 1 → ZMod d₀) :=
    (W.equivMapOfInjective f.toAddMonoidHom f.injective).symm.trans (e0.trans eFin)
  exact exists_clifford_map_eq_pureZ_of_equiv (d := fun _ : Unit ↦ d₀) (d' := fun _ : Fin 1 ↦ d₀)
    e (fun _ ↦ rfl) W hLag (exists_clifford_map_eq_pureZ_of_uniform 1 d₀ W' hLag' ⟨eW'⟩)

theorem codeEquivalent_cardy_of_isInvertibleSurface_single {b : PrimeBlock} (hb : b.IsCyclic)
    (D : HigherGauging (⟨1, fun _ ↦ b⟩ : MTCDecomposition).toModule)
    (hD : IsInvertibleSurface D)
    {S₁ S₂ : Subgroup (pauliGroup (⟨1, fun _ ↦ b⟩ : MTCDecomposition).quditDims)}
    (hS₁ : IsStabilizerSubgroup _ S₁)
    (hSab₁ : stabilizerAbelianSubgroup _ S₁ =
      codeMapSubgroup ⟨1, fun _ ↦ b⟩ (orbifoldSubgroup D))
    (hS₂ : IsStabilizerSubgroup _ S₂)
    (hSab₂ : stabilizerAbelianSubgroup _ S₂ =
      codeMapSubgroup ⟨1, fun _ ↦ b⟩ (orbifoldSubgroup (cardyGauging _))) :
    CodeEquivalent (⟨1, fun _ ↦ b⟩ : MTCDecomposition).quditDims S₁ S₂ := by
  let β : MTCDecomposition := ⟨1, fun _ ↦ b⟩
  let jB : b.quditIdx := cast (b.quditIdx_eq_unit_of_isCyclic hb).symm ()
  let d₀ := b.quditDims jB; let j₀ : β.quditIdx := ⟨0, jB⟩
  have hsub := subsingleton_fin1_quditIdx hb
  let eIdx : β.quditIdx ≃ Unit := ⟨fun _ ↦ (), fun _ ↦ j₀, fun j ↦ hsub.elim j₀ j, fun _ ↦ rfl⟩
  have hdim : ∀ j, β.quditDims j = (fun _ : Unit ↦ d₀) (eIdx j) :=
    fun j ↦ congrArg β.quditDims (hsub.elim j j₀)
  let unitEquiv : (Unit → ZMod d₀) ≃+ ZMod d₀ :=
    ⟨⟨(· ()), fun x _ ↦ x, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  exact codeEquivalent_cardy_of_equiv β (fun _ : Unit ↦ d₀) eIdx hdim D hD hS₁ hSab₁ hS₂ hSab₂
    fun W₁ hLag₁ ⟨eW₁⟩ ↦ exists_clifford_map_eq_pureZ_of_single_qudit d₀ W₁ hLag₁
      ⟨eW₁.trans unitEquiv⟩

end SingleAndUniformReduction

/-! ### 3. Coprime mixed-`d` CRT block projection and Eq. (1682) -/

section CoprimeReduction

private lemma exists_crt_idempotent {κ : Type*} [Finite κ]
    (d₀ : κ → ℕ) (hcop : Pairwise (fun a b ↦ Nat.Coprime (d₀ a) (d₀ b))) (a : κ) :
    ∃ u : ℤ, (u : ZMod (d₀ a)) = 1 ∧ ∀ b, b ≠ a → (u : ZMod (d₀ b)) = 0 := by
  let _ := Fintype.ofFinite κ
  classical
  let M : ℕ := ∏ b ∈ Finset.univ.erase a, d₀ b
  have hMa : Nat.Coprime (d₀ a) M :=
    Nat.Coprime.prod_right fun b hb ↦ hcop (Ne.symm (Finset.mem_erase.mp hb).1)
  have hbez := Nat.gcd_eq_gcd_ab (d₀ a) M
  rw [hMa.gcd_eq_one, Nat.cast_one] at hbez
  refine ⟨(M : ℤ) * Nat.gcdB (d₀ a) M, ?_, fun b hba ↦
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr <|
      dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem _
        (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩))) _⟩
  rw [show ((M : ℤ) * Nat.gcdB (d₀ a) M) = 1 - (d₀ a : ℤ) * Nat.gcdA (d₀ a) M by linarith]; simp

private def castSigma {κ : Type*} {n : κ → ℕ} {a b : κ} (h : b = a) (i : Fin (n b)) : Fin (n a) :=
  h ▸ i

private lemma castSigma_rfl {κ : Type*} {n : κ → ℕ} {a : κ} (i : Fin (n a)) :
    castSigma rfl i = i := rfl

private def idxProj {κ : Type*} (n d₀ : κ → ℕ) (a : κ) :
    (∀ p : Σ b : κ, Fin (n b), ZMod (d₀ p.1)) →+ (Fin (n a) → ZMod (d₀ a)) where
  toFun x i := x ⟨a, i⟩; map_zero' := rfl; map_add' _ _ := rfl

private def idxIncl {κ : Type*} [DecidableEq κ] (n d₀ : κ → ℕ) (a : κ) :
    (Fin (n a) → ZMod (d₀ a)) →+ (∀ p : Σ b : κ, Fin (n b), ZMod (d₀ p.1)) where
  toFun y p := if h : p.1 = a then castZMod (congrArg d₀ h.symm) (y (castSigma h p.2)) else 0
  map_zero' := funext fun ⟨b, _⟩ ↦ by by_cases h : b = a <;> simp [h]
  map_add' _ _ := funext fun ⟨b, _⟩ ↦ by
    by_cases h : b = a
    · subst h; dsimp; simp [castSigma_rfl, map_add]
    · dsimp; simp [h]

private lemma idxProj_idxIncl {κ : Type*} [DecidableEq κ] (n d₀ : κ → ℕ) (a : κ)
    (y : Fin (n a) → ZMod (d₀ a)) : idxProj n d₀ a (idxIncl n d₀ a y) = y :=
  funext fun _ ↦ by simp [idxProj, idxIncl, castSigma_rfl]

private lemma idxIncl_idxProj_eq_zsmul {κ : Type*} [DecidableEq κ] (n d₀ : κ → ℕ) (a : κ)
    {u : ℤ} (hua : (u : ZMod (d₀ a)) = 1) (hub : ∀ b, b ≠ a → (u : ZMod (d₀ b)) = 0)
    (x : ∀ p : Σ b : κ, Fin (n b), ZMod (d₀ p.1)) :
    idxIncl n d₀ a (idxProj n d₀ a x) = u • x := by
  ext ⟨b, i⟩; change (if h : b = a then _ else 0) = u • x ⟨b, i⟩; rw [zsmul_eq_mul]
  by_cases h : b = a
  · subst h; simp [idxProj, castSigma_rfl, hua]
  · simp [h, hub b h]

private def blockPredEquiv {κ : Type*} (n : κ → ℕ) (a : κ) :
    Fin (n a) ≃ {q : Σ b : κ, Fin (n b) // q.1 = a} where
  toFun i := ⟨⟨a, i⟩, rfl⟩; invFun q := q.2 ▸ q.1.2; left_inv _ := rfl
  right_inv q := Subtype.ext (by rcases q with ⟨⟨b, i⟩, h⟩; dsimp at h; subst h; rfl)

/-- Coprime mixed-`d` Lagrangian reduction (L1675–1681): any Lagrangian subgroup of
`AbelianPauli (fun p : Σ a, Fin (n a) ↦ d₀ p.1)` isomorphic to `∀ p, ZMod (d₀ p.1)` is mapped
to `pureZSubgroup` by a block-diagonal Clifford unitary whenever the `d₀ a` are pairwise coprime. -/
theorem exists_clifford_map_eq_pureZ_of_coprime_blocks {κ : Type*} [Fintype κ] [DecidableEq κ]
    (n d₀ : κ → ℕ) [∀ a, NeZero (d₀ a)]
    (hcop : Pairwise (fun a b ↦ Nat.Coprime (d₀ a) (d₀ b)))
    (W : AddSubgroup (AbelianPauli (fun p : Σ a : κ, Fin (n a) ↦ d₀ p.1)))
    (hLag : IsSymplecticLagrangian (fun p : Σ a : κ, Fin (n a) ↦ d₀ p.1) W)
    (hEquiv : Nonempty (W ≃+ (∀ p : Σ a : κ, Fin (n a), ZMod (d₀ p.1)))) :
    ∃ U : cliffordGroup (fun p : Σ a : κ, Fin (n a) ↦ d₀ p.1),
      W.map (cliffordSymplecticEquiv _ U).toAddMonoidHom = pureZSubgroup _ := by
  let d : (Σ a : κ, Fin (n a)) → ℕ := fun p ↦ d₀ p.1
  let blockProj : ∀ a : κ, AbelianPauli d →+ AbelianPauli (fun _ : Fin (n a) ↦ d₀ a) :=
    fun a ↦ (idxProj n d₀ a).prodMap (idxProj n d₀ a)
  let blockIncl : ∀ a : κ, AbelianPauli (fun _ : Fin (n a) ↦ d₀ a) →+ AbelianPauli d :=
    fun a ↦ (idxIncl n d₀ a).prodMap (idxIncl n d₀ a)
  obtain ⟨e0⟩ := hEquiv; let e : (∀ p : Σ a : κ, Fin (n a), ZMod (d p)) ≃+ W := e0.symm
  have hblock : ∀ a : κ, ∃ Ua : cliffordGroup (fun _ : Fin (n a) ↦ d₀ a),
      (W.map (blockProj a)).map (cliffordSymplecticEquiv _ Ua).toAddMonoidHom =
        pureZSubgroup (fun _ : Fin (n a) ↦ d₀ a) := fun a ↦ by
    obtain ⟨u, hua, hub⟩ := exists_crt_idempotent d₀ hcop a
    let Wa := W.map (blockProj a)
    have hbi_bp : ∀ w : AbelianPauli d, blockIncl a (blockProj a w) = u • w := fun w ↦ Prod.ext
      (idxIncl_idxProj_eq_zsmul n d₀ a hua hub w.1) (idxIncl_idxProj_eq_zsmul n d₀ a hua hub w.2)
    have hbp_bi : ∀ v, blockProj a (blockIncl a v) = v := fun v ↦
      Prod.ext (idxProj_idxIncl n d₀ a v.1) (idxProj_idxIncl n d₀ a v.2)
    have hmem_incl : ∀ v ∈ Wa, blockIncl a v ∈ W := by
      rintro _ ⟨w, hw, rfl⟩; rw [hbi_bp w]; exact zsmul_mem hw u
    have hIso_a : IsSymplecticIsotropic (fun _ : Fin (n a) ↦ d₀ a) Wa := by
      rw [isSymplecticIsotropic_def]; intro v₁ hv₁ v₂ hv₂
      have hp := (isSymplecticIsotropic_def _ _).mp hLag.isSymplecticIsotropic
        _ (hmem_incl v₁ hv₁) _ (hmem_incl v₂ hv₂)
      rw [symplecticPairing_apply, Fintype.sum_sigma, Finset.sum_eq_single a] at hp
      · simpa [blockIncl, idxIncl, castSigma_rfl, symplecticPairing_apply] using hp
      · intro b _ hba; exact Finset.sum_eq_zero fun i _ ↦ by simp [blockIncl, idxIncl, hba]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    let eWa : (Fin (n a) → ZMod (d₀ a)) ≃+ Wa :=
      { toFun := fun y ↦
          ⟨blockProj a (e (idxIncl n d₀ a y)).1, AddSubgroup.mem_map_of_mem _ (e _).2⟩
        invFun := fun v ↦ idxProj n d₀ a (e.symm ⟨blockIncl a v.1, hmem_incl v.1 v.2⟩)
        left_inv := fun y ↦ by
          have heq : (⟨blockIncl a (blockProj a (e (idxIncl n d₀ a y)).1),
              hmem_incl _ (AddSubgroup.mem_map_of_mem _ (e _).2)⟩ : W) = e (idxIncl n d₀ a y) :=
            Subtype.ext <| (hbi_bp _).trans <| by
              rw [← AddSubgroup.coe_zsmul, ← map_zsmul, ← idxIncl_idxProj_eq_zsmul n d₀ a hua hub,
                idxProj_idxIncl]
          simp [heq, idxProj_idxIncl]
        right_inv := fun v ↦ Subtype.ext <| by
          have hx : u • e.symm ⟨blockIncl a v.1, hmem_incl v.1 v.2⟩ =
              e.symm ⟨blockIncl a v.1, hmem_incl v.1 v.2⟩ := by
            rw [← map_zsmul]; congr 1
            exact Subtype.ext ((hbi_bp _).symm.trans (congrArg (blockIncl a) (hbp_bi v.1)))
          change blockProj a (e (idxIncl n d₀ a (idxProj n d₀ a
            (e.symm ⟨blockIncl a v.1, hmem_incl v.1 v.2⟩)))).1 = v.1
          rw [idxIncl_idxProj_eq_zsmul n d₀ a hua hub, hx, e.apply_symm_apply, hbp_bi]
        map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add]) }
    have hLag_a : IsSymplecticLagrangian (fun _ : Fin (n a) ↦ d₀ a) Wa := by
      rw [isSymplecticLagrangian_iff_card, Nat.card_congr eWa.symm.toEquiv, Nat.card_pi]
      exact ⟨hIso_a, by simp [ZMod.card]⟩
    exact exists_clifford_map_eq_pureZ_of_uniform (n a) (d₀ a) Wa hLag_a ⟨eWa.symm⟩
  choose Ua hUa using hblock
  let Uhat : κ → cliffordGroup d := fun a ↦
    liftPredClifford d (fun q ↦ q.1 = a) (reindexClifford (blockPredEquiv n a) (fun _ ↦ rfl) (Ua a))
  have hUhat : ∀ (a : κ) (w : AbelianPauli d),
      (∀ i : Fin (n a), (cliffordSymplecticEquiv d (Uhat a) w).1 ⟨a, i⟩ =
          (cliffordSymplecticEquiv _ (Ua a) (blockProj a w)).1 i ∧
        (cliffordSymplecticEquiv d (Uhat a) w).2 ⟨a, i⟩ =
          (cliffordSymplecticEquiv _ (Ua a) (blockProj a w)).2 i) ∧
      (∀ q : Σ b, Fin (n b), q.1 ≠ a → (cliffordSymplecticEquiv d (Uhat a) w).1 q = w.1 q ∧
        (cliffordSymplecticEquiv d (Uhat a) w).2 q = w.2 q) := fun a w ↦ by
    have h := cliffordSymplecticEquiv_liftPred_reindex d (fun _ : Fin (n a) ↦ d₀ a)
      (fun q ↦ q.1 = a) (blockPredEquiv n a) (fun _ ↦ rfl) (Ua a) w
    have hmap := congrArg (cliffordSymplecticEquiv (fun _ : Fin (n a) ↦ d₀ a) (Ua a))
      (show (fun i' ↦ castZMod (rfl : d₀ a = d (blockPredEquiv n a i').1).symm
          (w.1 (blockPredEquiv n a i').1),
        fun i' ↦ castZMod (rfl : d₀ a = d (blockPredEquiv n a i').1).symm
          (w.2 (blockPredEquiv n a i').1)) = blockProj a w from
        Prod.ext (funext fun _ ↦ castZMod_rfl _) (funext fun _ ↦ castZMod_rfl _))
    exact ⟨fun i ↦ ⟨((h.1 i).1.trans (castZMod_rfl _)).trans (congrFun (congrArg Prod.fst hmap) i),
      ((h.1 i).2.trans (castZMod_rfl _)).trans (congrFun (congrArg Prod.snd hmap) i)⟩, h.2⟩
  have hset : ∀ s : Finset κ, ∃ Us : cliffordGroup d, ∀ (w : AbelianPauli d) (q : Σ b, Fin (n b)),
      (q.1 ∈ s → (cliffordSymplecticEquiv d Us w).1 q =
        (cliffordSymplecticEquiv _ (Ua q.1) (blockProj q.1 w)).1 q.2 ∧
        (cliffordSymplecticEquiv d Us w).2 q =
        (cliffordSymplecticEquiv _ (Ua q.1) (blockProj q.1 w)).2 q.2) ∧
      (q.1 ∉ s → (cliffordSymplecticEquiv d Us w).1 q = w.1 q ∧
        (cliffordSymplecticEquiv d Us w).2 q = w.2 q) := by
    intro s; induction s using Finset.induction_on with
    | empty => exact ⟨1, fun w q ↦ ⟨fun h ↦ by simp at h, fun _ ↦ by simp⟩⟩
    | insert a s has ih =>
      obtain ⟨Us, hUs⟩ := ih; refine ⟨Uhat a * Us, fun w q ↦ ?_⟩; rw [cliffordSymplecticEquiv_mul]
      rcases eq_or_ne q.1 a with hqa | hqa
      · rcases q with ⟨b, i⟩; dsimp at hqa; subst hqa
        have hproj : blockProj b (cliffordSymplecticEquiv d Us w) = blockProj b w :=
          Prod.ext (funext fun j ↦ ((hUs w ⟨b, j⟩).2 has).1)
            (funext fun j ↦ ((hUs w ⟨b, j⟩).2 has).2)
        exact ⟨fun _ ↦ hproj ▸ (hUhat b _).1 i, fun h ↦ absurd (Finset.mem_insert_self b s) h⟩
      · have hfix := (hUhat a (cliffordSymplecticEquiv d Us w)).2 q hqa
        rw [hfix.1, hfix.2, Finset.mem_insert]
        exact ⟨fun h ↦ (hUs w q).1 (h.resolve_left hqa), fun h ↦ (hUs w q).2 (h <| Or.inr ·)⟩
  obtain ⟨U, hU⟩ := hset Finset.univ
  refine ⟨U, map_cliffordSymplecticEquiv_eq_pureZ d U W hLag fun w hw ↦ funext fun q ↦ ?_⟩
  rw [((hU w q).1 (Finset.mem_univ q.1)).1]
  have hmem := hUa q.1 ▸ AddSubgroup.mem_map_of_mem
    (cliffordSymplecticEquiv _ (Ua q.1)).toAddMonoidHom (AddSubgroup.mem_map_of_mem _ hw)
  rw [mem_pureZSubgroup_iff] at hmem; exact congrFun hmem q.2

theorem codeEquivalent_cardy_of_isInvertibleSurface_coprime (β : MTCDecomposition)
    {κ : Type*} [Finite κ] (n d₀ : κ → ℕ) [∀ a, NeZero (d₀ a)]
    (eIdx : β.quditIdx ≃ Σ a : κ, Fin (n a)) (hdim : ∀ j, β.quditDims j = d₀ (eIdx j).1)
    (hcop : Pairwise (fun a b ↦ Nat.Coprime (d₀ a) (d₀ b)))
    (D : HigherGauging β.toModule) (hD : IsInvertibleSurface D)
    {S₁ S₂ : Subgroup (pauliGroup β.quditDims)} (hS₁ : IsStabilizerSubgroup β.quditDims S₁)
    (hSab₁ : stabilizerAbelianSubgroup β.quditDims S₁ = codeMapSubgroup β (orbifoldSubgroup D))
    (hS₂ : IsStabilizerSubgroup β.quditDims S₂)
    (hSab₂ : stabilizerAbelianSubgroup β.quditDims S₂ =
      codeMapSubgroup β (orbifoldSubgroup (cardyGauging β.toModule))) :
    CodeEquivalent β.quditDims S₁ S₂ := by
  let _ := Fintype.ofFinite κ
  classical
  exact codeEquivalent_cardy_of_equiv β (fun p : Σ a : κ, Fin (n a) ↦ d₀ p.1) eIdx hdim D hD
    hS₁ hSab₁ hS₂ hSab₂ (exists_clifford_map_eq_pureZ_of_coprime_blocks n d₀ hcop)

theorem isInvertibleSurface_of_fuseSurface {A : FiniteQuadraticModule.{u}}
    {D₁ D₂ D₃ : HigherGauging A} (hD₂ : IsInvertibleSurface D₂) (hD₃ : IsInvertibleSurface D₃)
    (hfuse : orbifoldSubgroup D₁ = fuseSurface (orbifoldSubgroup D₂) (orbifoldSubgroup D₃)) :
    IsInvertibleSurface D₁ := by
  rw [isInvertibleSurface_iff_exists] at hD₂ hD₃ ⊢
  obtain ⟨φ₂, hφ₂⟩ := hD₂; obtain ⟨φ₃, hφ₃⟩ := hD₃
  refine ⟨φ₂.trans φ₃, fun p r ↦ ?_⟩; rw [hfuse, mem_fuseSurface_iff]
  exact ⟨fun ⟨q, h2, h3⟩ ↦ (congrArg φ₃ ((hφ₂ p q).mp h2)).trans ((hφ₃ q r).mp h3),
    fun h ↦ ⟨φ₂ p, (hφ₂ p _).mpr rfl, (hφ₃ _ r).mpr h⟩⟩

/-- Code equivalence for invertible surface fusion (Eq. 1682). -/
theorem codeEquivalent_of_fuseSurface_invertible_coprime (β : MTCDecomposition)
    {κ : Type*} [Finite κ] (n d₀ : κ → ℕ) [∀ a, NeZero (d₀ a)]
    (eIdx : β.quditIdx ≃ Σ a : κ, Fin (n a)) (hdim : ∀ j, β.quditDims j = d₀ (eIdx j).1)
    (hcop : Pairwise (fun a b ↦ Nat.Coprime (d₀ a) (d₀ b)))
    {D₁ D₂ D₃ : HigherGauging β.toModule}
    (hD₂ : IsInvertibleSurface D₂) (hD₃ : IsInvertibleSurface D₃)
    (hfuse : orbifoldSubgroup D₁ = fuseSurface (orbifoldSubgroup D₂) (orbifoldSubgroup D₃))
    {S₁ S₂ : Subgroup (pauliGroup β.quditDims)} (hS₁ : IsStabilizerSubgroup β.quditDims S₁)
    (hSab₁ : stabilizerAbelianSubgroup β.quditDims S₁ = codeMapSubgroup β (orbifoldSubgroup D₁))
    (hS₂ : IsStabilizerSubgroup β.quditDims S₂)
    (hSab₂ : stabilizerAbelianSubgroup β.quditDims S₂ = codeMapSubgroup β (orbifoldSubgroup D₂)) :
    CodeEquivalent β.quditDims S₁ S₂ := by
  let _ := Fintype.ofFinite κ
  obtain ⟨S₀, hSD₀, hSab₀⟩ :=
    exists_selfDualStabilizer_of_isSelfDualSurface β (isSelfDualSurface_cardyGauging β.toModule)
  rw [isSelfDualStabilizer_def] at hSD₀
  exact codeEquivalent_trans β.quditDims
    (codeEquivalent_cardy_of_isInvertibleSurface_coprime β n d₀ eIdx hdim hcop D₁
      (isInvertibleSurface_of_fuseSurface hD₂ hD₃ hfuse) hS₁ hSab₁ hSD₀.1 hSab₀)
    (codeEquivalent_symm β.quditDims
      (codeEquivalent_cardy_of_isInvertibleSurface_coprime β n d₀ eIdx hdim hcop D₂ hD₂
        hS₂ hSab₂ hSD₀.1 hSab₀))

end CoprimeReduction

/-! ### 4. Footnote 15 (cyclic single-qudit general fusion) and L1685 conjecture -/

section Footnote15

private lemma addMonoidHom_zmod_eq_mul {m : ℕ} [NeZero m] (f : ZMod m →+ ZMod m) (x : ZMod m) :
    f x = f 1 * x := by
  have hx : x = x.val • (1 : ZMod m) := by simp
  conv_lhs => rw [hx, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]

private lemma cyclic_isometry_mul_and_sq_dvd {A : FiniteQuadraticModule.{0}}
    (hA : A.IsNondegenerate) {d₀ : ℕ} [NeZero d₀] (e : A ≃+ ZMod d₀)
    (φ : FiniteQuadraticModule.Isometry A A) :
    let c := e (φ (e.symm 1))
    (∀ x : A, e (φ x) = c * e x) ∧ ((c.val : ℤ) ^ 2 - 1) • A.quadratic (e.symm 1) = 0 ∧
      (∀ z : ℤ, z • (2 • A.quadratic (e.symm 1)) = 0 ↔ (d₀ : ℤ) ∣ z) ∧ c ^ 2 = 1 := by
  intro c; let x₀ := e.symm 1
  have hx : ∀ y : A, y = (e y).val • x₀ := fun y ↦ e.injective (by simp [x₀])
  have hmul : ∀ y : A, e (φ y) = c * e y := fun y ↦ by
    conv_lhs => rw [hx y, map_nsmul, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
  have hq : ((c.val : ℤ) ^ 2 - 1) • A.quadratic x₀ = 0 := by
    have hq' := φ.map_app x₀
    rw [show φ x₀ = (c.val : ℤ) • x₀ from e.injective (by simp [c, x₀]),
      QuadraticMap.map_smul, ← sq (c.val : ℤ)] at hq'
    rw [sub_smul, one_zsmul, hq', sub_self]
  have h2 : ∀ z : ℤ, z • (2 • A.quadratic x₀) = 0 ↔ (d₀ : ℤ) ∣ z := fun z ↦ by
    rw [← QuadraticMap.polar_self, A.polar_eq_pairing]; refine ⟨fun hz ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · have h0 := FiniteBilinearModule.IsNondegenerate.eq_zero_of_forall_pairing_eq_zero
        (A := A.toFiniteBilinearModule) hA fun y ↦ by
          rw [hx y, map_nsmul, show A.toFiniteBilinearModule.pairing (z • x₀) x₀ = 0 by
            rwa [map_zsmul], smul_zero]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd z d₀).mp
        (by simpa [x₀, zsmul_one] using congrArg e h0)
    · rw [hk, mul_comm, mul_zsmul, ← map_zsmul,
        show (d₀ : ℤ) • x₀ = 0 from e.injective (by simp [x₀]), map_zero, zsmul_zero]
  have hsub := (ZMod.intCast_zmod_eq_zero_iff_dvd ((c.val : ℤ) ^ 2 - 1) d₀).mpr
    ((h2 _).mp (by rw [smul_comm, hq, smul_zero]))
  push_cast at hsub; exact ⟨hmul, hq, h2, sub_eq_zero.mp (by simpa using hsub)⟩

private lemma zmod_sq_eq_one_of_prime_pow {p r : ℕ} (hp_prime : Nat.Prime p) (hp_odd : Odd p)
    (c : ZMod (p ^ (r + 1))) (hc : c ^ 2 = 1) : c = 1 ∨ c = -1 := by
  have : NeZero (p ^ (r + 1)) := ⟨hp_odd.pow.pos.ne'⟩
  have hdvd : ((p ^ (r + 1) : ℕ) : ℤ) ∣ (c.val - 1 : ℤ) * (c.val + 1 : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp <| by
      push_cast; rw [ZMod.natCast_zmod_val]; linear_combination hc
  have hnot : ¬ ((p : ℤ) ∣ c.val - 1 ∧ (p : ℤ) ∣ c.val + 1) := fun ⟨h1, h2⟩ ↦ by
    have h2' : (p : ℤ) ∣ 2 := by
      simpa [show (c.val + 1 : ℤ) - (c.val - 1) = 2 by ring] using dvd_sub h2 h1
    have := Int.le_of_dvd (by decide) h2'; have := hp_prime.two_le
    have : p ≠ 2 := fun h ↦ Nat.not_even_iff_odd.mpr hp_odd (h ▸ even_two); omega
  have hzero : ∀ (s t : ℤ), ¬ ((p : ℤ) ∣ s) → ((p ^ (r + 1) : ℕ) : ℤ) ∣ t * s →
      (t : ZMod (p ^ (r + 1))) = 0 := fun s t hs hts ↦
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr <| by
      have hpz : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp_prime)
      have hcop : IsCoprime ((p ^ (r + 1) : ℕ) : ℤ) s := by
        simpa [Nat.cast_pow] using (hpz.coprime_iff_not_dvd.mpr hs).pow_left (m := r + 1)
      exact hcop.dvd_of_dvd_mul_right hts
  by_cases h1 : (p : ℤ) ∣ c.val - 1
  · have h0 := hzero _ _ (fun h2 ↦ hnot ⟨h1, h2⟩) hdvd
    push_cast at h0; rw [ZMod.natCast_zmod_val] at h0; exact Or.inl (sub_eq_zero.mp h0)
  · have h0 := hzero _ _ h1 (by rwa [mul_comm])
    push_cast at h0; rw [ZMod.natCast_zmod_val] at h0; exact Or.inr (eq_neg_of_add_eq_zero_left h0)

private lemma zmod_sq_eq_one_of_dyadic_dvd (k : ℕ) (c : ZMod (2 ^ (k + 1)))
    (hdvd : ((2 ^ (k + 2) : ℕ) : ℤ) ∣ (c.val : ℤ) ^ 2 - 1) : c = 1 ∨ c = -1 := by
  have hdvd1 : (2 : ℤ) ^ (k + 2) ∣ (c.val - 1 : ℤ) * (c.val + 1 : ℤ) := by
    rw [show (c.val - 1 : ℤ) * (c.val + 1 : ℤ) = (c.val : ℤ) ^ 2 - 1 by ring]; exact_mod_cast hdvd
  have hc_odd : Odd (c.val : ℤ) := by
    obtain ⟨m, hm⟩ : (2 : ℤ) ∣ (c.val : ℤ) ^ 2 - 1 :=
      dvd_trans (by exact_mod_cast dvd_pow_self 2 (Nat.succ_ne_zero (k + 1))) hdvd
    by_contra he; obtain ⟨s, hs⟩ := Int.not_odd_iff_even.mp he
    have : (2 : ℤ) * (2 * s ^ 2 - m) = 1 := by rw [hs] at hm; linear_combination hm
    omega
  obtain ⟨t, ht⟩ := hc_odd
  have hdvd_t : (2 : ℤ) ^ k ∣ t * (t + 1) := by
    rw [show (c.val - 1 : ℤ) * (c.val + 1 : ℤ) = 4 * (t * (t + 1)) by rw [ht]; ring,
      show (2 : ℤ) ^ (k + 2) = 4 * (2 : ℤ) ^ k by rw [pow_add]; ring] at hdvd1
    exact (mul_dvd_mul_iff_left (by decide : (4 : ℤ) ≠ 0)).mp hdvd1
  have hcop_odd : ∀ {u : ℤ}, Odd u → IsCoprime ((2 ^ k : ℕ) : ℤ) u := fun ⟨r, hr⟩ ↦ by
    exact_mod_cast (show IsCoprime (2 : ℤ) _ from ⟨-r, 1, by rw [hr]; ring⟩).pow_left (m := k)
  rcases Int.even_or_odd t with ⟨s, _⟩ | ho
  · obtain ⟨q, hq⟩ := (hcop_odd ⟨s, by omega⟩).dvd_of_dvd_mul_right hdvd_t
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (c.val - 1) (2 ^ (k + 1))).mpr
      ⟨q, by rw [ht, hq]; push_cast; ring⟩
    push_cast at h0; rw [ZMod.natCast_zmod_val] at h0; exact Or.inl (sub_eq_zero.mp h0)
  · obtain ⟨q, hq⟩ := (hcop_odd ho).dvd_of_dvd_mul_left hdvd_t
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (c.val + 1) (2 ^ (k + 1))).mpr
      ⟨q, by rw [show (c.val : ℤ) + 1 = 2 * (t + 1) by rw [ht]; ring, hq]; push_cast
             rw [pow_succ']; ring⟩
    push_cast at h0; rw [ZMod.natCast_zmod_val] at h0; exact Or.inr (eq_neg_of_add_eq_zero_left h0)

private lemma cyclic_autoIsometry_dyadic_eq_id_or_neg {A : FiniteQuadraticModule.{0}}
    (hA : A.IsNondegenerate) {k : ℕ} (e : A ≃+ ZMod (2 ^ (k + 1)))
    (φ : FiniteQuadraticModule.Isometry A A) :
    (∀ x : A, φ x = x) ∨ (∀ x : A, φ x = -x) := by
  obtain ⟨hmul, hq, h2, _⟩ := cyclic_isometry_mul_and_sq_dvd hA e φ
  let g := A.quadratic (e.symm 1)
  have hkill : (2 ^ (k + 2)) • g = 0 := by
    rw [pow_succ', mul_nsmul, ← Nat.cast_smul_eq_nsmul ℤ]; exact (h2 (2 ^ (k + 1) : ℕ)).mpr dvd_rfl
  have hnkill : (2 ^ (k + 1)) • g ≠ 0 := fun hz ↦ by
    have hd := (h2 (2 ^ k : ℕ)).mp (by rwa [Nat.cast_smul_eq_nsmul, ← mul_nsmul, ← pow_succ'])
    have : (2 ^ k : ℤ) < 2 ^ (k + 1) := by
      exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self k)
    have := Int.le_of_dvd (by positivity) hd; omega
  have hord : addOrderOf g = 2 ^ (k + 2) := by
    obtain ⟨m, _, hm⟩ :=
      (Nat.dvd_prime_pow Nat.prime_two).mp (addOrderOf_dvd_of_nsmul_eq_zero hkill)
    have : ¬ m ≤ k + 1 := fun hle ↦
      hnkill (addOrderOf_dvd_iff_nsmul_eq_zero.mp (hm.symm ▸ Nat.pow_dvd_pow 2 hle))
    rw [hm, show m = k + 2 by omega]
  have hdvd : ((2 ^ (k + 2) : ℕ) : ℤ) ∣ ((e (φ (e.symm 1))).val : ℤ) ^ 2 - 1 := by
    let z := ((e (φ (e.symm 1))).val : ℤ) ^ 2 - 1
    have hnat : z.natAbs • g = 0 := by
      rcases Int.natAbs_eq z with hz | hz
      · rw [← Nat.cast_smul_eq_nsmul ℤ, ← hz]; exact hq
      · rw [← Nat.cast_smul_eq_nsmul ℤ, show (z.natAbs : ℤ) = -z by omega, neg_smul, hq, neg_zero]
    exact Int.natCast_dvd.mpr (hord ▸ addOrderOf_dvd_of_nsmul_eq_zero hnat)
  rcases zmod_sq_eq_one_of_dyadic_dvd k _ hdvd with h1 | hm1
  · exact Or.inl fun x ↦ e.injective (by rw [hmul, h1, one_mul])
  · exact Or.inr fun x ↦ e.injective (by rw [hmul, hm1, neg_one_mul, map_neg])

/-- Auto-isometry rigidity for cyclic prime-power blocks (`dyadicA/B/C/D`, and `odd` with prime
base): every auto-isometry is `id` or `-id`. -/
theorem primeBlock_autoIsometry_eq_id_or_neg {b : PrimeBlock} (hb : b.IsCyclic) (hp : b.IsPrime)
    (φ : FiniteQuadraticModule.Isometry b.toModule b.toModule) :
    (∀ x : b.toModule, φ x = x) ∨ (∀ x : b.toModule, φ x = -x) := by
  have hnd : b.toModule.IsNondegenerate := PrimeBlock.isNondegenerate b
  cases b with
  | dyadicE _ | dyadicF _ => exact absurd hb id
  | dyadicA _ | dyadicB _ | dyadicC _ | dyadicD _ =>
    exact cyclic_autoIsometry_dyadic_eq_id_or_neg hnd (cyclicBlockUnitEquiv hb) φ
  | odd p r hp_odd θ hθ =>
    have hp_prime : Nat.Prime p := (PrimeBlock.isPrime_odd p r hp_odd θ hθ).mp hp
    have : NeZero p := ⟨hp_odd.pos.ne'⟩
    let b := PrimeBlock.odd p r hp_odd θ hθ; let e := cyclicBlockUnitEquiv (b := b) hb
    obtain ⟨hmul, _, _, hcsq⟩ := cyclic_isometry_mul_and_sq_dvd hnd e φ
    rcases zmod_sq_eq_one_of_prime_pow hp_prime hp_odd _ hcsq with h1 | hm1
    · exact Or.inl fun x ↦ e.injective (by rw [hmul, h1, one_mul])
    · exact Or.inr fun x ↦ e.injective (by rw [hmul, hm1, neg_one_mul, map_neg])

theorem isSelfDualSurface_of_isAddCyclic {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) [IsAddCyclic A] (D : HigherGauging A) : IsSelfDualSurface D := by
  rw [isSelfDualSurface_iff_xi_symm hA D]
  have _ : IsCyclic (Multiplicative A) := isCyclic_multiplicative_iff.mpr inferInstance
  have _ : IsCyclic D.Q.toSubgroup := Subgroup.isCyclic _
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := D.Q.toSubgroup)
  let q₀ : D.Q := ⟨Multiplicative.toAdd g₀.1, g₀.2⟩
  have hgen : ∀ q : D.Q, ∃ k : ℤ, q = k • q₀ := fun q ↦ by
    obtain ⟨k, hk⟩ := hg₀ ⟨Multiplicative.ofAdd q.1, q.2⟩
    exact ⟨k, Subtype.ext <| by
      simpa [q₀] using congrArg (fun z : D.Q.toSubgroup ↦ Multiplicative.toAdd z.1) hk.symm⟩
  intro g h; obtain ⟨m, rfl⟩ := hgen g; obtain ⟨n, rfl⟩ := hgen h; simp_rw [map_zsmul]
  change n • (m • D.ξ q₀ q₀) = m • (n • D.ξ q₀ q₀); exact zsmul_comm _ _ _

private lemma isSelfDualSurface_of_addEquiv_zmod {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) {m : ℕ} (e : A ≃+ ZMod m) (D : HigherGauging A) :
    IsSelfDualSurface D :=
  have _ : IsAddCyclic A := isCyclic_multiplicative_iff.mp
    ((MulEquiv.isCyclic e.toMultiplicative).mpr (isCyclic_multiplicative_iff.mpr inferInstance))
  isSelfDualSurface_of_isAddCyclic hA D

theorem isSelfDualSurface_of_cyclic {b : PrimeBlock} (hb : b.IsCyclic)
    (D : HigherGauging b.toModule) : IsSelfDualSurface D :=
  isSelfDualSurface_of_addEquiv_zmod b.isNondegenerate (cyclicBlockUnitEquiv hb) D

private noncomputable def fin1Isometry (b : PrimeBlock) :
    FiniteQuadraticModule.Isometry (⟨1, fun _ ↦ b⟩ : MTCDecomposition).toModule b.toModule where
  toLinearEquiv :=
    { toFun := (· 0), invFun := fun x _ ↦ x,
      left_inv := fun _ ↦ funext fun i ↦ by rw [Fin.eq_zero i],
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_app' x := by dsimp; rw [FiniteQuadraticModule.pi_quadratic, Fintype.sum_unique]; rfl

private noncomputable def fin1ModEquiv {b : PrimeBlock} (hb : b.IsCyclic) :
    (⟨1, fun _ ↦ b⟩ : MTCDecomposition).toModule ≃+
      ZMod (b.quditDims (cast (b.quditIdx_eq_unit_of_isCyclic hb).symm ())) :=
  (fin1Isometry b).toAddEquiv.trans (cyclicBlockUnitEquiv hb)

private theorem isSelfDualSurface_of_fin1_cyclic {b : PrimeBlock} (hb : b.IsCyclic)
    (D : HigherGauging (⟨1, fun _ ↦ b⟩ : MTCDecomposition).toModule) : IsSelfDualSurface D :=
  isSelfDualSurface_of_addEquiv_zmod (⟨1, fun _ ↦ b⟩ : MTCDecomposition).isNondegenerate
    (fin1ModEquiv hb) D

private noncomputable def unitMulOfAddEquiv {d₀ : ℕ} [NeZero d₀] (f : ZMod d₀ ≃+ ZMod d₀) :
    (ZMod d₀)ˣ where
  val := f 1; inv := f.symm 1
  val_inv :=
    (addMonoidHom_zmod_eq_mul f.toAddMonoidHom (f.symm 1)).symm.trans (f.apply_symm_apply 1)
  inv_val :=
    (addMonoidHom_zmod_eq_mul f.symm.toAddMonoidHom (f 1)).symm.trans (f.symm_apply_apply 1)

/-- The 4-gate single-qudit Clifford unitary from Footnote 15 mapping `(q - p, L₀ p)` to
`(-p - q, L₀ q)`. -/
noncomputable def fourGateFlipUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) [∀ j, NeZero (d j)] (j₀ : ι) (L₀ : (ZMod (d j₀))ˣ) : cliffordGroup d :=
  sitePhase d j₀ (-L₀.1) * siteHadamard d j₀ *
    sitePhase d j₀ (-2 * (L₀⁻¹ : (ZMod (d j₀))ˣ).1) * siteHadamard d j₀

theorem fourGateFlipUnitary_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) [∀ j, NeZero (d j)] (j₀ : ι) (L₀ : (ZMod (d j₀))ˣ) :
    fourGateFlipUnitary d j₀ L₀ = sitePhase d j₀ (-L₀.1) * siteHadamard d j₀ *
      sitePhase d j₀ (-2 * (L₀⁻¹ : (ZMod (d j₀))ˣ).1) * siteHadamard d j₀ := by rfl

theorem cliffordSymplecticEquiv_fourGateFlipUnitary (d₀ : ℕ) [NeZero d₀]
    (L₀ : (ZMod d₀)ˣ) (x y : ZMod d₀) :
    cliffordSymplecticEquiv (fun _ : Unit ↦ d₀)
        (fourGateFlipUnitary (fun _ : Unit ↦ d₀) () L₀) (fun _ ↦ y - x, fun _ ↦ L₀.1 * x) =
      (fun _ ↦ -x - y, fun _ ↦ L₀.1 * y) := by
  have hinv : (L₀⁻¹ : (ZMod d₀)ˣ).1 * L₀.1 = 1 := Units.inv_mul L₀
  rw [fourGateFlipUnitary_def, cliffordSymplecticEquiv_mul, cliffordSymplecticEquiv_mul,
    cliffordSymplecticEquiv_mul]
  simp only [cliffordSymplecticEquiv_siteHadamard, cliffordSymplecticEquiv_sitePhase]
  refine Prod.ext (funext fun () ↦ ?_) (funext fun () ↦ ?_) <;> simp only [Function.update_self]
  · linear_combination (-2 * x) * hinv
  · linear_combination (2 * L₀.1 * x) * hinv

private lemma exists_generalizedFourGateUnitary (d₀ : ℕ) [NeZero d₀] (L₀ : (ZMod d₀)ˣ)
    {u : ZMod d₀} (hu : u ^ 2 = u) :
    ∃ U : cliffordGroup (fun _ : Unit ↦ d₀), ∀ x y : ZMod d₀,
      cliffordSymplecticEquiv (fun _ : Unit ↦ d₀) U (fun _ ↦ y - x, fun _ ↦ L₀.1 * x) =
        (fun _ ↦ ((1 - u) * y - u * x) - ((1 - u) * x + u * y),
         fun _ ↦ L₀.1 * ((1 - u) * x + u * y)) := by
  let d1 : Unit → ℕ := fun _ ↦ d₀
  let V := siteHadamard d1 () * sitePhase d1 () (-u) * (siteHadamard d1 ())⁻¹
  let Su := V * sitePhase d1 () (-u) * V
  refine ⟨sitePhase d1 () (-L₀.1 * u) * (Su *
    (sitePhase d1 () (-2 * (L₀⁻¹ : (ZMod d₀)ˣ).1 * u) * Su)), fun x y ↦ ?_⟩
  have hinv : (L₀⁻¹ : (ZMod d₀)ˣ).1 * L₀.1 = 1 := Units.inv_mul L₀
  have hV : ∀ a b : ZMod d₀, cliffordSymplecticEquiv d1 V (fun _ ↦ a, fun _ ↦ b) =
      (fun _ ↦ a + u * b, fun _ ↦ b) := fun a b ↦ by
    simp only [V, cliffordSymplecticEquiv_mul, cliffordSymplecticEquiv_siteHadamard_inv,
      cliffordSymplecticEquiv_sitePhase, cliffordSymplecticEquiv_siteHadamard]
    exact Prod.ext (funext fun () ↦ by simp; ring) (funext fun () ↦ by simp)
  have hSu : ∀ a b : ZMod d₀, cliffordSymplecticEquiv d1 Su (fun _ ↦ a, fun _ ↦ b) =
      (fun _ ↦ (1 - u) * a + u * b, fun _ ↦ -u * a + (1 - u) * b) := fun a b ↦ by
    dsimp only [Su]; rw [cliffordSymplecticEquiv_mul, cliffordSymplecticEquiv_mul, hV,
      cliffordSymplecticEquiv_sitePhase, show Function.update (fun _ : Unit ↦ b) ()
        (-u * (a + u * b) + b) = fun _ ↦ -u * (a + u * b) + b from funext fun () ↦ by simp, hV]
    exact Prod.ext (funext fun () ↦ by linear_combination -(a + (1 + u) * b) * hu)
      (funext fun () ↦ by linear_combination -b * hu)
  rw [cliffordSymplecticEquiv_mul (U := sitePhase d1 () (-L₀.1 * u)),
    cliffordSymplecticEquiv_mul (U := Su),
    cliffordSymplecticEquiv_mul (U := sitePhase d1 () (-2 * (L₀⁻¹ : (ZMod d₀)ˣ).1 * u)),
    hSu (y - x) (L₀.1 * x)]
  have hP1 : cliffordSymplecticEquiv d1 (sitePhase d1 () (-2 * (L₀⁻¹ : (ZMod d₀)ˣ).1 * u))
      (fun _ ↦ (1 - u) * (y - x) + u * (L₀.1 * x),
       fun _ ↦ -u * (y - x) + (1 - u) * (L₀.1 * x)) =
      (fun _ ↦ (1 - u) * (y - x) + u * (L₀.1 * x),
       fun _ ↦ -u * (x + y) + (1 - u) * (L₀.1 * x)) := by
    rw [cliffordSymplecticEquiv_sitePhase]
    refine Prod.ext rfl (funext fun () ↦ ?_); simp only [Function.update_self]
    linear_combination (2 * (L₀⁻¹ : (ZMod d₀)ˣ).1 * ((y - x) - L₀.1 * x)) * hu + (-2 * u * x) * hinv
  rw [hP1, hSu, cliffordSymplecticEquiv_sitePhase]
  have hu3 : u ^ 3 = u := by rw [pow_succ, hu, ← sq, hu]
  refine Prod.ext (funext fun () ↦ ?_) (funext fun () ↦ ?_)
  · ring_nf; simp only [hu]; ring
  · simp only [Function.update_self]; ring_nf; simp only [hu3, hu]; ring

private lemma exists_odd_sq_one_idempotent {d₀ : ℕ} [NeZero d₀] (hd_odd : Odd d₀)
    (c : ZMod d₀) (hc : c ^ 2 = 1) :
    ∃ u : ZMod d₀, u ^ 2 = u ∧ c * u = -u ∧ c * (1 - u) = 1 - u := by
  let inv2 : ZMod d₀ := (((d₀ + 1) / 2 : ℕ) : ZMod d₀)
  have h2eq : 2 * ((d₀ + 1) / 2) = d₀ + 1 := by obtain ⟨t, rfl⟩ := hd_odd; omega
  have h2 : (2 : ZMod d₀) * inv2 = 1 := by
    rw [show (2 : ZMod d₀) * inv2 = ((2 * ((d₀ + 1) / 2) : ℕ) : ZMod d₀) by push_cast; rfl, h2eq]
    simp
  refine ⟨inv2 * (1 - c),
    eq_of_sub_eq_zero (by linear_combination inv2 ^ 2 * hc + inv2 * (1 - c) * h2),
    eq_neg_of_add_eq_zero_left (by linear_combination -inv2 * hc),
    sub_eq_zero.mp (by linear_combination (1 - c) * h2 + inv2 * hc)⟩

private noncomputable def fin1UnitL {b : PrimeBlock} (hb : b.IsCyclic) :
    (ZMod (b.quditDims (cast (b.quditIdx_eq_unit_of_isCyclic hb).symm ())))ˣ :=
  unitMulOfAddEquiv ((cyclicBlockCoordEquiv hb).symm.trans
    (b.carrierEquiv.symm.trans (b.applyL.trans (cyclicBlockCoordEquiv hb))))

private lemma codeEquivalent_fuseSurface_of_cyclic_helper (b : PrimeBlock) (hb : b.IsCyclic)
    (D₂ D₃ : HigherGauging (⟨1, fun _ ↦ b⟩ : MTCDecomposition).toModule)
    (hD₃ : IsInvertibleSurface D₃)
    {S₁ S₂ : Subgroup (pauliGroup (⟨1, fun _ ↦ b⟩ : MTCDecomposition).quditDims)}
    (hS₁ : IsStabilizerSubgroup _ S₁)
    (hSab₁ : stabilizerAbelianSubgroup _ S₁ =
      codeMapSubgroup ⟨1, fun _ ↦ b⟩ (fuseSurface (orbifoldSubgroup D₂) (orbifoldSubgroup D₃)))
    (hS₂ : IsStabilizerSubgroup _ S₂) (hSab₂ : stabilizerAbelianSubgroup _ S₂ =
      codeMapSubgroup ⟨1, fun _ ↦ b⟩ (orbifoldSubgroup D₂))
    (hunit : ∃ U' : cliffordGroup (fun _ : Unit ↦
        b.quditDims (cast (b.quditIdx_eq_unit_of_isCyclic hb).symm ())),
      ∀ p q : (⟨1, fun _ ↦ b⟩ : MTCDecomposition).toModule, (p, q) ∈ orbifoldSubgroup D₂ →
        ∃ p' r' : (⟨1, fun _ ↦ b⟩ : MTCDecomposition).toModule,
          (p', r') ∈ fuseSurface (orbifoldSubgroup D₂) (orbifoldSubgroup D₃) ∧
          cliffordSymplecticEquiv _ U'
            (fun _ ↦ fin1ModEquiv hb q - fin1ModEquiv hb p,
             fun _ ↦ (fin1UnitL hb).1 * fin1ModEquiv hb p) =
            (fun _ ↦ fin1ModEquiv hb r' - fin1ModEquiv hb p',
             fun _ ↦ (fin1UnitL hb).1 * fin1ModEquiv hb p')) :
    CodeEquivalent (⟨1, fun _ ↦ b⟩ : MTCDecomposition).quditDims S₁ S₂ := by
  let β : MTCDecomposition := ⟨1, fun _ ↦ b⟩
  let jB : b.quditIdx := cast (b.quditIdx_eq_unit_of_isCyclic hb).symm ()
  let d₀ := b.quditDims jB; let j₀ : β.quditIdx := ⟨0, jB⟩
  have hsub := subsingleton_fin1_quditIdx hb
  let eIdx : β.quditIdx ≃ Unit := ⟨fun _ ↦ (), fun _ ↦ j₀, fun j ↦ hsub.elim j₀ j, fun _ ↦ rfl⟩
  have hdim : ∀ j, β.quditDims j = (fun _ : Unit ↦ d₀) (eIdx j) :=
    fun j ↦ congrArg β.quditDims (hsub.elim j j₀)
  have hdim' : ∀ _ : Unit, d₀ = β.quditDims (eIdx.symm ()) := fun _ ↦ rfl
  let fL := (cyclicBlockCoordEquiv hb).symm.trans
    (b.carrierEquiv.symm.trans (b.applyL.trans (cyclicBlockCoordEquiv hb)))
  have hcoord : ∀ p q : β.toModule,
      abelianPauliAddEquiv (d' := β.quditDims) (d := fun _ : Unit ↦ d₀) eIdx hdim
        (foldedCodeEquiv β (p, q)) =
        (fun _ ↦ fin1ModEquiv hb q - fin1ModEquiv hb p,
         fun _ ↦ (fin1UnitL hb).1 * fin1ModEquiv hb p) := fun p q ↦ by
    rw [abelianPauliAddEquiv_apply, foldedCodeEquiv_apply]
    refine Prod.ext (funext fun () ↦ ?_) (funext fun () ↦ ?_)
    · change quditBasisAddEquiv (d := fun _ : Unit ↦ d₀) eIdx hdim (β.carrierEquiv (q - p))
          (eIdx j₀) = fin1ModEquiv hb q - fin1ModEquiv hb p
      rw [quditBasisAddEquiv_apply_eq, castZMod_rfl, β.carrierEquiv_apply,
        show (q - p) 0 = q 0 - p 0 from rfl, map_sub b.carrierEquiv]; rfl
    · change quditBasisAddEquiv (d := fun _ : Unit ↦ d₀) eIdx hdim (β.applyL p) (eIdx j₀) =
        (fin1UnitL hb).1 * fin1ModEquiv hb p
      rw [quditBasisAddEquiv_apply_eq, castZMod_rfl, β.applyL_apply]
      have hf : fL (fin1ModEquiv hb p) = b.applyL (p 0) jB := by
        dsimp [fL, fin1ModEquiv, fin1Isometry, cyclicBlockUnitEquiv]
        rw [(cyclicBlockCoordEquiv hb).symm_apply_apply, b.carrierEquiv.symm_apply_apply]; rfl
      rw [← hf]; exact addMonoidHom_zmod_eq_mul fL.toAddMonoidHom (fin1ModEquiv hb p)
  obtain ⟨U', hU'⟩ := hunit
  let U := reindexClifford eIdx.symm hdim' U'
  let L₁ := fuseSurface (orbifoldSubgroup D₂) (orbifoldSubgroup D₃)
  have hmap : (codeMapSubgroup β (orbifoldSubgroup D₂)).map
      (cliffordSymplecticEquiv β.quditDims U).toAddMonoidHom = codeMapSubgroup β L₁ := by
    apply AddSubgroup.eq_of_le_of_card_ge
    · rintro _ ⟨v, hv, rfl⟩; let pq := (foldedCodeEquiv β).symm v
      obtain ⟨p', r', hpr', heq⟩ := hU' pq.1 pq.2 ((mem_codeMapSubgroup_iff β _ v).mp hv)
      have hcomm : cliffordSymplecticEquiv β.quditDims U (foldedCodeEquiv β (pq.1, pq.2)) =
          foldedCodeEquiv β (p', r') := by
        rw [cliffordSymplecticEquiv_reindexClifford, abelianPauliAddEquiv_symm_eq eIdx hdim hdim',
          hcoord, heq, ← hcoord p' r', ← abelianPauliAddEquiv_symm_eq eIdx hdim hdim',
          (abelianPauliAddEquiv eIdx.symm hdim').apply_symm_apply]
      change cliffordSymplecticEquiv β.quditDims U v ∈ codeMapSubgroup β L₁
      rw [((foldedCodeEquiv β).apply_symm_apply v).symm, hcomm]
      exact (foldedCodeEquiv_mem_codeMapSubgroup_iff β L₁ _).mpr hpr'
    · rw [isInvertibleSurface_iff_exists] at hD₃; obtain ⟨φ, hφ⟩ := hD₃
      obtain ⟨eF⟩ := equiv_fuseSurface_of_graph (orbifoldSubgroup D₂) (orbifoldSubgroup D₃) φ hφ
      rw [Nat.card_congr ((codeMapSubgroup β _).equivMapOfInjective _
        (cliffordSymplecticEquiv _ U).injective).toEquiv.symm, natCard_codeMapSubgroup,
        natCard_codeMapSubgroup, Nat.card_congr eF.toEquiv]
  exact codeEquivalent_symm β.quditDims
    (codeEquivalent_of_symplectic_map β.quditDims hS₂ hS₁ hSab₂ hSab₁ U hmap)

/-- Footnote 15 (prime-power cyclic case): on a single cyclic prime block (`dyadicA/B/C/D` or
prime `odd`), fusion of any `D₂` with an invertible `D₃` yields a Clifford-equivalent code using
`fourGateFlipUnitary` when `φ = -id`. -/
theorem codeEquivalent_fuseSurface_invertible_of_primeCyclic {b : PrimeBlock}
    (hb : b.IsCyclic) (hp : b.IsPrime)
    (D₂ D₃ : HigherGauging (⟨1, fun _ ↦ b⟩ : MTCDecomposition).toModule)
    (hD₃ : IsInvertibleSurface D₃)
    {S₁ S₂ : Subgroup (pauliGroup (⟨1, fun _ ↦ b⟩ : MTCDecomposition).quditDims)}
    (hS₁ : IsStabilizerSubgroup _ S₁)
    (hSab₁ : stabilizerAbelianSubgroup _ S₁ =
      codeMapSubgroup ⟨1, fun _ ↦ b⟩ (fuseSurface (orbifoldSubgroup D₂) (orbifoldSubgroup D₃)))
    (hS₂ : IsStabilizerSubgroup _ S₂) (hSab₂ : stabilizerAbelianSubgroup _ S₂ =
      codeMapSubgroup ⟨1, fun _ ↦ b⟩ (orbifoldSubgroup D₂)) :
    CodeEquivalent (⟨1, fun _ ↦ b⟩ : MTCDecomposition).quditDims S₁ S₂ := by
  have hD₃' := hD₃; rw [isInvertibleSurface_iff_exists] at hD₃; obtain ⟨φ, hφ⟩ := hD₃
  let eB := fin1Isometry b
  let φB : FiniteQuadraticModule.Isometry b.toModule b.toModule := (eB.symm.trans φ).trans eB
  have hSD₂ : IsSelfDualSurface D₂ := isSelfDualSurface_of_fin1_cyclic hb D₂
  rcases primeBlock_autoIsometry_eq_id_or_neg hb hp φB with hid | hneg
  · have hid' : ∀ q : (⟨1, fun _ ↦ b⟩ : MTCDecomposition).toModule, φ q = q := fun q ↦ by
      have h := hid (eB q); change eB (φ (eB.symm (eB q))) = eB q at h
      rw [eB.symm_apply_apply] at h; exact eB.toEquiv.injective h
    exact codeEquivalent_fuseSurface_of_cyclic_helper b hb D₂ D₃ hD₃' hS₁ hSab₁ hS₂ hSab₂
      ⟨1, fun p q hpq ↦ ⟨p, q, (mem_fuseSurface_iff _ _ _).mpr ⟨q, hpq, (hφ q q).mpr (hid' q)⟩,
        by simp⟩⟩
  · refine codeEquivalent_fuseSurface_of_cyclic_helper b hb D₂ D₃ hD₃' hS₁ hSab₁ hS₂ hSab₂
      ⟨fourGateFlipUnitary _ () (fin1UnitL hb), fun p q hpq ↦ ?_⟩
    have hswap : (q, p) ∈ orbifoldSubgroup D₂ := by
      rwa [← (isSelfDualSurface_iff D₂).mp hSD₂, orbifoldSubgroup_dualGauging, mem_dualSubgroup_iff]
    have hφ_neg : φ p = -p := by
      have h := hneg (eB p); change eB (φ (eB.symm (eB p))) = -eB p at h
      rw [eB.symm_apply_apply, ← map_neg] at h; exact eB.toEquiv.injective h
    refine ⟨q, -p, (mem_fuseSurface_iff _ _ _).mpr ⟨p, hswap, (hφ p (-p)).mpr hφ_neg⟩, ?_⟩
    rw [cliffordSymplecticEquiv_fourGateFlipUnitary]; simp [map_neg, sub_eq_add_neg]

/-- Footnote 15 (full cyclic case, including general odd `PrimeBlock.odd` without `IsPrime`):
for every cyclic `PrimeBlock b`, fusion of `D₂` with an invertible `D₃` yields a
Clifford-equivalent code. -/
theorem codeEquivalent_fuseSurface_invertible_of_cyclic {b : PrimeBlock} (hb : b.IsCyclic)
    (D₂ D₃ : HigherGauging (⟨1, fun _ ↦ b⟩ : MTCDecomposition).toModule)
    (hD₃ : IsInvertibleSurface D₃)
    {S₁ S₂ : Subgroup (pauliGroup (⟨1, fun _ ↦ b⟩ : MTCDecomposition).quditDims)}
    (hS₁ : IsStabilizerSubgroup _ S₁)
    (hSab₁ : stabilizerAbelianSubgroup _ S₁ =
      codeMapSubgroup ⟨1, fun _ ↦ b⟩ (fuseSurface (orbifoldSubgroup D₂) (orbifoldSubgroup D₃)))
    (hS₂ : IsStabilizerSubgroup _ S₂) (hSab₂ : stabilizerAbelianSubgroup _ S₂ =
      codeMapSubgroup ⟨1, fun _ ↦ b⟩ (orbifoldSubgroup D₂)) :
    CodeEquivalent (⟨1, fun _ ↦ b⟩ : MTCDecomposition).quditDims S₁ S₂ := by
  cases b with
  | dyadicE _ | dyadicF _ => exact absurd hb id
  | dyadicA _ | dyadicB _ | dyadicC _ | dyadicD _ =>
    exact codeEquivalent_fuseSurface_invertible_of_primeCyclic hb (by simp) D₂ D₃ hD₃ hS₁ hSab₁
      hS₂ hSab₂
  | odd p r hp_odd θ hθ =>
    have : NeZero p := ⟨hp_odd.pos.ne'⟩
    let b := PrimeBlock.odd p r hp_odd θ hθ; let β : MTCDecomposition := ⟨1, fun _ ↦ b⟩
    have hD₃' := hD₃; rw [isInvertibleSurface_iff_exists] at hD₃; obtain ⟨φ, hφ⟩ := hD₃
    obtain ⟨hmul, _, _, hcsq⟩ :=
      cyclic_isometry_mul_and_sq_dvd β.isNondegenerate (fin1ModEquiv hb) φ
    obtain ⟨u, hu2, hcu, hcu1⟩ :=
      exists_odd_sq_one_idempotent (hp_odd.pow (n := r + 1))
        (fin1ModEquiv hb (φ ((fin1ModEquiv hb).symm 1))) hcsq
    obtain ⟨U, hU⟩ := exists_generalizedFourGateUnitary _ (fin1UnitL hb) hu2
    refine codeEquivalent_fuseSurface_of_cyclic_helper b hb D₂ D₃ hD₃' hS₁ hSab₁ hS₂ hSab₂
      ⟨U, fun x y hxy ↦ ?_⟩
    have hyx : (y, x) ∈ orbifoldSubgroup D₂ := by
      rwa [← (isSelfDualSurface_iff D₂).mp (isSelfDualSurface_of_fin1_cyclic hb D₂),
        orbifoldSubgroup_dualGauging, mem_dualSubgroup_iff]
    let p' : β.toModule := (1 - u).val • x + u.val • y
    let q' : β.toModule := (1 - u).val • y + u.val • x
    refine ⟨p', φ q', (mem_fuseSurface_iff _ _ _).mpr
      ⟨q', add_mem (nsmul_mem hxy (1 - u).val) (nsmul_mem hyx u.val), (hφ q' (φ q')).mpr rfl⟩, ?_⟩
    have hφq' : fin1ModEquiv hb (φ q') = (1 - u) * fin1ModEquiv hb y - u * fin1ModEquiv hb x := by
      rw [hmul]; simp only [q', map_add, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
      linear_combination (fin1ModEquiv hb y) * hcu1 + (fin1ModEquiv hb x) * hcu
    rw [hU, hφq']; simp [p', map_add, map_nsmul, nsmul_eq_mul]

/-- **Conjecture (L1685, bullet 2)**: for any decomposition with fusion group
`∏ a, (ZMod (d₀ a))^(n a)` with pairwise coprime `d₀ a`, two self-dual surfaces `D₁, D₂` related
by fusion with an invertible surface `D₃` yield Clifford-equivalent stabilizer codes. -/
def NoninvertibleFusionCodeEquivConjecture : Prop :=
  ∀ (β : MTCDecomposition) (κ : Type) [Fintype κ] [DecidableEq κ] (n d₀ : κ → ℕ)
    [∀ a, NeZero (d₀ a)] (eIdx : β.quditIdx ≃ Σ a : κ, Fin (n a)),
    (∀ j, β.quditDims j = d₀ (eIdx j).1) → Pairwise (fun a b ↦ Nat.Coprime (d₀ a) (d₀ b)) →
    ∀ {D₁ D₂ D₃ : HigherGauging β.toModule}, IsSelfDualSurface D₁ → IsSelfDualSurface D₂ →
    IsInvertibleSurface D₃ → orbifoldSubgroup D₁ = fuseSurface (orbifoldSubgroup D₂)
    (orbifoldSubgroup D₃) → ∀ {S₁ S₂ : Subgroup (pauliGroup β.quditDims)},
    IsStabilizerSubgroup β.quditDims S₁ → stabilizerAbelianSubgroup β.quditDims S₁ =
    codeMapSubgroup β (orbifoldSubgroup D₁) → IsStabilizerSubgroup β.quditDims S₂ →
    stabilizerAbelianSubgroup β.quditDims S₂ = codeMapSubgroup β (orbifoldSubgroup D₂) →
    CodeEquivalent β.quditDims S₁ S₂

theorem noninvertibleFusionCodeEquivConjecture_def :
    NoninvertibleFusionCodeEquivConjecture = (∀ (β : MTCDecomposition) (κ : Type) [Fintype κ]
      [DecidableEq κ] (n d₀ : κ → ℕ) [∀ a, NeZero (d₀ a)] (eIdx : β.quditIdx ≃ Σ a : κ, Fin (n a)),
      (∀ j, β.quditDims j = d₀ (eIdx j).1) → Pairwise (fun a b ↦ Nat.Coprime (d₀ a) (d₀ b)) →
      ∀ {D₁ D₂ D₃ : HigherGauging β.toModule}, IsSelfDualSurface D₁ → IsSelfDualSurface D₂ →
      IsInvertibleSurface D₃ → orbifoldSubgroup D₁ = fuseSurface (orbifoldSubgroup D₂)
      (orbifoldSubgroup D₃) → ∀ {S₁ S₂ : Subgroup (pauliGroup β.quditDims)},
      IsStabilizerSubgroup β.quditDims S₁ → stabilizerAbelianSubgroup β.quditDims S₁ =
      codeMapSubgroup β (orbifoldSubgroup D₁) → IsStabilizerSubgroup β.quditDims S₂ →
      stabilizerAbelianSubgroup β.quditDims S₂ = codeMapSubgroup β (orbifoldSubgroup D₂) →
      CodeEquivalent β.quditDims S₁ S₂) := by rfl

@[simp]
theorem noninvertibleFusionCodeEquivConjecture_iff :
    NoninvertibleFusionCodeEquivConjecture ↔ ∀ (β : MTCDecomposition) (κ : Type) [Fintype κ]
      [DecidableEq κ] (n d₀ : κ → ℕ) [∀ a, NeZero (d₀ a)] (eIdx : β.quditIdx ≃ Σ a : κ, Fin (n a)),
      (∀ j, β.quditDims j = d₀ (eIdx j).1) → Pairwise (fun a b ↦ Nat.Coprime (d₀ a) (d₀ b)) →
      ∀ {D₁ D₂ D₃ : HigherGauging β.toModule}, IsSelfDualSurface D₁ → IsSelfDualSurface D₂ →
      IsInvertibleSurface D₃ → orbifoldSubgroup D₁ = fuseSurface (orbifoldSubgroup D₂)
      (orbifoldSubgroup D₃) → ∀ {S₁ S₂ : Subgroup (pauliGroup β.quditDims)},
      IsStabilizerSubgroup β.quditDims S₁ → stabilizerAbelianSubgroup β.quditDims S₁ =
      codeMapSubgroup β (orbifoldSubgroup D₁) → IsStabilizerSubgroup β.quditDims S₂ →
      stabilizerAbelianSubgroup β.quditDims S₂ = codeMapSubgroup β (orbifoldSubgroup D₂) →
      CodeEquivalent β.quditDims S₁ S₂ := by rfl

end Footnote15

end Papers.arxiv_2311_13680
