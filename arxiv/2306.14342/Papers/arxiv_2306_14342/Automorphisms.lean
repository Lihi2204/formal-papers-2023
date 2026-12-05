module

public import «Papers».arxiv_2306_14342.DefiningSet
public import «Papers».arxiv_2306_14342.PlotkinSelfDual

import Mathlib.Data.ZMod.QuotientRing

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Chen, "New Euclidean and Hermitian
   Self-Dual Cyclic Codes with Square-Root-Like Minimum Distances", arXiv:2306.14342 (v1),
   https://arxiv.org/abs/2306.14342. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.14342/README.md.
-/

/-!
# Automorphism Subgroups and Permutation Transfer for Plotkin Cyclic Codes

This module formalizes the automorphism-group structure and permutation-equivalence transfer
properties for Section 4 of Hao Chen, *"New Euclidean and Hermitian Self-Dual Cyclic Codes with
Square-Root-Like Minimum Distances"* (`arXiv:2306.14342v1`):

1. Transfer of Euclidean self-duality (`isSelfDual_of_isPermutationEquivalent`), Hermitian
   self-duality (`isHermitianSelfDual_of_isPermutationEquivalent`), and coordinate permutation
   automorphism groups (`permutationAutMulEquivOfPerm`, `cyclicCode_cyclicSubgroupHom`) across
   coordinate permutations.
2. Unconditional $\mathbb{Z}_2 \times \mathbb{Z}_{n_0}$ (and $\mathbb{Z}_{2n_0}$ when $n_0$ is
   odd) permutation automorphism subgroups of `plotkinCode C C'` over any field $F$
   (`plotkinAutSubgroupHom`, `plotkinCyclicSubgroupHom`).
3. Conditional $\mathbb{Z}_{n_0} \times \mathbb{Z}_{n_0}$ automorphism subgroup via independent
   block shifts (`plotkinProdCycleSubgroupHom`) under the exact shift-difference criterion
   `∀ u ∈ C, cyclicShift F n₀ u - u ∈ C'`, together with `leftBlockShiftPerm_mem_permutationAut_iff`
   and `leftBlockShiftPerm_not_mem_permutationAut_of_not_mem`.
-/

public section

namespace Papers.arxiv_2306_14342

open Finset Module Polynomial TauCeti

/-! ### Permutation-equivalence transfer and cyclic automorphism subgroups -/

section PermutationEquivTransfer

/-- Coordinate permutation preserves the Euclidean inner product on `Fin n → R`. -/
theorem dotProduct_funCongrLeft {R ι κ : Type*} [CommSemiring R] [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (x y : ι → R) :
    LinearEquiv.funCongrLeft R R e.symm x ⬝ᵥ LinearEquiv.funCongrLeft R R e.symm y = x ⬝ᵥ y := by
  simp only [dotProduct, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  exact Fintype.sum_equiv e.symm _ (fun i ↦ x i * y i) fun _ ↦ rfl

/-- Coordinate permutation preserves the Hermitian inner product on `ι → F`. -/
theorem hermitianInner_funCongrLeft {F ι κ : Type*} [CommSemiring F] [Fintype ι] [Fintype κ]
    (q : ℕ) (e : ι ≃ κ) (x y : ι → F) :
    CodingTheory.hermitianInner q (LinearEquiv.funCongrLeft F F e.symm x)
        (LinearEquiv.funCongrLeft F F e.symm y) =
      CodingTheory.hermitianInner q x y := by
  simp only [CodingTheory.hermitianInner_def, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply]
  exact Fintype.sum_equiv e.symm _ (fun i ↦ x i ^ q * y i) fun _ ↦ rfl

/-- Euclidean self-duality is invariant under `IsPermutationEquivalent`. -/
theorem isSelfDual_of_isPermutationEquivalent {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ]
    {C : LinearCode F ι} {D : LinearCode F κ} (hCD : IsPermutationEquivalent C D)
    (hC : C.IsSelfDual) : D.IsSelfDual := by
  obtain ⟨e, hmap⟩ := isPermutationEquivalent_iff.mp hCD
  rw [Submodule.isSelfDual_iff_isSelfOrthogonal_and_two_mul_finrank_eq] at hC ⊢
  refine ⟨?_, ?_⟩
  · rw [Submodule.isSelfOrthogonal_iff]
    rintro x hx y hy
    rw [← hmap, Submodule.mem_map] at hx hy
    rcases hx with ⟨u, hu, rfl⟩
    rcases hy with ⟨v, hv, rfl⟩
    change LinearEquiv.funCongrLeft F F e.symm u ⬝ᵥ
      LinearEquiv.funCongrLeft F F e.symm v = 0
    rw [dotProduct_funCongrLeft]
    exact Submodule.isSelfOrthogonal_iff.mp hC.1 u hu v hv
  · rw [← hmap, LinearEquiv.finrank_map_eq, hC.2, Fintype.card_congr e]

/-- Hermitian self-duality is invariant under `IsPermutationEquivalent`. -/
theorem isHermitianSelfDual_of_isPermutationEquivalent {F ι κ : Type*} [Field F] [Finite F]
    [Fintype ι] [Fintype κ] {q : ℕ} (hq : Nat.card F = q ^ 2)
    {C : LinearCode F ι} {D : LinearCode F κ} (hCD : IsPermutationEquivalent C D)
    (hC : C.IsHermitianSelfDual q hq) : D.IsHermitianSelfDual q hq := by
  obtain ⟨e, hmap⟩ := isPermutationEquivalent_iff.mp hCD
  rw [Submodule.isHermitianSelfDual_iff_isHermitianSelfOrthogonal_and_two_mul_finrank_eq hq] at hC ⊢
  refine ⟨?_, ?_⟩
  · rw [Submodule.isHermitianSelfOrthogonal_iff hq]
    rintro x hx y hy
    rw [← hmap, Submodule.mem_map] at hx hy
    rcases hx with ⟨u, hu, rfl⟩
    rcases hy with ⟨v, hv, rfl⟩
    change CodingTheory.hermitianInner q (LinearEquiv.funCongrLeft F F e.symm u)
      (LinearEquiv.funCongrLeft F F e.symm v) = 0
    rw [hermitianInner_funCongrLeft]
    exact (Submodule.isHermitianSelfOrthogonal_iff hq).mp hC.1 u hu v hv
  · rw [← hmap, LinearEquiv.finrank_map_eq, hC.2, Fintype.card_congr e]

/-- Conjugating `permutationAut C` by a coordinate permutation `e : ι ≃ κ` mapping `C` onto `D`
gives a group isomorphism `permutationAut C ≃* permutationAut D`. -/
def permutationAutMulEquivOfPerm {R ι κ : Type*} [CommSemiring R]
    {C : Submodule R (ι → R)} {D : Submodule R (κ → R)} (e : ι ≃ κ)
    (hmap : C.map (LinearEquiv.funCongrLeft R R e.symm : (ι → R) →ₗ[R] (κ → R)) = D) :
    permutationAut C ≃* permutationAut D :=
  let φ : (ι → R) ≃ₗ[R] (κ → R) := LinearEquiv.funCongrLeft R R e.symm
  { toFun := fun g ↦
      ⟨φ.symm.trans ((g : (ι → R) ≃ₗ[R] (ι → R)).trans φ), by
        rw [mem_permutationAut]
        have hg_mem := mem_permutationAut.mp g.2
        obtain ⟨π, hπ⟩ := mem_permutationGroup.mp hg_mem.1
        refine ⟨mem_permutationGroup.mpr ⟨e.symm.trans (π.trans e), ?_⟩, ?_⟩
        · ext w k
          have hπ' := LinearEquiv.ext_iff.mp hπ
          change LinearEquiv.funCongrLeft R R (e.symm.trans (π.trans e)).symm w k =
            φ ((g : (ι → R) ≃ₗ[R] (ι → R)) (φ.symm w)) k
          have h1 : LinearEquiv.funCongrLeft R R (e.symm.trans (π.trans e)).symm w k =
              w (e (π.symm (e.symm k))) := by
            simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
          have h2 : φ ((g : (ι → R) ≃ₗ[R] (ι → R)) (φ.symm w)) k =
              (g : (ι → R) ≃ₗ[R] (ι → R)) ((LinearMap.funLeft R R e) w) (e.symm k) := by
            simp [φ, LinearEquiv.funCongrLeft_apply]
          rw [h1, h2, ← hπ', LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
            LinearMap.funLeft_apply]
        · have hgC : C.map ((g : (ι → R) ≃ₗ[R] (ι → R)) : (ι → R) →ₗ[R] (ι → R)) = C :=
            hg_mem.2
          rw [LinearEquiv.coe_trans, LinearEquiv.coe_trans, Submodule.map_comp,
            Submodule.map_comp, ← hmap]
          have hsym : (C.map (φ : (ι → R) →ₗ[R] (κ → R))).map
              (φ.symm : (κ → R) →ₗ[R] (ι → R)) = C := by
            rw [← Submodule.map_comp]
            have hid : (φ.symm : (κ → R) →ₗ[R] (ι → R)).comp
                (φ : (ι → R) →ₗ[R] (κ → R)) = LinearMap.id := by
              ext u i
              simp [φ, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
            rw [hid, Submodule.map_id]
          rw [hsym, hgC]⟩
    invFun := fun h ↦
      ⟨φ.trans ((h : (κ → R) ≃ₗ[R] (κ → R)).trans φ.symm), by
        rw [mem_permutationAut]
        have hh_mem := mem_permutationAut.mp h.2
        obtain ⟨σ, hσ⟩ := mem_permutationGroup.mp hh_mem.1
        refine ⟨mem_permutationGroup.mpr ⟨e.trans (σ.trans e.symm), ?_⟩, ?_⟩
        · ext w i
          have hσ' := LinearEquiv.ext_iff.mp hσ
          change LinearEquiv.funCongrLeft R R (e.trans (σ.trans e.symm)).symm w i =
            φ.symm ((h : (κ → R) ≃ₗ[R] (κ → R)) (φ w)) i
          have h1 : LinearEquiv.funCongrLeft R R (e.trans (σ.trans e.symm)).symm w i =
              w (e.symm (σ.symm (e i))) := by
            simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
          have h2 : φ.symm ((h : (κ → R) ≃ₗ[R] (κ → R)) (φ w)) i =
              (h : (κ → R) ≃ₗ[R] (κ → R)) ((LinearMap.funLeft R R e.symm) w) (e i) := by
            simp [φ, LinearEquiv.funCongrLeft_apply]
          rw [h1, h2, ← hσ', LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
            LinearMap.funLeft_apply]
        · have hhD : D.map ((h : (κ → R) ≃ₗ[R] (κ → R)) : (κ → R) →ₗ[R] (κ → R)) = D :=
            hh_mem.2
          rw [LinearEquiv.coe_trans, LinearEquiv.coe_trans, Submodule.map_comp,
            Submodule.map_comp, hmap, hhD, ← hmap, ← Submodule.map_comp]
          have hid : (φ.symm : (κ → R) →ₗ[R] (ι → R)).comp
              (φ : (ι → R) →ₗ[R] (κ → R)) = LinearMap.id := by
            ext u i
            simp [φ, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
          rw [hid, Submodule.map_id]⟩
    left_inv := fun g ↦ by
      apply Subtype.ext
      apply LinearEquiv.ext
      intro w
      change φ.symm (φ ((g : (ι → R) ≃ₗ[R] (ι → R)) (φ.symm (φ w)))) =
        (g : (ι → R) ≃ₗ[R] (ι → R)) w
      rw [LinearEquiv.symm_apply_apply φ, LinearEquiv.symm_apply_apply φ]
    right_inv := fun h ↦ by
      apply Subtype.ext
      apply LinearEquiv.ext
      intro w
      change φ (φ.symm ((h : (κ → R) ≃ₗ[R] (κ → R)) (φ (φ.symm w)))) =
        (h : (κ → R) ≃ₗ[R] (κ → R)) w
      rw [LinearEquiv.apply_symm_apply φ, LinearEquiv.apply_symm_apply φ]
    map_mul' := fun g₁ g₂ ↦ by
      apply Subtype.ext
      apply LinearEquiv.ext
      intro w
      simp only [Subgroup.coe_mul, mul_apply_eq_comp, LinearEquiv.trans_apply,
        LinearEquiv.symm_apply_apply] }

/-- Transfer an injective group homomorphism into `permutationAut C` across
`IsPermutationEquivalent C D`. -/
theorem exists_injective_hom_of_isPermutationEquivalent {R ι κ G : Type*} [CommSemiring R]
    [Group G] {C : Submodule R (ι → R)} {D : Submodule R (κ → R)}
    (hCD : IsPermutationEquivalent C D)
    (hφ : ∃ φ : G →* permutationAut C, Function.Injective φ) :
    ∃ ψ : G →* permutationAut D, Function.Injective ψ := by
  obtain ⟨e, hmap⟩ := isPermutationEquivalent_iff.mp hCD
  obtain ⟨φ, hinj⟩ := hφ
  let eAut := permutationAutMulEquivOfPerm e hmap
  exact ⟨eAut.toMonoidHom.comp φ, eAut.injective.comp hinj⟩

/-- Any cyclic code `C` of length `n ≠ 0` admits a group homomorphism from `Multiplicative (ZMod n)`
into `permutationAut C` generated by `cyclicShiftEquiv R n`. -/
def cyclicCode_cyclicSubgroupHom {R : Type*} [CommSemiring R] {n : ℕ} [NeZero n]
    {C : LinearCode R (Fin n)} (hC : IsCyclicCode C) :
    Multiplicative (ZMod n) →* permutationAut C where
  toFun k :=
    ⟨(cyclicShiftEquiv R n) ^ k.toAdd.val,
      Subgroup.pow_mem (permutationAut C) (isCyclicCode_iff_mem_permutationAut.mp hC) _⟩
  map_one' := by ext w i; simp
  map_mul' x y := by
    ext w i
    have hpow : (cyclicShiftEquiv R n) ^ (x.toAdd + y.toAdd).val =
        (cyclicShiftEquiv R n) ^ x.toAdd.val * (cyclicShiftEquiv R n) ^ y.toAdd.val := by
      rw [ZMod.val_add]
      have hdiv : (cyclicShiftEquiv R n) ^ (x.toAdd.val + y.toAdd.val) =
          (cyclicShiftEquiv R n) ^ ((x.toAdd.val + y.toAdd.val) % n) := by
        conv_lhs => rw [← Nat.mod_add_div (x.toAdd.val + y.toAdd.val) n]
        rw [pow_add, pow_mul, cyclicShiftEquiv_pow_self, one_pow, mul_one]
      rw [← hdiv, pow_add]
    change ((cyclicShiftEquiv R n) ^ (x.toAdd + y.toAdd).val) w i =
      ((cyclicShiftEquiv R n) ^ x.toAdd.val) (((cyclicShiftEquiv R n) ^ y.toAdd.val) w) i
    rw [hpow, mul_apply_eq_comp]

/-- `cyclicCode_cyclicSubgroupHom` is injective whenever `R` is nontrivial. -/
theorem injective_cyclicCode_cyclicSubgroupHom {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} [NeZero n] {C : LinearCode R (Fin n)} (hC : IsCyclicCode C) :
    Function.Injective (cyclicCode_cyclicSubgroupHom hC) := by
  rw [injective_iff_map_eq_one]
  intro k hk
  let i0 : Fin n := ⟨0, NeZero.pos n⟩
  let ik : Fin n := ⟨k.toAdd.val, k.toAdd.val_lt⟩
  let e₀ : Fin n → R := Pi.single i0 1
  have h0 : ((cyclicShiftEquiv R n) ^ k.toAdd.val) e₀ ik = e₀ ik := by
    have hhk := congrArg (fun g : permutationAut C ↦
      (g : (Fin n → R) ≃ₗ[R] (Fin n → R)) e₀ ik) hk
    simpa [cyclicCode_cyclicSubgroupHom] using hhk
  have hlhs : ((cyclicShiftEquiv R n) ^ k.toAdd.val) e₀ ik = 1 := by
    have hpow_single : ∀ t : ℕ, ∀ ht : t < n,
        ((cyclicShiftEquiv R n) ^ t) e₀ ⟨t, ht⟩ = 1 := fun t ht ↦ by
      induction t with
      | zero => simp [e₀, i0]
      | succ t ih =>
        rw [pow_succ', mul_apply_eq_comp, cyclicShiftEquiv_apply]
        have hsymm : (cyclicShiftPerm n).symm ⟨t + 1, ht⟩ = ⟨t, by omega⟩ := by
          refine Fin.ext ?_
          rw [cyclicShiftPerm_symm_apply_val]
          have h1 : t + 1 + (n - 1) = t + n := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hsymm]
        exact ih (by omega)
    exact hpow_single k.toAdd.val k.toAdd.val_lt
  rw [hlhs] at h0
  by_contra hk1
  have hval0 : k.toAdd.val ≠ 0 := fun hv ↦ hk1 (by
    apply Multiplicative.toAdd.injective
    exact ZMod.val_injective n (by simp [hv]))
  have hne : ik ≠ i0 := fun h ↦ hval0 (congrArg Fin.val h)
  dsimp only [e₀] at h0
  rw [Pi.single_eq_of_ne hne] at h0
  exact one_ne_zero h0

end PermutationEquivTransfer

/-! ### Automorphism subgroups of Plotkin cyclic codes -/

section AutomorphismSubgroup

private lemma cyclicShiftPerm_pow_succ_apply {n₀ : ℕ} (k : ℕ) (j : Fin n₀) :
    cyclicShiftPerm n₀ (((cyclicShiftPerm n₀) ^ k) j) = ((cyclicShiftPerm n₀) ^ (k + 1)) j := by
  rw [pow_succ', Equiv.Perm.mul_apply]

/-- The half-swap permutation on `Fin (2 * n₀)` exchanging `Sum.inl j` and `Sum.inr j`. -/
def halfSwapPerm (n₀ : ℕ) : Equiv.Perm (Fin (2 * n₀)) :=
  (finSumEquivFinTwoMul n₀).symm.trans
    ((Equiv.sumComm (Fin n₀) (Fin n₀)).trans (finSumEquivFinTwoMul n₀))

/-- `halfSwapPerm n₀` is an involution. -/
@[simp]
theorem halfSwapPerm_self_apply (n₀ : ℕ) (i : Fin (2 * n₀)) :
    halfSwapPerm n₀ (halfSwapPerm n₀ i) = i := by
  dsimp [halfSwapPerm]
  simp

/-- `halfSwapPerm n₀` squares to `1`. -/
@[simp]
theorem halfSwapPerm_sq (n₀ : ℕ) : (halfSwapPerm n₀) ^ 2 = 1 := by
  ext i
  simp [sq]

/-- Applying `halfSwapPerm n₀` to `plotkinWord u v` swaps the two length-$n_0$ halves. -/
theorem plotkinWord_halfSwapPerm {R : Type*} [Ring R] {n₀ : ℕ} (u v : Fin n₀ → R) :
    LinearEquiv.funCongrLeft R R (halfSwapPerm n₀).symm (plotkinWord u v) =
      plotkinWord (u + v) (-v) := by
  ext i
  obtain ⟨j | j, rfl⟩ := (finSumEquivFinTwoMul n₀).surjective i
  · change plotkinWord u v (halfSwapPerm n₀ (finSumEquivFinTwoMul n₀ (Sum.inl j))) = _
    have hswap : halfSwapPerm n₀ (finSumEquivFinTwoMul n₀ (Sum.inl j)) =
        finSumEquivFinTwoMul n₀ (Sum.inr j) := by
      dsimp [halfSwapPerm]
      simp
    rw [hswap, plotkinWord_inr, plotkinWord_inl, Pi.add_apply]
  · change plotkinWord u v (halfSwapPerm n₀ (finSumEquivFinTwoMul n₀ (Sum.inr j))) = _
    have hswap : halfSwapPerm n₀ (finSumEquivFinTwoMul n₀ (Sum.inr j)) =
        finSumEquivFinTwoMul n₀ (Sum.inl j) := by
      dsimp [halfSwapPerm]
      simp
    rw [hswap, plotkinWord_inl, plotkinWord_inr, Pi.add_apply, Pi.neg_apply]
    abel

/-- The diagonal cyclic shift permutation on `Fin (2 * n₀)` shifting each half by
`cyclicShiftPerm n₀`. -/
def diagCyclicShiftPerm (n₀ : ℕ) : Equiv.Perm (Fin (2 * n₀)) :=
  (finSumEquivFinTwoMul n₀).symm.trans
    ((Equiv.sumCongr (cyclicShiftPerm n₀) (cyclicShiftPerm n₀)).trans (finSumEquivFinTwoMul n₀))

/-- `diagCyclicShiftPerm n₀` has $n_0$-th power equal to `1`. -/
@[simp]
theorem diagCyclicShiftPerm_pow_self (n₀ : ℕ) : (diagCyclicShiftPerm n₀) ^ n₀ = 1 := by
  ext i
  obtain ⟨j | j, rfl⟩ := (finSumEquivFinTwoMul n₀).surjective i
  · have hpow : ∀ k : ℕ, ((diagCyclicShiftPerm n₀) ^ k) (finSumEquivFinTwoMul n₀ (Sum.inl j)) =
        finSumEquivFinTwoMul n₀ (Sum.inl (((cyclicShiftPerm n₀) ^ k) j)) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        dsimp [diagCyclicShiftPerm]
        simp [cyclicShiftPerm_pow_succ_apply]
    rw [hpow n₀, cyclicShiftPerm_pow_self, Equiv.Perm.one_apply, Equiv.Perm.one_apply]
  · have hpow : ∀ k : ℕ, ((diagCyclicShiftPerm n₀) ^ k) (finSumEquivFinTwoMul n₀ (Sum.inr j)) =
        finSumEquivFinTwoMul n₀ (Sum.inr (((cyclicShiftPerm n₀) ^ k) j)) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        dsimp [diagCyclicShiftPerm]
        simp [cyclicShiftPerm_pow_succ_apply]
    rw [hpow n₀, cyclicShiftPerm_pow_self, Equiv.Perm.one_apply, Equiv.Perm.one_apply]

/-- `halfSwapPerm n₀` and `diagCyclicShiftPerm n₀` commute. -/
theorem commute_halfSwapPerm_diagCyclicShiftPerm (n₀ : ℕ) :
    Commute (halfSwapPerm n₀) (diagCyclicShiftPerm n₀) := by
  ext i
  obtain ⟨j | j, rfl⟩ := (finSumEquivFinTwoMul n₀).surjective i <;>
    dsimp [halfSwapPerm, diagCyclicShiftPerm] <;> simp

/-- Applying `diagCyclicShiftPerm n₀` to `plotkinWord u v` shifts both `u` and `v`. -/
theorem plotkinWord_diagCyclicShiftPerm {R : Type*} [Ring R] {n₀ : ℕ} (u v : Fin n₀ → R) :
    LinearEquiv.funCongrLeft R R (diagCyclicShiftPerm n₀).symm (plotkinWord u v) =
      plotkinWord (cyclicShift R n₀ u) (cyclicShift R n₀ v) := by
  ext i
  obtain ⟨j | j, rfl⟩ := (finSumEquivFinTwoMul n₀).surjective i
  · change plotkinWord u v ((diagCyclicShiftPerm n₀).symm (finSumEquivFinTwoMul n₀ (Sum.inl j))) =
      _
    have hdiag : (diagCyclicShiftPerm n₀).symm (finSumEquivFinTwoMul n₀ (Sum.inl j)) =
        finSumEquivFinTwoMul n₀ (Sum.inl ((cyclicShiftPerm n₀).symm j)) := by
      dsimp [diagCyclicShiftPerm]
      simp
    rw [hdiag, plotkinWord_inl, plotkinWord_inl, cyclicShift_apply]
  · change plotkinWord u v ((diagCyclicShiftPerm n₀).symm (finSumEquivFinTwoMul n₀ (Sum.inr j))) =
      _
    have hdiag : (diagCyclicShiftPerm n₀).symm (finSumEquivFinTwoMul n₀ (Sum.inr j)) =
        finSumEquivFinTwoMul n₀ (Sum.inr ((cyclicShiftPerm n₀).symm j)) := by
      dsimp [diagCyclicShiftPerm]
      simp
    rw [hdiag, plotkinWord_inr, plotkinWord_inr, cyclicShift_apply, cyclicShift_apply]

/-- Over any field $F$, for any cyclic code ${\bf C} \subseteq F^{n_0}$ and subcode
${\bf C}' \subseteq {\bf C}$, `halfSwapPerm n₀` lies in `permutationAut (plotkinCode C C')`. -/
theorem halfSwapPerm_mem_permutationAut {F : Type*} [Field F] {n₀ : ℕ}
    {C C' : LinearCode F (Fin n₀)} (hsub : C' ≤ C) :
    LinearEquiv.funCongrLeft F F (halfSwapPerm n₀).symm ∈ permutationAut (plotkinCode C C') := by
  rw [mem_permutationAut]
  refine ⟨funCongrLeft_mem_permutationGroup (halfSwapPerm n₀), ?_⟩
  refine Submodule.eq_of_le_of_finrank_eq ?_ (LinearEquiv.finrank_map_eq _ _)
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_plotkinCode_iff.mp hw
  change LinearEquiv.funCongrLeft F F (halfSwapPerm n₀).symm (plotkinWord u v) ∈ plotkinCode C C'
  rw [plotkinWord_halfSwapPerm]
  exact plotkinWord_mem_plotkinCode (C.add_mem hu (hsub hv)) (C'.neg_mem hv)

/-- Over any field $F$, for two cyclic codes ${\bf C}, {\bf C}' \subseteq F^{n_0}$,
`diagCyclicShiftPerm n₀` lies in `permutationAut (plotkinCode C C')`. -/
theorem diagCyclicShiftPerm_mem_permutationAut {F : Type*} [Field F] {n₀ : ℕ}
    {C C' : LinearCode F (Fin n₀)} (hC : IsCyclicCode C) (hC' : IsCyclicCode C') :
    LinearEquiv.funCongrLeft F F (diagCyclicShiftPerm n₀).symm ∈
      permutationAut (plotkinCode C C') := by
  rw [mem_permutationAut]
  refine ⟨funCongrLeft_mem_permutationGroup (diagCyclicShiftPerm n₀), ?_⟩
  refine Submodule.eq_of_le_of_finrank_eq ?_ (LinearEquiv.finrank_map_eq _ _)
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_plotkinCode_iff.mp hw
  change LinearEquiv.funCongrLeft F F (diagCyclicShiftPerm n₀).symm (plotkinWord u v) ∈
    plotkinCode C C'
  rw [plotkinWord_diagCyclicShiftPerm]
  exact plotkinWord_mem_plotkinCode (hC u hu) (hC' v hv)

private lemma funCongrLeft_symm_mul_eq {R ι : Type*} [Ring R] (π₁ π₂ : Equiv.Perm ι) :
    LinearEquiv.funCongrLeft R R (π₁ * π₂).symm =
      LinearEquiv.funCongrLeft R R π₁.symm * LinearEquiv.funCongrLeft R R π₂.symm := by
  ext w i
  simp only [mul_apply_eq_comp, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  rw [← Equiv.Perm.inv_def, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.inv_def,
    Equiv.Perm.inv_def]

private lemma funCongrLeft_symm_pow_eq {R ι : Type*} [Ring R] (π : Equiv.Perm ι) (k : ℕ) :
    LinearEquiv.funCongrLeft R R (π ^ k).symm = (LinearEquiv.funCongrLeft R R π.symm) ^ k := by
  induction k with
  | zero => ext w i; simp [Equiv.Perm.one_def]
  | succ k ih => rw [pow_succ, pow_succ, funCongrLeft_symm_mul_eq, ih]

/-- **Injective $\mathbb{Z}_2 \times \mathbb{Z}_{n_0}$ subgroup in `permutationAut`**
(`main.tex:156`):
over any field $F$, for any cyclic code ${\bf C} \subseteq F^{n_0}$ ($n_0 \ge 1$) and cyclic
subcode ${\bf C}' \subseteq {\bf C}$, the permutation automorphism group of `plotkinCode C C'`
contains an isomorphic copy of
$\mathrm{Multiplicative}(\mathbb{Z}_2) \times \mathrm{Multiplicative}(\mathbb{Z}_{n_0})$. -/
def plotkinAutSubgroupHom {F : Type*} [Field F] {n₀ : ℕ} [NeZero n₀]
    {C C' : LinearCode F (Fin n₀)} (hC : IsCyclicCode C) (hC' : IsCyclicCode C') (hsub : C' ≤ C) :
    Multiplicative (ZMod 2) × Multiplicative (ZMod n₀) →* permutationAut (plotkinCode C C') where
  toFun ab :=
    ⟨LinearEquiv.funCongrLeft F F
        (((halfSwapPerm n₀) ^ ab.1.toAdd.val * (diagCyclicShiftPerm n₀) ^ ab.2.toAdd.val).symm),
      by
        have hmem1 : LinearEquiv.funCongrLeft F F (halfSwapPerm n₀).symm ∈
            permutationAut (plotkinCode C C') := halfSwapPerm_mem_permutationAut hsub
        have hmem2 : LinearEquiv.funCongrLeft F F (diagCyclicShiftPerm n₀).symm ∈
            permutationAut (plotkinCode C C') := diagCyclicShiftPerm_mem_permutationAut hC hC'
        rw [funCongrLeft_symm_mul_eq, funCongrLeft_symm_pow_eq, funCongrLeft_symm_pow_eq]
        exact Subgroup.mul_mem (permutationAut (plotkinCode C C'))
          (Subgroup.pow_mem _ hmem1 _) (Subgroup.pow_mem _ hmem2 _)⟩
  map_one' := by
    ext w i
    change LinearEquiv.funCongrLeft F F
      (((halfSwapPerm n₀) ^ (1 : Multiplicative (ZMod 2)).toAdd.val *
        (diagCyclicShiftPerm n₀) ^ (1 : Multiplicative (ZMod n₀)).toAdd.val).symm) w i = w i
    simp only [toAdd_one, ZMod.val_zero, pow_zero, mul_one, LinearEquiv.funCongrLeft_apply,
      LinearMap.funLeft_apply]
    rfl
  map_mul' x y := by
    ext w i
    have h1 : (halfSwapPerm n₀) ^ (x.1.toAdd + y.1.toAdd).val =
        (halfSwapPerm n₀) ^ x.1.toAdd.val * (halfSwapPerm n₀) ^ y.1.toAdd.val := by
      rw [ZMod.val_add]
      have hdiv : (halfSwapPerm n₀) ^ (x.1.toAdd.val + y.1.toAdd.val) =
          (halfSwapPerm n₀) ^ ((x.1.toAdd.val + y.1.toAdd.val) % 2) := by
        conv_lhs => rw [← Nat.mod_add_div (x.1.toAdd.val + y.1.toAdd.val) 2]
        rw [pow_add, pow_mul, halfSwapPerm_sq, one_pow, mul_one]
      rw [← hdiv, pow_add]
    have h2 : (diagCyclicShiftPerm n₀) ^ (x.2.toAdd + y.2.toAdd).val =
        (diagCyclicShiftPerm n₀) ^ x.2.toAdd.val * (diagCyclicShiftPerm n₀) ^ y.2.toAdd.val := by
      rw [ZMod.val_add]
      have hdiv : (diagCyclicShiftPerm n₀) ^ (x.2.toAdd.val + y.2.toAdd.val) =
          (diagCyclicShiftPerm n₀) ^ ((x.2.toAdd.val + y.2.toAdd.val) % n₀) := by
        conv_lhs => rw [← Nat.mod_add_div (x.2.toAdd.val + y.2.toAdd.val) n₀]
        rw [pow_add, pow_mul, diagCyclicShiftPerm_pow_self, one_pow, mul_one]
      rw [← hdiv, pow_add]
    have hcomm : Commute ((halfSwapPerm n₀) ^ y.1.toAdd.val)
        ((diagCyclicShiftPerm n₀) ^ x.2.toAdd.val) :=
      (commute_halfSwapPerm_diagCyclicShiftPerm n₀).pow_pow y.1.toAdd.val x.2.toAdd.val
    have hperm :
        (halfSwapPerm n₀) ^ (x.1.toAdd + y.1.toAdd).val *
            (diagCyclicShiftPerm n₀) ^ (x.2.toAdd + y.2.toAdd).val =
          ((halfSwapPerm n₀) ^ x.1.toAdd.val * (diagCyclicShiftPerm n₀) ^ x.2.toAdd.val) *
            ((halfSwapPerm n₀) ^ y.1.toAdd.val * (diagCyclicShiftPerm n₀) ^ y.2.toAdd.val) := by
      rw [h1, h2]
      calc (halfSwapPerm n₀) ^ x.1.toAdd.val * (halfSwapPerm n₀) ^ y.1.toAdd.val *
              ((diagCyclicShiftPerm n₀) ^ x.2.toAdd.val *
                (diagCyclicShiftPerm n₀) ^ y.2.toAdd.val) =
            (halfSwapPerm n₀) ^ x.1.toAdd.val *
              ((halfSwapPerm n₀) ^ y.1.toAdd.val * (diagCyclicShiftPerm n₀) ^ x.2.toAdd.val) *
              (diagCyclicShiftPerm n₀) ^ y.2.toAdd.val := by group
        _ = (halfSwapPerm n₀) ^ x.1.toAdd.val *
              ((diagCyclicShiftPerm n₀) ^ x.2.toAdd.val * (halfSwapPerm n₀) ^ y.1.toAdd.val) *
              (diagCyclicShiftPerm n₀) ^ y.2.toAdd.val := by rw [hcomm.eq]
        _ = ((halfSwapPerm n₀) ^ x.1.toAdd.val * (diagCyclicShiftPerm n₀) ^ x.2.toAdd.val) *
              ((halfSwapPerm n₀) ^ y.1.toAdd.val * (diagCyclicShiftPerm n₀) ^ y.2.toAdd.val) := by
            group
    change LinearEquiv.funCongrLeft F F
        (((halfSwapPerm n₀) ^ (x.1.toAdd + y.1.toAdd).val *
          (diagCyclicShiftPerm n₀) ^ (x.2.toAdd + y.2.toAdd).val).symm) w i =
      (LinearEquiv.funCongrLeft F F
          (((halfSwapPerm n₀) ^ x.1.toAdd.val *
            (diagCyclicShiftPerm n₀) ^ x.2.toAdd.val).symm) *
        LinearEquiv.funCongrLeft F F
          (((halfSwapPerm n₀) ^ y.1.toAdd.val *
            (diagCyclicShiftPerm n₀) ^ y.2.toAdd.val).symm)) w i
    rw [hperm, funCongrLeft_symm_mul_eq]

private lemma cyclicShiftPerm_pow_zero_val {n₀ : ℕ} [NeZero n₀] (k : ℕ) :
    (((cyclicShiftPerm n₀) ^ k) ⟨0, NeZero.pos n₀⟩ : ℕ) = k % n₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      Nat.add_comm]

/-- `plotkinAutSubgroupHom` is injective. -/
theorem injective_plotkinAutSubgroupHom {F : Type*} [Field F] {n₀ : ℕ} [NeZero n₀]
    {C C' : LinearCode F (Fin n₀)} (hC : IsCyclicCode C) (hC' : IsCyclicCode C') (hsub : C' ≤ C) :
    Function.Injective (plotkinAutSubgroupHom hC hC' hsub) := by
  rw [injective_iff_map_eq_one]
  rintro ⟨a, b⟩ hab
  have hperm_eq :
      (halfSwapPerm n₀) ^ a.toAdd.val * (diagCyclicShiftPerm n₀) ^ b.toAdd.val = 1 := by
    refine Equiv.Perm.ext fun i ↦ ?_
    rw [Equiv.Perm.one_apply]
    let eᵢ : Fin (2 * n₀) → F := Pi.single i 1
    have hbasis : LinearEquiv.funCongrLeft F F
        (((halfSwapPerm n₀) ^ a.toAdd.val * (diagCyclicShiftPerm n₀) ^ b.toAdd.val).symm)
        eᵢ i = eᵢ i := by
      have h := congrArg (fun g : permutationAut (plotkinCode C C') ↦
        (g : (Fin (2 * n₀) → F) ≃ₗ[F] (Fin (2 * n₀) → F)) eᵢ i) hab
      simpa [plotkinAutSubgroupHom] using h
    simp only [eᵢ, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
      Pi.single_eq_same] at hbasis
    by_contra hne
    have hzero : eᵢ
        (((halfSwapPerm n₀) ^ a.toAdd.val * (diagCyclicShiftPerm n₀) ^ b.toAdd.val).symm i) = 0 :=
      Pi.single_eq_of_ne (fun hsymm ↦ hne ((Equiv.symm_apply_eq _).mp hsymm).symm) _
    dsimp only [eᵢ] at hzero
    rw [hzero] at hbasis
    exact zero_ne_one hbasis
  let i₀ : Fin (2 * n₀) := finSumEquivFinTwoMul n₀ (Sum.inl ⟨0, NeZero.pos n₀⟩)
  have hev := congrArg (fun π : Equiv.Perm (Fin (2 * n₀)) ↦ π i₀) hperm_eq
  rw [Equiv.Perm.one_apply, Equiv.Perm.mul_apply] at hev
  have hdiag_apply :
      ((diagCyclicShiftPerm n₀) ^ b.toAdd.val) i₀ =
        finSumEquivFinTwoMul n₀
          (Sum.inl (((cyclicShiftPerm n₀) ^ b.toAdd.val) ⟨0, NeZero.pos n₀⟩)) := by
    induction b.toAdd.val with
    | zero => simp [i₀]
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      dsimp [diagCyclicShiftPerm]
      simp [cyclicShiftPerm_pow_succ_apply]
  rw [hdiag_apply] at hev
  have ha0 : a = 1 := by
    have ha_lt : a.toAdd.val < 2 := a.toAdd.val_lt
    interval_cases haval : a.toAdd.val
    · apply Multiplicative.toAdd.injective
      exact ZMod.val_injective 2 (by simp [haval])
    · rw [pow_one] at hev
      dsimp [halfSwapPerm] at hev
      simp [i₀] at hev
  have ha_val0 : a.toAdd.val = 0 := by
    rw [ha0]; simp
  rw [ha_val0, pow_zero, Equiv.Perm.one_apply] at hev
  have hshift_eq : ((cyclicShiftPerm n₀) ^ b.toAdd.val) ⟨0, NeZero.pos n₀⟩ = ⟨0, NeZero.pos n₀⟩ :=
    Sum.inl.inj ((finSumEquivFinTwoMul n₀).injective hev)
  have hb0 : b = 1 := by
    have h0 : b.toAdd.val % n₀ = 0 := by
      rw [← cyclicShiftPerm_pow_zero_val b.toAdd.val, hshift_eq]
    rw [Nat.mod_eq_of_lt b.toAdd.val_lt] at h0
    apply Multiplicative.toAdd.injective
    exact ZMod.val_injective n₀ (by simp [h0])
  exact Prod.ext ha0 hb0

/-- When $n_0$ is odd over any field $F$, the $\mathbb{Z}_2 \times \mathbb{Z}_{n_0}$ subgroup
`plotkinAutSubgroupHom` yields an injective cyclic subgroup
$\mathrm{Multiplicative}(\mathbb{Z}_{2n_0}) \hookrightarrow \mathrm{permutationAut}({\bf C}_1)$
via the Chinese Remainder Theorem. -/
def plotkinCyclicSubgroupHom {F : Type*} [Field F] {n₀ : ℕ} [NeZero n₀]
    (hn₀ : Odd n₀) {C C' : LinearCode F (Fin n₀)} (hC : IsCyclicCode C)
    (hC' : IsCyclicCode C') (hsub : C' ≤ C) :
    Multiplicative (ZMod (2 * n₀)) →* permutationAut (plotkinCode C C') :=
  let hcop : Nat.Coprime 2 n₀ := Nat.coprime_two_left.mpr hn₀
  let cr := ZMod.chineseRemainder hcop
  let toProd : Multiplicative (ZMod (2 * n₀)) →*
      Multiplicative (ZMod 2) × Multiplicative (ZMod n₀) :=
    { toFun := fun x ↦ (Multiplicative.ofAdd (cr x.toAdd).1, Multiplicative.ofAdd (cr x.toAdd).2)
      map_one' := by simp [map_zero]
      map_mul' := fun x y ↦ by
        simp [map_add, ofAdd_add] }
  (plotkinAutSubgroupHom hC hC' hsub).comp toProd

/-- `plotkinCyclicSubgroupHom` is injective. -/
theorem injective_plotkinCyclicSubgroupHom {F : Type*} [Field F] {n₀ : ℕ} [NeZero n₀]
    (hn₀ : Odd n₀) {C C' : LinearCode F (Fin n₀)} (hC : IsCyclicCode C)
    (hC' : IsCyclicCode C') (hsub : C' ≤ C) :
    Function.Injective (plotkinCyclicSubgroupHom hn₀ hC hC' hsub) := by
  intro x y hxy
  have h1 := injective_plotkinAutSubgroupHom hC hC' hsub hxy
  have h2 : ZMod.chineseRemainder (Nat.coprime_two_left.mpr hn₀) x.toAdd =
      ZMod.chineseRemainder (Nat.coprime_two_left.mpr hn₀) y.toAdd :=
    Prod.ext (Multiplicative.ofAdd.injective (congrArg Prod.fst h1))
      (Multiplicative.ofAdd.injective (congrArg Prod.snd h1))
  exact Multiplicative.toAdd.injective ((ZMod.chineseRemainder _).injective h2)

/-- Left-block cyclic shift permutation on `Fin (2 * n₀)`. -/
def leftBlockShiftPerm (n₀ : ℕ) : Equiv.Perm (Fin (2 * n₀)) :=
  (finSumEquivFinTwoMul n₀).symm.trans
    ((Equiv.sumCongr (cyclicShiftPerm n₀) (Equiv.refl (Fin n₀))).trans (finSumEquivFinTwoMul n₀))

/-- Right-block cyclic shift permutation on `Fin (2 * n₀)`. -/
def rightBlockShiftPerm (n₀ : ℕ) : Equiv.Perm (Fin (2 * n₀)) :=
  (finSumEquivFinTwoMul n₀).symm.trans
    ((Equiv.sumCongr (Equiv.refl (Fin n₀)) (cyclicShiftPerm n₀)).trans (finSumEquivFinTwoMul n₀))

private lemma plotkinWord_leftBlockShiftPerm {R : Type*} [Ring R] {n₀ : ℕ} (u v : Fin n₀ → R) :
    LinearEquiv.funCongrLeft R R (leftBlockShiftPerm n₀).symm (plotkinWord u v) =
      plotkinWord (cyclicShift R n₀ u) (v - (cyclicShift R n₀ u - u)) := by
  ext i
  obtain ⟨j | j, rfl⟩ := (finSumEquivFinTwoMul n₀).surjective i
  · change plotkinWord u v ((leftBlockShiftPerm n₀).symm (finSumEquivFinTwoMul n₀ (Sum.inl j))) = _
    have hl : (leftBlockShiftPerm n₀).symm (finSumEquivFinTwoMul n₀ (Sum.inl j)) =
        finSumEquivFinTwoMul n₀ (Sum.inl ((cyclicShiftPerm n₀).symm j)) := by
      dsimp [leftBlockShiftPerm]; simp
    rw [hl, plotkinWord_inl, plotkinWord_inl, cyclicShift_apply]
  · change plotkinWord u v ((leftBlockShiftPerm n₀).symm (finSumEquivFinTwoMul n₀ (Sum.inr j))) = _
    have hr : (leftBlockShiftPerm n₀).symm (finSumEquivFinTwoMul n₀ (Sum.inr j)) =
        finSumEquivFinTwoMul n₀ (Sum.inr j) := by
      dsimp [leftBlockShiftPerm]; simp
    rw [hr, plotkinWord_inr, plotkinWord_inr, Pi.sub_apply, Pi.sub_apply]
    abel

private lemma plotkinWord_rightBlockShiftPerm {R : Type*} [Ring R] {n₀ : ℕ} (u v : Fin n₀ → R) :
    LinearEquiv.funCongrLeft R R (rightBlockShiftPerm n₀).symm (plotkinWord u v) =
      plotkinWord u (cyclicShift R n₀ u + cyclicShift R n₀ v - u) := by
  ext i
  obtain ⟨j | j, rfl⟩ := (finSumEquivFinTwoMul n₀).surjective i
  · change plotkinWord u v ((rightBlockShiftPerm n₀).symm (finSumEquivFinTwoMul n₀ (Sum.inl j))) =
      _
    have hl : (rightBlockShiftPerm n₀).symm (finSumEquivFinTwoMul n₀ (Sum.inl j)) =
        finSumEquivFinTwoMul n₀ (Sum.inl j) := by
      dsimp [rightBlockShiftPerm]; simp
    rw [hl, plotkinWord_inl, plotkinWord_inl]
  · change plotkinWord u v ((rightBlockShiftPerm n₀).symm (finSumEquivFinTwoMul n₀ (Sum.inr j))) =
      _
    have hr : (rightBlockShiftPerm n₀).symm (finSumEquivFinTwoMul n₀ (Sum.inr j)) =
        finSumEquivFinTwoMul n₀ (Sum.inr ((cyclicShiftPerm n₀).symm j)) := by
      dsimp [rightBlockShiftPerm]; simp
    rw [hr, plotkinWord_inr, plotkinWord_inr, Pi.sub_apply, Pi.add_apply,
      cyclicShift_apply, cyclicShift_apply]
    abel

/-- Exact characterization of when `leftBlockShiftPerm n₀` preserves `plotkinCode C C'`:
it holds if and only if `cyclicShift F n₀ u - u ∈ C'` for all `u ∈ C`. -/
theorem leftBlockShiftPerm_mem_permutationAut_iff {F : Type*} [Field F] {n₀ : ℕ}
    {C C' : LinearCode F (Fin n₀)} (hC : IsCyclicCode C) :
    LinearEquiv.funCongrLeft F F (leftBlockShiftPerm n₀).symm ∈
        permutationAut (plotkinCode C C') ↔
      ∀ u ∈ C, cyclicShift F n₀ u - u ∈ C' := by
  constructor
  · intro hmem u hu
    have hw : LinearEquiv.funCongrLeft F F (leftBlockShiftPerm n₀).symm (plotkinWord u 0) ∈
        plotkinCode C C' :=
      apply_mem_of_mem_permutationAut hmem (plotkinWord_mem_plotkinCode hu C'.zero_mem)
    rw [plotkinWord_leftBlockShiftPerm, mem_plotkinCode_iff] at hw
    obtain ⟨u', _, v', hv', heq⟩ := hw
    have h2 : v' = 0 - (cyclicShift F n₀ u - u) := (plotkinWord_inj.mp heq).2
    rw [zero_sub] at h2
    simpa [h2] using C'.neg_mem hv'
  · intro hdiff
    rw [mem_permutationAut]
    refine ⟨funCongrLeft_mem_permutationGroup _,
      Submodule.eq_of_le_of_finrank_eq ?_ (LinearEquiv.finrank_map_eq _ _)⟩
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_plotkinCode_iff.mp hw
    change LinearEquiv.funCongrLeft F F (leftBlockShiftPerm n₀).symm (plotkinWord u v) ∈
      plotkinCode C C'
    rw [plotkinWord_leftBlockShiftPerm]
    exact plotkinWord_mem_plotkinCode (hC u hu) (C'.sub_mem hv (hdiff u hu))

/-- When `u ↦ cyclicShift F n₀ u - u` maps `C` into `C'`, `plotkinCode C C'` admits a full
injective
$\mathrm{Multiplicative}(\mathbb{Z}_{n_0}) \times \mathrm{Multiplicative}(\mathbb{Z}_{n_0})$
subgroup of coordinate permutation automorphisms (`main.tex:156`). -/
def plotkinProdCycleSubgroupHom {F : Type*} [Field F] {n₀ : ℕ} [NeZero n₀]
    {C C' : LinearCode F (Fin n₀)} (hC : IsCyclicCode C) (hC' : IsCyclicCode C')
    (hdiff : ∀ u ∈ C, cyclicShift F n₀ u - u ∈ C') :
    Multiplicative (ZMod n₀) × Multiplicative (ZMod n₀) →* permutationAut (plotkinCode C C') where
  toFun ab :=
    ⟨LinearEquiv.funCongrLeft F F
        (((leftBlockShiftPerm n₀) ^ ab.1.toAdd.val *
          (rightBlockShiftPerm n₀) ^ ab.2.toAdd.val).symm),
      by
        have hmem1 : LinearEquiv.funCongrLeft F F (leftBlockShiftPerm n₀).symm ∈
            permutationAut (plotkinCode C C') :=
          (leftBlockShiftPerm_mem_permutationAut_iff hC).mpr hdiff
        have hmem2 : LinearEquiv.funCongrLeft F F (rightBlockShiftPerm n₀).symm ∈
            permutationAut (plotkinCode C C') := by
          rw [mem_permutationAut]
          refine ⟨funCongrLeft_mem_permutationGroup _,
            Submodule.eq_of_le_of_finrank_eq ?_ (LinearEquiv.finrank_map_eq _ _)⟩
          rintro _ ⟨w, hw, rfl⟩
          obtain ⟨u, hu, v, hv, rfl⟩ := mem_plotkinCode_iff.mp hw
          change LinearEquiv.funCongrLeft F F (rightBlockShiftPerm n₀).symm (plotkinWord u v) ∈
            plotkinCode C C'
          rw [plotkinWord_rightBlockShiftPerm]
          have hadd : cyclicShift F n₀ u + cyclicShift F n₀ v - u =
              (cyclicShift F n₀ u - u) + cyclicShift F n₀ v := by abel
          rw [hadd]
          exact plotkinWord_mem_plotkinCode hu (C'.add_mem (hdiff u hu) (hC' v hv))
        rw [funCongrLeft_symm_mul_eq, funCongrLeft_symm_pow_eq, funCongrLeft_symm_pow_eq]
        exact Subgroup.mul_mem (permutationAut (plotkinCode C C'))
          (Subgroup.pow_mem _ hmem1 _) (Subgroup.pow_mem _ hmem2 _)⟩
  map_one' := by
    ext w i
    change LinearEquiv.funCongrLeft F F
      (((leftBlockShiftPerm n₀) ^ (1 : Multiplicative (ZMod n₀)).toAdd.val *
        (rightBlockShiftPerm n₀) ^ (1 : Multiplicative (ZMod n₀)).toAdd.val).symm) w i = w i
    simp only [toAdd_one, ZMod.val_zero, pow_zero, mul_one, LinearEquiv.funCongrLeft_apply,
      LinearMap.funLeft_apply]
    rfl
  map_mul' x y := by
    ext w i
    have hpowL : (leftBlockShiftPerm n₀) ^ n₀ = 1 := by
      ext j
      obtain ⟨k | k, rfl⟩ := (finSumEquivFinTwoMul n₀).surjective j
      · have hp : ∀ t : ℕ, ((leftBlockShiftPerm n₀) ^ t) (finSumEquivFinTwoMul n₀ (Sum.inl k)) =
            finSumEquivFinTwoMul n₀ (Sum.inl (((cyclicShiftPerm n₀) ^ t) k)) := fun t ↦ by
          induction t with
          | zero => simp
          | succ t ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ih]
            dsimp [leftBlockShiftPerm]; simp [cyclicShiftPerm_pow_succ_apply]
        rw [hp n₀, cyclicShiftPerm_pow_self, Equiv.Perm.one_apply, Equiv.Perm.one_apply]
      · have hp : ∀ t : ℕ, ((leftBlockShiftPerm n₀) ^ t) (finSumEquivFinTwoMul n₀ (Sum.inr k)) =
            finSumEquivFinTwoMul n₀ (Sum.inr k) := fun t ↦ by
          induction t with
          | zero => simp
          | succ t ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ih]; dsimp [leftBlockShiftPerm]; simp
        rw [hp n₀, Equiv.Perm.one_apply]
    have hpowR : (rightBlockShiftPerm n₀) ^ n₀ = 1 := by
      ext j
      obtain ⟨k | k, rfl⟩ := (finSumEquivFinTwoMul n₀).surjective j
      · have hp : ∀ t : ℕ, ((rightBlockShiftPerm n₀) ^ t) (finSumEquivFinTwoMul n₀ (Sum.inl k)) =
            finSumEquivFinTwoMul n₀ (Sum.inl k) := fun t ↦ by
          induction t with
          | zero => simp
          | succ t ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ih]; dsimp [rightBlockShiftPerm]; simp
        rw [hp n₀, Equiv.Perm.one_apply]
      · have hp : ∀ t : ℕ, ((rightBlockShiftPerm n₀) ^ t) (finSumEquivFinTwoMul n₀ (Sum.inr k)) =
            finSumEquivFinTwoMul n₀ (Sum.inr (((cyclicShiftPerm n₀) ^ t) k)) := fun t ↦ by
          induction t with
          | zero => simp
          | succ t ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ih]
            dsimp [rightBlockShiftPerm]; simp [cyclicShiftPerm_pow_succ_apply]
        rw [hp n₀, cyclicShiftPerm_pow_self, Equiv.Perm.one_apply, Equiv.Perm.one_apply]
    have hcomm : Commute (leftBlockShiftPerm n₀) (rightBlockShiftPerm n₀) := by
      ext j
      obtain ⟨k | k, rfl⟩ := (finSumEquivFinTwoMul n₀).surjective j <;>
        dsimp [leftBlockShiftPerm, rightBlockShiftPerm] <;> simp
    have h1 : (leftBlockShiftPerm n₀) ^ (x.1.toAdd + y.1.toAdd).val =
        (leftBlockShiftPerm n₀) ^ x.1.toAdd.val * (leftBlockShiftPerm n₀) ^ y.1.toAdd.val := by
      rw [ZMod.val_add]
      have hdiv : (leftBlockShiftPerm n₀) ^ (x.1.toAdd.val + y.1.toAdd.val) =
          (leftBlockShiftPerm n₀) ^ ((x.1.toAdd.val + y.1.toAdd.val) % n₀) := by
        conv_lhs => rw [← Nat.mod_add_div (x.1.toAdd.val + y.1.toAdd.val) n₀]
        rw [pow_add, pow_mul, hpowL, one_pow, mul_one]
      rw [← hdiv, pow_add]
    have h2 : (rightBlockShiftPerm n₀) ^ (x.2.toAdd + y.2.toAdd).val =
        (rightBlockShiftPerm n₀) ^ x.2.toAdd.val * (rightBlockShiftPerm n₀) ^ y.2.toAdd.val := by
      rw [ZMod.val_add]
      have hdiv : (rightBlockShiftPerm n₀) ^ (x.2.toAdd.val + y.2.toAdd.val) =
          (rightBlockShiftPerm n₀) ^ ((x.2.toAdd.val + y.2.toAdd.val) % n₀) := by
        conv_lhs => rw [← Nat.mod_add_div (x.2.toAdd.val + y.2.toAdd.val) n₀]
        rw [pow_add, pow_mul, hpowR, one_pow, mul_one]
      rw [← hdiv, pow_add]
    have hperm :
        (leftBlockShiftPerm n₀) ^ (x.1.toAdd + y.1.toAdd).val *
            (rightBlockShiftPerm n₀) ^ (x.2.toAdd + y.2.toAdd).val =
          ((leftBlockShiftPerm n₀) ^ x.1.toAdd.val * (rightBlockShiftPerm n₀) ^ x.2.toAdd.val) *
            ((leftBlockShiftPerm n₀) ^ y.1.toAdd.val *
              (rightBlockShiftPerm n₀) ^ y.2.toAdd.val) := by
      rw [h1, h2]
      calc (leftBlockShiftPerm n₀) ^ x.1.toAdd.val * (leftBlockShiftPerm n₀) ^ y.1.toAdd.val *
              ((rightBlockShiftPerm n₀) ^ x.2.toAdd.val *
                (rightBlockShiftPerm n₀) ^ y.2.toAdd.val) =
            (leftBlockShiftPerm n₀) ^ x.1.toAdd.val *
              ((leftBlockShiftPerm n₀) ^ y.1.toAdd.val * (rightBlockShiftPerm n₀) ^ x.2.toAdd.val) *
              (rightBlockShiftPerm n₀) ^ y.2.toAdd.val := by group
        _ = (leftBlockShiftPerm n₀) ^ x.1.toAdd.val *
              ((rightBlockShiftPerm n₀) ^ x.2.toAdd.val * (leftBlockShiftPerm n₀) ^ y.1.toAdd.val) *
              (rightBlockShiftPerm n₀) ^ y.2.toAdd.val := by
              rw [(hcomm.pow_pow y.1.toAdd.val x.2.toAdd.val).eq]
        _ = ((leftBlockShiftPerm n₀) ^ x.1.toAdd.val * (rightBlockShiftPerm n₀) ^ x.2.toAdd.val) *
              ((leftBlockShiftPerm n₀) ^ y.1.toAdd.val *
                (rightBlockShiftPerm n₀) ^ y.2.toAdd.val) := by group
    change LinearEquiv.funCongrLeft F F
        (((leftBlockShiftPerm n₀) ^ (x.1.toAdd + y.1.toAdd).val *
          (rightBlockShiftPerm n₀) ^ (x.2.toAdd + y.2.toAdd).val).symm) w i =
      (LinearEquiv.funCongrLeft F F
          (((leftBlockShiftPerm n₀) ^ x.1.toAdd.val *
            (rightBlockShiftPerm n₀) ^ x.2.toAdd.val).symm) *
        LinearEquiv.funCongrLeft F F
          (((leftBlockShiftPerm n₀) ^ y.1.toAdd.val *
            (rightBlockShiftPerm n₀) ^ y.2.toAdd.val).symm)) w i
    rw [hperm, funCongrLeft_symm_mul_eq]

/-- `plotkinProdCycleSubgroupHom` is injective. -/
theorem injective_plotkinProdCycleSubgroupHom {F : Type*} [Field F] {n₀ : ℕ} [NeZero n₀]
    {C C' : LinearCode F (Fin n₀)} (hC : IsCyclicCode C) (hC' : IsCyclicCode C')
    (hdiff : ∀ u ∈ C, cyclicShift F n₀ u - u ∈ C') :
    Function.Injective (plotkinProdCycleSubgroupHom hC hC' hdiff) := by
  rw [injective_iff_map_eq_one]
  rintro ⟨a, b⟩ hab
  have hperm_eq :
      (leftBlockShiftPerm n₀) ^ a.toAdd.val * (rightBlockShiftPerm n₀) ^ b.toAdd.val = 1 := by
    refine Equiv.Perm.ext fun i ↦ ?_
    rw [Equiv.Perm.one_apply]
    let eᵢ : Fin (2 * n₀) → F := Pi.single i 1
    have hbasis : LinearEquiv.funCongrLeft F F
        (((leftBlockShiftPerm n₀) ^ a.toAdd.val * (rightBlockShiftPerm n₀) ^ b.toAdd.val).symm)
        eᵢ i = eᵢ i := by
      have h := congrArg (fun g : permutationAut (plotkinCode C C') ↦
        (g : (Fin (2 * n₀) → F) ≃ₗ[F] (Fin (2 * n₀) → F)) eᵢ i) hab
      simpa [plotkinProdCycleSubgroupHom] using h
    simp only [eᵢ, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
      Pi.single_eq_same] at hbasis
    by_contra hne
    have hzero : eᵢ
        (((leftBlockShiftPerm n₀) ^ a.toAdd.val *
          (rightBlockShiftPerm n₀) ^ b.toAdd.val).symm i) = 0 :=
      Pi.single_eq_of_ne (fun hsymm ↦ hne ((Equiv.symm_apply_eq _).mp hsymm).symm) _
    dsimp only [eᵢ] at hzero
    rw [hzero] at hbasis
    exact zero_ne_one hbasis
  let iL : Fin (2 * n₀) := finSumEquivFinTwoMul n₀ (Sum.inl ⟨0, NeZero.pos n₀⟩)
  let iR : Fin (2 * n₀) := finSumEquivFinTwoMul n₀ (Sum.inr ⟨0, NeZero.pos n₀⟩)
  have hL : ((leftBlockShiftPerm n₀) ^ a.toAdd.val *
      (rightBlockShiftPerm n₀) ^ b.toAdd.val) iL = iL := by
    rw [hperm_eq, Equiv.Perm.one_apply]
  have hR : ((leftBlockShiftPerm n₀) ^ a.toAdd.val *
      (rightBlockShiftPerm n₀) ^ b.toAdd.val) iR = iR := by
    rw [hperm_eq, Equiv.Perm.one_apply]
  have hRL : ∀ t : ℕ, ((rightBlockShiftPerm n₀) ^ t) iL = iL := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; dsimp [rightBlockShiftPerm, iL]; simp
  have hLL : ∀ t : ℕ, ((leftBlockShiftPerm n₀) ^ t) iL =
      finSumEquivFinTwoMul n₀
        (Sum.inl (((cyclicShiftPerm n₀) ^ t) ⟨0, NeZero.pos n₀⟩)) := fun t ↦ by
    induction t with
    | zero => simp [iL]
    | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      dsimp [leftBlockShiftPerm]; simp [cyclicShiftPerm_pow_succ_apply]
  have hRR : ∀ t : ℕ, ((rightBlockShiftPerm n₀) ^ t) iR =
      finSumEquivFinTwoMul n₀
        (Sum.inr (((cyclicShiftPerm n₀) ^ t) ⟨0, NeZero.pos n₀⟩)) := fun t ↦ by
    induction t with
    | zero => simp [iR]
    | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      dsimp [rightBlockShiftPerm]; simp [cyclicShiftPerm_pow_succ_apply]
  have hLR : ∀ k : Fin n₀, ∀ t : ℕ,
      ((leftBlockShiftPerm n₀) ^ t) (finSumEquivFinTwoMul n₀ (Sum.inr k)) =
        finSumEquivFinTwoMul n₀ (Sum.inr k) := fun k t ↦ by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; dsimp [leftBlockShiftPerm]; simp
  rw [Equiv.Perm.mul_apply, hRL, hLL] at hL
  rw [Equiv.Perm.mul_apply, hRR, hLR] at hR
  have ha_eq : ((cyclicShiftPerm n₀) ^ a.toAdd.val) ⟨0, NeZero.pos n₀⟩ = ⟨0, NeZero.pos n₀⟩ :=
    Sum.inl.inj ((finSumEquivFinTwoMul n₀).injective hL)
  have hb_eq : ((cyclicShiftPerm n₀) ^ b.toAdd.val) ⟨0, NeZero.pos n₀⟩ = ⟨0, NeZero.pos n₀⟩ :=
    Sum.inr.inj ((finSumEquivFinTwoMul n₀).injective hR)
  have ha0 : a = 1 := by
    have hmod : a.toAdd.val % n₀ = 0 := by
      rw [← cyclicShiftPerm_pow_zero_val a.toAdd.val, ha_eq]
    rw [Nat.mod_eq_of_lt a.toAdd.val_lt] at hmod
    apply Multiplicative.toAdd.injective
    exact ZMod.val_injective n₀ (by simp [hmod])
  have hb0 : b = 1 := by
    have hmod : b.toAdd.val % n₀ = 0 := by
      rw [← cyclicShiftPerm_pow_zero_val b.toAdd.val, hb_eq]
    rw [Nat.mod_eq_of_lt b.toAdd.val_lt] at hmod
    apply Multiplicative.toAdd.injective
    exact ZMod.val_injective n₀ (by simp [hmod])
  exact Prod.ext ha0 hb0

/-- Defining-set obstruction to `leftBlockShiftPerm`: whenever a residue `j ≠ 0` lies in `T' \ T`,
shifting only the left half of `plotkinCode C C'` fails to preserve the Plotkin code. -/
theorem leftBlockShiftPerm_not_mem_permutationAut_of_not_mem (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] {n₀ : ℕ} [NeZero n₀]
    (hcop : (Fintype.card F).Coprime n₀) {α : E} (hα : IsPrimitiveRoot α n₀)
    {T T' : Finset (ZMod n₀)} (hT : IsCyclotomicClosed n₀ (Fintype.card F) T)
    (hT' : IsCyclotomicClosed n₀ (Fintype.card F) T') (hT_lt : T.card < n₀)
    {j : ZMod n₀} (hj0 : j ≠ 0) (hjT : j ∉ T) (hjT' : j ∈ T') :
    LinearEquiv.funCongrLeft F F (leftBlockShiftPerm n₀).symm ∉
      permutationAut
        (plotkinCode (cyclicCodeOfGenPoly n₀ (genPolyOfDefiningSet F α T))
          (cyclicCodeOfGenPoly n₀ (genPolyOfDefiningSet F α T'))) := by
  intro hmem
  have hC := isCyclicCode_cyclicCodeOfGenPoly
    (genPolyOfDefiningSet_dvd_X_pow_sub_one F hcop hα hT)
  have hdiff := (leftBlockShiftPerm_mem_permutationAut_iff hC).mp hmem
  let g₁ := genPolyOfDefiningSet F α T
  let u : Fin n₀ → F := polyToCodeword n₀ g₁
  have hdeg : g₁.natDegree < n₀ := by
    simpa [g₁, natDegree_genPolyOfDefiningSet F hcop hα hT] using hT_lt
  have hu_mem : u ∈ cyclicCodeOfGenPoly n₀ g₁ := by
    rw [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_natDegree_lt hdeg]
  have hshift_mem := hdiff u hu_mem
  rw [mem_cyclicCodeOfGenPoly] at hshift_mem
  have haeval_g2 : aeval (α ^ j.val) (genPolyOfDefiningSet F α T') = 0 :=
    (aeval_pow_val_genPolyOfDefiningSet_eq_zero_iff F hcop hα hT' j).mpr hjT'
  have haeval_zero : aeval (α ^ j.val) (codewordToPoly (cyclicShift F n₀ u - u)) = 0 := by
    rcases hshift_mem with ⟨q, hq⟩
    rw [hq, map_mul, haeval_g2, zero_mul]
  rw [map_sub, codewordToPoly_cyclicShift,
    codewordToPoly_polyToCodeword_of_natDegree_lt hdeg] at haeval_zero
  have haeval_Xn : aeval (α ^ j.val) (Polynomial.X ^ n₀ - 1 : F[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, map_one, ← pow_mul, mul_comm, pow_mul, hα.pow_eq_one,
      one_pow, sub_self]
  have haeval_prod :
      aeval (α ^ j.val) ((Polynomial.X - 1 : F[X]) * g₁) = 0 := by
    have hcalc : (Polynomial.X - 1 : F[X]) * g₁ =
        (Polynomial.X * g₁ - Polynomial.C (u ⟨n₀ - 1, Nat.sub_lt (NeZero.pos n₀) Nat.one_pos⟩) *
          (Polynomial.X ^ n₀ - 1) - g₁) +
          Polynomial.C (u ⟨n₀ - 1, Nat.sub_lt (NeZero.pos n₀) Nat.one_pos⟩) *
            (Polynomial.X ^ n₀ - 1) := by ring
    rw [hcalc, map_add, haeval_zero, zero_add, map_mul, haeval_Xn, mul_zero]
  rw [map_mul, map_sub, aeval_X, map_one, mul_eq_zero] at haeval_prod
  rcases haeval_prod with hroot1 | hrootg1
  · have hpow_eq : α ^ j.val = α ^ (0 : ZMod n₀).val := by
      simpa using sub_eq_zero.mp hroot1
    exact hj0 (ZMod.pow_val_injective hα hpow_eq)
  · exact hjT ((aeval_pow_val_genPolyOfDefiningSet_eq_zero_iff F hcop hα hT j).mp hrootg1)

end AutomorphismSubgroup

end Papers.arxiv_2306_14342
