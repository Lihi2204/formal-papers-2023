module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyung-Su Kim, Hosho Katsura, "Exact
   hole-induced $SU(N)$ flavor-singlets in certain $U=\infty$ $SU(N)$ Hubbard models",
   arXiv:2307.09500 (v1), https://arxiv.org/abs/2307.09500v1, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.013307. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09500.HubbardModel
public import Papers.arxiv_2307_09500.FockInner

import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Particle-Hole Transformation and Bipartite Gauge Duality

This module formalizes the particle-hole transformation `c_{i,a} ↔ c^\dagger_{i,a}` and the
bipartite sublattice gauge transformation on the fermionic Fock space `FockSpace V N`. It shows
that the particle-hole transformation is unitary, reverses the sign of inter-site hopping
`t_{ij} ↦ -t_{ij}`, and maps the `U = ∞` single-hole problem at `1/N` filling onto the dual
single-`N`-on problem at `(N - 1)/N` filling. Combining the particle-hole transformation with a
bipartite gauge transformation flips the hopping sign a second time (`-(-t) = t`), yielding the
particle-hole symmetry of bipartite Hubbard models (especially around half-filling for `N = 2`).

## Main declarations

* `modeRank`, `phWeight`, `phSign`, `particleHoleMap`, `particleHoleEquiv`: Jordan-Wigner signed
  particle-hole transformation on `FockSpace V N`.
* `fockInner_particleHoleEquiv`, `particleHoleEquiv_createOp`, `particleHoleEquiv_annihilateOp`,
  `particleHoleEquiv_numOp`, `particleHoleEquiv_siteNumOp`, `particleHoleEquiv_hoppingOp`:
  unitarity and transformation rules on Fock operators.
* `IsSingleNOccConfig`, `SingleNOccSubspace`, `isSingleNOccConfig_compl_iff`,
  `particleHoleEquiv_mem_singleNOccSubspace_iff`: bijection between single-hole and single-`N`-on
  sectors.
* `nOccProj`, `projHoppingNOccOp`, `totalHoppingNOccOp`, `nOccProj_particleHoleEquiv`,
  `particleHoleEquiv_projHoppingOp`, `particleHoleEquiv_totalHoppingOp`: dual `N`-on hopping
  Hamiltonian and its correspondence with `totalHoppingOp`.
* `bipartiteGaugeHom`, `bipartiteGaugeEquiv`, `bipartiteGaugeEquiv_fockBasis`,
  `bipartiteGaugeEquiv_hoppingOp`, `bipartiteGaugeEquiv_hubbardOp`: bipartite sublattice gauge
  automorphism negating `t` on bipartite graphs while preserving `fockInner`, `gutzwillerProj`,
  `densityInteractionOp`, and `SingleHoleSubspace`.
* `bipartite_particleHole_symmetry`, `bipartite_particleHole_symmetry_su2`: invariance of the
  hopping sign under combined particle-hole and bipartite gauge transformations.

## Source correspondence

* `main.tex` (`arXiv:2307.09500v1`), Section
  : particle-hole transformation `c_{i,\sigma} \to c_{i,\sigma}^\dagger`,
  bipartite gauge transformation flipping the sign of `t_{ij}`, and mapping between the
  single-hole problem at `1/N` filling and the single-`N`-on problem at `(N - 1)/N` filling with
  `-t_{ij}`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2307_09500

/-! ### 1. Particle-hole transformation on Fock space -/

section ParticleHole

variable {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}

/-- The number of modes strictly preceding `p` in the lexicographic mode ordering on
`V ×ₗ Fin N`. -/
def modeRank (p : V ×ₗ Fin N) : ℕ :=
  ((Finset.univ : Finset (V ×ₗ Fin N)).filter (· < p)).card

/-- Definitional expansion of `modeRank`. -/
theorem modeRank_def (p : V ×ₗ Fin N) :
    modeRank p = ((Finset.univ : Finset (V ×ₗ Fin N)).filter (· < p)).card := by
  rfl

/-- Total mode-rank weight of a mode subset `S`. -/
def phWeight (S : Finset (V ×ₗ Fin N)) : ℕ :=
  ∑ p ∈ S, modeRank p

/-- Definitional expansion of `phWeight`. -/
theorem phWeight_def (S : Finset (V ×ₗ Fin N)) :
    phWeight S = ∑ p ∈ S, modeRank p := by
  rfl

/-- Jordan-Wigner sign `(-1)^(phWeight S)` accompanying the complement basis state under the
particle-hole transformation. -/
def phSign (S : Finset (V ×ₗ Fin N)) : ℝ :=
  (-1 : ℝ) ^ phWeight S

/-- Definitional expansion of `phSign`. -/
theorem phSign_def (S : Finset (V ×ₗ Fin N)) :
    phSign S = (-1 : ℝ) ^ phWeight S := by
  rfl

private lemma phWeight_insert {p : V ×ₗ Fin N} {S : Finset (V ×ₗ Fin N)} (hp : p ∉ S) :
    phWeight (insert p S) = modeRank p + phWeight S := by
  simp [phWeight_def, Finset.sum_insert hp]

private lemma phWeight_add_compl (S : Finset (V ×ₗ Fin N)) :
    phWeight S + phWeight Sᶜ = ∑ p : V ×ₗ Fin N, modeRank p := by
  simp only [phWeight_def]
  exact Finset.sum_add_sum_compl S modeRank

private lemma modeRank_eq_card_add_compl (S : Finset (V ×ₗ Fin N)) (p : V ×ₗ Fin N) :
    modeRank p = (S.filter (· < p)).card + (Sᶜ.filter (· < p)).card := by
  rw [modeRank_def, ← Finset.card_union_of_disjoint]
  · congr 1
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_compl]
    tauto
  · refine Finset.disjoint_left.mpr fun q h1 h2 ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_compl] at h1 h2
    exact h2.1 h1.1

/-- The particle-hole linear endomorphism on `FockSpace V N`, mapping `fockBasis S` to
`phSign S • fockBasis Sᶜ`. -/
noncomputable def particleHoleMap : Module.End ℝ (FockSpace V N) :=
  fockBasis.constr ℝ fun S ↦ phSign S • fockBasis Sᶜ

/-- Definitional expansion of `particleHoleMap`. -/
theorem particleHoleMap_def :
    (particleHoleMap : Module.End ℝ (FockSpace V N)) =
      fockBasis.constr ℝ fun S ↦ phSign S • fockBasis Sᶜ := by
  rfl

/-- Action of `particleHoleMap` on a Fock basis vector `fockBasis S`. -/
@[simp]
theorem particleHoleMap_fockBasis (S : Finset (V ×ₗ Fin N)) :
    particleHoleMap (fockBasis S) = phSign S • fockBasis Sᶜ := by
  simp [particleHoleMap_def]

/-- Applying `particleHoleMap` twice scales every state by `(-1) ^ ∑ p, modeRank p`. -/
theorem particleHoleMap_comp_self :
    (particleHoleMap : Module.End ℝ (FockSpace V N)) ∘ₗ particleHoleMap =
      ((-1 : ℝ) ^ (∑ p : V ×ₗ Fin N, modeRank p)) • 1 := by
  refine fockBasis.ext fun S ↦ ?_
  simp only [LinearMap.comp_apply, particleHoleMap_fockBasis, map_smul, compl_compl,
    LinearMap.smul_apply, one_apply_eq_self, smul_smul]
  rw [phSign_def, phSign_def, ← pow_add, phWeight_add_compl]

/-- The particle-hole transformation as a linear automorphism `FockSpace V N ≃ₗ[ℝ] FockSpace V N`
interchanging creation and annihilation operators (`c_{i,a} ↔ c†_{i,a}`). -/
noncomputable def particleHoleEquiv : FockSpace V N ≃ₗ[ℝ] FockSpace V N where
  toLinearMap := particleHoleMap
  invFun := ((-1 : ℝ) ^ (∑ p : V ×ₗ Fin N, modeRank p)) • particleHoleMap
  left_inv ψ := by
    have h := LinearMap.congr_fun particleHoleMap_comp_self ψ
    change ((-1 : ℝ) ^ (∑ p : V ×ₗ Fin N, modeRank p)) •
      particleHoleMap (particleHoleMap ψ) = ψ
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, one_apply_eq_self] at h
    rw [h, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  right_inv ψ := by
    have h := LinearMap.congr_fun particleHoleMap_comp_self ψ
    change particleHoleMap (((-1 : ℝ) ^ (∑ p : V ×ₗ Fin N, modeRank p)) •
      particleHoleMap ψ) = ψ
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, one_apply_eq_self] at h
    rw [map_smul, h, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

/-- Underlying linear endomorphism of `particleHoleEquiv`. -/
theorem particleHoleEquiv_toLinearMap :
    (particleHoleEquiv : FockSpace V N ≃ₗ[ℝ] FockSpace V N).toLinearMap = particleHoleMap := by
  rfl

/-- Evaluation of `particleHoleEquiv` agrees with `particleHoleMap`. -/
theorem particleHoleEquiv_apply (ψ : FockSpace V N) :
    particleHoleEquiv ψ = particleHoleMap ψ := by
  rfl

/-- Action of `particleHoleEquiv` on a Fock basis vector `fockBasis S`. -/
@[simp]
theorem particleHoleEquiv_fockBasis (S : Finset (V ×ₗ Fin N)) :
    particleHoleEquiv (fockBasis S) = phSign S • fockBasis Sᶜ := by
  simp [particleHoleEquiv_apply]

/-- Evaluation of `particleHoleEquiv.symm` on any Fock state `ψ`. -/
theorem particleHoleEquiv_symm_apply (ψ : FockSpace V N) :
    particleHoleEquiv.symm ψ =
      ((-1 : ℝ) ^ (∑ p : V ×ₗ Fin N, modeRank p)) • particleHoleEquiv ψ := by
  rfl

/-- Action of `particleHoleEquiv.symm` on a Fock basis vector `fockBasis S`. -/
@[simp]
theorem particleHoleEquiv_symm_fockBasis (S : Finset (V ×ₗ Fin N)) :
    particleHoleEquiv.symm (fockBasis S) = phSign Sᶜ • fockBasis Sᶜ := by
  rw [particleHoleEquiv_symm_apply, particleHoleEquiv_fockBasis, smul_smul, phSign_def,
    phSign_def, ← pow_add, ← phWeight_add_compl S]
  have hexp : phWeight S + phWeight Sᶜ + phWeight S = 2 * phWeight S + phWeight Sᶜ := by omega
  rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

/-- `particleHoleEquiv.symm` is the adjoint of `particleHoleEquiv` under `fockInner`. -/
theorem fockInner_particleHoleEquiv_left (ψ φ : FockSpace V N) :
    fockInner (particleHoleEquiv ψ) φ = fockInner ψ (particleHoleEquiv.symm φ) := by
  classical
  refine fockInner_linearMap_eq_of_basis (particleHoleEquiv (V := V) (N := N)).toLinearMap
    (particleHoleEquiv (V := V) (N := N)).symm.toLinearMap (fun S T ↦ ?_) ψ φ
  simp only [LinearEquiv.coe_toLinearMap, particleHoleEquiv_fockBasis,
    particleHoleEquiv_symm_fockBasis, fockInner_smul_left, fockInner_smul_right,
    fockInner_fockBasis]
  by_cases hST : Sᶜ = T
  · subst hST
    simp
  · have hTS : S ≠ Tᶜ := fun h ↦ hST (by rw [h, compl_compl])
    simp [hST, hTS]

/-- The particle-hole transformation is unitary with respect to `fockInner`. -/
theorem fockInner_particleHoleEquiv (ψ φ : FockSpace V N) :
    fockInner (particleHoleEquiv ψ) (particleHoleEquiv φ) = fockInner ψ φ := by
  rw [fockInner_particleHoleEquiv_left, LinearEquiv.symm_apply_apply]

/-- `particleHoleEquiv` intertwines `createOp i a` with `annihilateOp i a`. -/
theorem particleHoleEquiv_createOp (i : V) (a : Fin N) (ψ : FockSpace V N) :
    particleHoleEquiv (createOp i a ψ) = annihilateOp i a (particleHoleEquiv ψ) := by
  classical
  suffices hlin :
      (particleHoleEquiv (V := V) (N := N)).toLinearMap ∘ₗ createOp i a =
        annihilateOp i a ∘ₗ (particleHoleEquiv (V := V) (N := N)).toLinearMap from
    LinearMap.congr_fun hlin ψ
  refine fockBasis.ext fun S ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, particleHoleEquiv_fockBasis,
    createOp_fockBasis, map_smul, annihilateOp_fockBasis]
  by_cases hmem : modeIdx i a ∈ S
  · have hnot : modeIdx i a ∉ Sᶜ := Finset.notMem_compl.mpr hmem
    simp [hmem, hnot]
  · have hmemc : modeIdx i a ∈ Sᶜ := Finset.mem_compl.mpr hmem
    simp only [hmem, ↓reduceIte, hmemc, map_smul, particleHoleEquiv_fockBasis, smul_smul]
    have hset : (insert (modeIdx i a) S)ᶜ = Sᶜ.erase (modeIdx i a) := by
      ext p
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_erase, not_or]
    rw [hset]
    congr 1
    rw [phSign_def, phSign_def, phWeight_insert hmem, ← pow_add, ← pow_add]
    have hrank := modeRank_eq_card_add_compl S (modeIdx i a)
    have hexp : (S.filter (· < modeIdx i a)).card + (modeRank (modeIdx i a) + phWeight S) =
        2 * (S.filter (· < modeIdx i a)).card +
          (phWeight S + (Sᶜ.filter (· < modeIdx i a)).card) := by omega
    rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

/-- `particleHoleEquiv` intertwines `annihilateOp i a` with `createOp i a`. -/
theorem particleHoleEquiv_annihilateOp (i : V) (a : Fin N) (ψ : FockSpace V N) :
    particleHoleEquiv (annihilateOp i a ψ) = createOp i a (particleHoleEquiv ψ) := by
  have h1 := congr_arg particleHoleEquiv
    (particleHoleEquiv_createOp i a (particleHoleEquiv.symm ψ))
  rw [LinearEquiv.apply_symm_apply] at h1
  have h2 : particleHoleEquiv (particleHoleEquiv (createOp i a (particleHoleEquiv.symm ψ))) =
      createOp i a (particleHoleEquiv ψ) := by
    rw [particleHoleEquiv_apply, particleHoleEquiv_apply, ← LinearMap.comp_apply,
      particleHoleMap_comp_self, LinearMap.smul_apply, one_apply_eq_self,
      particleHoleEquiv_symm_apply, map_smul, smul_smul, ← pow_add, ← two_mul, pow_mul,
      neg_one_sq, one_pow, one_smul]
  exact h1.symm.trans h2

/-- Under `particleHoleEquiv`, the mode number operator `n_{i,a}` maps to `1 - n_{i,a}`. -/
theorem particleHoleEquiv_numOp (i : V) (a : Fin N) (ψ : FockSpace V N) :
    particleHoleEquiv (numOp i a ψ) = (1 - numOp i a) (particleHoleEquiv ψ) := by
  rw [numOp_apply, particleHoleEquiv_createOp, particleHoleEquiv_annihilateOp,
    annihilateOp_createOp_self, LinearMap.sub_apply, one_apply_eq_self, numOp_apply]

/-- Under `particleHoleEquiv`, the on-site number operator `n_i` maps to `N - n_i`. -/
theorem particleHoleEquiv_siteNumOp (i : V) (ψ : FockSpace V N) :
    particleHoleEquiv (siteNumOp i ψ) = ((N : ℝ) • 1 - siteNumOp i) (particleHoleEquiv ψ) := by
  simp only [siteNumOp_apply, map_sum, particleHoleEquiv_numOp, LinearMap.sub_apply,
    one_apply_eq_self, LinearMap.smul_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, Nat.cast_smul_eq_nsmul]

/-- For distinct sites `i ≠ j`, `particleHoleEquiv` reverses the sign of the bare bond hopping
operator `hoppingOp t i j` (`t ↦ -t`). -/
theorem particleHoleEquiv_hoppingOp (t : V → V → ℝ) {i j : V} (hij : i ≠ j)
    (ψ : FockSpace V N) :
    particleHoleEquiv (hoppingOp t i j ψ) = hoppingOp (-t) i j (particleHoleEquiv ψ) := by
  have hij_pair : ∀ a : Fin N, (i, a) ≠ (j, a) := fun a h ↦ hij (congr_arg Prod.fst h)
  have hji_pair : ∀ a : Fin N, (j, a) ≠ (i, a) := fun a h ↦ hij.symm (congr_arg Prod.fst h)
  simp only [hoppingOp_apply, Pi.neg_apply, neg_neg, map_smul, map_sum, map_add,
    particleHoleEquiv_createOp, particleHoleEquiv_annihilateOp]
  have hsum :
      (∑ a : Fin N, (annihilateOp i a (createOp j a (particleHoleEquiv ψ)) +
        annihilateOp j a (createOp i a (particleHoleEquiv ψ)))) =
      - ∑ a : Fin N, (createOp i a (annihilateOp j a (particleHoleEquiv ψ)) +
        createOp j a (annihilateOp i a (particleHoleEquiv ψ))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [annihilateOp_createOp_of_ne (hij_pair a), annihilateOp_createOp_of_ne (hji_pair a)]
    abel
  rw [hsum, smul_neg, neg_smul, neg_neg]

end ParticleHole

/-! ### 2. Single-hole vs. single-`N`-on sector and dual Hamiltonian -/

section SingleNOccDuality

variable {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}

/-- A configuration `S : Finset (V ×ₗ Fin N)` is a single-`N`-on configuration at `(N - 1)/N`
filling if there is a unique site `h` carrying `N` fermions while every other site carries
`N - 1` fermions. -/
def IsSingleNOccConfig (S : Finset (V ×ₗ Fin N)) : Prop :=
  ∃! h : V, occProfile S h = N ∧ ∀ v ≠ h, occProfile S v = N - 1

omit [Fintype V] in
/-- Definitional expansion of `IsSingleNOccConfig`. -/
theorem isSingleNOccConfig_def (S : Finset (V ×ₗ Fin N)) :
    IsSingleNOccConfig S ↔
      ∃! h : V, occProfile S h = N ∧ ∀ v ≠ h, occProfile S v = N - 1 := by
  rfl

omit [Fintype V] in
/-- Characterization of `IsSingleNOccConfig`. -/
@[simp]
theorem isSingleNOccConfig_iff {S : Finset (V ×ₗ Fin N)} :
    IsSingleNOccConfig S ↔
      ∃! h : V, occProfile S h = N ∧ ∀ v ≠ h, occProfile S v = N - 1 := by
  rfl

/-- Subspace of `FockSpace V N` spanned by single-`N`-on configurations at `(N - 1)/N` filling. -/
noncomputable def SingleNOccSubspace : Submodule ℝ (FockSpace V N) :=
  Submodule.span ℝ {fockBasis S | (S : Finset (V ×ₗ Fin N)) (_ : IsSingleNOccConfig S)}

/-- Definitional expansion of `SingleNOccSubspace`. -/
theorem singleNOccSubspace_def :
    SingleNOccSubspace (V := V) (N := N) =
      Submodule.span ℝ {fockBasis S | (S : Finset (V ×ₗ Fin N)) (_ : IsSingleNOccConfig S)} := by
  rfl

/-- Any basis vector `fockBasis S` for a single-`N`-on configuration `S` lies in
`SingleNOccSubspace`. -/
theorem fockBasis_mem_singleNOccSubspace {S : Finset (V ×ₗ Fin N)} (hS : IsSingleNOccConfig S) :
    fockBasis S ∈ SingleNOccSubspace (V := V) (N := N) :=
  Submodule.subset_span ⟨S, hS, rfl⟩

omit [Fintype V] in
private lemma occProfile_eq (S : Finset (V ×ₗ Fin N)) (v : V) :
    occProfile S v = (S.filter (fun p ↦ (ofLex p).1 = v)).card := by
  rfl

private lemma occProfile_add_occProfile_compl (S : Finset (V ×ₗ Fin N)) (v : V) :
    occProfile S v + occProfile Sᶜ v = N := by
  classical
  simp only [occProfile_eq]
  rw [← Finset.card_union_of_disjoint]
  · have hunion : S.filter (fun p ↦ (ofLex p).1 = v) ∪
        Sᶜ.filter (fun p ↦ (ofLex p).1 = v) =
        Finset.univ.filter (fun p : V ×ₗ Fin N ↦ (ofLex p).1 = v) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
      tauto
    rw [hunion]
    have hbij : (Finset.univ.filter (fun p : V ×ₗ Fin N ↦ (ofLex p).1 = v)).card =
        (Finset.univ : Finset (Fin N)).card := by
      refine Finset.card_bij (fun p _ ↦ (ofLex p).2) ?_ ?_ ?_
      · intro _ _
        exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact ofLex_inj.mp (Prod.ext (hp₁.trans hp₂.symm) heq)
      · intro a _
        exact ⟨modeIdx v a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [hbij, Finset.card_fin]
  · refine Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_compl] at h1 h2
    exact h2.1 h1.1

private lemma card_eq_sum_occProfile (S : Finset (V ×ₗ Fin N)) :
    S.card = ∑ v : V, occProfile S v := by
  simp only [occProfile_eq]
  rw [← Finset.card_biUnion]
  · congr 1
    ext p
    simp
  · intro u _ w _ huw
    refine Finset.disjoint_left.mpr fun p hpu hpw ↦ ?_
    simp only [Finset.mem_filter] at hpu hpw
    exact huw (hpu.2.symm.trans hpw.2)

private lemma linearMap_mem_span_of_mem {M : Type*} [AddCommGroup M] [Module ℝ M]
    (f : M →ₗ[ℝ] M) {s : Set M} {P : Submodule ℝ M} (hf : ∀ x ∈ s, f x ∈ P)
    {x : M} (hx : x ∈ Submodule.span ℝ s) : f x ∈ P :=
  Submodule.span_induction hf (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hx

/-- Complementing the occupation set puts single-hole configurations (`1/N` filling) in bijection
with single-`N`-on configurations (`(N - 1)/N` filling). -/
theorem isSingleNOccConfig_compl_iff (S : Finset (V ×ₗ Fin N)) :
    IsSingleNOccConfig Sᶜ ↔ IsSingleHoleConfig S := by
  classical
  by_cases hN : N = 0
  · subst hN
    have hS : S = ∅ := Finset.eq_empty_of_forall_notMem fun p _ ↦ Fin.elim0 (ofLex p).2
    subst hS
    have hocc : ∀ T : Finset (V ×ₗ Fin 0), ∀ v : V, occProfile T v = 0 := fun T v ↦ by
      rw [occProfile_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun p _ ↦ Fin.elim0 (ofLex p).2
    simp only [isSingleNOccConfig_iff, isSingleHoleConfig_iff, isSingleOccupancy_iff,
      Finset.card_empty, zero_add, hocc, Nat.zero_sub, and_self, implies_true]
    constructor
    · rintro ⟨h, _, huniq⟩
      exact ⟨fun _ ↦ by simp, (Fintype.card_eq_one_iff.mpr ⟨h, fun v ↦ huniq v trivial⟩).symm⟩
    · rintro ⟨_, h1⟩
      obtain ⟨h, huniq⟩ := Fintype.card_eq_one_iff.mp h1.symm
      exact ⟨h, trivial, fun v _ ↦ huniq v⟩
  · have hNpos : 1 ≤ N := Nat.pos_of_ne_zero hN
    constructor
    · rintro ⟨h, ⟨hh, hne⟩, _⟩
      have hprof_h : occProfile S h = 0 := by
        have := occProfile_add_occProfile_compl S h; omega
      have hprof_ne : ∀ v ≠ h, occProfile S v = 1 := fun v hv ↦ by
        have := occProfile_add_occProfile_compl S v; have := hne v hv; omega
      refine ⟨fun i ↦ ?_, ?_⟩
      · change occProfile S i ≤ 1
        by_cases hi : i = h <;> [subst hi; have := hprof_ne i hi] <;> omega
      · rw [card_eq_sum_occProfile, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h),
          hprof_h, zero_add]
        have hsum_er : ∑ v ∈ Finset.univ.erase h, occProfile S v =
            ∑ _ ∈ Finset.univ.erase h, (1 : ℕ) :=
          Finset.sum_congr rfl fun v hv ↦ hprof_ne v (Finset.mem_erase.mp hv).1
        rw [hsum_er, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_erase_of_mem (Finset.mem_univ h), Finset.card_univ]
        have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨h⟩
        omega
    · rintro ⟨hocc, hcard⟩
      let Z : Finset V := Finset.univ.filter fun v ↦ occProfile S v = 0
      have hle1 : ∀ v : V, occProfile S v ≤ 1 := fun v ↦ hocc v
      have hsum_eq :
          ∑ v : V, (occProfile S v + if occProfile S v = 0 then 1 else 0) = Fintype.card V := by
        calc ∑ v : V, (occProfile S v + if occProfile S v = 0 then 1 else 0)
            = ∑ _ : V, (1 : ℕ) :=
              Finset.sum_congr rfl fun v _ ↦ by have := hle1 v; split_ifs <;> omega
          _ = Fintype.card V := by simp
      rw [Finset.sum_add_distrib, ← card_eq_sum_occProfile, Finset.sum_boole,
        Nat.cast_id] at hsum_eq
      have hZcard : Z.card = 1 := by
        change S.card + Z.card = Fintype.card V at hsum_eq
        omega
      obtain ⟨h, hh⟩ := Finset.card_eq_one.mp hZcard
      have hv1 : ∀ v ≠ h, occProfile S v = 1 := fun v hv ↦ by
        have hnot : v ∉ Z := by rw [hh, Finset.mem_singleton]; exact hv
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        have := hle1 v
        omega
      refine ⟨h, ⟨?_, fun v hv ↦ ?_⟩, fun h' ⟨hh', _⟩ ↦ ?_⟩
      · have := occProfile_add_occProfile_compl S h
        have hmem : h ∈ Z := hh ▸ Finset.mem_singleton_self h
        have hh0 : occProfile S h = 0 := (Finset.mem_filter.mp hmem).2
        omega
      · have := occProfile_add_occProfile_compl S v; have := hv1 v hv; omega
      · have := occProfile_add_occProfile_compl S h'
        have hz : occProfile S h' = 0 := by omega
        have hmem : h' ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
        rw [hh, Finset.mem_singleton] at hmem
        exact hmem

/-- `particleHoleEquiv` maps `SingleHoleSubspace` onto `SingleNOccSubspace`. -/
theorem particleHoleEquiv_mem_singleNOccSubspace_iff (ψ : FockSpace V N) :
    particleHoleEquiv ψ ∈ SingleNOccSubspace (V := V) (N := N) ↔
      ψ ∈ SingleHoleSubspace (V := V) (N := N) := by
  have hfwd : ∀ φ ∈ SingleHoleSubspace (V := V) (N := N),
      particleHoleEquiv φ ∈ SingleNOccSubspace (V := V) (N := N) := fun φ hφ ↦
    linearMap_mem_span_of_mem (particleHoleEquiv (V := V) (N := N)).toLinearMap
      (by
        rintro _ ⟨S, hS, rfl⟩
        rw [LinearEquiv.coe_toLinearMap, particleHoleEquiv_fockBasis]
        exact Submodule.smul_mem _ _
          (fockBasis_mem_singleNOccSubspace ((isSingleNOccConfig_compl_iff S).mpr hS))) hφ
  have hbwd : ∀ φ ∈ SingleNOccSubspace (V := V) (N := N),
      particleHoleEquiv φ ∈ SingleHoleSubspace (V := V) (N := N) := fun φ hφ ↦
    linearMap_mem_span_of_mem (particleHoleEquiv (V := V) (N := N)).toLinearMap
      (by
        rintro _ ⟨T, hT, rfl⟩
        rw [LinearEquiv.coe_toLinearMap, particleHoleEquiv_fockBasis]
        exact Submodule.smul_mem _ _ (fockBasis_mem_singleHoleSubspace
          (by rw [← isSingleNOccConfig_compl_iff, compl_compl]; exact hT))) hφ
  refine ⟨fun h ↦ ?_, hfwd ψ⟩
  have h2 := hbwd (particleHoleEquiv ψ) h
  rw [particleHoleEquiv_apply, particleHoleEquiv_apply, ← LinearMap.comp_apply,
    particleHoleMap_comp_self, LinearMap.smul_apply, one_apply_eq_self] at h2
  have hback : ψ = ((-1 : ℝ) ^ (∑ p : V ×ₗ Fin N, modeRank p)) •
      (((-1 : ℝ) ^ (∑ p : V ×ₗ Fin N, modeRank p)) • ψ) := by
    rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  rw [hback]
  exact Submodule.smul_mem _ _ h2

/-- Projector onto the dual `(N - 1)/N`-filling sector with at least `N - 1` fermions at every
site (`n_v ≥ N - 1`). -/
noncomputable def nOccProj : Module.End ℝ (FockSpace V N) :=
  fockBasis.constr ℝ fun S ↦ if ∀ v : V, N - 1 ≤ occProfile S v then fockBasis S else 0

/-- Definitional expansion of `nOccProj`. -/
theorem nOccProj_def :
    (nOccProj : Module.End ℝ (FockSpace V N)) =
      fockBasis.constr ℝ fun S ↦
        if ∀ v : V, N - 1 ≤ occProfile S v then fockBasis S else 0 := by
  rfl

/-- Action of `nOccProj` on a Fock basis vector `fockBasis S`. -/
@[simp]
theorem nOccProj_fockBasis (S : Finset (V ×ₗ Fin N)) :
    nOccProj (fockBasis S) = if ∀ v : V, N - 1 ≤ occProfile S v then fockBasis S else 0 := by
  simp only [nOccProj_def, Module.Basis.constr_basis]

/-- `nOccProj` is idempotent. -/
theorem nOccProj_comp_self :
    (nOccProj : Module.End ℝ (FockSpace V N)) ∘ₗ nOccProj = nOccProj := by
  refine fockBasis.ext fun S ↦ ?_
  simp only [LinearMap.comp_apply, nOccProj_fockBasis]
  by_cases h : ∀ v : V, N - 1 ≤ occProfile S v
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), nOccProj_fockBasis,
      ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
  · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h), map_zero]

/-- `particleHoleEquiv` conjugates the Gutzwiller projector `gutzwillerProj` to `nOccProj`. -/
theorem nOccProj_particleHoleEquiv (ψ : FockSpace V N) :
    nOccProj (particleHoleEquiv ψ) = particleHoleEquiv (gutzwillerProj ψ) := by
  classical
  suffices hlin :
      nOccProj ∘ₗ (particleHoleEquiv (V := V) (N := N)).toLinearMap =
        (particleHoleEquiv (V := V) (N := N)).toLinearMap ∘ₗ gutzwillerProj from
    LinearMap.congr_fun hlin ψ
  refine fockBasis.ext fun S ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, particleHoleEquiv_fockBasis,
    map_smul, nOccProj_fockBasis, gutzwillerProj_fockBasis]
  have hiff : (∀ v : V, N - 1 ≤ occProfile Sᶜ v) ↔ IsSingleOccupancy S := by
    simp only [isSingleOccupancy_iff]
    refine forall_congr' fun v ↦ ?_
    have hsum := occProfile_add_occProfile_compl S v
    change N - 1 ≤ occProfile Sᶜ v ↔ occProfile S v ≤ 1
    omega
  split_ifs with h1 h2 h2
  · rw [particleHoleEquiv_fockBasis]
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · simp

/-- Projected bond hopping operator on the `n_v ≥ N - 1` sector. -/
noncomputable def projHoppingNOccOp (t : V → V → ℝ) (i j : V) :
    Module.End ℝ (FockSpace V N) :=
  nOccProj ∘ₗ hoppingOp t i j ∘ₗ nOccProj

/-- Definitional expansion of `projHoppingNOccOp`. -/
theorem projHoppingNOccOp_def (t : V → V → ℝ) (i j : V) :
    projHoppingNOccOp (N := N) t i j = nOccProj ∘ₗ hoppingOp t i j ∘ₗ nOccProj := by
  rfl

/-- Total projected kinetic hopping operator on the `n_v ≥ N - 1` sector, summed over undirected
edges of `G`. -/
noncomputable def totalHoppingNOccOp (G : SimpleGraph V) (t : V → V → ℝ) :
    Module.End ℝ (FockSpace V N) :=
  ((1 / 2 : ℝ)) • ∑ i : V, ∑ j : V,
    @ite _ (G.Adj i j) (Classical.propDecidable _) (projHoppingNOccOp t i j) 0

/-- Definitional expansion of `totalHoppingNOccOp`. -/
theorem totalHoppingNOccOp_def (G : SimpleGraph V) (t : V → V → ℝ) :
    (totalHoppingNOccOp G t : Module.End ℝ (FockSpace V N)) =
      ((1 / 2 : ℝ)) • ∑ i : V, ∑ j : V,
        @ite _ (G.Adj i j) (Classical.propDecidable _) (projHoppingNOccOp t i j) 0 := by
  rfl

/-- For `i ≠ j`, `particleHoleEquiv` maps `projHoppingOp t i j` to
`projHoppingNOccOp (-t) i j`. -/
theorem particleHoleEquiv_projHoppingOp (t : V → V → ℝ) {i j : V} (hij : i ≠ j)
    (ψ : FockSpace V N) :
    particleHoleEquiv (projHoppingOp t i j ψ) =
      projHoppingNOccOp (-t) i j (particleHoleEquiv ψ) := by
  simp only [projHoppingOp_def, projHoppingNOccOp_def, LinearMap.comp_apply]
  rw [← nOccProj_particleHoleEquiv, particleHoleEquiv_hoppingOp t hij,
    ← nOccProj_particleHoleEquiv]

/-- Under `particleHoleEquiv`, the `U = ∞` total hopping Hamiltonian `totalHoppingOp G t`
transforms into `totalHoppingNOccOp G (-t)` with opposite hopping sign. -/
theorem particleHoleEquiv_totalHoppingOp (G : SimpleGraph V) (t : V → V → ℝ)
    (ψ : FockSpace V N) :
    particleHoleEquiv (totalHoppingOp G t ψ) =
      totalHoppingNOccOp G (-t) (particleHoleEquiv ψ) := by
  classical
  rw [totalHoppingOp_def, totalHoppingNOccOp_def, LinearMap.smul_apply, LinearMap.smul_apply,
    map_smul]
  congr 1
  simp only [LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hadj : G.Adj i j
  · simp only [hadj, ↓reduceIte]
    exact particleHoleEquiv_projHoppingOp t (G.ne_of_adj hadj) ψ
  · simp [hadj]

/-- Under `particleHoleEquiv`, the density interaction `densityInteractionOp Vpot` becomes
`densityInteractionOp (fun n ↦ Vpot (fun v ↦ N - n v))`. -/
theorem particleHoleEquiv_densityInteractionOp (Vpot : (V → ℕ) → ℝ) (ψ : FockSpace V N) :
    particleHoleEquiv (densityInteractionOp Vpot ψ) =
      densityInteractionOp (fun n ↦ Vpot (fun v ↦ N - n v)) (particleHoleEquiv ψ) := by
  suffices hlin :
      (particleHoleEquiv (V := V) (N := N)).toLinearMap ∘ₗ densityInteractionOp Vpot =
        densityInteractionOp (fun n ↦ Vpot (fun v ↦ N - n v)) ∘ₗ
          (particleHoleEquiv (V := V) (N := N)).toLinearMap from
    LinearMap.congr_fun hlin ψ
  refine fockBasis.ext fun S ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    densityInteractionOp_fockBasis, map_smul, particleHoleEquiv_fockBasis]
  have hprof : (fun v ↦ N - occProfile Sᶜ v) = occProfile S := by
    ext v
    have hsum := occProfile_add_occProfile_compl S v
    omega
  rw [hprof, smul_comm]

/-- Image of the `U = ∞` Hubbard Hamiltonian `hubbardOp G params` under `particleHoleEquiv`. -/
theorem particleHoleEquiv_hubbardOp (G : SimpleGraph V) (params : HubbardParams G)
    (ψ : FockSpace V N) :
    particleHoleEquiv (hubbardOp G params ψ) =
      ((totalHoppingNOccOp G (-params.t) +
        nOccProj ∘ₗ densityInteractionOp (fun n ↦ params.Vpot (fun v ↦ N - n v)) ∘ₗ nOccProj) :
        Module.End ℝ (FockSpace V N)) (particleHoleEquiv ψ) := by
  rw [hubbardOp_def, LinearMap.add_apply, LinearMap.add_apply, map_add,
    particleHoleEquiv_totalHoppingOp]
  congr 1
  dsimp only [LinearMap.comp_apply]
  rw [← nOccProj_particleHoleEquiv, particleHoleEquiv_densityInteractionOp,
    ← nOccProj_particleHoleEquiv]

/-- `totalHoppingOp G t` maps `SingleHoleSubspace` into itself for arbitrary `t : V → V → ℝ`. -/
theorem totalHoppingOp_mem_singleHoleSubspace (G : SimpleGraph V) (t : V → V → ℝ)
    {ψ : FockSpace V N} (hψ : ψ ∈ SingleHoleSubspace (V := V) (N := N)) :
    totalHoppingOp G t ψ ∈ SingleHoleSubspace (V := V) (N := N) := by
  classical
  refine linearMap_mem_span_of_mem (totalHoppingOp G t) ?_ hψ
  rintro _ ⟨S, hS, rfl⟩
  obtain ⟨c, rfl, _⟩ := existsUnique_singleHoleState_of_isSingleHoleConfig hS
  rw [totalHoppingOp_def, LinearMap.smul_apply]
  simp only [LinearMap.sum_apply]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_)
  split_ifs with hadj
  · rw [projHoppingOp_fockBasis_singleHole t (G.ne_of_adj hadj) c]
    split_ifs with h1 h2
    · exact Submodule.smul_mem _ _
        (fockBasis_mem_singleHoleSubspace (c.hop _ h1).isSingleHoleConfig_toModeSet)
    · exact Submodule.smul_mem _ _
        (fockBasis_mem_singleHoleSubspace (c.hop _ h2).isSingleHoleConfig_toModeSet)
    · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

/-- `totalHoppingNOccOp G t` maps `SingleNOccSubspace` into itself. -/
theorem totalHoppingNOccOp_mem_singleNOccSubspace (G : SimpleGraph V) (t : V → V → ℝ)
    {ψ : FockSpace V N} (hψ : ψ ∈ SingleNOccSubspace (V := V) (N := N)) :
    totalHoppingNOccOp G t ψ ∈ SingleNOccSubspace (V := V) (N := N) := by
  have hpre : particleHoleEquiv.symm ψ ∈ SingleHoleSubspace (V := V) (N := N) := by
    rw [← particleHoleEquiv_mem_singleNOccSubspace_iff, LinearEquiv.apply_symm_apply]
    exact hψ
  have hhop := totalHoppingOp_mem_singleHoleSubspace G (-t) hpre
  rw [← particleHoleEquiv_mem_singleNOccSubspace_iff, particleHoleEquiv_totalHoppingOp,
    neg_neg, LinearEquiv.apply_symm_apply] at hhop
  exact hhop

end SingleNOccDuality

/-! ### 3. Bipartite sublattice gauge transformation and combined symmetry -/

section BipartiteGauge

variable {V : Type*} {N : ℕ}

/-- Linear transformation on the single-particle mode space `(V ×ₗ Fin N) → ℝ` scaling modes at
sites with `color v = true` by `-1` and modes at sites with `color v = false` by `+1`. -/
def bipartiteModeMap (color : V → Bool) :
    ((V ×ₗ Fin N) → ℝ) →ₗ[ℝ] ((V ×ₗ Fin N) → ℝ) where
  toFun f p := (if color (ofLex p).1 then (-1 : ℝ) else 1) * f p
  map_add' f g := by ext p; simp [mul_add]
  map_smul' r f := by ext p; simp [mul_left_comm]

/-- Evaluation of `bipartiteModeMap`. -/
@[simp]
theorem bipartiteModeMap_apply (color : V → Bool) (f : (V ×ₗ Fin N) → ℝ) (p : V ×ₗ Fin N) :
    bipartiteModeMap color f p = (if color (ofLex p).1 then (-1 : ℝ) else 1) * f p := by
  rfl

/-- `bipartiteModeMap color` is an involution. -/
theorem bipartiteModeMap_comp_self (color : V → Bool) :
    (bipartiteModeMap (V := V) (N := N) color).comp (bipartiteModeMap color) = LinearMap.id := by
  ext f p
  simp only [LinearMap.comp_apply, LinearMap.id_apply, bipartiteModeMap_apply]
  split_ifs <;> ring

private lemma ofLex_modeIdx_fst_eq (i : V) (a : Fin N) :
    (ofLex (modeIdx i a)).1 = i := by
  rfl

private lemma modeProj_apply_eq (i : V) (a : Fin N) (f : (V ×ₗ Fin N) → ℝ) :
    modeProj V N i a f = f (modeIdx i a) := by
  rfl

private lemma bipartiteModeMap_single [DecidableEq V] (color : V → Bool) (i : V) (a : Fin N)
    (r : ℝ) :
    bipartiteModeMap color (Pi.single (modeIdx i a) r) =
      (if color i then (-1 : ℝ) else 1) • Pi.single (modeIdx i a) r := by
  ext p
  simp only [bipartiteModeMap_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hp : p = modeIdx i a
  · subst hp
    rw [ofLex_modeIdx_fst_eq, Pi.single_eq_same]
  · simp [Pi.single_eq_of_ne hp]

private lemma modeProj_comp_bipartiteModeMap (color : V → Bool) (i : V) (a : Fin N) :
    (modeProj V N i a).comp (bipartiteModeMap color) =
      (if color i then (-1 : ℝ) else 1) • modeProj V N i a := by
  ext f
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, modeProj_apply_eq,
    bipartiteModeMap_apply, ofLex_modeIdx_fst_eq]

/-- The bipartite sublattice gauge algebra endomorphism on `FockSpace V N` induced by
`ExteriorAlgebra.map (bipartiteModeMap color)`. -/
noncomputable def bipartiteGaugeHom (color : V → Bool) :
    FockSpace V N →ₐ[ℝ] FockSpace V N :=
  ExteriorAlgebra.map (bipartiteModeMap color)

/-- Definitional expansion of `bipartiteGaugeHom`. -/
theorem bipartiteGaugeHom_def (color : V → Bool) :
    (bipartiteGaugeHom (V := V) (N := N) color : FockSpace V N →ₐ[ℝ] FockSpace V N) =
      ExteriorAlgebra.map (bipartiteModeMap color) := by
  rfl

/-- `bipartiteGaugeHom color` is involutive. -/
theorem bipartiteGaugeHom_comp_self (color : V → Bool) :
    AlgHom.comp (bipartiteGaugeHom (V := V) (N := N) color) (bipartiteGaugeHom color) =
      AlgHom.id ℝ (FockSpace V N) := by
  rw [bipartiteGaugeHom_def, ExteriorAlgebra.map_comp_map, bipartiteModeMap_comp_self,
    ExteriorAlgebra.map_id]

/-- The bipartite sublattice gauge transformation as an algebra automorphism
`FockSpace V N ≃ₐ[ℝ] FockSpace V N` sending `c†_{i,a} ↦ ±c†_{i,a}` and `c_{i,a} ↦ ±c_{i,a}`. -/
noncomputable def bipartiteGaugeEquiv (color : V → Bool) :
    FockSpace V N ≃ₐ[ℝ] FockSpace V N where
  toFun := bipartiteGaugeHom color
  invFun := bipartiteGaugeHom color
  left_inv ψ := AlgHom.congr_fun (bipartiteGaugeHom_comp_self color) ψ
  right_inv ψ := AlgHom.congr_fun (bipartiteGaugeHom_comp_self color) ψ
  map_mul' := map_mul (bipartiteGaugeHom color)
  map_add' := map_add (bipartiteGaugeHom color)
  commutes' := (bipartiteGaugeHom color).commutes

/-- Evaluation of `bipartiteGaugeEquiv` agrees with `bipartiteGaugeHom`. -/
theorem bipartiteGaugeEquiv_apply (color : V → Bool) (ψ : FockSpace V N) :
    bipartiteGaugeEquiv color ψ = bipartiteGaugeHom color ψ := by
  rfl

/-- `bipartiteGaugeEquiv color` is its own inverse. -/
theorem bipartiteGaugeEquiv_symm_apply (color : V → Bool) (ψ : FockSpace V N) :
    (bipartiteGaugeEquiv color).symm ψ = bipartiteGaugeEquiv color ψ := by
  rfl

/-- Applying `bipartiteGaugeEquiv color` twice yields the identity. -/
@[simp]
theorem bipartiteGaugeEquiv_comp_self (color : V → Bool) (ψ : FockSpace V N) :
    bipartiteGaugeEquiv color (bipartiteGaugeEquiv color ψ) = ψ :=
  AlgHom.congr_fun (bipartiteGaugeHom_comp_self color) ψ

/-- Under `bipartiteGaugeEquiv color`, `createOp i a` picks up the sublattice sign
`if color i then -1 else 1`. -/
theorem bipartiteGaugeEquiv_createOp [DecidableEq V] (color : V → Bool) (i : V) (a : Fin N)
    (ψ : FockSpace V N) :
    bipartiteGaugeEquiv color (createOp i a ψ) =
      (if color i then (-1 : ℝ) else 1) • createOp i a (bipartiteGaugeEquiv color ψ) := by
  rw [createOp_apply, createOp_apply, bipartiteGaugeEquiv_apply, bipartiteGaugeHom_def, map_mul,
    ExteriorAlgebra.map_apply_ι, bipartiteModeMap_single, map_smul, smul_mul_assoc]
  rfl

/-- Under `bipartiteGaugeEquiv color`, `annihilateOp i a` picks up the sublattice sign
`if color i then -1 else 1`. -/
theorem bipartiteGaugeEquiv_annihilateOp (color : V → Bool) (i : V) (a : Fin N)
    (ψ : FockSpace V N) :
    bipartiteGaugeEquiv color (annihilateOp i a ψ) =
      (if color i then (-1 : ℝ) else 1) • annihilateOp i a (bipartiteGaugeEquiv color ψ) := by
  have h := ExteriorAlgebra.contractLeft_map (bipartiteModeMap color) (modeProj V N i a) ψ
  rw [modeProj_comp_bipartiteModeMap, LinearMap.map_smul, LinearMap.smul_apply,
    ← bipartiteGaugeHom_def, ← bipartiteGaugeEquiv_apply, ← bipartiteGaugeEquiv_apply,
    ← annihilateOp_apply, ← annihilateOp_apply, map_smul] at h
  have h2 := congr_arg (fun x ↦ (if color i then (-1 : ℝ) else 1) • x) h
  rw [smul_smul] at h2
  have hsq : (if color i then (-1 : ℝ) else 1) * (if color i then (-1 : ℝ) else 1) = 1 := by
    split_ifs <;> norm_num
  rw [hsq, one_smul] at h2
  exact h2.symm

/-- Action of `bipartiteGaugeEquiv color` on a Fock basis vector `fockBasis S`: multiplies by
`(-1)` raised to the number of occupied modes on sites with `color v = true`. -/
@[simp]
theorem bipartiteGaugeEquiv_fockBasis [Fintype V] [LinearOrder V] (color : V → Bool)
    (S : Finset (V ×ₗ Fin N)) :
    bipartiteGaugeEquiv color (fockBasis S) =
      ((-1 : ℝ) ^ (S.filter (fun p ↦ color (ofLex p).1 = true)).card) • fockBasis S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [fockBasis_empty, vacuum_def, map_one]
    simp
  | @insert p T hp ih =>
    have hcre := createOp_fockBasis (ofLex p).1 (ofLex p).2 T
    have hp_eq : modeIdx (ofLex p).1 (ofLex p).2 = p := rfl
    simp only [hp_eq, hp, ↓reduceIte] at hcre
    have hbasis : fockBasis (insert p T) =
        ((-1 : ℝ) ^ (T.filter (· < p)).card) •
          createOp (ofLex p).1 (ofLex p).2 (fockBasis T) := by
      rw [hcre, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
    conv_lhs => rw [hbasis]
    rw [map_smul, bipartiteGaugeEquiv_createOp, ih, map_smul, smul_comm, smul_smul, hcre,
      smul_smul, smul_smul]
    congr 1
    set a := (T.filter (· < p)).card
    set b := (T.filter (fun q ↦ color (ofLex q).1 = true)).card
    have hpow : (-1 : ℝ) ^ a * (-1 : ℝ) ^ a = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    by_cases hc : color (ofLex p).1 = true
    · have hcard : ((insert p T).filter (fun q ↦ color (ofLex q).1 = true)).card = b + 1 := by
        simp only [b, Finset.filter_insert, hc, ↓reduceIte]
        exact Finset.card_insert_of_notMem (fun hmem ↦ hp (Finset.mem_filter.mp hmem).1)
      simp only [hc, ↓reduceIte]
      rw [hcard, pow_succ]
      calc (-1 : ℝ) * (-1 : ℝ) ^ a * (-1 : ℝ) ^ b * (-1 : ℝ) ^ a
          = ((-1 : ℝ) ^ a * (-1 : ℝ) ^ a) * ((-1 : ℝ) ^ b * -1) := by ring
        _ = (-1 : ℝ) ^ b * -1 := by rw [hpow, one_mul]
    · have hc' : color (ofLex p).1 = false := Bool.eq_false_iff.mpr hc
      have hcard : ((insert p T).filter (fun q ↦ color (ofLex q).1 = true)).card = b := by
        simp [b, Finset.filter_insert, hc']
      simp only [hc', Bool.false_eq_true, ↓reduceIte]
      rw [hcard]
      calc (1 : ℝ) * (-1 : ℝ) ^ a * (-1 : ℝ) ^ b * (-1 : ℝ) ^ a
          = ((-1 : ℝ) ^ a * (-1 : ℝ) ^ a) * (-1 : ℝ) ^ b := by ring
        _ = (-1 : ℝ) ^ b := by rw [hpow, one_mul]

/-- `bipartiteGaugeEquiv color` is unitary with respect to `fockInner`. -/
theorem fockInner_bipartiteGaugeEquiv [Fintype V] [LinearOrder V] (color : V → Bool)
    (ψ φ : FockSpace V N) :
    fockInner (bipartiteGaugeEquiv color ψ) (bipartiteGaugeEquiv color φ) = fockInner ψ φ := by
  have hadj : ∀ x y : FockSpace V N,
      fockInner (bipartiteGaugeEquiv color x) y = fockInner x (bipartiteGaugeEquiv color y) :=
    fockInner_linearMap_eq_of_basis (bipartiteGaugeHom (V := V) (N := N) color).toLinearMap
      (bipartiteGaugeHom (V := V) (N := N) color).toLinearMap fun S T ↦ by
      simp only [AlgHom.toLinearMap_apply, ← bipartiteGaugeEquiv_apply,
        bipartiteGaugeEquiv_fockBasis, fockInner_smul_left, fockInner_smul_right,
        fockInner_fockBasis]
      split_ifs with hST
      · subst hST; ring
      · simp
  rw [hadj, bipartiteGaugeEquiv_comp_self]

/-- `bipartiteGaugeEquiv color` commutes with the Gutzwiller projector `gutzwillerProj`. -/
theorem bipartiteGaugeEquiv_gutzwillerProj [Fintype V] [LinearOrder V] (color : V → Bool)
    (ψ : FockSpace V N) :
    bipartiteGaugeEquiv color (gutzwillerProj ψ) =
      gutzwillerProj (bipartiteGaugeEquiv color ψ) := by
  classical
  suffices hlin :
      (bipartiteGaugeHom (V := V) (N := N) color).toLinearMap ∘ₗ gutzwillerProj =
        gutzwillerProj ∘ₗ (bipartiteGaugeHom (V := V) (N := N) color).toLinearMap from
    LinearMap.congr_fun hlin ψ
  refine fockBasis.ext fun S ↦ ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← bipartiteGaugeEquiv_apply,
    bipartiteGaugeEquiv_fockBasis, gutzwillerProj_fockBasis, map_smul]
  split_ifs with hS
  · rw [bipartiteGaugeEquiv_fockBasis]
  · simp

/-- `bipartiteGaugeEquiv color` commutes with `nOccProj`. -/
theorem bipartiteGaugeEquiv_nOccProj [Fintype V] [LinearOrder V] (color : V → Bool)
    (ψ : FockSpace V N) :
    bipartiteGaugeEquiv color (nOccProj ψ) = nOccProj (bipartiteGaugeEquiv color ψ) := by
  suffices hlin :
      (bipartiteGaugeHom (V := V) (N := N) color).toLinearMap ∘ₗ nOccProj =
        nOccProj ∘ₗ (bipartiteGaugeHom (V := V) (N := N) color).toLinearMap from
    LinearMap.congr_fun hlin ψ
  refine fockBasis.ext fun S ↦ ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← bipartiteGaugeEquiv_apply,
    bipartiteGaugeEquiv_fockBasis, nOccProj_fockBasis, map_smul]
  split_ifs with hS
  · rw [bipartiteGaugeEquiv_fockBasis]
  · simp

/-- `bipartiteGaugeEquiv color` commutes with `densityInteractionOp Vpot`. -/
theorem bipartiteGaugeEquiv_densityInteractionOp [Fintype V] [LinearOrder V]
    (color : V → Bool) (Vpot : (V → ℕ) → ℝ) (ψ : FockSpace V N) :
    bipartiteGaugeEquiv color (densityInteractionOp Vpot ψ) =
      densityInteractionOp Vpot (bipartiteGaugeEquiv color ψ) := by
  suffices hlin :
      (bipartiteGaugeHom (V := V) (N := N) color).toLinearMap ∘ₗ densityInteractionOp Vpot =
        densityInteractionOp Vpot ∘ₗ (bipartiteGaugeHom (V := V) (N := N) color).toLinearMap from
    LinearMap.congr_fun hlin ψ
  refine fockBasis.ext fun S ↦ ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, ← bipartiteGaugeEquiv_apply,
    bipartiteGaugeEquiv_fockBasis, densityInteractionOp_fockBasis, map_smul]
  rw [smul_comm]

/-- `bipartiteGaugeEquiv color` preserves `SingleHoleSubspace`. -/
theorem bipartiteGaugeEquiv_mem_singleHoleSubspace_iff [Fintype V] [LinearOrder V]
    (color : V → Bool) (ψ : FockSpace V N) :
    bipartiteGaugeEquiv color ψ ∈ SingleHoleSubspace (V := V) (N := N) ↔
      ψ ∈ SingleHoleSubspace (V := V) (N := N) := by
  have hfwd : ∀ φ ∈ SingleHoleSubspace (V := V) (N := N),
      bipartiteGaugeEquiv color φ ∈ SingleHoleSubspace (V := V) (N := N) := fun φ hφ ↦
    linearMap_mem_span_of_mem (bipartiteGaugeHom (V := V) (N := N) color).toLinearMap
      (by
        rintro _ ⟨S, hS, rfl⟩
        rw [AlgHom.toLinearMap_apply, ← bipartiteGaugeEquiv_apply, bipartiteGaugeEquiv_fockBasis]
        exact Submodule.smul_mem _ _ (fockBasis_mem_singleHoleSubspace hS)) hφ
  refine ⟨fun h ↦ ?_, hfwd ψ⟩
  simpa using hfwd (bipartiteGaugeEquiv color ψ) h

/-- `bipartiteGaugeEquiv color` preserves `SingleNOccSubspace`. -/
theorem bipartiteGaugeEquiv_mem_singleNOccSubspace_iff [Fintype V] [LinearOrder V]
    (color : V → Bool) (ψ : FockSpace V N) :
    bipartiteGaugeEquiv color ψ ∈ SingleNOccSubspace (V := V) (N := N) ↔
      ψ ∈ SingleNOccSubspace (V := V) (N := N) := by
  have hfwd : ∀ φ ∈ SingleNOccSubspace (V := V) (N := N),
      bipartiteGaugeEquiv color φ ∈ SingleNOccSubspace (V := V) (N := N) := fun φ hφ ↦
    linearMap_mem_span_of_mem (bipartiteGaugeHom (V := V) (N := N) color).toLinearMap
      (by
        rintro _ ⟨S, hS, rfl⟩
        rw [AlgHom.toLinearMap_apply, ← bipartiteGaugeEquiv_apply, bipartiteGaugeEquiv_fockBasis]
        exact Submodule.smul_mem _ _ (fockBasis_mem_singleNOccSubspace hS)) hφ
  refine ⟨fun h ↦ ?_, hfwd ψ⟩
  simpa using hfwd (bipartiteGaugeEquiv color ψ) h

/-- When `i` and `j` lie on opposite sublattices (`color i ≠ color j`),
`bipartiteGaugeEquiv color` negates the bond hopping operator `hoppingOp t i j`. -/
theorem bipartiteGaugeEquiv_hoppingOp [LinearOrder V] (color : V → Bool) (t : V → V → ℝ)
    {i j : V} (hcol : color i ≠ color j) (ψ : FockSpace V N) :
    bipartiteGaugeEquiv color (hoppingOp t i j ψ) =
      hoppingOp (-t) i j (bipartiteGaugeEquiv color ψ) := by
  have hsign : (if color i then (-1 : ℝ) else 1) * (if color j then (-1 : ℝ) else 1) = -1 := by
    cases hi : color i <;> cases hj : color j <;> simp_all
  have hsign' : (if color j then (-1 : ℝ) else 1) * (if color i then (-1 : ℝ) else 1) = -1 := by
    rw [mul_comm, hsign]
  rw [hoppingOp_apply, hoppingOp_apply, map_smul, map_sum]
  simp only [Pi.neg_apply, neg_neg]
  simp_rw [map_add, bipartiteGaugeEquiv_createOp, bipartiteGaugeEquiv_annihilateOp, map_smul,
    smul_smul, hsign, hsign', neg_one_smul, ← neg_add]
  rw [Finset.sum_neg_distrib, smul_neg, neg_smul, neg_neg]

/-- Under a bipartite 2-coloring of `G`, `bipartiteGaugeEquiv color` maps `projHoppingOp t i j`
to `projHoppingOp (-t) i j` whenever `color i ≠ color j`. -/
theorem bipartiteGaugeEquiv_projHoppingOp [Fintype V] [LinearOrder V] (color : V → Bool)
    (t : V → V → ℝ) {i j : V} (hcol : color i ≠ color j) (ψ : FockSpace V N) :
    bipartiteGaugeEquiv color (projHoppingOp t i j ψ) =
      projHoppingOp (-t) i j (bipartiteGaugeEquiv color ψ) := by
  simp only [projHoppingOp_def, LinearMap.comp_apply]
  rw [bipartiteGaugeEquiv_gutzwillerProj, bipartiteGaugeEquiv_hoppingOp color t hcol,
    bipartiteGaugeEquiv_gutzwillerProj]

/-- Under a bipartite 2-coloring of `G`, `bipartiteGaugeEquiv color` maps
`projHoppingNOccOp t i j` to `projHoppingNOccOp (-t) i j` whenever `color i ≠ color j`. -/
theorem bipartiteGaugeEquiv_projHoppingNOccOp [Fintype V] [LinearOrder V] (color : V → Bool)
    (t : V → V → ℝ) {i j : V} (hcol : color i ≠ color j) (ψ : FockSpace V N) :
    bipartiteGaugeEquiv color (projHoppingNOccOp t i j ψ) =
      projHoppingNOccOp (-t) i j (bipartiteGaugeEquiv color ψ) := by
  simp only [projHoppingNOccOp_def, LinearMap.comp_apply]
  rw [bipartiteGaugeEquiv_nOccProj, bipartiteGaugeEquiv_hoppingOp color t hcol,
    bipartiteGaugeEquiv_nOccProj]

/-- On a bipartite graph `(G, color)`, `bipartiteGaugeEquiv color` conjugates `totalHoppingOp G t`
to `totalHoppingOp G (-t)`. -/
theorem bipartiteGaugeEquiv_totalHoppingOp [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (color : V → Bool) (hbip : ∀ {u v}, G.Adj u v → color u ≠ color v) (t : V → V → ℝ)
    (ψ : FockSpace V N) :
    bipartiteGaugeEquiv color (totalHoppingOp G t ψ) =
      totalHoppingOp G (-t) (bipartiteGaugeEquiv color ψ) := by
  classical
  rw [totalHoppingOp_def, totalHoppingOp_def, LinearMap.smul_apply, LinearMap.smul_apply,
    map_smul]
  congr 1
  simp only [LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hadj : G.Adj i j
  · simp only [hadj, ↓reduceIte]
    exact bipartiteGaugeEquiv_projHoppingOp color t (hbip hadj) ψ
  · simp [hadj]

/-- On a bipartite graph `(G, color)`, `bipartiteGaugeEquiv color` conjugates
`totalHoppingNOccOp G t` to `totalHoppingNOccOp G (-t)`. -/
theorem bipartiteGaugeEquiv_totalHoppingNOccOp [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (color : V → Bool) (hbip : ∀ {u v}, G.Adj u v → color u ≠ color v) (t : V → V → ℝ)
    (ψ : FockSpace V N) :
    bipartiteGaugeEquiv color (totalHoppingNOccOp G t ψ) =
      totalHoppingNOccOp G (-t) (bipartiteGaugeEquiv color ψ) := by
  classical
  rw [totalHoppingNOccOp_def, totalHoppingNOccOp_def, LinearMap.smul_apply, LinearMap.smul_apply,
    map_smul]
  congr 1
  simp only [LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hadj : G.Adj i j
  · simp only [hadj, ↓reduceIte]
    exact bipartiteGaugeEquiv_projHoppingNOccOp color t (hbip hadj) ψ
  · simp [hadj]

/-- On a bipartite graph `(G, color)`, `bipartiteGaugeEquiv color` conjugates `totalHoppingOp G t`
to `totalHoppingOp G (-t)` while fixing `densityInteractionOp` and `gutzwillerProj`. -/
theorem bipartiteGaugeEquiv_hubbardOp [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (params : HubbardParams G) (color : V → Bool)
    (hbip : ∀ {u v}, G.Adj u v → color u ≠ color v) (ψ : FockSpace V N) :
    bipartiteGaugeEquiv color (hubbardOp G params ψ) =
      ((totalHoppingOp G (-params.t) +
        gutzwillerProj ∘ₗ densityInteractionOp params.Vpot ∘ₗ gutzwillerProj) :
        Module.End ℝ (FockSpace V N)) (bipartiteGaugeEquiv color ψ) := by
  rw [hubbardOp_def, LinearMap.add_apply, LinearMap.add_apply, map_add,
    bipartiteGaugeEquiv_totalHoppingOp G color hbip params.t]
  congr 1
  dsimp only [LinearMap.comp_apply]
  rw [bipartiteGaugeEquiv_gutzwillerProj, bipartiteGaugeEquiv_densityInteractionOp,
    bipartiteGaugeEquiv_gutzwillerProj]

/-- Combining `particleHoleEquiv` and `bipartiteGaugeEquiv` leaves the bare bond hopping
`hoppingOp t i j` completely invariant whenever `color i ≠ color j` (`-(-t) = t`). -/
theorem bipartite_particleHole_hoppingOp [Fintype V] [LinearOrder V] (color : V → Bool)
    (t : V → V → ℝ) {i j : V} (hij : i ≠ j) (hcol : color i ≠ color j) (ψ : FockSpace V N) :
    bipartiteGaugeEquiv color (particleHoleEquiv (hoppingOp t i j ψ)) =
      hoppingOp t i j (bipartiteGaugeEquiv color (particleHoleEquiv ψ)) := by
  rw [particleHoleEquiv_hoppingOp t hij, bipartiteGaugeEquiv_hoppingOp color (-t) hcol, neg_neg]

/-- **Bipartite particle-hole symmetry**: on a bipartite graph `(G, color)`, the composition of
`particleHoleEquiv` and `bipartiteGaugeEquiv color` maps the `U = ∞` single-hole kinetic
Hamiltonian `totalHoppingOp G t` to the dual `N`-on kinetic Hamiltonian `totalHoppingNOccOp G t`
with the same hopping amplitudes `t` (`-(-t) = t`). -/
theorem bipartite_particleHole_symmetry [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (color : V → Bool) (hbip : ∀ {u v}, G.Adj u v → color u ≠ color v) (t : V → V → ℝ)
    (ψ : FockSpace V N) :
    bipartiteGaugeEquiv color (particleHoleEquiv (totalHoppingOp G t ψ)) =
      totalHoppingNOccOp G t (bipartiteGaugeEquiv color (particleHoleEquiv ψ)) := by
  rw [particleHoleEquiv_totalHoppingOp,
    bipartiteGaugeEquiv_totalHoppingNOccOp G color hbip (-t), neg_neg]

/-- The combined bipartite particle-hole transformation maps `SingleHoleSubspace` bijectively onto
`SingleNOccSubspace`. -/
theorem bipartite_particleHole_mem_singleNOccSubspace_iff [Fintype V] [LinearOrder V]
    (color : V → Bool) (ψ : FockSpace V N) :
    bipartiteGaugeEquiv color (particleHoleEquiv ψ) ∈ SingleNOccSubspace (V := V) (N := N) ↔
      ψ ∈ SingleHoleSubspace (V := V) (N := N) := by
  rw [bipartiteGaugeEquiv_mem_singleNOccSubspace_iff,
    particleHoleEquiv_mem_singleNOccSubspace_iff]

/-- At `SU(2)` half-filling (`N = 2`), the combined bipartite particle-hole map intertwines the
single-hole kinetic operator (`n_v ≤ 1`) and the single-doublon kinetic operator (`n_v ≥ 1`) with
the same hopping matrix `t`, while mapping single-hole states to single-doublon states. -/
theorem bipartite_particleHole_symmetry_su2 [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    (color : V → Bool) (hbip : ∀ {u v}, G.Adj u v → color u ≠ color v) (t : V → V → ℝ)
    (ψ : FockSpace V 2) :
    bipartiteGaugeEquiv color (particleHoleEquiv (totalHoppingOp G t ψ)) =
        totalHoppingNOccOp G t (bipartiteGaugeEquiv color (particleHoleEquiv ψ)) ∧
      (bipartiteGaugeEquiv color (particleHoleEquiv ψ) ∈ SingleNOccSubspace (V := V) (N := 2) ↔
        ψ ∈ SingleHoleSubspace (V := V) (N := 2)) :=
  ⟨bipartite_particleHole_symmetry G color hbip t ψ,
    bipartite_particleHole_mem_singleNOccSubspace_iff color ψ⟩

end BipartiteGauge

end Papers.arxiv_2307_09500
