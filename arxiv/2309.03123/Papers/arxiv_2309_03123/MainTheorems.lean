module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuliy Baryshnikov, Joseph Root, "A
   Topological Proof of The Gibbard-Satterthwaite Theorem", arXiv:2309.03123 (v1),
   https://arxiv.org/abs/2309.03123v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03123.ArrangementCohomology
public import Papers.arxiv_2309_03123.CycleHomology
public import Papers.arxiv_2309_03123.SocialChoiceEquivalence
public import Mathlib.LinearAlgebra.Dual.Basis

import Mathlib.RingTheory.Noetherian.Orzech

/-!
# Homology Bases, Dictators in Homology, and the Gibbard–Satterthwaite Theorem

Formalizes Sections 4.2–4.3 (`main.tex:107-109, 140-142, 304-345`) of Yuliy Baryshnikov and
Joseph Root, *A Topological Proof of the Gibbard-Satterthwaite Theorem* (`arXiv:2309.03123v1`),
under standard Lean axioms:

1. **Homology and dual cohomology bases (`main.tex:304-310`, Lemma 6)**:
   `profileHomologyBasis` and `profileCohomologyBasis` show `{h_1, ..., h_N}` and
   `{p_1^*(c^*), ..., p_N^*(c^*)}` are dual `ℤ`-bases of `H_{n-2}(|N_𝒫|; ℤ)` and
   `H^{n-2}(|N_𝒫|; ℤ)`, with `profileHomologyBasis_repr_apply` identifying coordinates.
2. **Homologous orientations (`main.tex:312-314`)**:
   `homologous_orientations` proves `h(G) = h(G')` whenever `G k = G' k` and all `G l, G' l`
   (`l ≠ k`) are acyclic (omitting the redundant acyclicity condition on `G k` from `main.tex:313`
   so it also applies at `main.tex:328`), yielding `profileCycleClass_eq_profileBasisClass` and
   `profileHomologyBasisOfTuple`.
3. **Dictators in homology (`main.tex:321-329`)**:
   `dictators_in_homology` and `dictators_in_homology_of_tuple` prove `(f_*(h_l), d^*) = 1` iff
   `l` is a dictator of `f`, and otherwise `0` (`3 ≤ n`).
4. **Muller–Satterthwaite and Gibbard–Satterthwaite (`main.tex:107-109, 140-142, 331-345`)**:
   `profileCycleClass_allCanonical_eq_sum_profileBasisClass`,
   `existsUnique_dictator_of_isMonotonic_of_isUnanimous`, `muller_satterthwaite`,
   `isMonotonic_and_isUnanimous_iff_surjective_and_isStrategyProof`, `gibbard_satterthwaite`, and
   the concrete `n = 3, N = 2` witness `gibbard_satterthwaite_witness_fin_three`.

## Main declarations
- `Papers.arxiv_2309_03123.profileHomologyBasis`, `profileHomologyBasis_apply`,
  `profileHomologyBasis_repr_apply`, `profileCohomologyBasis`, `profileCohomologyBasis_apply`,
  `profileHomologyBasisOfTuple`, `profileHomologyBasisOfTuple_apply`
- `Papers.arxiv_2309_03123.homologous_orientations`, `profileCycleClass_eq_profileBasisClass`
- `Papers.arxiv_2309_03123.dictators_in_homology`, `dictators_in_homology_of_tuple`
- `Papers.arxiv_2309_03123.profileCycleClass_allCanonical_eq_sum_profileBasisClass`,
  `existsUnique_dictator_of_isMonotonic_of_isUnanimous`, `muller_satterthwaite`,
  `isMonotonic_and_isUnanimous_iff_surjective_and_isStrategyProof`, `gibbard_satterthwaite`,
  `gibbard_satterthwaite_witness_fin_three`

## Source correspondence
- `main.tex:304-310` (Lemma): `profileHomologyBasis`, `profileCohomologyBasis`,
  `profileHomologyBasis_repr_apply`, `profileHomologyBasisOfTuple`.
- `main.tex:312-314`: `homologous_orientations`,
  `profileCycleClass_eq_profileBasisClass`.
- `main.tex:321-329`: `dictators_in_homology`,
  `dictators_in_homology_of_tuple`.
- `main.tex:140-142, 331`: `profileCycleClass_allCanonical_eq_sum_profileBasisClass`,
  `existsUnique_dictator_of_isMonotonic_of_isUnanimous`, `muller_satterthwaite`.
- `main.tex:107-109, 335-345`: `isMonotonic_and_isUnanimous_iff_surjective_and_isStrategyProof`,
  `gibbard_satterthwaite`, `gibbard_satterthwaite_witness_fin_three`.

## Formalization Notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2309_03123

open AbstractSimplicialComplex CategoryTheory SocialChoice

private abbrev profileHom (n N : ℕ) :=
  (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (n - 2)).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Realization (profileNerve n N))) : Type)

private abbrev outcomeKron {n N : ℕ} [NeZero n] (hn : 3 ≤ n) (f : Profile (Fin n) N → Fin n)
    (hf_mono : IsMonotonic f) (hf_unan : IsUnanimous f) (c : profileHom n N) : ℤ :=
  ((TopCat.of (Realization (outcomeNerve n (by omega)))).singularKronecker ℤ (n - 2)
    (outcomeCohomologyGen hn)) ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ)
    (n - 2)).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (inducedSimplicialMap (by omega) f
    hf_mono hf_unan).realizationMap)) c)

private lemma int_smul_eq_zsmul {A : Type*} [AddCommGroup A] [Module ℤ A] (r : ℤ) (x : A) :
    @HSMul.hSMul ℤ A A (@instHSMul ℤ A DistribMulAction.toDistribSMul.toSMul) r x =
      @HSMul.hSMul ℤ A A (@instHSMul ℤ A ZSMul.toSMul) r x :=
  (Int.cast_smul_eq_zsmul ℤ r x).trans rfl

/-! ### 1. Homology and Dual Cohomology Bases of `N_𝒫` (`main.tex:304-310`) -/

private def profileKroneckerEval {n N : ℕ} (hn : 3 ≤ n) : profileHom n N →ₗ[ℤ] (Fin N → ℤ) where
  toFun x l := ((TopCat.of (Realization (profileNerve n N))).singularKronecker ℤ (n - 2)
    (profileDualBasisClass hn l)) x
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' r x := funext fun l ↦ by
    dsimp only
    rw [int_smul_eq_zsmul r x, map_zsmul, zsmul_eq_mul, RingHom.id_apply, Pi.smul_apply,
      smul_eq_mul, Int.cast_id]

private lemma profileKroneckerEval_bijective {n N : ℕ} (hn : 3 ≤ n) :
    Function.Bijective (profileKroneckerEval (n := n) (N := N) hn) := by
  have hsurj : Function.Surjective (profileKroneckerEval (n := n) (N := N) hn) := fun c ↦ by
    refine ⟨∑ k : Fin N, c k • profileBasisClass hn k, funext fun l ↦ ?_⟩
    dsimp only [profileKroneckerEval, LinearMap.coe_mk, AddHom.coe_mk]; rw [map_sum]
    have hsum : ∑ k : Fin N, ((TopCat.of (Realization (profileNerve n N))).singularKronecker ℤ
        (n - 2) (profileDualBasisClass hn l)) (c k • profileBasisClass hn k) =
        ∑ k : Fin N, if k = l then c k else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [map_zsmul, zsmul_eq_mul, Int.cast_id,
          kronecker_profileDualBasisClass_profileBasisClass, mul_ite, mul_one, mul_zero]
    rw [hsum, Finset.sum_ite_eq']; simp
  let eH := singularHomologyProfileNerveEquiv (n := n) (N := N) hn
  let endom := (profileKroneckerEval (n := n) (N := N) hn).comp eH.symm.toLinearMap
  have hendom_inj := IsNoetherian.injective_of_surjective_endomorphism endom
    (hsurj.comp eH.symm.surjective)
  refine ⟨fun x y hxy ↦ eH.injective (hendom_inj ?_), hsurj⟩
  simpa [endom] using hxy

private def profileKroneckerEvalEquiv {n N : ℕ} (hn : 3 ≤ n) :
    profileHom n N ≃ₗ[ℤ] (Fin N → ℤ) :=
  LinearEquiv.ofBijective _ (profileKroneckerEval_bijective hn)

/-- **Lemma 6 (homology basis)** (`main.tex:304-310`): `{h_1, ..., h_N}` is a `ℤ`-basis of
`H_{n-2}(|N_𝒫|; ℤ)` for `3 ≤ n`. -/
def profileHomologyBasis {n N : ℕ} (hn : 3 ≤ n) :
    Module.Basis (Fin N) ℤ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (n - 2)).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Realization (profileNerve n N))) : Type) :=
  Module.Basis.ofEquivFun (profileKroneckerEvalEquiv hn)

@[simp] theorem profileHomologyBasis_apply {n N : ℕ} (hn : 3 ≤ n) (l : Fin N) :
    profileHomologyBasis hn l = profileBasisClass hn l := by
  rw [profileHomologyBasis, Module.Basis.coe_ofEquivFun]
  exact (LinearEquiv.symm_apply_eq (profileKroneckerEvalEquiv hn)).mpr <| funext fun k ↦ by
    change Pi.single (M := fun _ ↦ ℤ) l 1 k =
      ((TopCat.of (Realization (profileNerve n N))).singularKronecker ℤ (n - 2)
        (profileDualBasisClass hn k)) (profileBasisClass hn l)
    rw [kronecker_profileDualBasisClass_profileBasisClass, Pi.single_apply]; simp only [eq_comm]

theorem profileHomologyBasis_repr_apply {n N : ℕ} (hn : 3 ≤ n)
    (x : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (n - 2)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Realization (profileNerve n N)))) (l : Fin N) :
    (profileHomologyBasis hn).repr x l =
      ((TopCat.of (Realization (profileNerve n N))).singularKronecker ℤ (n - 2)
        (profileDualBasisClass hn l)) x := by
  rw [profileHomologyBasis, Module.Basis.ofEquivFun_repr_apply]; rfl

private def profileCohomologyDualEquiv {n N : ℕ} (hn : 3 ≤ n) :
    (TopCat.of (Realization (profileNerve n N))).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (n - 2) ≃ₗ[ℤ] Module.Dual ℤ (profileHom n N) :=
  (LinearEquiv.ofBijective _ (singularKronecker_profileNerve_bijective hn)).trans
    ModuleCat.homLinearEquiv

/-- **Lemma 6 (dual cohomology basis)** (`main.tex:304-310`): `{p_1^*(c^*), ..., p_N^*(c^*)}` is
the dual `ℤ`-basis of `H^{n-2}(|N_𝒫|; ℤ)` for `3 ≤ n`. -/
def profileCohomologyBasis {n N : ℕ} (hn : 3 ≤ n) :
    Module.Basis (Fin N) ℤ
      ((TopCat.of (Realization (profileNerve n N))).singularCohomology
        (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) (n - 2)) :=
  (profileHomologyBasis hn).dualBasis.map (profileCohomologyDualEquiv hn).symm

@[simp] theorem profileCohomologyBasis_apply {n N : ℕ} (hn : 3 ≤ n) (l : Fin N) :
    profileCohomologyBasis hn l = profileDualBasisClass hn l := by
  rw [profileCohomologyBasis, Module.Basis.map_apply]
  refine (LinearEquiv.symm_apply_eq (profileCohomologyDualEquiv hn)).mpr ?_
  refine (profileHomologyBasis hn).ext fun k ↦ ?_
  rw [Module.Basis.dualBasis_apply_self, profileHomologyBasis_apply]
  change (if k = l then (1 : ℤ) else 0) =
    ((TopCat.of (Realization (profileNerve n N))).singularKronecker ℤ (n - 2)
      (profileDualBasisClass hn l)) (profileBasisClass hn k)
  exact (kronecker_profileDualBasisClass_profileBasisClass hn k l).symm

/-! ### 2. Homologous Orientations (`main.tex:312-314`) -/

/-- **Corollary 1** (`main.tex:312-314`): Two orientation
tuples agreeing at voter `k` and acyclic at every `l ≠ k` represent the same homology class
`h(G) = h(G')` in `H_{n-2}(|N_𝒫|; ℤ)`. -/
theorem homologous_orientations {n N : ℕ} (hn : 3 ≤ n)
    {G G' : Fin N → CycleOrientation n} {k : Fin N} (hGk : G k = G' k)
    (hG_acyc : ∀ l : Fin N, l ≠ k → IsAcyclicOrientation (G l) ∧ IsAcyclicOrientation (G' l)) :
    profileCycleClass hn G = profileCycleClass hn G' := by
  apply (profileHomologyBasis hn).repr.injective; ext l
  rw [profileHomologyBasis_repr_apply, profileHomologyBasis_repr_apply,
    kronecker_profileDualBasisClass_profileCycleClass,
    kronecker_profileDualBasisClass_profileCycleClass]
  by_cases hlk : l = k
  · subst hlk; rw [hGk]
  · obtain ⟨h1, h2⟩ := hG_acyc l hlk
    rw [kronecker_prefCohomologyGen_prefCycleClass_of_isAcyclicOrientation hn h1,
      kronecker_prefCohomologyGen_prefCycleClass_of_isAcyclicOrientation hn h2]

/-- Any orientation tuple `G` with `G k = canonicalCycle n` and `G l` acyclic for all `l ≠ k`
represents `profileBasisClass hn k`. -/
theorem profileCycleClass_eq_profileBasisClass {n N : ℕ} (hn : 3 ≤ n)
    {G : Fin N → CycleOrientation n} {k : Fin N} (hGk : G k = canonicalCycle n)
    (hG_acyc : ∀ l : Fin N, l ≠ k → IsAcyclicOrientation (G l)) :
    profileCycleClass hn G = profileBasisClass hn k := by
  rw [profileBasisClass_def]
  refine homologous_orientations hn (k := k) ?_ fun l hl ↦ ⟨hG_acyc l hl, ?_⟩
  · rw [basisOrientationTuple_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hGk]
  · rw [basisOrientationTuple_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hl]
    exact isAcyclicOrientation_canonicalAcyclic hn

/-- Any family of orientation tuples `(G_tuple l)` with `G_tuple l l = canonicalCycle n` and
`G_tuple l k` acyclic for `k ≠ l` yields the same `ℤ`-basis `{h(G_tuple l)}` of
`H_{n-2}(|N_𝒫|; ℤ)`. -/
def profileHomologyBasisOfTuple {n N : ℕ} (hn : 3 ≤ n)
    (G_tuple : Fin N → Fin N → CycleOrientation n)
    (hdiag : ∀ l : Fin N, G_tuple l l = canonicalCycle n)
    (hacyc : ∀ l k : Fin N, k ≠ l → IsAcyclicOrientation (G_tuple l k)) :
    Module.Basis (Fin N) ℤ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (n - 2)).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Realization (profileNerve n N))) : Type) :=
  let heq : (fun l ↦ profileCycleClass hn (G_tuple l)) = ⇑(profileHomologyBasis hn) :=
    funext fun l ↦ (profileCycleClass_eq_profileBasisClass hn (hdiag l) (hacyc l)).trans
      (profileHomologyBasis_apply hn l).symm
  Module.Basis.mk
    (heq.symm ▸ (profileHomologyBasis hn).linearIndependent)
    (heq.symm ▸ (profileHomologyBasis hn).span_eq.ge)

@[simp] theorem profileHomologyBasisOfTuple_apply {n N : ℕ} (hn : 3 ≤ n)
    (G_tuple : Fin N → Fin N → CycleOrientation n)
    (hdiag : ∀ l : Fin N, G_tuple l l = canonicalCycle n)
    (hacyc : ∀ l k : Fin N, k ≠ l → IsAcyclicOrientation (G_tuple l k)) (l : Fin N) :
    profileHomologyBasisOfTuple hn G_tuple hdiag hacyc l = profileCycleClass hn (G_tuple l) := by
  rw [profileHomologyBasisOfTuple, Module.Basis.coe_mk]

/-! ### 3. Dictators in Homology (`main.tex:321-329`) -/

private lemma cycleStep_ne_self {n : ℕ} (hn : 3 ≤ n) (m : Fin n) : cycleStep hn m ≠ m := by
  intro hEq; have hval := congrArg Fin.val hEq; have hm := m.isLt
  by_cases h : (m : ℕ) + 1 < n
  · rw [cycleStep_of_succ_lt hn h] at hval; dsimp at hval; omega
  · rw [cycleStep_of_not_succ_lt hn h] at hval; dsimp at hval; omega

private lemma inducedVertexMap_cycleEdge_eq_or {n N : ℕ} (hn : 3 ≤ n)
    (f : Profile (Fin n) N → Fin n) (m : Fin n) (σ : Fin N → Bool) :
    inducedVertexMap f (cycleEdge hn m, σ) = m ∨
      inducedVertexMap f (cycleEdge hn m, σ) = cycleStep hn m := by
  rw [inducedVertexMap_def]; have hm := m.isLt
  by_cases h : (m : ℕ) + 1 < n
  · have h1 : (cycleEdge hn m, σ).1.1.1 = m := by rw [cycleEdge_of_succ_lt hn h]
    have h2 : (cycleEdge hn m, σ).1.1.2 = cycleStep hn m := by
      rw [cycleEdge_of_succ_lt hn h, cycleStep_of_succ_lt hn h]
    split_ifs <;> [exact Or.inr h2; exact Or.inl h1]
  · have h1 : (cycleEdge hn m, σ).1.1.1 = cycleStep hn m := by
      rw [cycleEdge_of_not_succ_lt hn h, cycleStep_of_not_succ_lt hn h]
    have h2 : (cycleEdge hn m, σ).1.1.2 = m := by
      rw [cycleEdge_of_not_succ_lt hn h]; exact Fin.ext (by dsimp; omega)
    split_ifs <;> [exact Or.inl h2; exact Or.inr h1]

private lemma inducedVertexMap_cycleEdge_eq_cycleStep_of_mem {n N : ℕ} [NeZero n] (hn : 3 ≤ n)
    {f : Profile (Fin n) N → Fin n} (hf_mono : IsMonotonic f) (hf_unan : IsUnanimous f)
    (m : Fin n) (σ : Fin N → Bool) (P : Profile (Fin n) N)
    (hP : P ∈ profileCoverSet (cycleEdge hn m, σ)) (hfP : f P = m) :
    inducedVertexMap f (cycleEdge hn m, σ) = cycleStep hn m := by
  have hmem : m ∈ outcomeCoverSet (inducedVertexMap f (cycleEdge hn m, σ)) :=
    hfP ▸ image_profileCoverSet_subset_inducedVertexMap hf_mono hf_unan
      (cycleEdge hn m, σ) ⟨P, hP, rfl⟩
  exact (inducedVertexMap_cycleEdge_eq_or hn f m σ).resolve_left
    (mem_outcomeCoverSet_iff.mp hmem).symm

private lemma inducedVertexMap_cycleEdge_canonical {n N : ℕ} [NeZero n] (hn : 3 ≤ n)
    {f : Profile (Fin n) N → Fin n} (hf_mono : IsMonotonic f) (hf_unan : IsUnanimous f)
    (m : Fin n) :
    inducedVertexMap f (cycleEdge hn m, fun _ : Fin N ↦ canonicalCycle n m) = cycleStep hn m := by
  let P₀ : Profile (Fin n) N := fun _ ↦ (stdLinearPreference n).moveToTop m
  have htop : ∀ k : Fin N, (P₀ k).top = m := fun _ ↦ LinearPreference.top_moveToTop _ m
  refine inducedVertexMap_cycleEdge_eq_cycleStep_of_mem hn hf_mono hf_unan m _ P₀
    (mem_profileCoverSet_iff.mpr fun k ↦ ?_) (hf_unan P₀ m htop)
  rw [mem_prefCoverSet_cycleEdge_iff hn, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ← htop k]
  exact (P₀ k).top_rel_of_ne (by rw [htop k]; exact cycleStep_ne_self hn m)

private lemma exists_acyclic_two_step_update {n : ℕ} (hn : 3 ≤ n) {g : CycleOrientation n}
    (hg : IsAcyclicOrientation g) (m₀ : Fin n) (b : Bool) :
    ∃ (g₁ g₂ : CycleOrientation n),
      IsAcyclicOrientation g₁ ∧ IsAcyclicOrientation g₂ ∧ g₂ m₀ = b ∧
      (g₁ = g ∨ ∃ m₁, g₁ = Function.update g m₁ (!g m₁)) ∧
      (g₂ = Function.update g₁ m₀ b) := by
  let g' := Function.update g m₀ b
  by_cases hg' : IsAcyclicOrientation g'
  · exact ⟨g, g', hg, hg', Function.update_self m₀ b g, Or.inl rfl, rfl⟩
  · have hcyc : g' = forwardCycle n ∨ g' = reverseCycle n := by
      rwa [isAcyclicOrientation_iff, not_and_or, not_not, not_not] at hg'
    obtain ⟨m₁, hm1_mem⟩ := Finset.card_pos.mp <| by
      rw [Finset.card_erase_of_mem (Finset.mem_univ m₀), Finset.card_fin]; omega
    have hm₁ : m₁ ≠ m₀ := (Finset.mem_erase.mp hm1_mem).1
    obtain ⟨m₂, hm2_mem⟩ := Finset.card_pos.mp <| by
      rw [Finset.card_erase_of_mem hm1_mem, Finset.card_erase_of_mem (Finset.mem_univ m₀),
        Finset.card_fin]; omega
    have hm₂₁ : m₂ ≠ m₁ := (Finset.mem_erase.mp hm2_mem).1
    have hm₂₀ : m₂ ≠ m₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hm2_mem).2).1
    let g₁ := Function.update g m₁ (!g m₁); let g₂ := Function.update g₁ m₀ b
    have hg₁_m1 : g₁ m₁ = !g' m₁ := by simp [g₁, g', hm₁]
    have hg₁_m2 : g₁ m₂ = g' m₂ := by simp [g₁, g', hm₂₁, hm₂₀]
    have hg₂_m0 : g₂ m₀ = g' m₀ := by simp [g₂, g']
    have hg₂_m1 : g₂ m₁ = !g' m₁ := by simp [g₂, hm₁, hg₁_m1]
    have hacyc_pair : ∀ (h : CycleOrientation n) {i j : Fin n},
        h i = !g' i → h j = g' j → IsAcyclicOrientation h := fun h {i j} hi hj ↦
      isAcyclicOrientation_iff.mpr <| by
        rcases hcyc with hfor | hrev <;> refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
        · have := congrFun hc i; rw [hi, hfor] at this; simp at this
        · have := congrFun hc j; rw [hj, hfor] at this; simp at this
        · have := congrFun hc j; rw [hj, hrev] at this; simp at this
        · have := congrFun hc i; rw [hi, hrev] at this; simp at this
    exact ⟨g₁, g₂, hacyc_pair g₁ hg₁_m1 hg₁_m2, hacyc_pair g₂ hg₂_m1 hg₂_m0,
      Function.update_self m₀ b g₁, Or.inr ⟨m₁, rfl⟩, rfl⟩

private lemma inducedVertexMap_eq_of_acyclic_single_update {n N : ℕ} [NeZero n] (hn : 3 ≤ n)
    {f : Profile (Fin n) N → Fin n} (hf_mono : IsMonotonic f) (hf_unan : IsUnanimous f)
    {l k : Fin N} (hkl : k ≠ l) {G : Fin N → CycleOrientation n}
    (hG_acyc : ∀ j ≠ l, IsAcyclicOrientation (G j))
    (hkron : outcomeKron hn f hf_mono hf_unan (profileCycleClass hn G) ≠ 0)
    (m₀ : Fin n) (b : Bool) (hacyc' : IsAcyclicOrientation (Function.update (G k) m₀ b)) :
    ∀ m : Fin n,
      inducedVertexMap f (profileCycleVertex hn (Function.update G k
        (Function.update (G k) m₀ b)) m) = inducedVertexMap f (profileCycleVertex hn G m) := by
  let G' := Function.update G k (Function.update (G k) m₀ b)
  have hclass : profileCycleClass hn G' = profileCycleClass hn G :=
    homologous_orientations hn (k := l)
      (by dsimp only [G']; rw [Function.update_of_ne hkl.symm]) fun j hj ↦
      ⟨by dsimp only [G']; by_cases hjk : j = k
          · subst hjk; rw [Function.update_self]; exact hacyc'
          · rw [Function.update_of_ne hjk]; exact hG_acyc j hj, hG_acyc j hj⟩
  have hinj :
      Function.Injective (fun m : Fin n ↦ inducedVertexMap f (profileCycleVertex hn G m)) :=
    by_contra fun hnot ↦ hkron <| by
      rw [outcomeKron,
        inducedHomology_profileCycleClass_eq_zero_of_not_injective hn hf_mono hf_unan hnot,
        map_zero]
  have hinj' :
      Function.Injective (fun m : Fin n ↦ inducedVertexMap f (profileCycleVertex hn G' m)) :=
    by_contra fun hnot ↦ hkron <| by
      rw [outcomeKron, ← hclass,
        inducedHomology_profileCycleClass_eq_zero_of_not_injective hn hf_mono hf_unan hnot,
        map_zero]
  have hbij' :
      Function.Bijective (fun m : Fin n ↦ inducedVertexMap f (profileCycleVertex hn G' m)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj', rfl⟩
  have hagree : ∀ m ≠ m₀, inducedVertexMap f (profileCycleVertex hn G' m) =
      inducedVertexMap f (profileCycleVertex hn G m) := fun m hm ↦ by
    have hv : profileCycleVertex hn G' m = profileCycleVertex hn G m := by
      rw [profileCycleVertex_apply, profileCycleVertex_apply]
      refine Prod.ext rfl (funext fun j ↦ ?_)
      by_cases hjk : j = k <;> simp [G', hjk, hm]
    rw [hv]
  intro m; by_cases hmm₀ : m = m₀
  · subst hmm₀; obtain ⟨m₁, hm₁⟩ := hbij'.2 (inducedVertexMap f (profileCycleVertex hn G m))
    dsimp only at hm₁; by_cases hm₁m : m₁ = m
    · rw [hm₁m] at hm₁; exact hm₁
    · exact absurd (hinj ((hagree m₁ hm₁m).symm.trans hm₁)) hm₁m
  · exact hagree m hmm₀

private lemma inducedVertexMap_eq_basisVertex_of_kronecker_ne_zero {n N : ℕ} [NeZero n]
    (hn : 3 ≤ n) {f : Profile (Fin n) N → Fin n} (hf_mono : IsMonotonic f)
    (hf_unan : IsUnanimous f) {l : Fin N}
    (hkron : outcomeKron hn f hf_mono hf_unan (profileBasisClass hn l) ≠ 0)
    (m : Fin n) (σ : Fin N → Bool) (hσl : σ l = canonicalCycle n m) :
    inducedVertexMap f (cycleEdge hn m, σ) =
      inducedVertexMap f (profileCycleVertex hn (basisOrientationTuple n l) m) := by
  let G₀ := basisOrientationTuple n l
  have hstep : ∀ r : ℕ, r ≤ N → ∃ G : Fin N → CycleOrientation n,
      G l = canonicalCycle n ∧ (∀ k ≠ l, IsAcyclicOrientation (G k)) ∧
      (∀ k : Fin N, (k : ℕ) < r → G k m = σ k) ∧
      (∀ m' : Fin n, inducedVertexMap f (profileCycleVertex hn G m') =
        inducedVertexMap f (profileCycleVertex hn G₀ m')) := by
    intro r hr; induction r with
    | zero =>
      refine ⟨G₀, ?_, fun k hk ↦ ?_, fun _ hk ↦ absurd hk (Nat.not_lt_zero _), fun _ ↦ rfl⟩
      · dsimp only [G₀]
        rw [basisOrientationTuple_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · dsimp only [G₀]
        rw [basisOrientationTuple_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
        exact isAcyclicOrientation_canonicalAcyclic hn
    | succ r ih =>
      obtain ⟨G, hGl, hG_acyc, hG_prefix, hG_vert⟩ := ih (Nat.le_of_succ_le hr)
      let k : Fin N := ⟨r, hr⟩
      have hG_kron : outcomeKron hn f hf_mono hf_unan (profileCycleClass hn G) ≠ 0 := by
        rwa [profileCycleClass_eq_profileBasisClass hn hGl hG_acyc]
      by_cases hkl : k = l
      · refine ⟨G, hGl, hG_acyc, fun j hj ↦ ?_, hG_vert⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
        · exact hG_prefix j hlt
        · rw [show j = k from Fin.ext heq, hkl, hGl, hσl]
      · obtain ⟨g₁, g₂, hg₁, hg₂, hg₂m, hstep1, hstep2⟩ :=
          exists_acyclic_two_step_update hn (hG_acyc k hkl) m (σ k)
        let G₁ := Function.update G k g₁; let G₂ := Function.update G k g₂
        have hG₁_l : G₁ l = canonicalCycle n := by
          dsimp only [G₁]; rw [Function.update_of_ne (Ne.symm hkl), hGl]
        have hG₁_acyc : ∀ j ≠ l, IsAcyclicOrientation (G₁ j) := fun j hj ↦ by
          dsimp only [G₁]; by_cases hjk : j = k
          · subst hjk; rw [Function.update_self]; exact hg₁
          · rw [Function.update_of_ne hjk]; exact hG_acyc j hj
        have hG₁_vert : ∀ m' : Fin n, inducedVertexMap f (profileCycleVertex hn G₁ m') =
            inducedVertexMap f (profileCycleVertex hn G m') := by
          rcases hstep1 with rfl | ⟨m₁, hm₁⟩
          · intro m'; simp [G₁, Function.update_eq_self]
          · dsimp only [G₁]; rw [hm₁]
            exact inducedVertexMap_eq_of_acyclic_single_update hn hf_mono hf_unan hkl hG_acyc
              hG_kron m₁ (!G k m₁) (hm₁ ▸ hg₁)
        have hG₁_kron : outcomeKron hn f hf_mono hf_unan (profileCycleClass hn G₁) ≠ 0 := by
          rwa [profileCycleClass_eq_profileBasisClass hn hG₁_l hG₁_acyc]
        have hG₂_eq : G₂ = Function.update G₁ k (Function.update (G₁ k) m (σ k)) := by
          ext j e; by_cases hjk : j = k <;> simp [G₂, G₁, hjk, hstep2]
        have hG₂_vert : ∀ m' : Fin n, inducedVertexMap f (profileCycleVertex hn G₂ m') =
            inducedVertexMap f (profileCycleVertex hn G₁ m') := by
          rw [hG₂_eq]
          exact inducedVertexMap_eq_of_acyclic_single_update hn hf_mono hf_unan hkl hG₁_acyc
            hG₁_kron m (σ k) (by simpa [G₁, hstep2] using hg₂)
        refine ⟨G₂, by dsimp only [G₂]; rw [Function.update_of_ne (Ne.symm hkl), hGl],
          fun j hj ↦ ?_, fun j hj ↦ ?_,
          fun m' ↦ (hG₂_vert m').trans ((hG₁_vert m').trans (hG_vert m'))⟩
        · dsimp only [G₂]; by_cases hjk : j = k
          · subst hjk; rw [Function.update_self]; exact hg₂
          · rw [Function.update_of_ne hjk]; exact hG_acyc j hj
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · have hjk : j ≠ k := fun h ↦ by subst h; exact Nat.lt_irrefl _ hlt
            dsimp only [G₂]; rw [Function.update_of_ne hjk]; exact hG_prefix j hlt
          · dsimp only [G₂]; rw [show j = k from Fin.ext heq, Function.update_self, hg₂m]
  obtain ⟨GN, _, _, hGN_eq, hGN_vert⟩ := hstep N le_rfl
  have hv : profileCycleVertex hn GN m = (cycleEdge hn m, σ) := by
    rw [profileCycleVertex_apply]; exact Prod.ext rfl (funext fun k ↦ hGN_eq k k.isLt)
  exact hv ▸ hGN_vert m

private lemma inducedVertexMap_eq_cycleStep_of_kronecker_ne_zero {n N : ℕ} [NeZero n] (hn : 3 ≤ n)
    {f : Profile (Fin n) N → Fin n} (hf_mono : IsMonotonic f) (hf_unan : IsUnanimous f)
    {l : Fin N} (hkron : outcomeKron hn f hf_mono hf_unan (profileBasisClass hn l) ≠ 0)
    (m : Fin n) (σ : Fin N → Bool) (hσl : σ l = canonicalCycle n m) :
    inducedVertexMap f (cycleEdge hn m, σ) = cycleStep hn m :=
  (inducedVertexMap_eq_basisVertex_of_kronecker_ne_zero hn hf_mono hf_unan hkron m σ hσl).trans
    ((inducedVertexMap_eq_basisVertex_of_kronecker_ne_zero hn hf_mono hf_unan hkron m
      (fun _ ↦ canonicalCycle n m) rfl).symm.trans
      (inducedVertexMap_cycleEdge_canonical hn hf_mono hf_unan m))

private lemma dictator_of_kronecker_ne_zero {n N : ℕ} [NeZero n] (hn : 3 ≤ n)
    {f : Profile (Fin n) N → Fin n} (hf_mono : IsMonotonic f) (hf_unan : IsUnanimous f)
    {l : Fin N} (hkron : outcomeKron hn f hf_mono hf_unan (profileBasisClass hn l) ≠ 0) :
    ∀ P : Profile (Fin n) N, f P = (P l).top := by
  classical
  intro P; let a : Fin n := (P l).top
  let rk : Fin n → ℕ := fun x ↦ ((x : ℕ) + n - (a : ℕ)) % n
  have hrk_mod (z : Fin n) : (rk z + (a : ℕ)) % n = (z : ℕ) := by
    dsimp only [rk]
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (by have := a.isLt; omega), Nat.add_mod_right,
      Nat.mod_eq_of_lt z.isLt]
  have hrk_inj : Function.Injective rk := fun x y hxy ↦ Fin.ext <|
    (hrk_mod x).symm.trans ((congrArg (fun t ↦ (t + (a : ℕ)) % n) hxy).trans (hrk_mod y))
  let Qa : LinearPreference (Fin n) := LinearPreference.ofRank rk hrk_inj
  let P' : Profile (Fin n) N := Function.update P l Qa
  have hQa_mem : ∀ m : Fin n, cycleStep hn m ≠ a →
      Qa ∈ prefCoverSet (cycleEdge hn m, canonicalCycle n m) := fun m hma ↦ by
    rw [mem_prefCoverSet_cycleEdge_iff hn, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    simp only [Qa, LinearPreference.ofRank_rel_iff]; dsimp only [rk]
    have ha := a.isLt; have hm := m.isLt
    by_cases hsucc : (m : ℕ) + 1 < n
    · have hma' : (m : ℕ) + 1 ≠ (a : ℕ) :=
        fun h ↦ hma (by rw [cycleStep_of_succ_lt hn hsucc]; exact Fin.ext h)
      rw [cycleStep_of_succ_lt hn hsucc]; dsimp only
      by_cases hlt : (m : ℕ) + 1 < (a : ℕ)
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      · have hle : (a : ℕ) ≤ (m : ℕ) := by omega
        rw [show (m : ℕ) + n - (a : ℕ) = n + ((m : ℕ) - (a : ℕ)) by omega,
          show (m : ℕ) + 1 + n - (a : ℕ) = n + ((m : ℕ) + 1 - (a : ℕ)) by omega,
          Nat.add_mod_left, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]; omega
    · have ha0 : (a : ℕ) ≠ 0 :=
        fun h ↦ hma (by rw [cycleStep_of_not_succ_lt hn hsucc]; exact Fin.ext h.symm)
      rw [cycleStep_of_not_succ_lt hn hsucc]; dsimp only
      rw [show (m : ℕ) = n - 1 by omega, show n - 1 + n - (a : ℕ) = n + (n - 1 - (a : ℕ)) by
        omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.zero_add,
        Nat.mod_eq_of_lt (by omega)]; omega
  have hfP'_ne : ∀ m : Fin n, cycleStep hn m ≠ a → f P' ≠ cycleStep hn m := fun m hma ↦ by
    let σm : Fin N → Bool := fun k ↦
      if k = l then canonicalCycle n m
      else decide ((P' k).rel (cycleEdge hn m).1.1 (cycleEdge hn m).1.2)
    have hP'_mem : P' ∈ profileCoverSet (cycleEdge hn m, σm) :=
      mem_profileCoverSet_iff.mpr fun k ↦ by
        by_cases hkl : k = l
        · subst hkl; simp only [σm, ↓reduceIte, P', Function.update_self]; exact hQa_mem m hma
        · simp only [σm, hkl, ↓reduceIte, mem_prefCoverSet_iff]
          by_cases hrel : (P' k).rel (cycleEdge hn m).1.1 (cycleEdge hn m).1.2
          · simp [hrel]
          · rcases (P' k).trichotomous (cycleEdge hn m).1.1 (cycleEdge hn m).1.2 with h | heq | h
            · exact absurd h hrel
            · exact absurd heq (ne_of_lt (cycleEdge hn m).2)
            · simpa [hrel] using h
    have hind := inducedVertexMap_eq_cycleStep_of_kronecker_ne_zero hn hf_mono hf_unan hkron m σm
      (by simp [σm])
    have hcov := image_profileCoverSet_subset_inducedVertexMap hf_mono hf_unan
      (cycleEdge hn m, σm) ⟨P', hP'_mem, rfl⟩
    rwa [hind, mem_outcomeCoverSet_iff] at hcov
  have hfP' : f P' = a := by
    by_contra hne; obtain ⟨m, hm⟩ := (cycleStep_bijective hn).2 (f P')
    exact hfP'_ne m (hm.symm ▸ hne) hm.symm
  refine hf_mono P' P a hfP' fun k b hkb ↦ ?_
  by_cases hkl : k = l
  · subst hkl; exact (P k).top_rel_of_ne (Qa.ne_of_rel (by simpa [P'] using hkb)).symm
  · simpa [P', hkl] using hkb

private lemma inducedVertexMap_dictator_cycleStep {n N : ℕ} [NeZero n] (hn : 3 ≤ n)
    {f : Profile (Fin n) N → Fin n} (hf_mono : IsMonotonic f) (hf_unan : IsUnanimous f)
    {l : Fin N} (hdict : ∀ P : Profile (Fin n) N, f P = (P l).top)
    {G : Fin N → CycleOrientation n} (hGl : G l = canonicalCycle n) (m : Fin n) :
    inducedVertexMap f (profileCycleVertex hn G m) = cycleStep hn m := by
  classical
  rw [profileCycleVertex_apply]
  let P : Profile (Fin n) N := fun k ↦
    if k = l then (stdLinearPreference n).moveToTop m
    else (prefCoverSet_nonempty (cycleEdge hn m, G k m)).some
  refine inducedVertexMap_cycleEdge_eq_cycleStep_of_mem hn hf_mono hf_unan m _ P
    (mem_profileCoverSet_iff.mpr fun k ↦ ?_) ?_
  · by_cases hkl : k = l
    · subst hkl; dsimp only [P]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mem_prefCoverSet_cycleEdge_iff hn, hGl,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have htop : ((stdLinearPreference n).moveToTop m).top = m :=
        LinearPreference.top_moveToTop _ m
      have hrel := ((stdLinearPreference n).moveToTop m).top_rel_of_ne
        (by rw [htop]; exact cycleStep_ne_self hn m)
      rwa [htop] at hrel
    · dsimp only [P]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkl]
      exact (prefCoverSet_nonempty _).some_mem
  · rw [hdict P]; dsimp only [P]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, LinearPreference.top_moveToTop]

/-- **Proposition 1** (`main.tex:321-329`): For a
monotonic and unanimous social choice function `f` (`3 ≤ n`), `(f_*(h_l), d^*) = 1` if and only if
voter `l` is a dictator of `f`, and otherwise `(f_*(h_l), d^*) = 0`. -/
theorem dictators_in_homology {n N : ℕ} [NeZero n] (hn : 3 ≤ n) {f : Profile (Fin n) N → Fin n}
    (hf_mono : IsMonotonic f) (hf_unan : IsUnanimous f) (l : Fin N) :
    (((TopCat.of (Realization (outcomeNerve n (by omega)))).singularKronecker ℤ (n - 2)
      (outcomeCohomologyGen hn)) ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ)
      (n - 2)).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (inducedSimplicialMap (by omega) f
      hf_mono hf_unan).realizationMap)) (profileBasisClass hn l)) = 1 ↔
      ∀ P : Profile (Fin n) N, f P = (P l).top) ∧
    ((¬ ∀ P : Profile (Fin n) N, f P = (P l).top) →
      ((TopCat.of (Realization (outcomeNerve n (by omega)))).singularKronecker ℤ (n - 2)
        (outcomeCohomologyGen hn)) ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ)
        (n - 2)).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (inducedSimplicialMap (by omega) f
        hf_mono hf_unan).realizationMap)) (profileBasisClass hn l)) = 0) := by
  have hdict_one : (∀ P : Profile (Fin n) N, f P = (P l).top) →
      outcomeKron hn f hf_mono hf_unan (profileBasisClass hn l) = 1 := fun hdict ↦ by
    rw [profileBasisClass_def]
    have hstep (m : Fin n) :
        inducedVertexMap f (profileCycleVertex hn (basisOrientationTuple n l) m) =
          cycleStep hn m :=
      inducedVertexMap_dictator_cycleStep hn hf_mono hf_unan hdict
        (by rw [basisOrientationTuple_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]) m
    exact (kronecker_inducedHomology_profileCycleClass_of_injective hn hf_mono hf_unan
      (fun a b hab ↦ (cycleStep_bijective hn).1 (by
        dsimp only at hab; rwa [hstep a, hstep b] at hab))).2 hstep
  refine ⟨⟨fun h1 ↦ dictator_of_kronecker_ne_zero hn hf_mono hf_unan
    (by dsimp only [outcomeKron]; rw [h1]; decide), hdict_one⟩, fun hnd ↦ ?_⟩
  by_contra hne0
  exact hnd (dictator_of_kronecker_ne_zero hn hf_mono hf_unan
    (by dsimp only [outcomeKron] at hne0; exact hne0))

/-- Generalization of `dictators_in_homology` to any tuple `G` with `G l = canonicalCycle n` and
`G k` acyclic for `k ≠ l`. -/
theorem dictators_in_homology_of_tuple {n N : ℕ} [NeZero n] (hn : 3 ≤ n)
    {f : Profile (Fin n) N → Fin n} (hf_mono : IsMonotonic f) (hf_unan : IsUnanimous f)
    {G : Fin N → CycleOrientation n} {l : Fin N} (hGl : G l = canonicalCycle n)
    (hG_acyc : ∀ k : Fin N, k ≠ l → IsAcyclicOrientation (G k)) :
    (((TopCat.of (Realization (outcomeNerve n (by omega)))).singularKronecker ℤ (n - 2)
      (outcomeCohomologyGen hn)) ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ)
      (n - 2)).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (inducedSimplicialMap (by omega) f
      hf_mono hf_unan).realizationMap)) (profileCycleClass hn G)) = 1 ↔
      ∀ P : Profile (Fin n) N, f P = (P l).top) ∧
    ((¬ ∀ P : Profile (Fin n) N, f P = (P l).top) →
      ((TopCat.of (Realization (outcomeNerve n (by omega)))).singularKronecker ℤ (n - 2)
        (outcomeCohomologyGen hn)) ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ)
        (n - 2)).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (inducedSimplicialMap (by omega) f
        hf_mono hf_unan).realizationMap)) (profileCycleClass hn G)) = 0) := by
  rw [profileCycleClass_eq_profileBasisClass hn hGl hG_acyc]
  exact dictators_in_homology hn hf_mono hf_unan l

/-! ### 4. Muller–Satterthwaite and Gibbard–Satterthwaite (`main.tex:107-109, 331-345`) -/

/-- The all-canonical cycle class `h(ĝ, ..., ĝ)` decomposes in `H_{n-2}(|N_𝒫|; ℤ)` as the sum
`∑ l : Fin N, h_l` (`main.tex:331`). -/
theorem profileCycleClass_allCanonical_eq_sum_profileBasisClass {n N : ℕ} (hn : 3 ≤ n) :
    profileCycleClass hn (fun _ : Fin N ↦ canonicalCycle n) =
      ∑ l : Fin N, profileBasisClass hn l := by
  apply (profileHomologyBasis hn).repr.injective; ext k
  rw [profileHomologyBasis_repr_apply, profileHomologyBasis_repr_apply,
    kronecker_profileDualBasisClass_profileCycleClass,
    ← prefHomologyGen_def, kronecker_prefCohomologyGen_prefHomologyGen, map_sum]
  have hsum : ∑ l : Fin N, ((TopCat.of (Realization (profileNerve n N))).singularKronecker ℤ
      (n - 2) (profileDualBasisClass hn k)) (profileBasisClass hn l) =
      ∑ l : Fin N, if l = k then (1 : ℤ) else 0 :=
    Finset.sum_congr rfl fun l _ ↦ kronecker_profileDualBasisClass_profileBasisClass hn l k
  rw [hsum, Finset.sum_ite_eq']; simp

/-- **Muller–Satterthwaite (unique dictator)**: For `3 ≤ n`, every monotonic and unanimous social
choice function `f : Profile (Fin n) N → Fin n` admits a unique dictator (`main.tex:331`). -/
theorem existsUnique_dictator_of_isMonotonic_of_isUnanimous {n N : ℕ} [NeZero n] (hn : 3 ≤ n)
    {f : Profile (Fin n) N → Fin n} (hf_mono : IsMonotonic f) (hf_unan : IsUnanimous f) :
    ∃! l : Fin N, ∀ P : Profile (Fin n) N, f P = (P l).top := by
  let G : Fin N → CycleOrientation n := fun _ ↦ canonicalCycle n
  have hG_step : ∀ m : Fin n, inducedVertexMap f (profileCycleVertex hn G m) = cycleStep hn m :=
    fun m ↦ by
      rw [profileCycleVertex_apply]
      exact inducedVertexMap_cycleEdge_canonical hn hf_mono hf_unan m
  have hG_one : outcomeKron hn f hf_mono hf_unan (profileCycleClass hn G) = 1 :=
    (kronecker_inducedHomology_profileCycleClass_of_injective hn hf_mono hf_unan
      (fun a b hab ↦ (cycleStep_bijective hn).1 (by
        dsimp only at hab; rwa [hG_step a, hG_step b] at hab))).2 hG_step
  let c : Fin N → ℤ := fun l ↦ outcomeKron hn f hf_mono hf_unan (profileBasisClass hn l)
  have hsum : ∑ l : Fin N, c l = 1 := by
    rw [← hG_one, profileCycleClass_allCanonical_eq_sum_profileBasisClass hn]
    dsimp only [c, outcomeKron]; rw [map_sum, map_sum]
  have hnonneg : ∀ l : Fin N, 0 ≤ c l := fun l ↦ by
    dsimp only [c, outcomeKron]; by_cases h : ∀ P : Profile (Fin n) N, f P = (P l).top
    · rw [(dictators_in_homology hn hf_mono hf_unan l).1.mpr h]; norm_num
    · rw [(dictators_in_homology hn hf_mono hf_unan l).2 h]
  obtain ⟨l₀, hl₀_ne⟩ : ∃ l₀ : Fin N, c l₀ ≠ 0 := by
    by_contra hall; push Not at hall; simp [hall] at hsum
  have hl₀_dict : ∀ P : Profile (Fin n) N, f P = (P l₀).top := by
    by_contra hnot; exact hl₀_ne ((dictators_in_homology hn hf_mono hf_unan l₀).2 hnot)
  refine ⟨l₀, hl₀_dict, fun l₁ hl₁_dict ↦ ?_⟩; by_contra hne
  have hc₀ : c l₀ = 1 := (dictators_in_homology hn hf_mono hf_unan l₀).1.mpr hl₀_dict
  have hc₁ : c l₁ = 1 := (dictators_in_homology hn hf_mono hf_unan l₁).1.mpr hl₁_dict
  have hle : ∑ l ∈ ({l₀, l₁} : Finset (Fin N)), c l ≤ ∑ l : Fin N, c l :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ ↦ hnonneg l
  rw [Finset.sum_pair (Ne.symm hne), hc₀, hc₁, hsum] at hle; omega

/-- **Theorem 2 (Muller–Satterthwaite)** (`main.tex:140-142, 331`): For `n ≥ 3`, a social choice
function `f : Profile (Fin n) N → Fin n` is Maskin monotonic and unanimous iff it is
dictatorial. -/
theorem muller_satterthwaite {n N : ℕ} [NeZero n] (hn : 3 ≤ n) (f : Profile (Fin n) N → Fin n) :
    (IsMonotonic f ∧ IsUnanimous f) ↔ IsDictatorial f :=
  ⟨fun ⟨hmono, hunan⟩ ↦
    (existsUnique_dictator_of_isMonotonic_of_isUnanimous hn hmono hunan).exists,
    fun hdict ↦ ⟨hdict.isMonotonic, hdict.isUnanimous⟩⟩

/-- **Proposition 2** (`main.tex:335-343`): A social choice function
`f : Profile (Fin n) N → Fin n` is Maskin monotonic and unanimous if and only if it is surjective
and strategy-proof. -/
theorem isMonotonic_and_isUnanimous_iff_surjective_and_isStrategyProof {n N : ℕ} [NeZero n]
    (f : Profile (Fin n) N → Fin n) :
    (IsMonotonic f ∧ IsUnanimous f) ↔ (Function.Surjective f ∧ IsStrategyProof f) :=
  SocialChoice.isMonotonic_and_isUnanimous_iff_surjective_and_isStrategyProof f

/-- **Theorem 1 (Gibbard–Satterthwaite)** (`main.tex:107-109, 345`): For `n ≥ 3`, a social choice
function `f : Profile (Fin n) N → Fin n` is surjective and strategy-proof iff it is
dictatorial. -/
theorem gibbard_satterthwaite {n N : ℕ} [NeZero n] (hn : 3 ≤ n) (f : Profile (Fin n) N → Fin n) :
    (Function.Surjective f ∧ IsStrategyProof f) ↔ IsDictatorial f :=
  (isMonotonic_and_isUnanimous_iff_surjective_and_isStrategyProof f).symm.trans
    (muller_satterthwaite hn f)

/-- Concrete intended-domain witness (`n = 3, N = 2`): `SocialChoice.dictatorRule (Fin 3) 0`
jointly satisfies surjectivity, strategy-proofness, Maskin monotonicity, unanimity, dictatorship,
`(f_*(h_0), d^*) = 1`, and `(f_*(h_1), d^*) = 0`. -/
theorem gibbard_satterthwaite_witness_fin_three :
    Function.Surjective (dictatorRule (Fin 3) (0 : Fin 2)) ∧
      IsStrategyProof (dictatorRule (Fin 3) (0 : Fin 2)) ∧
      IsDictatorial (dictatorRule (Fin 3) (0 : Fin 2)) ∧
      ∃ (hf_mono : IsMonotonic (dictatorRule (Fin 3) (0 : Fin 2)))
        (hf_unan : IsUnanimous (dictatorRule (Fin 3) (0 : Fin 2))),
        ((TopCat.of (Realization (outcomeNerve 3 (by omega)))).singularKronecker ℤ (3 - 2)
          (outcomeCohomologyGen (by omega : 3 ≤ 3)))
          ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (3 - 2)).obj
            (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (inducedSimplicialMap (by omega)
              (dictatorRule (Fin 3) (0 : Fin 2)) hf_mono hf_unan).realizationMap))
            (profileBasisClass (by omega : 3 ≤ 3) (0 : Fin 2))) = 1 ∧
        ((TopCat.of (Realization (outcomeNerve 3 (by omega)))).singularKronecker ℤ (3 - 2)
          (outcomeCohomologyGen (by omega : 3 ≤ 3)))
          ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (3 - 2)).obj
            (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (inducedSimplicialMap (by omega)
              (dictatorRule (Fin 3) (0 : Fin 2)) hf_mono hf_unan).realizationMap))
            (profileBasisClass (by omega : 3 ≤ 3) (1 : Fin 2))) = 0 := by
  have hprops := dictatorFinThree_properties
  refine ⟨hprops.2.2.2.2, hprops.2.2.2.1, hprops.1, hprops.2.1, hprops.2.2.1, ?_, ?_⟩
  · exact (dictators_in_homology (by omega : 3 ≤ 3) hprops.2.1 hprops.2.2.1 (0 : Fin 2)).1.mpr
      fun _ ↦ rfl
  · refine (dictators_in_homology (by omega : 3 ≤ 3) hprops.2.1 hprops.2.2.1 (1 : Fin 2)).2 ?_
    intro hdict
    let P : Profile (Fin 3) 2 := fun l ↦
      if l = 0 then (stdLinearPreference 3).moveToTop 0 else (stdLinearPreference 3).moveToTop 1
    have h0 : dictatorRule (Fin 3) (0 : Fin 2) P = 0 := by simp [P, dictatorRule_apply]
    have h1 : (P (1 : Fin 2)).top = 1 := by simp [P]
    exact absurd ((h0.symm.trans (hdict P)).trans h1) (by decide)

end Papers.arxiv_2309_03123
