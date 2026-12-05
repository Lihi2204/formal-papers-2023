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

/-!
# Canonical Inner Product and Self-Adjointness on Fermionic Fock Space

This module defines the Euclidean inner product `fockInner` on `FockSpace V N` induced by the
canonical orthonormal occupation-subset basis `fockBasis`, proves bilinearity, positive
definiteness, orthonormality, creation/annihilation adjointness (`fockInner_createOp`), and
self-adjointness of the `U = ∞` `SU(N)` Hubbard Hamiltonian (`fockInner_hubbardOp_symm`).

## Main declarations

* `fockInner`: Euclidean inner product on `FockSpace V N` in `fockBasis`.
* `fockInner_symm`, `fockInner_add_left`, `fockInner_add_right`, `fockInner_smul_left`,
  `fockInner_smul_right`, `fockInner_sum_left`, `fockInner_sum_right`: bilinearity.
* `fockInner_self_nonneg`, `fockInner_self_eq_zero`, `fockInner_fockBasis`,
  `linearIndependent_of_fockInner_orthonormal`: inner-product positivity and orthonormality.
* `fockInner_linearMap_eq_of_basis`, `fockInner_createOp`, `fockInner_hubbardOp_symm`:
  adjointness of creation/annihilation operators and self-adjointness of `hubbardOp`.

## Source correspondence

* `main.tex` (`arXiv:2307.09500v1`), Section
  (Eqs. (4)–(7)) and Section  (Eqs. (13)–(15)): inner product
  `⟨σ | ⋯ | τ⟩` and Rayleigh-quotient variational characterization of ground states.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2307_09500

section InnerProduct

variable {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}

/-- Canonical Euclidean inner product on `FockSpace V N` in the occupation-subset basis
`fockBasis`. -/
@[expose] noncomputable def fockInner (ψ φ : FockSpace V N) : ℝ :=
  ∑ S : Finset (V ×ₗ Fin N), fockBasis.repr ψ S * fockBasis.repr φ S

/-- Symmetry of `fockInner`. -/
theorem fockInner_symm (ψ φ : FockSpace V N) : fockInner ψ φ = fockInner φ ψ :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Left additivity of `fockInner`. -/
theorem fockInner_add_left (ψ₁ ψ₂ φ : FockSpace V N) :
    fockInner (ψ₁ + ψ₂) φ = fockInner ψ₁ φ + fockInner ψ₂ φ := by
  simp [fockInner, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `fockInner`. -/
theorem fockInner_add_right (ψ φ₁ φ₂ : FockSpace V N) :
    fockInner ψ (φ₁ + φ₂) = fockInner ψ φ₁ + fockInner ψ φ₂ := by
  rw [fockInner_symm, fockInner_add_left, fockInner_symm φ₁, fockInner_symm φ₂]

/-- Left scalar multiplication for `fockInner`. -/
theorem fockInner_smul_left (r : ℝ) (ψ φ : FockSpace V N) :
    fockInner (r • ψ) φ = r * fockInner ψ φ := by
  simp [fockInner, mul_assoc, Finset.mul_sum]

/-- Right scalar multiplication for `fockInner`. -/
theorem fockInner_smul_right (r : ℝ) (ψ φ : FockSpace V N) :
    fockInner ψ (r • φ) = r * fockInner ψ φ := by
  rw [fockInner_symm, fockInner_smul_left, fockInner_symm]

/-- Left zero vanishing of `fockInner`. -/
@[simp]
theorem fockInner_zero_left (φ : FockSpace V N) : fockInner (0 : FockSpace V N) φ = 0 := by
  simp [fockInner]

/-- Right zero vanishing of `fockInner`. -/
@[simp]
theorem fockInner_zero_right (ψ : FockSpace V N) : fockInner ψ (0 : FockSpace V N) = 0 := by
  simp [fockInner]

/-- Left finite-sum linearity of `fockInner`. -/
theorem fockInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → FockSpace V N)
    (φ : FockSpace V N) : fockInner (∑ i ∈ s, f i) φ = ∑ i ∈ s, fockInner (f i) φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => simp [Finset.sum_insert ha, fockInner_add_left, ih]

/-- Right finite-sum linearity of `fockInner`. -/
theorem fockInner_sum_right {ι : Type*} (s : Finset ι) (ψ : FockSpace V N)
    (f : ι → FockSpace V N) : fockInner ψ (∑ i ∈ s, f i) = ∑ i ∈ s, fockInner ψ (f i) := by
  rw [fockInner_symm, fockInner_sum_left]
  exact Finset.sum_congr rfl fun i _ ↦ fockInner_symm _ _

/-- Nonnegativity of `fockInner ψ ψ`. -/
theorem fockInner_self_nonneg (ψ : FockSpace V N) : 0 ≤ fockInner ψ ψ :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Positive definiteness: `fockInner ψ ψ = 0` if and only if `ψ = 0`. -/
theorem fockInner_self_eq_zero (ψ : FockSpace V N) : fockInner ψ ψ = 0 ↔ ψ = 0 := by
  refine ⟨fun h ↦ fockBasis.repr.injective (Finsupp.ext fun S ↦ ?_), fun h ↦ by simp [h]⟩
  have h0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun S _ ↦ mul_self_nonneg (fockBasis.repr ψ S))).mp
      h S (Finset.mem_univ S)
  simp [mul_self_eq_zero.mp h0]

/-- Orthonormality of `fockBasis` with respect to `fockInner`. -/
theorem fockInner_fockBasis (S T : Finset (V ×ₗ Fin N)) :
    fockInner (fockBasis S) (fockBasis T) = if S = T then 1 else 0 := by
  classical
  simp only [fockInner, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hST : S = T
  · subst hST; simp
  · rw [ite_eq_right hST]; refine Finset.sum_eq_zero fun U _ ↦ ?_
    by_cases hSU : S = U
    · subst hSU; simp [Ne.symm hST]
    · simp [hSU]

/-- Any orthonormal family in `FockSpace V N` indexed by a finite type is linearly independent. -/
theorem linearIndependent_of_fockInner_orthonormal {ι : Type*} [Finite ι] [DecidableEq ι]
    (v : ι → FockSpace V N) (horth : ∀ i j, fockInner (v i) (v j) = if i = j then 1 else 0) :
    LinearIndependent ℝ v := by
  cases nonempty_fintype ι
  rw [Fintype.linearIndependent_iff]; intro g hg i₀
  have hinner : fockInner (v i₀) (∑ i, g i • v i) = 0 := by rw [hg]; simp
  rw [fockInner_sum_right] at hinner
  have hterm : ∀ i : ι, fockInner (v i₀) (g i • v i) = if i = i₀ then g i₀ else 0 := fun i ↦ by
    rw [fockInner_smul_right, horth]
    by_cases h : i = i₀
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ i₀)] at hinner
  exact hinner

/-- Adjointness of linear endomorphisms on `FockSpace V N` checked on `fockBasis`. -/
theorem fockInner_linearMap_eq_of_basis (A B : Module.End ℝ (FockSpace V N))
    (h : ∀ S T : Finset (V ×ₗ Fin N), fockInner (A (fockBasis S)) (fockBasis T) =
      fockInner (fockBasis S) (B (fockBasis T))) (ψ φ : FockSpace V N) :
    fockInner (A ψ) φ = fockInner ψ (B φ) := by
  have h1 : ∀ T : Finset (V ×ₗ Fin N), fockInner (A ψ) (fockBasis T) =
      fockInner ψ (B (fockBasis T)) := fun T ↦ by
    rw [← fockBasis.sum_repr ψ, map_sum, fockInner_sum_left, fockInner_sum_left]
    exact Finset.sum_congr rfl fun S _ ↦ by simp only [map_smul, fockInner_smul_left]; rw [h S T]
  rw [← fockBasis.sum_repr φ, map_sum, fockInner_sum_right, fockInner_sum_right]
  exact Finset.sum_congr rfl fun T _ ↦ by simp only [map_smul, fockInner_smul_right]; rw [h1 T]

/-- `createOp i a` and `annihilateOp i a` are mutual adjoints under `fockInner`. -/
theorem fockInner_createOp (i : V) (a : Fin N) (ψ φ : FockSpace V N) :
    fockInner (createOp i a ψ) φ = fockInner ψ (annihilateOp i a φ) := by
  classical
  refine fockInner_linearMap_eq_of_basis _ _ (fun S T ↦ ?_) ψ φ
  rw [createOp_fockBasis, annihilateOp_fockBasis]
  by_cases hmS : modeIdx i a ∈ S <;> by_cases hmT : modeIdx i a ∈ T
  · simp only [hmS, hmT, ↓reduceIte, fockInner_zero_left, fockInner_smul_right, fockInner_fockBasis]
    simp [show S ≠ T.erase (modeIdx i a) from fun h ↦ Finset.notMem_erase _ T (h ▸ hmS)]
  · simp [hmS, hmT]
  · simp only [hmS, hmT, ↓reduceIte, fockInner_smul_left, fockInner_smul_right, fockInner_fockBasis]
    by_cases h1 : insert (modeIdx i a) S = T
    · subst h1
      have hfilt : ((insert (modeIdx i a) S).filter (· < modeIdx i a)).card =
          (S.filter (· < modeIdx i a)).card := by
        congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hp, hl⟩ ↦ ⟨hp.resolve_left (fun h ↦ lt_irrefl _ (h ▸ hl)), hl⟩,
          fun ⟨hp, hl⟩ ↦ ⟨Or.inr hp, hl⟩⟩
      rw [ite_eq_left rfl, ite_eq_left (Finset.erase_insert hmS).symm, hfilt]
    · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 (by rw [h, Finset.insert_erase hmT])),
        mul_zero, mul_zero]
  · simp only [hmS, hmT, ↓reduceIte, fockInner_smul_left, fockInner_fockBasis, fockInner_zero_right]
    rw [ite_eq_right (fun h : insert (modeIdx i a) S = T ↦ hmT (h ▸ Finset.mem_insert_self _ _)),
      mul_zero]

/-- Self-adjointness of the `U = ∞` `SU(N)` Hubbard Hamiltonian `hubbardOp G params` under
`fockInner`. -/
theorem fockInner_hubbardOp_symm (G : SimpleGraph V) (params : HubbardParams G)
    (ψ φ : FockSpace V N) :
    fockInner (hubbardOp G params ψ) φ = fockInner ψ (hubbardOp G params φ) := by
  classical
  have hgut : ∀ x y : FockSpace V N,
      fockInner (gutzwillerProj x) y = fockInner x (gutzwillerProj y) :=
    fockInner_linearMap_eq_of_basis _ _ fun S T ↦ by
      rw [gutzwillerProj_fockBasis, gutzwillerProj_fockBasis]
      by_cases hS : IsSingleOccupancy S <;> by_cases hT : IsSingleOccupancy T
      · rw [ite_eq_left hS, ite_eq_left hT]
      · rw [ite_eq_left hS, ite_eq_right hT, fockInner_zero_right, fockInner_fockBasis,
          ite_eq_right (fun h : S = T ↦ hT (by subst h; exact hS))]
      · rw [ite_eq_right hS, ite_eq_left hT, fockInner_zero_left, fockInner_fockBasis,
          ite_eq_right (fun h : S = T ↦ hS (by subst h; exact hT))]
      · rw [ite_eq_right hS, ite_eq_right hT, fockInner_zero_left, fockInner_zero_right]
  have hden : ∀ x y : FockSpace V N,
      fockInner (densityInteractionOp params.Vpot x) y =
        fockInner x (densityInteractionOp params.Vpot y) :=
    fockInner_linearMap_eq_of_basis _ _ fun S T ↦ by
      simp only [densityInteractionOp_fockBasis, fockInner_smul_left, fockInner_smul_right,
        fockInner_fockBasis]; split_ifs with hST <;> simp [hST]
  rw [hubbardOp_def, LinearMap.add_apply, LinearMap.add_apply, fockInner_add_left,
    fockInner_add_right]
  congr 1
  · rw [totalHoppingOp_def, LinearMap.smul_apply, LinearMap.smul_apply, fockInner_smul_left,
      fockInner_smul_right]; congr 1
    simp only [LinearMap.sum_apply, fockInner_sum_left, fockInner_sum_right]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hadj : G.Adj u w
    · simp only [hadj, ↓reduceIte, projHoppingOp_def, LinearMap.comp_apply]
      rw [hgut (hoppingOp _ _ _ _) φ, ← hgut ψ _]
      simp only [hoppingOp_apply, fockInner_smul_left, fockInner_smul_right, params.t_symm u w,
        fockInner_sum_left, fockInner_sum_right, fockInner_add_left, fockInner_add_right]
      congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [fockInner_createOp, fockInner_createOp, add_comm]; congr 1
      · rw [fockInner_symm (gutzwillerProj ψ), fockInner_createOp, fockInner_symm]
      · rw [fockInner_symm (gutzwillerProj ψ), fockInner_createOp, fockInner_symm]
    · simp [hadj]
  · dsimp only [LinearMap.comp_apply]; rw [hgut, hden, hgut]

end InnerProduct

end Papers.arxiv_2307_09500
