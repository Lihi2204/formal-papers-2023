module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Pearce-Crump, "How Jellyfish
   Characterise Alternating Group Equivariant Neural Networks", arXiv:2301.10152 (v1),
   https://arxiv.org/abs/2301.10152. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2301_10152.OrbitSplitting

/-!
# Jellyfish Functional and Basis of $\mathrm{Hom}_{A_n}(V^{\otimes k}, V^{\otimes l})$

This module formalizes the jellyfish construction and main basis theorem from Section 6.1 of
Pearce-Crump, *How Jellyfish Characterise Alternating Group Equivariant Neural Networks*
(`arXiv:2301.10152v1`) for $V = \mathbb{R}^n$.

## Main declarations

* `Papers.arxiv_2301_10152.basisTupleMatrix`, `Papers.arxiv_2301_10152.tensorDetMap`:
  the linear determinant functional $\det : (\mathbb{R}^n)^{\otimes n} \to \mathbb{R}$
  (Definition 6.1).
* `Papers.arxiv_2301_10152.tensorDetTrivialIntertwining`,
  `Papers.arxiv_2301_10152.tensorDetIntertwining`,
  `Papers.arxiv_2301_10152.not_tensorDetMap_snEquivariant`:
  $\det \in \mathrm{Hom}_{A_n}((\mathbb{R}^n)^{\otimes n}, \mathbb{R})$, while for $n \ge 2$,
  $\det \notin \mathrm{Hom}_{S_n}((\mathbb{R}^n)^{\otimes n}, \mathbb{R})$ (Lemma 6.4).
* `Papers.arxiv_2301_10152.tensorDetMap_basis_mem`: $\det(e_I) \in \{-1, 0, +1\}$ for every
  standard basis vector $e_I$ (Lemma 6.5).
* `Papers.arxiv_2301_10152.jellyfishLiftMap`, `Papers.arxiv_2301_10152.jellyfishFunctional`:
  the $S_n$-equivariant diagram map
  $g_\pi : (\mathbb{R}^n)^{\otimes (l+k)} \to (\mathbb{R}^n)^{\otimes n}$
  (Propositions 6.6–6.7) and the $A_n$-equivariant jellyfish map
  $f_\pi = \det \circ g_\pi : (\mathbb{R}^n)^{\otimes (l+k)} \to \mathbb{R}$ (Proposition 6.8).
* `Papers.arxiv_2301_10152.jellyfishFunctional_basis_eq`, `Papers.arxiv_2301_10152.anOrbitPlus`,
  `Papers.arxiv_2301_10152.anOrbitMinus`: characterization of $f_\pi(e_{(I, J)})$ and separation
  of $O_{S_n}((I_\pi, J_\pi))$ into $O_\pi^+$ and $O_\pi^-$ (Theorems 6.9–6.10).
* `Papers.arxiv_2301_10152.anBasisMatrix`, `Papers.arxiv_2301_10152.anBasisIntertwiner`,
  `Papers.arxiv_2301_10152.anIntertwiningBasis`,
  `Papers.arxiv_2301_10152.finrank_anIntertwiningMap`:
  the complete basis $\{X_\pi\} \cup \{X_\pi^+, X_\pi^-\}$ of
  $\mathrm{Hom}_{A_n}((\mathbb{R}^n)^{\otimes k}, (\mathbb{R}^n)^{\otimes l})$ and its
  dimension formula for $n \ge 2$ (Theorem 6.11).

## Source correspondence

Source file: `jellyfish.tex` (`arXiv:2301.10152v1`):
* Section 6.1:
  `basisTupleMatrix`, `tensorDetMap`, `tensorDetIntertwining`, `not_tensorDetMap_snEquivariant`,
  `tensorDetMap_basis_mem`, `jellyfishLiftMap`, `jellyfishFunctional`,
  `jellyfishFunctional_basis_of_notMem`, `jellyfishFunctional_basis_comp_perm`, `anOrbitPlus`,
  `anOrbitMinus`, `anOrbitPlus_eq_anOrbit`, `anOrbitMinus_eq_anOddCosetOrbit`, `anBasisMatrix`,
  `anBasisIntertwiner`, `anIntertwiningBasis`, `finrank_anIntertwiningMap`.

## Formalization Notes

* Lemma (Section 6.1, line 883) states
  $\det \notin \mathrm{Hom}_{S_n}((\mathbb{R}^n)^{\otimes n}, (\mathbb{R}^n)^{\otimes 0})$
  for $n \in \mathbb{Z}_{\ge 1}$, and Theorem `mainAnthm` (line 1245) states the split basis for
  $n \in \mathbb{Z}_{\ge 1}$; both require $2 \le n$ since for $n = 1$ we have $S_1 = A_1 = \{1\}$
  and $X_\pi^- = 0$.
-/

@[expose] public section

open scoped Finset Matrix TensorProduct

namespace Papers.arxiv_2301_10152

/-! ### Determinant map $\det : (\mathbb{R}^n)^{\otimes n} \to \mathbb{R}$
(Definition 6.1, Lemmas 6.4 & 6.5) -/

/-- The $n \times n$ matrix whose $j$-th column is the standard basis vector $e_{I(j)}$
(equation (22)). -/
def basisTupleMatrix {n : ℕ} (I : Fin n → Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if I j = i then 1 else 0

/-- For `I = id`, `basisTupleMatrix id` is the identity matrix. -/
@[simp]
theorem basisTupleMatrix_id (n : ℕ) :
    basisTupleMatrix (id : Fin n → Fin n) = 1 := by
  ext i j
  simp [basisTupleMatrix, Matrix.one_apply, eq_comm]

/-- Left-composing $I$ with $\sigma \in S_n$ permutes the rows of `basisTupleMatrix I` by
$\sigma^{-1}$. -/
theorem basisTupleMatrix_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (I : Fin n → Fin n) :
    basisTupleMatrix (σ ∘ I) = (basisTupleMatrix I).submatrix σ.symm id := by
  ext i j
  simp only [basisTupleMatrix, Matrix.of_apply, Matrix.submatrix_apply, Function.comp_apply,
    id_eq]
  by_cases h : I j = σ.symm i
  · have h' : σ (I j) = i := by rw [h, Equiv.apply_symm_apply]
    simp only [h', ↓reduceIte]
    simp only [h, ↓reduceIte]
  · have h' : σ (I j) ≠ i := fun hσ ↦ h (by rw [← hσ, Equiv.symm_apply_apply])
    simp only [h, h', ↓reduceIte]

/-- Determinant of `basisTupleMatrix (σ ∘ I)` multiplies by `Equiv.Perm.sign σ`. -/
theorem det_basisTupleMatrix_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (I : Fin n → Fin n) :
    (basisTupleMatrix (σ ∘ I)).det = (Equiv.Perm.sign σ : ℝ) * (basisTupleMatrix I).det := by
  rw [basisTupleMatrix_comp_perm, Matrix.det_permute, Equiv.Perm.sign_symm]

/-- Determinant of `basisTupleMatrix I` belongs to $\{-1, 0, 1\}$ (Lemma 6.5). -/
theorem det_basisTupleMatrix_mem {n : ℕ} (I : Fin n → Fin n) :
    (basisTupleMatrix I).det ∈ ({-1, 0, 1} : Set ℝ) := by
  by_cases hinj : Function.Injective I
  · let σ : Equiv.Perm (Fin n) :=
      Equiv.ofBijective I ((Fintype.bijective_iff_injective_and_card I).2 ⟨hinj, rfl⟩)
    have hI : I = σ ∘ id := by
      funext x
      rfl
    rw [hI, det_basisTupleMatrix_comp_perm, basisTupleMatrix_id, Matrix.det_one, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
    · simp [h1]
    · simp [hm1]
  · obtain ⟨j₁, j₂, heq, hne⟩ := Function.not_injective_iff.1 hinj
    have hcol : ∀ k : Fin n, basisTupleMatrix I k j₁ = basisTupleMatrix I k j₂ := fun i ↦ by
      simp [basisTupleMatrix, heq]
    have hzero : (basisTupleMatrix I).det = 0 :=
      Matrix.det_zero_of_column_eq hne hcol
    simp [hzero]

/-- The linear determinant map $\det : (\mathbb{R}^n)^{\otimes n} \to \mathbb{R}$ sending
$e_I \mapsto \det(e_{i_1} \cdots e_{i_n})$ (Definition 6.1). -/
noncomputable def tensorDetMap (n : ℕ) : (⨂[ℝ]^n (Fin n → ℝ)) →ₗ[ℝ] ℝ :=
  (TauCeti.tensorPowerBasis ℝ n n).constr ℝ fun I ↦ (basisTupleMatrix I).det

/-- Evaluation of `tensorDetMap n` on a standard basis element $e_I$. -/
theorem tensorDetMap_basis (n : ℕ) (I : Fin n → Fin n) :
    tensorDetMap n (TauCeti.tensorPowerBasis ℝ n n I) = (basisTupleMatrix I).det := by
  rw [tensorDetMap, Module.Basis.constr_basis]

/-- Under $\sigma \in S_n$, `tensorDetMap n` transforms by $\mathrm{sgn}(\sigma)$:
$\det(\rho_n(\sigma)(e_I)) = \mathrm{sgn}(\sigma) \det(e_I)$. -/
theorem tensorDetMap_comp_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) (I : Fin n → Fin n) :
    tensorDetMap n (tensorPowerSnRep n n σ (TauCeti.tensorPowerBasis ℝ n n I)) =
      (Equiv.Perm.sign σ : ℝ) * tensorDetMap n (TauCeti.tensorPowerBasis ℝ n n I) := by
  rw [tensorPowerSnRep_tensorPowerBasis, tensorDetMap_basis, tensorDetMap_basis,
    det_basisTupleMatrix_comp_perm]

/-- **Lemma 6.5 (`detbasis`)**: `tensorDetMap n` applied to any standard basis vector of
$(\mathbb{R}^n)^{\otimes n}$ gives $-1$, $0$, or $+1$. -/
theorem tensorDetMap_basis_mem (n : ℕ) (I : Fin n → Fin n) :
    tensorDetMap n (TauCeti.tensorPowerBasis ℝ n n I) ∈ ({-1, 0, 1} : Set ℝ) := by
  rw [tensorDetMap_basis]
  exact det_basisTupleMatrix_mem I

/-- **Lemma 6.4 (part 1, trivial target)**: `tensorDetMap n` is $A_n$-invariant, i.e., an
element of $\mathrm{Hom}_{A_n}((\mathbb{R}^n)^{\otimes n}, \mathbb{R})$. -/
noncomputable def tensorDetTrivialIntertwining (n : ℕ) :
    Representation.IntertwiningMap (tensorPowerAnRep n n)
      (Representation.trivial ℝ (alternatingGroup (Fin n)) ℝ) where
  toLinearMap := tensorDetMap n
  isIntertwining' g := by
    apply (TauCeti.tensorPowerBasis ℝ n n).ext
    intro I
    simp only [LinearMap.comp_apply, tensorPowerAnRep_apply, tensorDetMap_comp_perm,
      Equiv.Perm.mem_alternatingGroup.1 g.2, Units.val_one, Int.cast_one, one_mul]
    rfl

@[simp]
theorem tensorDetTrivialIntertwining_apply (n : ℕ) (x : ⨂[ℝ]^n (Fin n → ℝ)) :
    tensorDetTrivialIntertwining n x = tensorDetMap n x :=
  rfl

/-- **Lemma 6.4 (part 1, $(\mathbb{R}^n)^{\otimes 0}$ target)**: `tensorDetMap n` composed with
the canonical isomorphism $\mathbb{R} \simeq (\mathbb{R}^n)^{\otimes 0}$ is an element of
$\mathrm{Hom}_{A_n}((\mathbb{R}^n)^{\otimes n}, (\mathbb{R}^n)^{\otimes 0})$. -/
noncomputable def tensorDetIntertwining (n : ℕ) :
    Representation.IntertwiningMap (tensorPowerAnRep n n) (tensorPowerAnRep n 0) where
  toLinearMap := (PiTensorProduct.isEmptyEquiv (Fin 0)).symm.toLinearMap ∘ₗ tensorDetMap n
  isIntertwining' g := by
    apply (TauCeti.tensorPowerBasis ℝ n n).ext
    intro I
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, tensorPowerAnRep_apply,
      tensorDetMap_comp_perm, Equiv.Perm.mem_alternatingGroup.1 g.2, Units.val_one,
      Int.cast_one, one_mul]
    rw [tensorPowerSnRep_def, Representation.tensorPower_zero_apply, LinearMap.id_apply]

/-- **Lemma 6.4 (part 2)**: for $2 \le n$, `tensorDetMap n` is not $S_n$-equivariant. -/
theorem not_tensorDetMap_snEquivariant (n : ℕ) (hn : 2 ≤ n) :
    ¬ ∀ σ : Equiv.Perm (Fin n), tensorDetMap n ∘ₗ tensorPowerSnRep n n σ = tensorDetMap n := by
  intro hall
  let τ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have hτ_ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have h1 := LinearMap.congr_fun (hall τ) (TauCeti.tensorPowerBasis ℝ n n id)
  simp only [LinearMap.comp_apply, tensorDetMap_comp_perm, tensorDetMap_basis,
    basisTupleMatrix_id, Matrix.det_one, mul_one, τ, Equiv.Perm.sign_swap hτ_ne,
    Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h1
  norm_num at h1

/-! ### Diagram lift $g_\pi$ and jellyfish functional $f_\pi = \det \circ g_\pi$
(Propositions 6.6–6.8, Theorems 6.9–6.10) -/

/-- The extended tuple $(K_\pi, I_\pi, J_\pi) \in [n]^{n + m}$ where $K_\pi = (0, 1, \dots, n-1)$
and $(I_\pi, J_\pi) = \mathrm{canonicalTuple}\, \pi.1$. -/
def jellyfishExtendedTuple {m n : ℕ} (π : SplittingSetPartition m n) : Fin (n + m) → Fin n :=
  concatTuple (id : Fin n → Fin n) (canonicalTuple π.1)

/-- The set partition $b_\pi \in \Pi_{n + m, n}$ induced by `jellyfishExtendedTuple π`
(Proposition 6.6). -/
def jellyfishExtendedPartition {m n : ℕ} (π : SplittingSetPartition m n) :
    RestrictedSetPartition (n + m) n :=
  fiberRestrictedSetPartition (jellyfishExtendedTuple π)

/-- The diagram partition $b_\pi$ has exact block count $\#b_\pi = n$. -/
theorem card_parts_jellyfishExtendedPartition {m n : ℕ} (π : SplittingSetPartition m n) :
    #(jellyfishExtendedPartition π).1.parts = n := by
  change #(fiberSetPartition (jellyfishExtendedTuple π)).parts = n
  rw [card_parts_fiberSetPartition]
  have himg : Finset.univ.image (jellyfishExtendedTuple π) = Finset.univ := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    refine ⟨Fin.castAdd m c, ?_⟩
    rw [jellyfishExtendedTuple, concatTuple_def]
    simp
  rw [himg, Finset.card_univ, Fintype.card_fin]

/-- The $S_n$-orbit of `canonicalTuple (jellyfishExtendedPartition π)` coincides with the
$S_n$-orbit of `jellyfishExtendedTuple π`. -/
theorem snOrbit_canonicalTuple_jellyfishExtendedPartition {m n : ℕ}
    (π : SplittingSetPartition m n) :
    snOrbit (canonicalTuple (jellyfishExtendedPartition π)) =
      snOrbit (jellyfishExtendedTuple π) := by
  have hmem := mem_snOrbit_fiberRestrictedSetPartition (jellyfishExtendedTuple π)
  rw [mem_snOrbit_iff] at hmem
  obtain ⟨σ₀, hσ₀⟩ := hmem
  ext w
  simp only [mem_snOrbit_iff]
  constructor
  · rintro ⟨σ, rfl⟩
    refine ⟨σ * σ₀⁻¹, ?_⟩
    have hcan : canonicalTuple (jellyfishExtendedPartition π) =
        (σ₀⁻¹ : Equiv.Perm (Fin n)) ∘ jellyfishExtendedTuple π := by
      funext x
      have hx : σ₀ (canonicalTuple (jellyfishExtendedPartition π) x) =
          jellyfishExtendedTuple π x := congr_fun hσ₀ x
      dsimp
      rw [← hx, Equiv.symm_apply_apply]
    rw [hcan]
    rfl
  · rintro ⟨σ, rfl⟩
    refine ⟨σ * σ₀, ?_⟩
    rw [← hσ₀]
    rfl

/-- **Proposition 6.6 (`gpiSnequiv`)**: the diagram map
$g_\pi \in \mathrm{Hom}_{S_n}((\mathbb{R}^n)^{\otimes (l+k)}, (\mathbb{R}^n)^{\otimes n})$
associated to $b_\pi$. -/
noncomputable def jellyfishLiftMap {l k n : ℕ} (π : SplittingSetPartition (l + k) n) :
    Representation.IntertwiningMap (tensorPowerSnRep n (l + k)) (tensorPowerSnRep n n) :=
  snBasisIntertwiner (jellyfishExtendedPartition π)

/-- **Proposition 6.7 (`gpiform`)**: in the standard tensor-power bases, the matrix entry
$(K, (I, J))$ of $g_\pi$ is $1$ iff $(I, J) = \sigma(I_\pi, J_\pi)$ and $K = \sigma(K_\pi)$
for some $\sigma \in S_n$, and $0$ otherwise. -/
theorem toMatrix_jellyfishLiftMap_apply {l k n : ℕ} (π : SplittingSetPartition (l + k) n)
    (K : Fin n → Fin n) (u : Fin (l + k) → Fin n) :
    LinearMap.toMatrix (TauCeti.tensorPowerBasis ℝ n (l + k)) (TauCeti.tensorPowerBasis ℝ n n)
        (jellyfishLiftMap π).toLinearMap K u =
      by
        classical
        exact if ∃ σ : Equiv.Perm (Fin n),
          (σ : Fin n → Fin n) = K ∧ σ ∘ canonicalTuple π.1 = u then 1 else 0 := by
  classical
  rw [jellyfishLiftMap, toMatrix_snBasisIntertwiner, snBasisMatrix_apply,
    snOrbit_canonicalTuple_jellyfishExtendedPartition, jellyfishExtendedTuple, mem_snOrbit_iff]
  have hiff :
      (∃ σ : Equiv.Perm (Fin n), σ ∘ concatTuple id (canonicalTuple π.1) = concatTuple K u) ↔
        ∃ σ : Equiv.Perm (Fin n), (σ : Fin n → Fin n) = K ∧ σ ∘ canonicalTuple π.1 = u := by
    constructor
    · rintro ⟨σ, hσ⟩
      refine ⟨σ, ?_, ?_⟩
      · have hl := congrArg leftTuple hσ
        simpa using hl
      · have hr := congrArg rightTuple hσ
        simpa using hr
    · rintro ⟨σ, hK, hu⟩
      refine ⟨σ, ?_⟩
      rw [comp_concatTuple, hu, hK]
      rfl
  by_cases h : ∃ σ : Equiv.Perm (Fin n), (σ : Fin n → Fin n) = K ∧ σ ∘ canonicalTuple π.1 = u
  · simp only [hiff, h, ↓reduceIte]
  · simp only [hiff, h, ↓reduceIte]

/-- Evaluation of $g_\pi$ on a standard basis element $e_u$: it vanishes outside
$O_{S_n}((I_\pi, J_\pi))$, and sends $e_{\sigma \circ u_\pi}$ to $e_{\sigma}$. -/
theorem jellyfishLiftMap_basis_of_notMem {l k n : ℕ} (π : SplittingSetPartition (l + k) n)
    {u : Fin (l + k) → Fin n} (hu : u ∉ snOrbit (canonicalTuple π.1)) :
    jellyfishLiftMap π (TauCeti.tensorPowerBasis ℝ n (l + k) u) = 0 := by
  apply (TauCeti.tensorPowerBasis ℝ n n).repr.injective
  ext K
  have h0 :
      LinearMap.toMatrix (TauCeti.tensorPowerBasis ℝ n (l + k)) (TauCeti.tensorPowerBasis ℝ n n)
        (jellyfishLiftMap π).toLinearMap K u = 0 := by
    rw [toMatrix_jellyfishLiftMap_apply]
    have hno : ¬ ∃ σ : Equiv.Perm (Fin n),
        (σ : Fin n → Fin n) = K ∧ σ ∘ canonicalTuple π.1 = u := by
      rintro ⟨σ, -, rfl⟩
      exact hu ⟨σ, rfl⟩
    simp [hno]
  simpa [LinearMap.toMatrix_apply] using h0

theorem jellyfishLiftMap_basis_comp_perm {l k n : ℕ} (π : SplittingSetPartition (l + k) n)
    (σ : Equiv.Perm (Fin n)) :
    jellyfishLiftMap π (TauCeti.tensorPowerBasis ℝ n (l + k) (σ ∘ canonicalTuple π.1)) =
      TauCeti.tensorPowerBasis ℝ n n (σ : Fin n → Fin n) := by
  apply (TauCeti.tensorPowerBasis ℝ n n).repr.injective
  ext K
  have hmat :
      LinearMap.toMatrix (TauCeti.tensorPowerBasis ℝ n (l + k)) (TauCeti.tensorPowerBasis ℝ n n)
        (jellyfishLiftMap π).toLinearMap K (σ ∘ canonicalTuple π.1) =
      by classical exact if (σ : Fin n → Fin n) = K then 1 else 0 := by
    classical
    rw [toMatrix_jellyfishLiftMap_apply]
    have hiff :
        (∃ τ : Equiv.Perm (Fin n),
          (τ : Fin n → Fin n) = K ∧ τ ∘ canonicalTuple π.1 = σ ∘ canonicalTuple π.1) ↔
        (σ : Fin n → Fin n) = K := by
      constructor
      · rintro ⟨τ, rfl, hcomp⟩
        have h1 : (σ⁻¹ * τ) ∘ canonicalTuple π.1 = canonicalTuple π.1 := by
          funext x
          have hx : τ (canonicalTuple π.1 x) = σ (canonicalTuple π.1 x) := congr_fun hcomp x
          dsimp [Equiv.Perm.mul_apply]
          rw [hx, Equiv.symm_apply_apply]
        have hτ : τ = σ := (inv_mul_eq_one.1 (perm_eq_one_of_comp_canonicalTuple_eq π h1)).symm
        rw [hτ]
      · rintro rfl
        exact ⟨σ, rfl, rfl⟩
    simp only [hiff]
  classical
  simp only [LinearMap.toMatrix_apply] at hmat
  rw [← Representation.IntertwiningMap.coe_toLinearMap, hmat, Module.Basis.repr_self,
    Finsupp.single_apply]

/-- **Proposition 6.8 (`fpiAnequiv`)**: the jellyfish functional
$f_\pi = \det \circ g_\pi \in \mathrm{Hom}_{A_n}((\mathbb{R}^n)^{\otimes (l+k)},
\mathbb{R})$. -/
noncomputable def jellyfishFunctional {l k n : ℕ} (π : SplittingSetPartition (l + k) n) :
    Representation.IntertwiningMap (tensorPowerAnRep n (l + k))
      (Representation.trivial ℝ (alternatingGroup (Fin n)) ℝ) where
  toLinearMap := tensorDetMap n ∘ₗ (jellyfishLiftMap π).toLinearMap
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    have hg : jellyfishLiftMap π (tensorPowerSnRep n (l + k) g x) =
        tensorPowerSnRep n n g (jellyfishLiftMap π x) :=
      LinearMap.congr_fun ((jellyfishLiftMap π).isIntertwining' g) x
    have hd : tensorDetMap n (tensorPowerSnRep n n g (jellyfishLiftMap π x)) =
        tensorDetMap n (jellyfishLiftMap π x) := by
      have hd0 :=
        LinearMap.congr_fun ((tensorDetTrivialIntertwining n).isIntertwining' g)
          (jellyfishLiftMap π x)
      simpa using hd0
    simpa [hg] using hd

@[simp]
theorem jellyfishFunctional_apply {l k n : ℕ} (π : SplittingSetPartition (l + k) n)
    (x : ⨂[ℝ]^(l + k) (Fin n → ℝ)) :
    jellyfishFunctional π x = tensorDetMap n (jellyfishLiftMap π x) :=
  rfl

/-- **Theorem 6.9 (`fpimaps`)**: on a standard basis element $e_{(I, J)}$:
* $f_\pi(e_{(I, J)}) = 0$ if $(I, J) \notin O_{S_n}((I_\pi, J_\pi))$, and
* $f_\pi(e_{\sigma \circ u_\pi}) = \mathrm{sgn}(\sigma) \in \{\pm 1\}$ if
  $(I, J) = \sigma \circ u_\pi \in O_{S_n}((I_\pi, J_\pi))$. -/
theorem jellyfishFunctional_basis_of_notMem {l k n : ℕ} (π : SplittingSetPartition (l + k) n)
    (I : Fin l → Fin n) (J : Fin k → Fin n)
    (hu : concatTuple I J ∉ snOrbit (canonicalTuple π.1)) :
    jellyfishFunctional π (TauCeti.tensorPowerBasis ℝ n (l + k) (concatTuple I J)) = 0 := by
  rw [jellyfishFunctional_apply, jellyfishLiftMap_basis_of_notMem π hu, map_zero]

theorem jellyfishFunctional_basis_comp_perm {l k n : ℕ} (π : SplittingSetPartition (l + k) n)
    (σ : Equiv.Perm (Fin n)) :
    jellyfishFunctional π (TauCeti.tensorPowerBasis ℝ n (l + k) (σ ∘ canonicalTuple π.1)) =
      (Equiv.Perm.sign σ : ℝ) := by
  rw [jellyfishFunctional_apply, jellyfishLiftMap_basis_comp_perm π σ]
  have hid : (σ : Fin n → Fin n) = σ ∘ id := rfl
  rw [hid, ← tensorPowerSnRep_tensorPowerBasis, tensorDetMap_comp_perm, tensorDetMap_basis,
    basisTupleMatrix_id, Matrix.det_one, mul_one]

/-! ### Orbit identification $O_\pi^+$, $O_\pi^-$ and basis of $\mathrm{Hom}_{A_n}$
(Theorems 6.10 & 6.11) -/

/-- The positive jellyfish orbit $O_\pi^+ = \{u \in O_{S_n}(u_\pi) \mid f_\pi(e_u) = +1\}$
(equation (31)). -/
noncomputable def anOrbitPlus {l k n : ℕ} (π : SplittingSetPartition (l + k) n) :
    Set (Fin (l + k) → Fin n) :=
  {u ∈ snOrbit (canonicalTuple π.1) |
    jellyfishFunctional π (TauCeti.tensorPowerBasis ℝ n (l + k) u) = 1}

/-- The negative jellyfish orbit $O_\pi^- = \{u \in O_{S_n}(u_\pi) \mid f_\pi(e_u) = -1\}$
(equation (32)). -/
noncomputable def anOrbitMinus {l k n : ℕ} (π : SplittingSetPartition (l + k) n) :
    Set (Fin (l + k) → Fin n) :=
  {u ∈ snOrbit (canonicalTuple π.1) |
    jellyfishFunctional π (TauCeti.tensorPowerBasis ℝ n (l + k) u) = -1}

/-- **Theorem 6.10 (part 1)**: $O_\pi^+$ equals the $A_n$-orbit $O_{A_n}(u_\pi)$. -/
theorem anOrbitPlus_eq_anOrbit {l k n : ℕ} (π : SplittingSetPartition (l + k) n) :
    anOrbitPlus π = anOrbit (canonicalTuple π.1) := by
  ext u
  simp only [anOrbitPlus, Set.mem_ofPred_eq, mem_snOrbit_iff, mem_anOrbit_iff]
  constructor
  · rintro ⟨⟨σ, rfl⟩, hf⟩
    rw [jellyfishFunctional_basis_comp_perm] at hf
    have hsign : Equiv.Perm.sign σ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
      · exact h1
      · rw [hm1] at hf
        norm_num at hf
    exact ⟨⟨σ, Equiv.Perm.mem_alternatingGroup.2 hsign⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    refine ⟨⟨(g : Equiv.Perm (Fin n)), rfl⟩, ?_⟩
    rw [jellyfishFunctional_basis_comp_perm, Equiv.Perm.mem_alternatingGroup.1 g.2]
    norm_num

/-- **Theorem 6.10 (part 2)**: $O_\pi^-$ equals the odd-coset $A_n$-orbit `anOddCosetOrbit π`. -/
theorem anOrbitMinus_eq_anOddCosetOrbit {l k n : ℕ} (π : SplittingSetPartition (l + k) n) :
    anOrbitMinus π = anOddCosetOrbit π := by
  ext u
  simp only [anOrbitMinus, Set.mem_ofPred_eq, mem_snOrbit_iff, mem_anOddCosetOrbit_iff]
  constructor
  · rintro ⟨⟨σ, rfl⟩, hf⟩
    rw [jellyfishFunctional_basis_comp_perm] at hf
    have hsign : Equiv.Perm.sign σ = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
      · rw [h1] at hf
        norm_num at hf
      · exact hm1
    exact ⟨σ, hsign, rfl⟩
  · rintro ⟨σ, hsign, rfl⟩
    refine ⟨⟨σ, rfl⟩, ?_⟩
    rw [jellyfishFunctional_basis_comp_perm, hsign]
    norm_num

/-- Embed an `(n - 2)`-restricted set partition into an `n`-restricted set partition. -/
def embedRestricted {m n : ℕ} (π : RestrictedSetPartition m (n - 2)) : RestrictedSetPartition m n :=
  ⟨π.1, le_trans π.2 (Nat.sub_le n 2)⟩

/-- Basis matrix $X_\pi^+$ (when `b = true`) or $X_\pi^-$ (when `b = false`) corresponding to a
splitting partition $\pi \in \Pi_{l+k, n} \setminus \Pi_{l+k, n - 2}$ (equations (34)–(35)). -/
noncomputable def anSplitBasisMatrix {l k n : ℕ} (π : SplittingSetPartition (l + k) n)
    (b : Bool) : Matrix (Fin l → Fin n) (Fin k → Fin n) ℝ := by
  classical
  exact fun I J ↦
    if concatTuple I J ∈ (if b then anOrbitPlus π else anOrbitMinus π) then 1 else 0

/-- Entry evaluation for `anSplitBasisMatrix`. -/
theorem anSplitBasisMatrix_apply {l k n : ℕ} (π : SplittingSetPartition (l + k) n)
    (b : Bool) (I : Fin l → Fin n) (J : Fin k → Fin n) :
    anSplitBasisMatrix π b I J =
      by
        classical
        exact if concatTuple I J ∈ (if b then anOrbitPlus π else anOrbitMinus π) then 1 else 0 :=
  rfl

/-- Basis matrix indexed by `AnBasisIndex (l + k) n` for
$\mathrm{Hom}_{A_n}((\mathbb{R}^n)^{\otimes k}, (\mathbb{R}^n)^{\otimes l})$. -/
noncomputable def anBasisMatrix {l k n : ℕ} (idx : AnBasisIndex (l + k) n) :
    Matrix (Fin l → Fin n) (Fin k → Fin n) ℝ :=
  match idx with
  | Sum.inl π => snBasisMatrix (embedRestricted π)
  | Sum.inr (π, b) => anSplitBasisMatrix π b

/-- Left-composition by $g \in A_n$ preserves membership in `anOrbitPlus π` and `anOrbitMinus π`. -/
theorem comp_mem_anOrbitPlus_iff {l k n : ℕ} (π : SplittingSetPartition (l + k) n)
    (g : alternatingGroup (Fin n)) (u : Fin (l + k) → Fin n) :
    (g : Equiv.Perm (Fin n)) ∘ u ∈ anOrbitPlus π ↔ u ∈ anOrbitPlus π := by
  rw [anOrbitPlus_eq_anOrbit]
  exact ⟨fun ⟨h, hcomp⟩ ↦ ⟨g⁻¹ * h, by
      ext x
      have hx : (h : Equiv.Perm (Fin n)) (canonicalTuple π.1 x) =
          (g : Equiv.Perm (Fin n)) (u x) := congr_fun hcomp x
      dsimp [Equiv.Perm.mul_apply]
      rw [hx, Equiv.symm_apply_apply]⟩,
    fun hu ↦ comp_mem_anOrbit hu g⟩

theorem comp_mem_anOrbitMinus_iff {l k n : ℕ} (π : SplittingSetPartition (l + k) n)
    (g : alternatingGroup (Fin n)) (u : Fin (l + k) → Fin n) :
    (g : Equiv.Perm (Fin n)) ∘ u ∈ anOrbitMinus π ↔ u ∈ anOrbitMinus π := by
  rw [anOrbitMinus_eq_anOddCosetOrbit, mem_anOddCosetOrbit_iff, mem_anOddCosetOrbit_iff]
  constructor
  · rintro ⟨σ, hsign, hcomp⟩
    refine ⟨(g : Equiv.Perm (Fin n))⁻¹ * σ, ?_, ?_⟩
    · rw [map_mul, map_inv, Equiv.Perm.mem_alternatingGroup.1 g.2, hsign]
      decide
    · ext x
      have hx : σ (canonicalTuple π.1 x) = (g : Equiv.Perm (Fin n)) (u x) := congr_fun hcomp x
      dsimp [Equiv.Perm.mul_apply]
      rw [hx, Equiv.symm_apply_apply]
  · rintro ⟨σ, hsign, rfl⟩
    refine ⟨(g : Equiv.Perm (Fin n)) * σ, ?_, ?_⟩
    · rw [map_mul, Equiv.Perm.mem_alternatingGroup.1 g.2, hsign]
      decide
    · ext x
      simp

/-- Every `anBasisMatrix idx` is invariant under simultaneous $A_n$-action on rows and columns. -/
theorem anBasisMatrix_comp_alt {l k n : ℕ} (idx : AnBasisIndex (l + k) n)
    (g : alternatingGroup (Fin n)) (I : Fin l → Fin n) (J : Fin k → Fin n) :
    anBasisMatrix idx ((g : Equiv.Perm (Fin n)) ∘ I) ((g : Equiv.Perm (Fin n)) ∘ J) =
      anBasisMatrix idx I J := by
  rcases idx with π | ⟨π, b⟩
  · exact snBasisMatrix_comp_perm (embedRestricted π) (g : Equiv.Perm (Fin n)) I J
  · classical
    simp only [anBasisMatrix, anSplitBasisMatrix, ← comp_concatTuple]
    cases b <;>
      simp only [Bool.false_eq_true, ↓reduceIte, comp_mem_anOrbitPlus_iff,
        comp_mem_anOrbitMinus_iff]

/-- The $A_n$-equivariant linear map $X_\pi$, $X_\pi^+$, or $X_\pi^-$ in
$\mathrm{Hom}_{A_n}((\mathbb{R}^n)^{\otimes k}, (\mathbb{R}^n)^{\otimes l})$
indexed by `idx : AnBasisIndex (l + k) n`. -/
noncomputable def anBasisIntertwiner {n k l : ℕ} (idx : AnBasisIndex (l + k) n) :
    Representation.IntertwiningMap (tensorPowerAnRep n k) (tensorPowerAnRep n l) where
  toLinearMap := Matrix.toLin (TauCeti.tensorPowerBasis ℝ n k) (TauCeti.tensorPowerBasis ℝ n l)
    (anBasisMatrix idx)
  isIntertwining' :=
    (toMatrix_anIntertwining_iff n k l _).2 fun g I J ↦ by
      rw [LinearMap.toMatrix_toLin]
      exact anBasisMatrix_comp_alt idx g I J

theorem anBasisIntertwiner_toLinearMap {n k l : ℕ} (idx : AnBasisIndex (l + k) n) :
    (anBasisIntertwiner idx).toLinearMap =
      Matrix.toLin (TauCeti.tensorPowerBasis ℝ n k) (TauCeti.tensorPowerBasis ℝ n l)
        (anBasisMatrix idx) :=
  rfl

@[simp]
theorem toMatrix_anBasisIntertwiner {n k l : ℕ} (idx : AnBasisIndex (l + k) n) :
    LinearMap.toMatrix (TauCeti.tensorPowerBasis ℝ n k) (TauCeti.tensorPowerBasis ℝ n l)
      (anBasisIntertwiner idx).toLinearMap = anBasisMatrix idx := by
  rw [anBasisIntertwiner_toLinearMap, LinearMap.toMatrix_toLin]

/-- Underlying `RestrictedSetPartition m n` of a basis index `idx : AnBasisIndex m n`. -/
def anBasisPartition {m n : ℕ} : AnBasisIndex m n → RestrictedSetPartition m n
  | Sum.inl π => embedRestricted π
  | Sum.inr (π, _) => π.1

/-- Canonical representative tuple $u_{\mathrm{idx}} \in [n]^{l+k}$ for each basis index
`idx : AnBasisIndex (l + k) n` when $2 \le n$:
* for `Sum.inl π`, $u_\pi$;
* for `Sum.inr (π, true)`, $u_\pi$;
* for `Sum.inr (π, false)`, $(0\; 1) \circ u_\pi$. -/
def anBasisRepTuple {m n : ℕ} (hn : 2 ≤ n) (idx : AnBasisIndex m n) : Fin m → Fin n :=
  match idx with
  | Sum.inl π => canonicalTuple (embedRestricted π)
  | Sum.inr (π, true) => canonicalTuple π.1
  | Sum.inr (π, false) =>
      Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ∘ canonicalTuple π.1

/-- The fiber partition of `anBasisRepTuple hn idx` is `anBasisPartition idx`. -/
@[simp]
theorem fiberRestrictedSetPartition_anBasisRepTuple {m n : ℕ} (hn : 2 ≤ n)
    (idx : AnBasisIndex m n) :
    fiberRestrictedSetPartition (anBasisRepTuple hn idx) = anBasisPartition idx := by
  rcases idx with π | ⟨π, b⟩
  · exact fiberRestrictedSetPartition_canonicalTuple (embedRestricted π)
  · cases b
    · rw [anBasisRepTuple, fiberRestrictedSetPartition_comp_perm]
      exact fiberRestrictedSetPartition_canonicalTuple π.1
    · exact fiberRestrictedSetPartition_canonicalTuple π.1

/-- For any tuple $u : \mathrm{Fin}\, m \to \mathrm{Fin}\, n$ (with $2 \le n$), there is a
unique basis index `idx₀ : AnBasisIndex m n` whose orbit contains $u$, together with $g \in A_n$
such that $g \circ u_{\mathrm{idx}_0} = u$. -/
theorem exists_anBasisIndex_orbit {l k n : ℕ} (hn : 2 ≤ n) (u : Fin (l + k) → Fin n) :
    ∃ (idx₀ : AnBasisIndex (l + k) n) (g : alternatingGroup (Fin n)),
      (g : Equiv.Perm (Fin n)) ∘ anBasisRepTuple hn idx₀ = u ∧
      ∀ idx : AnBasisIndex (l + k) n,
        anBasisMatrix idx (leftTuple u) (rightTuple u) = if idx = idx₀ then 1 else 0 := by
  classical
  set π₀ : RestrictedSetPartition (l + k) n := fiberRestrictedSetPartition u
  have hu_mem : u ∈ snOrbit (canonicalTuple π₀) := mem_snOrbit_fiberRestrictedSetPartition u
  by_cases hle : #π₀.1.parts ≤ n - 2
  · let π_small : RestrictedSetPartition (l + k) (n - 2) := ⟨π₀.1, hle⟩
    have hemp_eq : embedRestricted π_small = π₀ := Subtype.ext rfl
    have horb : u ∈ anOrbit (canonicalTuple (embedRestricted π_small)) := by
      rw [anOrbit_eq_snOrbit_of_card_parts_le (embedRestricted π_small) hle, hemp_eq]
      exact hu_mem
    obtain ⟨g, hg⟩ := horb
    refine ⟨Sum.inl π_small, g, hg, fun idx ↦ ?_⟩
    rcases idx with π | ⟨π, b⟩
    · simp only [anBasisMatrix, snBasisMatrix_apply, concatTuple_left_right,
        mem_snOrbit_canonicalTuple_iff, Sum.inl.injEq]
      by_cases h : π = π_small
      · subst h
        simp [π₀, hemp_eq]
      · have hne : π₀ ≠ embedRestricted π := fun heq ↦
          h (Subtype.ext (congrArg (fun q : RestrictedSetPartition (l + k) n ↦ q.1)
            (hemp_eq.trans heq).symm))
        simp [π₀, hne, h]
    · have hne_part : #π₀.1.parts ≠ #π.1.1.parts := by
        rcases π.2 with h2 | h2 <;> omega
      have hnot : u ∉ snOrbit (canonicalTuple π.1) := by
        rw [mem_snOrbit_canonicalTuple_iff]
        intro heq
        exact hne_part (congrArg (fun q : RestrictedSetPartition (l + k) n ↦ #q.1.parts) heq)
      have hnot_pm : u ∉ (if b then anOrbitPlus π else anOrbitMinus π) := by
        intro hmem
        apply hnot
        cases b <;>
          simp only [Bool.false_eq_true, ↓reduceIte, anOrbitPlus, anOrbitMinus,
            Set.mem_ofPred_eq] at hmem
        · exact hmem.1
        · exact hmem.1
      simp [anBasisMatrix, anSplitBasisMatrix, concatTuple_left_right, hnot_pm]
  · have hsplit_prop : #π₀.1.parts = n - 1 ∨ #π₀.1.parts = n := by
      have hpi2 := π₀.2
      omega
    let π_big : SplittingSetPartition (l + k) n := ⟨π₀, hsplit_prop⟩
    have hunion : u ∈ anOrbit (canonicalTuple π_big.1) ∪ anOddCosetOrbit π_big := by
      rw [← snOrbit_eq_union_anOrbit π_big]
      exact hu_mem
    rcases hunion with heven | hodd
    · obtain ⟨g, hg⟩ := heven
      refine ⟨Sum.inr (π_big, true), g, hg, fun idx ↦ ?_⟩
      rcases idx with π | ⟨π, b⟩
      · have hne_part : #π₀.1.parts ≠ #(embedRestricted π).1.parts := by
          simp only [embedRestricted]
          have h2 := π.2
          omega
        have hnot : u ∉ snOrbit (canonicalTuple (embedRestricted π)) := by
          rw [mem_snOrbit_canonicalTuple_iff]
          intro heq
          exact hne_part (congrArg (fun q : RestrictedSetPartition (l + k) n ↦ #q.1.parts) heq)
        simp [anBasisMatrix, snBasisMatrix_apply, concatTuple_left_right, hnot]
      · simp only [anBasisMatrix, anSplitBasisMatrix, concatTuple_left_right, Sum.inr.injEq,
          Prod.mk.injEq]
        by_cases hπ : π = π_big
        · rw [hπ]
          cases b
          · have hnot_m : u ∉ anOrbitMinus π_big := by
              rw [anOrbitMinus_eq_anOddCosetOrbit]
              exact Set.disjoint_left.1 (disjoint_anOrbit_anOddCosetOrbit π_big) ⟨g, hg⟩
            simp [hnot_m]
          · have hmem_p : u ∈ anOrbitPlus π_big := by
              rw [anOrbitPlus_eq_anOrbit]
              exact ⟨g, hg⟩
            simp [hmem_p]
        · have hnot : u ∉ snOrbit (canonicalTuple π.1) := by
            rw [mem_snOrbit_canonicalTuple_iff]
            intro heq
            exact hπ (Subtype.ext heq.symm)
          have hnot_pm : u ∉ (if b then anOrbitPlus π else anOrbitMinus π) := by
            intro hmem
            apply hnot
            cases b <;>
              simp only [Bool.false_eq_true, ↓reduceIte, anOrbitPlus, anOrbitMinus,
                Set.mem_ofPred_eq] at hmem
            · exact hmem.1
            · exact hmem.1
          simp [hπ, hnot_pm]
    · have hodd_orb : u ∈ anOrbit (anBasisRepTuple hn (Sum.inr (π_big, false))) := by
        dsimp only [anBasisRepTuple]
        rw [← anOddCosetOrbit_eq_anOrbit_swap hn π_big]
        exact hodd
      obtain ⟨g, hg⟩ := hodd_orb
      refine ⟨Sum.inr (π_big, false), g, hg, fun idx ↦ ?_⟩
      rcases idx with π | ⟨π, b⟩
      · have hne_part : #π₀.1.parts ≠ #(embedRestricted π).1.parts := by
          simp only [embedRestricted]
          have h2 := π.2
          omega
        have hnot : u ∉ snOrbit (canonicalTuple (embedRestricted π)) := by
          rw [mem_snOrbit_canonicalTuple_iff]
          intro heq
          exact hne_part (congrArg (fun q : RestrictedSetPartition (l + k) n ↦ #q.1.parts) heq)
        simp [anBasisMatrix, snBasisMatrix_apply, concatTuple_left_right, hnot]
      · simp only [anBasisMatrix, anSplitBasisMatrix, concatTuple_left_right, Sum.inr.injEq,
          Prod.mk.injEq]
        by_cases hπ : π = π_big
        · rw [hπ]
          cases b
          · have hmem_m : u ∈ anOrbitMinus π_big := by
              rw [anOrbitMinus_eq_anOddCosetOrbit]
              exact hodd
            simp [hmem_m]
          · have hnot_p : u ∉ anOrbitPlus π_big := by
              rw [anOrbitPlus_eq_anOrbit]
              exact Set.disjoint_right.1 (disjoint_anOrbit_anOddCosetOrbit π_big) hodd
            simp [hnot_p]
        · have hnot : u ∉ snOrbit (canonicalTuple π.1) := by
            rw [mem_snOrbit_canonicalTuple_iff]
            intro heq
            exact hπ (Subtype.ext heq.symm)
          have hnot_pm : u ∉ (if b then anOrbitPlus π else anOrbitMinus π) := by
            intro hmem
            apply hnot
            cases b <;>
              simp only [Bool.false_eq_true, ↓reduceIte, anOrbitPlus, anOrbitMinus,
                Set.mem_ofPred_eq] at hmem
            · exact hmem.1
            · exact hmem.1
          simp [hπ, hnot_pm]

/-- At the representative tuple `anBasisRepTuple hn idx`, `anBasisMatrix idx'` is $1$ iff
`idx = idx'`. -/
theorem anBasisMatrix_repTuple_apply {l k n : ℕ} (hn : 2 ≤ n)
    (idx idx' : AnBasisIndex (l + k) n) :
    anBasisMatrix idx'
        (leftTuple (anBasisRepTuple hn idx)) (rightTuple (anBasisRepTuple hn idx)) =
      if idx = idx' then 1 else 0 := by
  obtain ⟨idx₀, g, hg, hmat⟩ := exists_anBasisIndex_orbit hn (anBasisRepTuple hn idx)
  have hpart : anBasisPartition idx₀ = anBasisPartition idx := by
    have hf := congrArg fiberRestrictedSetPartition hg
    rw [fiberRestrictedSetPartition_comp_perm, fiberRestrictedSetPartition_anBasisRepTuple,
      fiberRestrictedSetPartition_anBasisRepTuple] at hf
    exact hf
  have hidx_eq : idx = idx₀ := by
    rcases idx with π | ⟨π, b⟩ <;> rcases idx₀ with π₀ | ⟨π₀, b₀⟩
    · simp only [anBasisPartition, embedRestricted, Subtype.mk.injEq] at hpart
      exact congrArg Sum.inl (Subtype.ext hpart.symm)
    · exfalso
      have h1 : #π.1.parts ≤ n - 2 := π.2
      have hparts : #π₀.1.1.parts = #π.1.parts := congrArg (fun q ↦ #q.1.parts) hpart
      rcases π₀.2 with h2 | h2 <;> omega
    · exfalso
      have h2 : #π₀.1.parts ≤ n - 2 := π₀.2
      have hparts : #π₀.1.parts = #π.1.1.parts := congrArg (fun q ↦ #q.1.parts) hpart
      rcases π.2 with h1 | h1 <;> omega
    · simp only [anBasisPartition] at hpart
      have hπ : π = π₀ := Subtype.ext hpart.symm
      subst hπ
      cases b <;> cases b₀
      · rfl
      · exfalso
        have horb : anBasisRepTuple hn (Sum.inr (π, false)) ∈ anOrbit (canonicalTuple π.1) :=
          ⟨g, hg⟩
        have hodd : anBasisRepTuple hn (Sum.inr (π, false)) ∈ anOddCosetOrbit π := by
          rw [anOddCosetOrbit_eq_anOrbit_swap hn π]
          exact ⟨1, by simp [anBasisRepTuple]⟩
        exact Set.disjoint_left.1 (disjoint_anOrbit_anOddCosetOrbit π) horb hodd
      · exfalso
        have hodd : anBasisRepTuple hn (Sum.inr (π, true)) ∈ anOddCosetOrbit π := by
          rw [anOddCosetOrbit_eq_anOrbit_swap hn π]
          exact ⟨g, hg⟩
        exact Set.disjoint_left.1 (disjoint_anOrbit_anOddCosetOrbit π)
          ⟨1, by simp [anBasisRepTuple]⟩ hodd
      · rfl
  rw [hmat idx', hidx_eq]
  by_cases h : idx' = idx₀ <;> simp [h, eq_comm]

private theorem anIntertwiningMap_toLinearMap_sum {n k l : ℕ}
    {ι : Type*} (s : Finset ι)
    (f : ι → Representation.IntertwiningMap (tensorPowerAnRep n k) (tensorPowerAnRep n l)) :
    (∑ i ∈ s, f i).toLinearMap = ∑ i ∈ s, (f i).toLinearMap := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((f a).toLinearMap + ·) ih

/-- Linear independence of the $A_n$-equivariant basis elements
$\{X_\pi\} \cup \{X_\pi^+, X_\pi^-\}$ for $2 \le n$. -/
theorem linearIndependent_anBasisIntertwiner (n k l : ℕ) (hn : 2 ≤ n) :
    LinearIndependent ℝ (fun idx : AnBasisIndex (l + k) n ↦ anBasisIntertwiner idx) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc idx
  have h0 :
      LinearMap.toMatrix (TauCeti.tensorPowerBasis ℝ n k) (TauCeti.tensorPowerBasis ℝ n l)
        (∑ idx', c idx' • anBasisIntertwiner idx').toLinearMap
        (leftTuple (anBasisRepTuple hn idx)) (rightTuple (anBasisRepTuple hn idx)) = 0 := by
    rw [hc]
    simp
  rw [anIntertwiningMap_toLinearMap_sum] at h0
  simp only [Representation.IntertwiningMap.toLinearMap_smul, map_sum, map_smul,
    toMatrix_anBasisIntertwiner, Matrix.sum_apply, Matrix.smul_apply,
    anBasisMatrix_repTuple_apply hn, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte] at h0
  exact h0

/-- Every $f \in \mathrm{Hom}_{A_n}((\mathbb{R}^n)^{\otimes k}, (\mathbb{R}^n)^{\otimes l})$
(for $2 \le n$) is a linear combination of the basis intertwiners `anBasisIntertwiner idx`. -/
theorem eq_sum_anBasisIntertwiner (n k l : ℕ) (hn : 2 ≤ n)
    (f : Representation.IntertwiningMap (tensorPowerAnRep n k) (tensorPowerAnRep n l)) :
    f = ∑ idx : AnBasisIndex (l + k) n,
      (LinearMap.toMatrix (TauCeti.tensorPowerBasis ℝ n k) (TauCeti.tensorPowerBasis ℝ n l)
        f.toLinearMap
        (leftTuple (anBasisRepTuple hn idx)) (rightTuple (anBasisRepTuple hn idx))) •
        anBasisIntertwiner idx := by
  apply Representation.IntertwiningMap.ext
  apply (LinearMap.toMatrix (TauCeti.tensorPowerBasis ℝ n k)
    (TauCeti.tensorPowerBasis ℝ n l)).injective
  ext I J
  have hM := (toMatrix_anIntertwining_iff n k l f.toLinearMap).1 (fun g ↦ f.isIntertwining' g)
  obtain ⟨idx₀, g, hg, hmat⟩ := exists_anBasisIndex_orbit hn (concatTuple I J)
  simp only [leftTuple_concatTuple, rightTuple_concatTuple] at hmat
  have hI : (g : Equiv.Perm (Fin n)) ∘ leftTuple (anBasisRepTuple hn idx₀) = I := by
    have hl := congrArg leftTuple hg
    simpa using hl
  have hJ : (g : Equiv.Perm (Fin n)) ∘ rightTuple (anBasisRepTuple hn idx₀) = J := by
    have hr := congrArg rightTuple hg
    simpa using hr
  rw [anIntertwiningMap_toLinearMap_sum, ← hI, ← hJ, hM g]
  simp only [Representation.IntertwiningMap.toLinearMap_smul, map_sum, map_smul,
    toMatrix_anBasisIntertwiner, Matrix.sum_apply, Matrix.smul_apply, hI, hJ, hmat, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Main Theorem (Theorem 6.11 `mainAnthm`)**: for $2 \le n$ and $k, l \in \mathbb{N}$,
the union $\{X_\pi \mid \pi \in \Pi_{l+k, n-2}\} \cup
\{X_\pi^+, X_\pi^- \mid \pi \in \Pi_{l+k, n} \setminus \Pi_{l+k, n-2}\}$ forms a basis of
$\mathrm{Hom}_{A_n}((\mathbb{R}^n)^{\otimes k}, (\mathbb{R}^n)^{\otimes l})$. -/
noncomputable def anIntertwiningBasis (n k l : ℕ) (hn : 2 ≤ n) :
    Module.Basis (AnBasisIndex (l + k) n) ℝ
      (Representation.IntertwiningMap (tensorPowerAnRep n k) (tensorPowerAnRep n l)) :=
  Module.Basis.mk (linearIndependent_anBasisIntertwiner n k l hn) fun f _ ↦ by
    rw [eq_sum_anBasisIntertwiner n k l hn f]
    exact Submodule.sum_mem _ fun idx _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx, rfl⟩)

@[simp]
theorem anIntertwiningBasis_apply (n k l : ℕ) (hn : 2 ≤ n) (idx : AnBasisIndex (l + k) n) :
    anIntertwiningBasis n k l hn idx = anBasisIntertwiner idx :=
  Module.Basis.mk_apply _ _ idx

/-- **Dimension of $\mathrm{Hom}_{A_n}((\mathbb{R}^n)^{\otimes k},
(\mathbb{R}^n)^{\otimes l})$** (Theorems 6.3 and 6.11): for $2 \le n$, the dimension equals
`anHomDimension (l + k) n`. -/
theorem finrank_anIntertwiningMap (n k l : ℕ) (hn : 2 ≤ n) :
    Module.finrank ℝ
        (Representation.IntertwiningMap (tensorPowerAnRep n k) (tensorPowerAnRep n l)) =
      anHomDimension (l + k) n := by
  rw [Module.finrank_eq_card_basis (anIntertwiningBasis n k l hn), card_anBasisIndex _ _ hn]

end Papers.arxiv_2301_10152
