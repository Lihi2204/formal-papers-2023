module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Berger, Tom Drescher, Tim Netzer,
   "Classifying linear matrix inequalities via abstract operator systems", arXiv:2301.11054v1,
   https://arxiv.org/abs/2301.11054, DOI: https://doi.org/10.1016/j.laa.2023.10.027. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorSystem.Basic
public import PaperLib.Analysis.OperatorSystem.Defs
public import PaperLib.Analysis.OperatorSystem.MatrixIsometry
public import PaperLib.Analysis.OperatorSystem.Polyhedral
public import PaperLib.Optimization.Conic.ProperCone
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2301_11054.CircularConeDeriv

import PaperLib.Analysis.OperatorSystem.FreeDuality
import PaperLib.Analysis.OperatorSystem.PolyhedralSystem
import Mathlib.Analysis.Matrix.PosDef

/-!
# Linear Matrix Inequalities of Polyhedral and Simplicial Cones

This module formalizes Section 3.3 of Berger, Drescher, and Netzer,
*Classifying linear matrix inequalities via abstract operator systems* (`arXiv:2301.11054v1`).

All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2301.11054».exists_infinite_lmi_chain_of_polyhedral_not_simplex`.
- `Papers.«arxiv-2301.11054».facet_blockDiagSplit`,
  `Papers.«arxiv-2301.11054».unitary_facet_blockDiagSplit`.
- `Papers.«arxiv-2301.11054».nonnegOrthant_subset_spectrahedralCone_iff`,
  `Papers.«arxiv-2301.11054».nonnegOrthant_eq_spectrahedralCone_iff`.
- `Papers.«arxiv-2301.11054».not_isSimplexCone_regPolyCone_four`,
  `Papers.«arxiv-2301.11054».nonvacuity_polyhedralCones_chain`.

## Source correspondence

- `OSaNRfinal.tex:198-200`: infinite strictly strengthening LMI sequence for polyhedral non-simplex
  cones.
- `OSaNRfinal.tex:202-203`: Bhardwaj–Rostalski–Sanyal facet block-splitting lemma in general and
  unital unitary forms.
- `OSaNRfinal.tex:205-213`: LMI classification for the standard nonnegative orthant.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_11054

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder OperatorSystemOrder Topology

open OperatorSystemOrder

/-! ### Infinite LMI Chain for Non-Simplicial Polyhedral Cones -/

private structure LmiRealization {d : ℕ} (P : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) where
  size : ℕ
  tuple : Fin d → Matrix (Fin size) (Fin size) ℂ
  isHermitian : ∀ i, (tuple i).IsHermitian
  cone_eq : ProperCone.spectrahedralCone tuple isHermitian = P

private lemma exists_next_lmiRealization {d : ℕ}
    {P : ProperCone ℝ (EuclideanSpace ℝ (Fin d))} (hReg : P.IsRegular)
    (hpoly : P.IsPolyhedralCone) (hnotsimp : ¬ P.IsSimplexCone)
    (L : LmiRealization P) :
    ∃ L' : LmiRealization P,
      freeSpectrahedron L'.tuple L'.isHermitian (L'.cone_eq.symm ▸ hReg) <
        freeSpectrahedron L.tuple L.isHermitian (L.cone_eq.symm ▸ hReg) := by
  have hnot : ¬ (smallestOver P hReg).IsFreeSpectrahedron := fun hfs ↦
    hnotsimp ((isFreeSpectrahedron_smallestOver_iff_isSimplexCone P hReg hpoly).mp hfs)
  obtain ⟨r', M', hM', hRegM', hM'C, _, hlt⟩ :=
    exists_strictly_stronger_lmi_of_not_isFreeSpectrahedron_smallestOver
      hReg hnot L.tuple L.isHermitian L.cone_eq
  exact ⟨⟨r', M', hM', hM'C⟩, hlt⟩

/-- **Infinite strictly strengthening LMI chain for non-simplicial polyhedral cones**: for any
regular polyhedral cone `P` that is not a simplex cone, there is an infinite sequence of Hermitian
matrix tuples `M k` all realizing `P` as `ProperCone.spectrahedralCone (M k) (hM k) = P` whose
free spectrahedra form a strictly decreasing chain `freeSpectrahedron (M (k + 1)) < ...`, and in
particular for every `j < k`, `M k` cannot be obtained from `M j` by a finite sum of
compressions. -/
theorem exists_infinite_lmi_chain_of_polyhedral_not_simplex {d : ℕ}
    (P : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) (hReg : P.IsRegular)
    (hpoly : P.IsPolyhedralCone) (hnotsimp : ¬ P.IsSimplexCone) :
    ∃ (r : ℕ → ℕ)
      (M : ∀ k : ℕ, Fin d → Matrix (Fin (r k)) (Fin (r k)) ℂ)
      (hM : ∀ k i, (M k i).IsHermitian)
      (hRegM : ∀ k, (ProperCone.spectrahedralCone (M k) (hM k)).IsRegular),
      (∀ k, ProperCone.spectrahedralCone (M k) (hM k) = P) ∧
      (∀ k, freeSpectrahedron (M (k + 1)) (hM (k + 1)) (hRegM (k + 1)) <
        freeSpectrahedron (M k) (hM k) (hRegM k)) ∧
      (∀ j k, j < k →
        ¬ ∃ (m : ℕ) (V : Fin m → Matrix (Fin (r j)) (Fin (r k)) ℂ),
          ∀ i : Fin d, ∑ l : Fin m, (V l)ᴴ * M j i * V l = M k i) := by
  classical
  obtain ⟨k₀, f, hf⟩ := (ProperCone.isPolyhedralCone_iff P).mp hpoly
  let base : LmiRealization P :=
    { size := k₀
      tuple := fun i ↦ Matrix.diagonal fun j ↦ ((f j).ofLp i : ℂ)
      isHermitian := fun _ ↦ Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ Complex.conj_ofReal _
      cone_eq := ProperCone.spectrahedralCone_diagonal_eq P hf }
  let next (L : LmiRealization P) : LmiRealization P :=
    (exists_next_lmiRealization hReg hpoly hnotsimp L).choose
  let seq : ℕ → LmiRealization P := Nat.rec base (fun _ L ↦ next L)
  let r : ℕ → ℕ := fun k ↦ (seq k).size
  let M : ∀ k : ℕ, Fin d → Matrix (Fin (r k)) (Fin (r k)) ℂ := fun k ↦ (seq k).tuple
  let hM : ∀ k i, (M k i).IsHermitian := fun k ↦ (seq k).isHermitian
  let hMC : ∀ k, ProperCone.spectrahedralCone (M k) (hM k) = P := fun k ↦ (seq k).cone_eq
  let hRegM : ∀ k, (ProperCone.spectrahedralCone (M k) (hM k)).IsRegular := fun k ↦
    (hMC k).symm ▸ hReg
  have hsucc : ∀ k, freeSpectrahedron (M (k + 1)) (hM (k + 1)) (hRegM (k + 1)) <
      freeSpectrahedron (M k) (hM k) (hRegM k) := fun k ↦
    (exists_next_lmiRealization hReg hpoly hnotsimp (seq k)).choose_spec
  have hanti : StrictAnti fun k ↦ freeSpectrahedron (M k) (hM k) (hRegM k) :=
    strictAnti_nat_of_succ_lt hsucc
  refine ⟨r, M, hM, hRegM, hMC, hsucc, fun j k hjk ⟨m, V, hV⟩ ↦ ?_⟩
  have hle : freeSpectrahedron (M j) (hM j) (hRegM j) ≤
      freeSpectrahedron (M k) (hM k) (hRegM k) :=
    (freeSpectrahedron_le_iff_exists_kraus (M j) (hM j) (hRegM j)
      (M k) (hM k) (hRegM k)).mpr ⟨m, V, hV⟩
  exact absurd hle (not_le_of_gt (hanti hjk))

/-! ### Bhardwaj–Rostalski–Sanyal Facet Block-Splitting -/

/-- **Bhardwaj–Rostalski–Sanyal facet block-splitting**: if a Hermitian matrix tuple `M` defines a
regular spectrahedral cone `C` and `m ∈ C* \ {0}` defines a `(d - 1)`-dimensional facet
`{x ∈ C | ⟪m, x⟫ = 0}`, then `1 ≤ r` and there exist `A ∈ GL(r, ℂ)` and `(r - 1) × (r - 1)`
Hermitian matrices `Mtilde i` such that `Aᴴ * M i * A = diag(m_i, Mtilde i)`. -/
theorem facet_blockDiagSplit {d r : ℕ} (M : Fin d → Matrix (Fin r) (Fin r) ℂ)
    (hM : ∀ i, (M i).IsHermitian) (hReg : (ProperCone.spectrahedralCone M hM).IsRegular)
    {m : EuclideanSpace ℝ (Fin d)}
    (hm : m ∈ ProperCone.innerDual (ProperCone.spectrahedralCone M hM :
      Set (EuclideanSpace ℝ (Fin d))))
    (hm_ne : m ≠ 0)
    (hfacet : Module.finrank ℝ (Submodule.span ℝ
      {x ∈ (ProperCone.spectrahedralCone M hM : Set (EuclideanSpace ℝ (Fin d))) |
        inner ℝ m x = 0}) = d - 1) :
    ∃ (hr : 1 ≤ r) (A : Matrix.GeneralLinearGroup (Fin r) ℂ)
      (Mtilde : Fin d → Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ),
      (∀ i, (Mtilde i).IsHermitian) ∧
        ∀ i, (A : Matrix (Fin r) (Fin r) ℂ)ᴴ * M i * (A : Matrix (Fin r) (Fin r) ℂ) =
          Matrix.blockDiagSplit hr !![(m.ofLp i : ℂ)] (Mtilde i) :=
  Matrix.exists_blockDiagSplit_of_facet M hM hReg hm hm_ne hfacet

/-- **Unital Bhardwaj–Rostalski–Sanyal facet block-splitting**: when `u ∈ interior C` satisfies
`∑ i, u_i M_i = 1` and `⟪m, u⟫ = 1`, the facet block-splitting holds via a unitary matrix
`U : Matrix.unitaryGroup (Fin r) ℂ`. -/
theorem unitary_facet_blockDiagSplit {d r : ℕ} (M : Fin d → Matrix (Fin r) (Fin r) ℂ)
    (hM : ∀ i, (M i).IsHermitian) (hReg : (ProperCone.spectrahedralCone M hM).IsRegular)
    {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ interior (ProperCone.spectrahedralCone M hM : Set _))
    (hunital : ∑ i : Fin d, (u.ofLp i : ℂ) • M i = 1)
    {m : EuclideanSpace ℝ (Fin d)}
    (hm : m ∈ ProperCone.innerDual (ProperCone.spectrahedralCone M hM :
      Set (EuclideanSpace ℝ (Fin d))))
    (hm_ne : m ≠ 0) (hmu : inner ℝ m u = 1)
    (hfacet : Module.finrank ℝ (Submodule.span ℝ
      {x ∈ (ProperCone.spectrahedralCone M hM : Set (EuclideanSpace ℝ (Fin d))) |
        inner ℝ m x = 0}) = d - 1) :
    ∃ (hr : 1 ≤ r) (U : Matrix.unitaryGroup (Fin r) ℂ)
      (Mtilde : Fin d → Matrix (Fin (r - 1)) (Fin (r - 1)) ℂ),
      (∀ i, (Mtilde i).IsHermitian) ∧
        ∀ i, (U : Matrix (Fin r) (Fin r) ℂ)ᴴ * M i * (U : Matrix (Fin r) (Fin r) ℂ) =
          Matrix.blockDiagSplit hr !![(m.ofLp i : ℂ)] (Mtilde i) :=
  Matrix.exists_unitary_blockDiagSplit_of_facet M hM hReg hu hunital hm hm_ne hmu hfacet

/-! ### LMI Definitions of the Nonnegative Orthant -/

private lemma posSemidef_finsetSum {ι n : Type*} (s : Finset ι)
    {f : ι → Matrix n n ℂ} (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma posSemidef_ofReal_smul {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) : ((c : ℂ) • A).PosSemidef := by
  have hH : ((c : ℂ) • A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      hA.isHermitian.eq]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg (Complex.nonneg_iff.mpr ⟨hc, rfl⟩) (hA.dotProduct_mulVec_nonneg v)

/-- First part of the classification of unital LMIs for the nonnegative orthant (holding even
without assuming `∑ i, N i = 1`): `ℝ_≥0^d ⊆ S₁(N)` iff every `N i` is positive semidefinite. -/
theorem nonnegOrthant_subset_spectrahedralCone_iff {d n : ℕ}
    (N : Fin d → Matrix (Fin n) (Fin n) ℂ) (hN : ∀ i, (N i).IsHermitian) :
    (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d))) ⊆
        ProperCone.spectrahedralCone N hN ↔
      ∀ i : Fin d, (N i).PosSemidef := by
  refine ⟨fun hsub i ↦ ?_, fun hpsd a ha ↦ ?_⟩
  · let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    have hei_orth : ei ∈ ProperCone.nonnegOrthant (Fin d) := by
      rw [ProperCone.mem_nonnegOrthant_iff]
      intro j
      by_cases hj : j = i
      · subst hj; simp [ei]
      · simp [ei, hj]
    have hei_spec : ei ∈ ProperCone.spectrahedralCone N hN := hsub hei_orth
    rw [ProperCone.mem_spectrahedralCone_iff] at hei_spec
    have hsum_ei : (∑ j : Fin d, (ei.ofLp j : ℂ) • N j) = N i := by
      rw [Finset.sum_eq_single i]
      · simp [ei]
      · intro j _ hj; simp [ei, hj]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rwa [hsum_ei] at hei_spec
  · rw [SetLike.mem_coe, ProperCone.mem_nonnegOrthant_iff] at ha
    rw [SetLike.mem_coe, ProperCone.mem_spectrahedralCone_iff]
    exact posSemidef_finsetSum Finset.univ fun i _ ↦ posSemidef_ofReal_smul (ha i) (hpsd i)

private lemma posSemidef_iff_conjTranspose_mul_mul_unitary {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    A.PosSemidef ↔
      ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * A * (U : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
  refine ⟨fun hA ↦ hA.conjTranspose_mul_mul_same _, fun hU ↦ ?_⟩
  have hU_mul : (U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp U.2
  have heq : (((U : Matrix (Fin n) (Fin n) ℂ)ᴴ)ᴴ *
      ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * A * (U : Matrix (Fin n) (Fin n) ℂ)) *
        (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) = A := by
    rw [Matrix.conjTranspose_conjTranspose]
    calc
      (U : Matrix (Fin n) (Fin n) ℂ) *
          ((U : Matrix (Fin n) (Fin n) ℂ)ᴴ * A * (U : Matrix (Fin n) (Fin n) ℂ)) *
          (U : Matrix (Fin n) (Fin n) ℂ)ᴴ
          = ((U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) * A *
              ((U : Matrix (Fin n) (Fin n) ℂ) * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = A := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
  rw [← heq]
  exact hU.conjTranspose_mul_mul_same _

private lemma isHermitian_erase_sum {d n : ℕ}
    (N : Fin d → Matrix (Fin n) (Fin n) ℂ) (hN : ∀ i, (N i).IsHermitian) (j : Fin d) :
    (∑ i ∈ Finset.univ.erase j, N i).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (hN i).eq

/-- **Classification of unital LMIs for the nonnegative orthant**: if `N₁, ..., N_d ∈ Her_n(ℂ)`
satisfy `∑ i, N i = 1`, then `S₁(N) = ℝ_≥0^d` if and only if `d ≤ n` and there exist a unitary
`U ∈ U(n)` and positive semidefinite matrices `Ntilde i ∈ Mat_{n-d}(ℂ)` such that
`Uᴴ * N i * U = diag(E_{ii}, Ntilde i)` for every `i`. -/
theorem nonnegOrthant_eq_spectrahedralCone_iff {d n : ℕ}
    (N : Fin d → Matrix (Fin n) (Fin n) ℂ) (hN : ∀ i, (N i).IsHermitian)
    (hsum : ∑ i : Fin d, N i = 1) :
    ProperCone.nonnegOrthant (Fin d) = ProperCone.spectrahedralCone N hN ↔
      ∃ (hdn : d ≤ n) (U : Matrix.unitaryGroup (Fin n) ℂ)
        (Ntilde : Fin d → Matrix (Fin (n - d)) (Fin (n - d)) ℂ),
        (∀ i, (Ntilde i).PosSemidef) ∧
        ∀ i, (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * N i * (U : Matrix (Fin n) (Fin n) ℂ) =
          Matrix.blockDiagSplit hdn (Matrix.single i i 1) (Ntilde i) := by
  classical
  constructor
  · intro hEq
    have hsub : (ProperCone.nonnegOrthant (Fin d) : Set (EuclideanSpace ℝ (Fin d))) ⊆
        ProperCone.spectrahedralCone N hN := by rw [hEq]
    have hN_psd : ∀ i : Fin d, (N i).PosSemidef :=
      (nonnegOrthant_subset_spectrahedralCone_iff N hN).mp hsub
    have hS_not_pd : ∀ j : Fin d, ¬ (∑ i ∈ Finset.univ.erase j, N i).PosDef := by
      intro j hpd
      let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ if i = j then (0 : ℝ) else 1
      let ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
      let g : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x₀ - t • ej
      have hg_cont : Continuous g :=
        continuous_const.sub (continuous_id.smul continuous_const)
      have hg0_eval : Matrix.lmiHermCLM N hN (g 0) =
          Matrix.HermFrobenius.ofIsHermitian (∑ i ∈ Finset.univ.erase j, N i)
            (isHermitian_erase_sum N hN j) := by
        apply Matrix.HermFrobenius.toMatrix_injective
        rw [Matrix.toMatrix_lmiHermCLM, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
        simp only [g, zero_smul, sub_zero, x₀, WithLp.ofLp_toLp]
        rw [← Finset.add_sum_erase Finset.univ
          (fun i ↦ ((if i = j then (0 : ℝ) else 1 : ℝ) : ℂ) • N i) (Finset.mem_univ j)]
        simp only [↓reduceIte, Complex.ofReal_zero, zero_smul, zero_add]
        exact Finset.sum_congr rfl fun i hi ↦ by
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          simp [hij]
      have hg0_int : Matrix.lmiHermCLM N hN (g 0) ∈
          interior (ProperCone.hermPsdCone (Fin n) : Set _) := by
        rw [hg0_eval, ProperCone.mem_interior_hermPsdCone_iff,
          Matrix.HermFrobenius.toMatrix_ofIsHermitian]
        exact hpd
      have hnhds : (fun t : ℝ ↦ Matrix.lmiHermCLM N hN (g t)) ⁻¹'
          interior (ProperCone.hermPsdCone (Fin n) : Set _) ∈ 𝓝 (0 : ℝ) :=
        (isOpen_interior.preimage
          ((Matrix.lmiHermCLM N hN).continuous.comp hg_cont)).mem_nhds hg0_int
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      let δ : ℝ := ε / 2
      have hδ : 0 < δ := half_pos hε
      have hmem_int : Matrix.lmiHermCLM N hN (g δ) ∈
          interior (ProperCone.hermPsdCone (Fin n) : Set _) := by
        refine hball ?_
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hδ.le]
        exact half_lt_self hε
      have hmem_cone : g δ ∈ ProperCone.spectrahedralCone N hN := by
        rw [ProperCone.spectrahedralCone_def, ProperCone.mem_comap]
        exact interior_subset hmem_int
      rw [← hEq, ProperCone.mem_nonnegOrthant_iff] at hmem_cone
      have hcoord := hmem_cone j
      have hgj : (g δ).ofLp j = -δ := by
        simp [g, x₀, ej]
      linarith
    have hex_unit : ∀ j : Fin d, ∃ u : Fin n → ℂ,
        ‖WithLp.toLp 2 u‖ = 1 ∧ (∑ i ∈ Finset.univ.erase j, N i) *ᵥ u = 0 := by
      intro j
      have hS_psd : (∑ i ∈ Finset.univ.erase j, N i).PosSemidef :=
        posSemidef_finsetSum _ fun i _ ↦ hN_psd i
      have hnot_inj : ¬ Function.Injective (∑ i ∈ Finset.univ.erase j, N i).mulVec :=
        fun hinj ↦ hS_not_pd j (hS_psd.posDef_iff_mulVec_injective.mpr hinj)
      simp only [Function.Injective, not_forall] at hnot_inj
      obtain ⟨z₁, z₂, hz_eq, hz_ne⟩ := hnot_inj
      let w : Fin n → ℂ := z₁ - z₂
      have hw_ne : (WithLp.toLp 2 w : EuclideanSpace ℂ (Fin n)) ≠ 0 := fun h0 ↦
        sub_ne_zero.mpr hz_ne (congrArg WithLp.ofLp h0)
      have hw_norm_ne : ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin n))‖ ≠ 0 :=
        norm_ne_zero_iff.mpr hw_ne
      let u : Fin n → ℂ := (‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin n))‖⁻¹ : ℝ) • w
      refine ⟨u, ?_, ?_⟩
      · change ‖‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin n))‖⁻¹ •
          (WithLp.toLp 2 w : EuclideanSpace ℂ (Fin n))‖ = 1
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hw_norm_ne]
      · change (∑ i ∈ Finset.univ.erase j, N i) *ᵥ
            (((‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin n))‖⁻¹ : ℝ) : ℂ) • w) = 0
        rw [Matrix.mulVec_smul, show (∑ i ∈ Finset.univ.erase j, N i) *ᵥ w = 0 by
          simp only [w, Matrix.mulVec_sub, hz_eq, sub_self], smul_zero]
    choose u hu_norm hu_ker using hex_unit
    have hu_annih : ∀ i j : Fin d, i ≠ j → N i *ᵥ u j = 0 := by
      intro i j hij
      have hq_sum : ∑ l ∈ Finset.univ.erase j, (star (u j) ⬝ᵥ (N l *ᵥ u j)).re = 0 := by
        rw [← Complex.re_sum]
        have hdot_sum : (∑ l ∈ Finset.univ.erase j, star (u j) ⬝ᵥ (N l *ᵥ u j)) =
            star (u j) ⬝ᵥ ((∑ l ∈ Finset.univ.erase j, N l) *ᵥ u j) := by
          rw [Matrix.sum_mulVec, dotProduct_sum]
        rw [hdot_sum, hu_ker j, dotProduct_zero, Complex.zero_re]
      have hq_re : (star (u j) ⬝ᵥ (N i *ᵥ u j)).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ (hN_psd l).re_dotProduct_nonneg (u j)).mp
          hq_sum i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
      have hq_im : (star (u j) ⬝ᵥ (N i *ᵥ u j)).im = 0 :=
        (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr
          ((hN i).star_dotProduct_mulVec_comm (u j) (u j))
      exact (hN_psd i).dotProduct_mulVec_zero_iff.mp (Complex.ext hq_re hq_im)
    have hu_fix : ∀ j : Fin d, N j *ᵥ u j = u j := by
      intro j
      have hdecomp : N j + ∑ i ∈ Finset.univ.erase j, N i = 1 := by
        rw [Finset.add_sum_erase Finset.univ N (Finset.mem_univ j), hsum]
      calc
        N j *ᵥ u j = (N j + ∑ i ∈ Finset.univ.erase j, N i) *ᵥ u j := by
          rw [Matrix.add_mulVec, hu_ker j, add_zero]
        _ = u j := by rw [hdecomp, Matrix.one_mulVec]
    have hu_action : ∀ i j : Fin d, N i *ᵥ u j = if i = j then u i else 0 := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp [hu_fix]
      · simp [hij, hu_annih i j hij]
    let v : Fin d → EuclideanSpace ℂ (Fin n) := fun j ↦ WithLp.toLp 2 (u j)
    have hv_ortho : Orthonormal ℂ v := by
      rw [orthonormal_iff_ite]
      intro i j
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap]
        rw [hu_norm i]; norm_num
      · simp only [hij, ↓reduceIte]
        have h1 : ⟪v i, v j⟫_ℂ = star (u i) ⬝ᵥ u j := by
          simp [v, PiLp.inner_apply, dotProduct, mul_comm]
        rw [h1, ← hu_fix i, Matrix.star_mulVec, (hN i).eq, ← Matrix.dotProduct_mulVec,
          hu_annih i j hij, dotProduct_zero]
    have hli : LinearIndependent ℂ v := hv_ortho.linearIndependent
    let K : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := Submodule.span ℂ (Set.range v)
    have hdim_K : Module.finrank ℂ K = d := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hsum_dim : Module.finrank ℂ K + Module.finrank ℂ Kᗮ = n := by
      simpa [finrank_euclideanSpace_fin] using K.finrank_add_finrank_orthogonal
    have hdn : d ≤ n := by omega
    have hdim_orth : Module.finrank ℂ Kᗮ = n - d := by omega
    let b := stdOrthonormalBasis ℂ Kᗮ
    let eIdx : Fin (n - d) ≃ Fin (Module.finrank ℂ Kᗮ) := finCongr hdim_orth.symm
    let Um : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun k j ↦
      if hj : (j : ℕ) < d then u ⟨j, hj⟩ k
      else ((b (eIdx ⟨(j : ℕ) - d, by omega⟩) : EuclideanSpace ℂ (Fin n)).ofLp k)
    have hv_orth (i : Fin d) (l : Fin (n - d)) :
        ⟪v i, (b (eIdx l) : EuclideanSpace ℂ (Fin n))⟫_ℂ = 0 := by
      rw [← inner_conj_symm,
        (Submodule.mem_orthogonal' K _).mp (b (eIdx l)).2 (v i)
          (Submodule.subset_span ⟨i, rfl⟩),
        map_zero]
    have hUm_unitary : Um ∈ Matrix.unitaryGroup (Fin n) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      ext j₁ j₂
      rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
      by_cases hj₁ : (j₁ : ℕ) < d <;> by_cases hj₂ : (j₂ : ℕ) < d
      · simp only [Matrix.conjTranspose_apply, Um, Matrix.of_apply, hj₁, hj₂, ↓reduceDIte]
        have hinner : (∑ k : Fin n, star (u ⟨j₁, hj₁⟩ k) * u ⟨j₂, hj₂⟩ k) =
            ⟪v ⟨j₁, hj₁⟩, v ⟨j₂, hj₂⟩⟫_ℂ := by
          rw [PiLp.inner_apply]
          exact Finset.sum_congr rfl fun k _ ↦ by
            simp only [v, RCLike.inner_apply, starRingEnd_apply]
            exact mul_comm _ _
        rw [hinner, orthonormal_iff_ite.mp hv_ortho]
        have hij_iff : (⟨j₁, hj₁⟩ : Fin d) = ⟨j₂, hj₂⟩ ↔ j₁ = j₂ := by
          simp [Fin.ext_iff]
        simp [hij_iff]
      · have hne : j₁ ≠ j₂ := fun h ↦ hj₂ (h ▸ hj₁)
        simp only [Matrix.conjTranspose_apply, Um, Matrix.of_apply, hj₁, hj₂, ↓reduceDIte,
          hne, ↓reduceIte]
        have hinner : (∑ k : Fin n, star (u ⟨j₁, hj₁⟩ k) *
              (b (eIdx ⟨(j₂ : ℕ) - d, by omega⟩) : EuclideanSpace ℂ (Fin n)).ofLp k) =
            ⟪v ⟨j₁, hj₁⟩, (b (eIdx ⟨(j₂ : ℕ) - d, by omega⟩) : EuclideanSpace ℂ (Fin n))⟫_ℂ := by
          rw [PiLp.inner_apply]
          exact Finset.sum_congr rfl fun k _ ↦ by
            simp only [v, RCLike.inner_apply, starRingEnd_apply]
            exact mul_comm _ _
        rw [hinner, hv_orth]
      · have hne : j₁ ≠ j₂ := fun h ↦ hj₁ (h ▸ hj₂)
        simp only [Matrix.conjTranspose_apply, Um, Matrix.of_apply, hj₁, hj₂, ↓reduceDIte,
          hne, ↓reduceIte]
        have hinner : (∑ k : Fin n,
              star ((b (eIdx ⟨(j₁ : ℕ) - d, by omega⟩) : EuclideanSpace ℂ (Fin n)).ofLp k) *
              u ⟨j₂, hj₂⟩ k) =
            star ⟪v ⟨j₂, hj₂⟩,
              (b (eIdx ⟨(j₁ : ℕ) - d, by omega⟩) : EuclideanSpace ℂ (Fin n))⟫_ℂ := by
          rw [PiLp.inner_apply, star_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by
            simp only [v, RCLike.inner_apply, starRingEnd_apply, star_mul, star_star]
            exact mul_comm _ _
        rw [hinner, hv_orth, star_zero]
      · simp only [Matrix.conjTranspose_apply, Um, Matrix.of_apply, hj₁, hj₂, ↓reduceDIte]
        let l₁ : Fin (n - d) := ⟨(j₁ : ℕ) - d, by omega⟩
        let l₂ : Fin (n - d) := ⟨(j₂ : ℕ) - d, by omega⟩
        have hinner : (∑ k : Fin n,
              star ((b (eIdx l₁) : EuclideanSpace ℂ (Fin n)).ofLp k) *
              (b (eIdx l₂) : EuclideanSpace ℂ (Fin n)).ofLp k) =
            ⟪(b (eIdx l₁) : EuclideanSpace ℂ (Fin n)),
              (b (eIdx l₂) : EuclideanSpace ℂ (Fin n))⟫_ℂ := by
          rw [PiLp.inner_apply]
          exact Finset.sum_congr rfl fun k _ ↦ by
            simp only [RCLike.inner_apply, starRingEnd_apply]
            exact mul_comm _ _
        rw [hinner, ← Submodule.coe_inner Kᗮ, orthonormal_iff_ite.mp b.orthonormal]
        have hl_iff : eIdx l₁ = eIdx l₂ ↔ j₁ = j₂ := by
          rw [eIdx.injective.eq_iff]; simp only [l₁, l₂, Fin.ext_iff]; omega
        simp [hl_iff]
    let W : Matrix (Fin n) (Fin (n - d)) ℂ :=
      Matrix.of fun k l ↦ ((b (eIdx l) : EuclideanSpace ℂ (Fin n)).ofLp k)
    let Ntilde : Fin d → Matrix (Fin (n - d)) (Fin (n - d)) ℂ := fun i ↦ Wᴴ * N i * W
    refine ⟨hdn, ⟨Um, hUm_unitary⟩, Ntilde,
      fun i ↦ (hN_psd i).conjTranspose_mul_mul_same W, fun i ↦ ?_⟩
    ext j₁ j₂
    rw [Matrix.blockDiagSplit_apply]
    by_cases hj₁ : (j₁ : ℕ) < d <;> by_cases hj₂ : (j₂ : ℕ) < d
    · simp only [hj₁, hj₂, ↓reduceDIte, Matrix.single_apply]
      have hmul : (Umᴴ * N i * Um) j₁ j₂ = star (u ⟨j₁, hj₁⟩) ⬝ᵥ (N i *ᵥ u ⟨j₂, hj₂⟩) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Um, Matrix.of_apply, hj₁, hj₂,
          ↓reduceDIte, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum,
          mul_assoc]
        exact Finset.sum_comm
      rw [hmul, hu_action i ⟨j₂, hj₂⟩]
      by_cases hi₂ : i = ⟨j₂, hj₂⟩
      · subst hi₂; simp only [↓reduceIte]
        have hdot : star (u ⟨j₁, hj₁⟩) ⬝ᵥ u ⟨j₂, hj₂⟩ =
            ⟪v ⟨j₁, hj₁⟩, v ⟨j₂, hj₂⟩⟫_ℂ := by
          rw [PiLp.inner_apply]
          exact Finset.sum_congr rfl fun k _ ↦ by
            simp only [v, RCLike.inner_apply, starRingEnd_apply, Pi.star_apply]
            exact mul_comm _ _
        rw [hdot, orthonormal_iff_ite.mp hv_ortho]
        by_cases hi₁ : (j₁ : ℕ) = (j₂ : ℕ)
        · simp [hi₁]
        · simp [Fin.ext_iff, hi₁, Ne.symm hi₁]
      · simp [hi₂]
    · simp only [hj₁, hj₂, ↓reduceDIte]
      have hmul : (Umᴴ * N i * Um) j₁ j₂ =
          star (N i *ᵥ u ⟨j₁, hj₁⟩) ⬝ᵥ fun k ↦ Um k j₂ := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Um, Matrix.of_apply, hj₁,
          ↓reduceDIte, dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul,
          Finset.sum_mul, mul_assoc]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        have hhk : star (N i x k) = N i k x := by
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hN i) k) x
        exact congrArg (star (u ⟨j₁, hj₁⟩ k) * ·) (congrArg (· * _) hhk.symm)
      rw [hmul, hu_action i ⟨j₁, hj₁⟩]
      by_cases hi₁ : i = ⟨j₁, hj₁⟩
      · subst hi₁; simp only [↓reduceIte]
        have hdot : (star (u ⟨j₁, hj₁⟩) ⬝ᵥ fun k ↦ Um k j₂) =
            ⟪v ⟨j₁, hj₁⟩, (b (eIdx ⟨(j₂ : ℕ) - d, by omega⟩) : EuclideanSpace ℂ (Fin n))⟫_ℂ := by
          rw [PiLp.inner_apply]
          exact Finset.sum_congr rfl fun k _ ↦ by
            simp only [v, Um, Matrix.of_apply, hj₂, ↓reduceDIte, RCLike.inner_apply,
              starRingEnd_apply, Pi.star_apply]
            exact mul_comm _ _
        rw [hdot, hv_orth]
      · simp [hi₁]
    · simp only [hj₁, hj₂, ↓reduceDIte]
      have hmul : (Umᴴ * N i * Um) j₁ j₂ =
          star (fun k ↦ Um k j₁) ⬝ᵥ (N i *ᵥ u ⟨j₂, hj₂⟩) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Um, Matrix.of_apply, hj₂,
          ↓reduceDIte, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum,
          mul_assoc]
        exact Finset.sum_comm
      rw [hmul, hu_action i ⟨j₂, hj₂⟩]
      by_cases hi₂ : i = ⟨j₂, hj₂⟩
      · subst hi₂; simp only [↓reduceIte]
        have hdot : (star (fun k ↦ Um k j₁) ⬝ᵥ u ⟨j₂, hj₂⟩) =
            star ⟪v ⟨j₂, hj₂⟩,
              (b (eIdx ⟨(j₁ : ℕ) - d, by omega⟩) : EuclideanSpace ℂ (Fin n))⟫_ℂ := by
          rw [PiLp.inner_apply, star_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by
            simp only [v, Um, Matrix.of_apply, hj₁, ↓reduceDIte, RCLike.inner_apply,
              starRingEnd_apply, Pi.star_apply, star_mul, star_star]
            exact mul_comm _ _
        rw [hdot, hv_orth, star_zero]
      · simp [hi₂]
    · simp only [hj₁, hj₂, ↓reduceDIte]
      change (Umᴴ * N i * Um) j₁ j₂ =
        (Wᴴ * N i * W) ⟨(j₁ : ℕ) - d, by omega⟩ ⟨(j₂ : ℕ) - d, by omega⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Um, W, Matrix.of_apply,
        hj₁, hj₂, ↓reduceDIte]
  · rintro ⟨hdn, U, Ntilde, hNtilde_psd, hU⟩
    ext a
    rw [ProperCone.mem_nonnegOrthant_iff, ProperCone.mem_spectrahedralCone_iff,
      posSemidef_iff_conjTranspose_mul_mul_unitary U]
    have hconj : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (∑ i : Fin d, (a.ofLp i : ℂ) • N i) *
        (U : Matrix (Fin n) (Fin n) ℂ) =
        Matrix.blockDiagSplit hdn (Matrix.diagonal fun i : Fin d ↦ (a.ofLp i : ℂ))
          (∑ i : Fin d, (a.ofLp i : ℂ) • Ntilde i) := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      have hterm (i : Fin d) : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * ((a.ofLp i : ℂ) • N i) *
          (U : Matrix (Fin n) (Fin n) ℂ) =
          Matrix.blockDiagSplit hdn ((a.ofLp i : ℂ) • Matrix.single i i 1)
            ((a.ofLp i : ℂ) • Ntilde i) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, hU i, Matrix.blockDiagSplit_smul]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
      have hsum_bd (s : Finset (Fin d)) :
          (∑ i ∈ s, Matrix.blockDiagSplit hdn ((a.ofLp i : ℂ) • Matrix.single i i 1)
            ((a.ofLp i : ℂ) • Ntilde i)) =
            Matrix.blockDiagSplit hdn (∑ i ∈ s, (a.ofLp i : ℂ) • Matrix.single i i 1)
              (∑ i ∈ s, (a.ofLp i : ℂ) • Ntilde i) := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, ih,
            ← Matrix.blockDiagSplit_add]
      rw [hsum_bd]
      congr 1
      ext p q
      by_cases hpq : p = q
      · subst hpq
        rw [Matrix.sum_apply, Matrix.diagonal_apply_eq, Finset.sum_eq_single p]
        · simp
        · intro i _ hip; simp [hip]
        · intro hp; exact False.elim (hp (Finset.mem_univ p))
      · rw [Matrix.sum_apply, Matrix.diagonal_apply_ne _ hpq]
        exact Finset.sum_eq_zero fun i _ ↦ by
          by_cases hip : i = p <;> simp [hip, hpq]
    rw [hconj, Matrix.posSemidef_blockDiagSplit_iff, Matrix.posSemidef_diagonal_iff]
    refine ⟨fun ha ↦ ⟨fun i ↦ Complex.nonneg_iff.mpr ⟨ha i, rfl⟩,
        posSemidef_finsetSum Finset.univ fun i _ ↦ posSemidef_ofReal_smul (ha i) (hNtilde_psd i)⟩,
      fun ⟨hdiag, _⟩ i ↦ by
        simpa [Complex.ofReal_re] using (Complex.nonneg_iff.mp (hdiag i)).1⟩

/-! ### Non-Simplicial Polyhedral Witness (`regPolyCone 4`) -/

/-- The regular `4`-gonal pyramid cone `regPolyCone 4 ⊆ ℝ³` is not a simplex cone. -/
theorem not_isSimplexCone_regPolyCone_four : ¬ (regPolyCone 4).IsSimplexCone := by
  rintro ⟨e, he_eq⟩
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  let e₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  let c : ℝ := Real.cos (Real.pi / 4)
  have hc_pos : 0 < c := cos_pi_div_pos (by decide)
  have hsc : regPolyScale 4 * c = 1 := by
    rw [regPolyScale_def]; exact inv_mul_cancel₀ hc_pos.ne'
  have hcos_val (k : Fin 4) :
      Real.cos (2 * Real.pi * ((k : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) = ![1, 0, -1, 0] k := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by fin_cases k <;> simp) with rfl | rfl | rfl | rfl
    · simp
    · rw [show (2 * Real.pi * (((1 : Fin 4) : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) = Real.pi / 2 by
        norm_num; ring, Real.cos_pi_div_two]; rfl
    · rw [show (2 * Real.pi * (((2 : Fin 4) : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) = Real.pi by
        norm_num; ring, Real.cos_pi]; rfl
    · rw [show (2 * Real.pi * (((3 : Fin 4) : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) =
        Real.pi / 2 + Real.pi by norm_num; ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
      rfl
  have hsin_val (k : Fin 4) :
      Real.sin (2 * Real.pi * ((k : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) = ![0, 1, 0, -1] k := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by fin_cases k <;> simp) with rfl | rfl | rfl | rfl
    · simp
    · rw [show (2 * Real.pi * (((1 : Fin 4) : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) = Real.pi / 2 by
        norm_num; ring, Real.sin_pi_div_two]; rfl
    · rw [show (2 * Real.pi * (((2 : Fin 4) : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) = Real.pi by
        norm_num; ring, Real.sin_pi]; rfl
    · rw [show (2 * Real.pi * (((3 : Fin 4) : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) =
        Real.pi / 2 + Real.pi by norm_num; ring, Real.sin_add_pi, Real.sin_pi_div_two]
      rfl
  have hin0 (k : Fin 4) : inner ℝ (regPolyFacetNormal 4 k) e₀ = 1 := by
    rw [inner_regPolyFacetNormal]; simp [e₀]
  have hin1 (k : Fin 4) : inner ℝ (regPolyFacetNormal 4 k) e₁ =
      -regPolyScale 4 * ![1, 0, -1, 0] k := by
    rw [inner_regPolyFacetNormal, hcos_val k]; simp [e₁]
  have hin2 (k : Fin 4) : inner ℝ (regPolyFacetNormal 4 k) e₂ =
      -regPolyScale 4 * ![0, 1, 0, -1] k := by
    rw [inner_regPolyFacetNormal, hsin_val k]; simp [e₂]
  let signedAxis : Fin 4 → EuclideanSpace ℝ (Fin 3) := ![e₁, e₂, -e₁, -e₂]
  let basisDir : Fin 4 → EuclideanSpace ℝ (Fin 3) := ![e₂, e₁, e₂, e₁]
  let p (j : Fin 4) : EuclideanSpace ℝ (Fin 3) := e₀ + c • signedAxis j
  have h_sc_n : c * regPolyScale 4 = 1 := by linarith [hsc]
  have hp_mem (j : Fin 4) : p j ∈ regPolyCone 4 := by
    rw [mem_regPolyCone_iff]; intro k
    fin_cases j <;> fin_cases k <;>
      simp [p, signedAxis, inner_add_right, real_inner_smul_right, hin0, hin1, hin2] <;>
      linarith [h_sc_n]
  have hp_diag (j : Fin 4) : inner ℝ (regPolyFacetNormal 4 j) (p j) = 0 := by
    fin_cases j <;>
      simp [p, signedAxis, inner_add_right, real_inner_smul_right, hin0, hin1, hin2] <;>
      linarith [h_sc_n]
  have he0_int : e₀ ∈ interior (regPolyCone 4 : Set (EuclideanSpace ℝ (Fin 3))) :=
    mem_interior.mpr ⟨⋂ k : Fin 4, {x | 0 < inner ℝ (regPolyFacetNormal 4 k) x},
      fun _ hx ↦ (mem_regPolyCone_iff).mpr fun k ↦ (Set.mem_iInter.mp hx k).le,
      isOpen_iInter_of_finite fun _ ↦
        isOpen_lt continuous_const (continuous_const.inner continuous_id),
      Set.mem_iInter.mpr fun k ↦ by
        change 0 < inner ℝ (regPolyFacetNormal 4 k) e₀
        rw [hin0 k]; exact zero_lt_one⟩
  have hp_not_int (j : Fin 4) :
      p j ∉ interior (regPolyCone 4 : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro hpi
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hpi)
    have hnorm_e0 : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [e₀, Fin.sum_univ_three]
      nlinarith [norm_nonneg e₀]
    let t := δ / 2
    have ht_mem : p j - t • e₀ ∈ regPolyCone 4 := interior_subset <| hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul t e₀,
        Real.norm_of_nonneg (half_pos hδ).le, hnorm_e0, mul_one]
      linarith)
    have hneg := (mem_regPolyCone_iff.mp ht_mem) j
    rw [inner_sub_right, real_inner_smul_right, hp_diag j, hin0 j, mul_one] at hneg
    linarith [show (0 : ℝ) < t from half_pos hδ]
  let φ (m : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ℝ := (e x).ofLp m
  have hφ_nonneg {x} (hx : x ∈ regPolyCone 4) (m : Fin 3) : 0 ≤ φ m x :=
    (he_eq ▸ hx) m
  have hex_zero (j : Fin 4) : ∃ m : Fin 3, φ m (p j) = 0 := by
    by_contra hall; push Not at hall
    have hpos (m : Fin 3) : 0 < φ m (p j) :=
      lt_of_le_of_ne (hφ_nonneg (hp_mem j) m) (Ne.symm (hall m))
    have hcont (m : Fin 3) : Continuous (φ m) := (PiLp.continuous_apply 2 _ m).comp e.continuous
    refine hp_not_int j (mem_interior.mpr
      ⟨⋂ m : Fin 3, {x | 0 < φ m x}, fun x hx ↦ ?_,
        isOpen_iInter_of_finite fun m ↦ isOpen_lt continuous_const (hcont m),
        Set.mem_iInter.mpr hpos⟩)
    rw [he_eq]
    exact fun m ↦ (Set.mem_iInter.mp hx m).le
  choose m hm using hex_zero
  have hm_inj : Function.Injective m := by
    have he0_ne (i : Fin 3) : φ i e₀ ≠ 0 := by
      intro h0
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds he0_int)
      let v : EuclideanSpace ℝ (Fin 3) := e.symm (EuclideanSpace.single i 1)
      have hv_ne : v ≠ 0 := fun hv0 ↦ by
        have h1 : (e v).ofLp i = 1 := by simp [v]
        rw [hv0, map_zero] at h1; norm_num at h1
      let t := δ / (2 * ‖v‖)
      have ht_pos : 0 < t := div_pos hδ (by positivity [norm_pos_iff.mpr hv_ne])
      have hpos : e₀ + t • v ∈ regPolyCone 4 := interior_subset <| hball (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul t v,
          Real.norm_of_nonneg ht_pos.le]
        dsimp only [t]; field_simp [(norm_pos_iff.mpr hv_ne).ne']; linarith)
      have hneg : e₀ - t • v ∈ regPolyCone 4 := interior_subset <| hball (by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul t v,
          Real.norm_of_nonneg ht_pos.le]
        dsimp only [t]; field_simp [(norm_pos_iff.mpr hv_ne).ne']; linarith)
      have h1 : 0 ≤ φ i (e₀ + t • v) := hφ_nonneg hpos i
      have h2 : 0 ≤ φ i (e₀ - t • v) := hφ_nonneg hneg i
      have hadd : φ i (e₀ + t • v) = φ i e₀ + t * φ i v := by simp [φ]
      have hsub : φ i (e₀ - t • v) = φ i e₀ - t * φ i v := by simp [φ]
      have hiv : φ i v = 1 := by simp [φ, v]
      rw [hadd, h0, zero_add, hiv, mul_one] at h1
      rw [hsub, h0, zero_sub, hiv, mul_one] at h2
      linarith
    have hpm (j : Fin 4) : p j + (c / 2) • basisDir j ∈ regPolyCone 4 ∧
        p j - (c / 2) • basisDir j ∈ regPolyCone 4 := by
      fin_cases j <;> refine ⟨?_, ?_⟩ <;> rw [mem_regPolyCone_iff] <;> intro k <;>
        fin_cases k <;>
        simp [p, signedAxis, basisDir, inner_add_right, inner_sub_right, real_inner_smul_right,
          hin0, hin1, hin2] <;>
        linarith [h_sc_n]
    have hbasis_zero {i : Fin 3} (j : Fin 4) (hj : φ i (p j) = 0) : φ i (basisDir j) = 0 := by
      have h1 : 0 ≤ φ i (p j + (c / 2) • basisDir j) := hφ_nonneg (hpm j).1 i
      have h2 : 0 ≤ φ i (p j - (c / 2) • basisDir j) := hφ_nonneg (hpm j).2 i
      have hadd : φ i (p j + (c / 2) • basisDir j) = φ i (p j) + (c / 2) * φ i (basisDir j) := by
        simp [φ]
      have hsub : φ i (p j - (c / 2) • basisDir j) = φ i (p j) - (c / 2) * φ i (basisDir j) := by
        simp [φ]
      rw [hadd, hj, zero_add] at h1
      rw [hsub, hj, zero_sub] at h2
      have hc2 : 0 < c / 2 := half_pos hc_pos
      nlinarith
    intro j k hjk
    by_contra hne
    have hmj : φ (m j) (p j) = 0 := hm j
    have hmk : φ (m j) (p k) = 0 := hjk ▸ hm k
    have he0 : φ (m j) e₀ = 0 := by
      by_cases hpar : j.1 % 2 = k.1 % 2
      · have hs : signedAxis j + signedAxis k = 0 := by
          fin_cases j <;> fin_cases k <;> dsimp at hne hpar <;>
            first
            | exact absurd rfl hne
            | exact absurd hpar (by decide)
            | simp [signedAxis]
        have hsum : φ (m j) (p j) + φ (m j) (p k) = 2 * φ (m j) e₀ := by
          have hpadd : p j + p k = (2 : ℝ) • e₀ := by
            simp only [p]
            calc e₀ + c • signedAxis j + (e₀ + c • signedAxis k)
                = (e₀ + e₀) + c • (signedAxis j + signedAxis k) := by rw [smul_add]; abel
              _ = (2 : ℝ) • e₀ := by rw [hs, smul_zero, add_zero, two_smul]
          have hcon := congrArg (φ (m j)) hpadd
          dsimp only [φ] at hcon ⊢
          rw [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hcon
          exact hcon
        linarith
      · have hbk := hbasis_zero k hmk
        have hs : signedAxis j = basisDir k ∨ signedAxis j = -basisDir k := by
          fin_cases j <;> fin_cases k <;> dsimp at hne hpar <;>
            first
            | exact absurd rfl hne
            | exact absurd hpar (by decide)
            | exact Or.inl rfl
            | exact Or.inr rfl
        have hsz : φ (m j) (signedAxis j) = 0 := by
          rcases hs with h | h
          · rw [h, hbk]
          · simp only [φ, h, map_neg, PiLp.neg_apply]
            exact neg_eq_zero.mpr hbk
        have hjp : φ (m j) (p j) = φ (m j) e₀ + c * φ (m j) (signedAxis j) := by
          dsimp only [φ, p]
          rw [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hsz, mul_zero, add_zero] at hjp
        linarith
    exact he0_ne (m j) he0
  have hcard := Fintype.card_le_of_injective m hm_inj
  norm_num at hcard

/-- Concrete `d = 3` non-degenerate witness instantiating
`exists_infinite_lmi_chain_of_polyhedral_not_simplex` on `regPolyCone 4`. -/
theorem nonvacuity_polyhedralCones_chain :
    ∃ (r : ℕ → ℕ) (M : ∀ k, Fin 3 → Matrix (Fin (r k)) (Fin (r k)) ℂ)
      (hM : ∀ k i, (M k i).IsHermitian)
      (hReg : ∀ k, (ProperCone.spectrahedralCone (M k) (hM k)).IsRegular),
      (∀ k, ProperCone.spectrahedralCone (M k) (hM k) = regPolyCone 4) ∧
      (∀ k, freeSpectrahedron (M (k + 1)) (hM (k + 1)) (hReg (k + 1)) <
        freeSpectrahedron (M k) (hM k) (hReg k)) ∧
      (∀ j k : ℕ, j < k →
        ¬ ∃ (m : ℕ) (V : Fin m → Matrix (Fin (r j)) (Fin (r k)) ℂ),
          ∀ i : Fin 3, ∑ l : Fin m, (V l)ᴴ * M j i * V l = M k i) :=
  exists_infinite_lmi_chain_of_polyhedral_not_simplex (regPolyCone 4)
    (isRegular_regPolyCone (by decide)) (isPolyhedralCone_regPolyCone 4)
    not_isSimplexCone_regPolyCone_four

end Papers.arxiv_2301_11054

end
