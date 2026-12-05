module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hironobu Yoshida, "Uniqueness of steady
   states of Gorini-Kossakowski-Sudarshan-Lindblad equations: a simple proof", arXiv:2309.00335
   (v1), https://arxiv.org/abs/2309.00335v1, DOI: https://doi.org/10.1103/PhysRevA.109.022218.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FinCases

/-!
# Pauli Spin-1/2 and Jordan-Wigner Fermionic Operator Algebras

This module constructs the single-site Pauli matrices on `Fin 2`, their multi-site tensor-product
embeddings on configuration spaces `V → Fin 2`, and the Jordan-Wigner fermionic creation,
annihilation, and number operators on ordered finite lattices `V`. It establishes the algebraic
generation of the full matrix algebra by $\{\sigma_j^y, \sigma_j^z\}_{j \in V}$, the canonical
anticommutation relations (CAR), and the number-operator and hopping commutator identities.

## Main declarations

* `Papers.arxiv_2309_00335.pauliX`, `pauliY`, `pauliZ`, `pauliPlus`, `pauliMinus`, `pauliNumber`:
  single-site spin-$1/2$ matrices on `Fin 2` and their algebraic relations, including
  `adjoin_pauliY_pauliZ_eq_top`.
* `Papers.arxiv_2309_00335.siteOp` and `Papers.arxiv_2309_00335.siteOpAlgHom`: unital
  $\star$-algebra embedding of single-site matrices into `Matrix (V → Fin 2) (V → Fin 2) ℂ` at site
  `j : V`, commuting across distinct sites (`commute_siteOp_of_ne`).
* `Papers.arxiv_2309_00335.sigmaX`, `sigmaY`, `sigmaZ`, and `adjoin_sigmaY_sigmaZ_eq_top`:
  multi-site Pauli operators and generation of the full matrix algebra by $\{\sigma_j^y,
  \sigma_j^z\}_{j \in V}$.
* `Papers.arxiv_2309_00335.jwString`, `fermionCreate`, `fermionAnnihilate`, `fermionNumber`:
  Jordan-Wigner string, creation ($c_j^\dagger$), annihilation ($c_j$), and number ($n_j$)
  operators, satisfying the canonical anticommutation relations
  (`fermionAnnihilate_mul_create_add_self`, `fermionAnnihilate_mul_create_add_of_ne`,
  `fermionAnnihilate_anticomm`, `fermionCreate_anticomm`) and hopping commutators
  (`comm_fermionNumber_hop_left`, `comm_fermionNumber_hop_right`, `comm_hop_hop_of_ne`).

## Source correspondence

* Section 4.2 (`sec:TFIM`), Section 4.3 (`sec:XYZ`): multi-site Pauli operators $\sigma_j^\alpha$
  ($\alpha \in \{x, y, z\}$) and full-algebra generation from $\{\sigma_j^y, \sigma_j^z\}$.
* Section 4.4 (`sec:tb`): fermionic creation, annihilation, and number operators $c_j^\dagger,
  c_j, n_j$ and the hopping commutator $[c_l^\dagger c_m, c_m^\dagger c_n] = c_l^\dagger c_n$ for
  $l \neq n$.
* Formalized from `arXiv:2309.00335v1` (`uniqueness_Lindblad.tex`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2309_00335

section SingleSitePauli

/-- The single-site Pauli-$X$ matrix on `Fin 2`, exchanging occupied (`0`) and empty (`1`)
states. -/
noncomputable def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

/-- The single-site Pauli-$Y$ matrix on `Fin 2`. -/
noncomputable def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I; Complex.I, 0]

/-- The single-site Pauli-$Z$ matrix on `Fin 2`, diagonal with eigenvalues `1` on `0` and `-1` on
`1`. -/
noncomputable def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

/-- The single-site spin-raising / creation matrix `|0⟩⟨1| = Matrix.single 0 1 1`. -/
noncomputable def pauliPlus : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.single 0 1 1

/-- The single-site spin-lowering / annihilation matrix `|1⟩⟨0| = Matrix.single 1 0 1`. -/
noncomputable def pauliMinus : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.single 1 0 1

/-- The single-site occupation number projection `|0⟩⟨0| = Matrix.single 0 0 1`. -/
noncomputable def pauliNumber : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.single 0 0 1

@[simp]
lemma pauliX_isHermitian : pauliX.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX]

@[simp]
lemma pauliY_isHermitian : pauliY.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY]

@[simp]
lemma pauliZ_isHermitian : pauliZ.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ]

@[simp]
lemma pauliNumber_isHermitian : pauliNumber.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliNumber]

@[simp]
lemma pauliPlus_conjTranspose : pauliPlusᴴ = pauliMinus := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliPlus, pauliMinus]

@[simp]
lemma pauliMinus_conjTranspose : pauliMinusᴴ = pauliPlus := by
  rw [← pauliPlus_conjTranspose, Matrix.conjTranspose_conjTranspose]

@[simp]
lemma pauliX_mul_self : pauliX * pauliX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
lemma pauliY_mul_self : pauliY * pauliY = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
lemma pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliX_mem_unitary : pauliX ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Unitary.mem_iff]
  simp [Matrix.star_eq_conjTranspose, pauliX_isHermitian.eq]

lemma pauliY_mem_unitary : pauliY ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Unitary.mem_iff]
  simp [Matrix.star_eq_conjTranspose, pauliY_isHermitian.eq]

lemma pauliZ_mem_unitary : pauliZ ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Unitary.mem_iff]
  simp [Matrix.star_eq_conjTranspose, pauliZ_isHermitian.eq]

lemma pauliX_mul_pauliY : pauliX * pauliY = Complex.I • pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliY_mul_pauliX : pauliY * pauliX = (-Complex.I) • pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliY_mul_pauliZ : pauliY * pauliZ = Complex.I • pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliZ_mul_pauliY : pauliZ * pauliY = (-Complex.I) • pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliZ_mul_pauliX : pauliZ * pauliX = Complex.I • pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliX_mul_pauliZ : pauliX * pauliZ = (-Complex.I) • pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliX_eq_neg_I_smul_pauliY_mul_pauliZ :
    pauliX = (-Complex.I) • (pauliY * pauliZ) := by
  rw [pauliY_mul_pauliZ, smul_smul]
  simp

lemma pauliPlus_eq :
    pauliPlus = ((1 : ℂ) / 2) • (pauliX + Complex.I • pauliY) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliPlus, pauliX, pauliY]; ring

lemma pauliMinus_eq :
    pauliMinus = ((1 : ℂ) / 2) • (pauliX - Complex.I • pauliY) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliMinus, pauliX, pauliY]; ring

lemma pauliNumber_eq :
    pauliNumber = ((1 : ℂ) / 2) • (1 + pauliZ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliNumber, pauliZ]; ring

@[simp]
lemma pauliPlus_mul_pauliMinus : pauliPlus * pauliMinus = pauliNumber := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliPlus, pauliMinus, pauliNumber, Matrix.mul_apply, Matrix.single_apply]

@[simp]
lemma pauliMinus_mul_pauliPlus : pauliMinus * pauliPlus = Matrix.single 1 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliPlus, pauliMinus, Matrix.mul_apply, Matrix.single_apply]

lemma pauliMinus_mul_pauliPlus_add_self :
    pauliMinus * pauliPlus + pauliPlus * pauliMinus = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliPlus, pauliMinus]

@[simp]
lemma pauliMinus_mul_pauliMinus : pauliMinus * pauliMinus = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliMinus, Matrix.mul_apply, Matrix.single_apply]

@[simp]
lemma pauliPlus_mul_pauliPlus : pauliPlus * pauliPlus = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliPlus, Matrix.mul_apply, Matrix.single_apply]

@[simp]
lemma pauliZ_mul_pauliPlus : pauliZ * pauliPlus = pauliPlus := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, pauliPlus, Matrix.mul_apply, Matrix.single_apply]

@[simp]
lemma pauliPlus_mul_pauliZ : pauliPlus * pauliZ = -pauliPlus := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, pauliPlus, Matrix.mul_apply, Matrix.single_apply]

@[simp]
lemma pauliZ_mul_pauliMinus : pauliZ * pauliMinus = -pauliMinus := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, pauliMinus, Matrix.mul_apply, Matrix.single_apply]

@[simp]
lemma pauliMinus_mul_pauliZ : pauliMinus * pauliZ = pauliMinus := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, pauliMinus, Matrix.mul_apply, Matrix.single_apply]

@[simp]
lemma pauliNumber_mul_pauliPlus : pauliNumber * pauliPlus = pauliPlus := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliNumber, pauliPlus, Matrix.mul_apply, Matrix.single_apply]

@[simp]
lemma pauliPlus_mul_pauliNumber : pauliPlus * pauliNumber = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliNumber, pauliPlus, Matrix.mul_apply, Matrix.single_apply]

@[simp]
lemma pauliNumber_mul_pauliMinus : pauliNumber * pauliMinus = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliNumber, pauliMinus, Matrix.mul_apply, Matrix.single_apply]

@[simp]
lemma pauliMinus_mul_pauliNumber : pauliMinus * pauliNumber = pauliMinus := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliNumber, pauliMinus, Matrix.mul_apply, Matrix.single_apply]

@[simp]
lemma pauliNumber_mul_self : pauliNumber * pauliNumber = pauliNumber := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliNumber, Matrix.mul_apply, Matrix.single_apply]

/-- The single-site Pauli matrices `pauliY` and `pauliZ` generate the full complex matrix
algebra `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem adjoin_pauliY_pauliZ_eq_top :
    Algebra.adjoin ℂ ({pauliY, pauliZ} : Set (Matrix (Fin 2) (Fin 2) ℂ)) = ⊤ := by
  rw [eq_top_iff]
  set S := Algebra.adjoin ℂ ({pauliY, pauliZ} : Set (Matrix (Fin 2) (Fin 2) ℂ))
  have hY : pauliY ∈ S := Algebra.subset_adjoin (by simp)
  have hZ : pauliZ ∈ S := Algebra.subset_adjoin (by simp)
  have hX : pauliX ∈ S := by
    rw [pauliX_eq_neg_I_smul_pauliY_mul_pauliZ]
    exact S.smul_mem (S.mul_mem hY hZ) (-Complex.I)
  have hSingle : ∀ a b : Fin 2, Matrix.single a b (1 : ℂ) ∈ S := by
    intro a b
    fin_cases a <;> fin_cases b <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · change pauliNumber ∈ S
      rw [pauliNumber_eq]
      exact S.smul_mem (S.add_mem S.one_mem hZ) ((1 : ℂ) / 2)
    · change pauliPlus ∈ S
      rw [pauliPlus_eq]
      exact S.smul_mem (S.add_mem hX (S.smul_mem hY Complex.I)) ((1 : ℂ) / 2)
    · change pauliMinus ∈ S
      rw [pauliMinus_eq]
      exact S.smul_mem (S.sub_mem hX (S.smul_mem hY Complex.I)) ((1 : ℂ) / 2)
    · have h11 : Matrix.single (1 : Fin 2) 1 (1 : ℂ) = ((1 : ℂ) / 2) • (1 - pauliZ) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [pauliZ]; ring
      rw [h11]
      exact S.smul_mem (S.sub_mem S.one_mem hZ) ((1 : ℂ) / 2)
  intro M _
  have hdecomp : M = ∑ a : Fin 2, ∑ b : Fin 2, M a b • Matrix.single a b (1 : ℂ) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        simp [hb]
      · intro h
        exact absurd (Finset.mem_univ j) h
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [ha]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [hdecomp]
  exact S.sum_mem fun a _ ↦ S.sum_mem fun b _ ↦ S.smul_mem (hSingle a b) (M a b)

end SingleSitePauli

section MultiSitePauli

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Embed a single-site operator `A : Matrix (Fin 2) (Fin 2) ℂ` at site `j : V` as
`I ⊗ ⋯ ⊗ A ⊗ ⋯ ⊗ I` acting on `V → Fin 2`. -/
noncomputable def siteOp (j : V) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  fun s t ↦ if ∀ k ≠ j, s k = t k then A (s j) (t j) else 0

lemma siteOp_apply (j : V) (A : Matrix (Fin 2) (Fin 2) ℂ) (s t : V → Fin 2) :
    siteOp j A s t = if ∀ k ≠ j, s k = t k then A (s j) (t j) else 0 :=
  rfl

@[simp]
lemma siteOp_one (j : V) : siteOp j 1 = 1 := by
  ext s t
  simp only [siteOp_apply, Matrix.one_apply]
  by_cases hst : s = t
  · subst hst; simp
  · by_cases hall : ∀ k ≠ j, s k = t k
    · have hsj : s j ≠ t j := fun h ↦
        hst (funext fun k ↦ if hk : k = j then hk ▸ h else hall k hk)
      simp [hst, hsj]
    · simp [hst, hall]

@[simp]
lemma siteOp_zero (j : V) : siteOp j 0 = 0 := by
  ext s t
  simp [siteOp_apply]

lemma siteOp_add (j : V) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp j (A + B) = siteOp j A + siteOp j B := by
  ext s t
  simp only [siteOp_apply, Matrix.add_apply]
  split_ifs <;> simp

lemma siteOp_sub (j : V) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp j (A - B) = siteOp j A - siteOp j B := by
  ext s t
  simp only [siteOp_apply, Matrix.sub_apply]
  split_ifs <;> simp

lemma siteOp_neg (j : V) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp j (-A) = -siteOp j A := by
  ext s t
  simp only [siteOp_apply, Matrix.neg_apply]
  split_ifs <;> simp

lemma siteOp_smul (j : V) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp j (c • A) = c • siteOp j A := by
  ext s t
  simp only [siteOp_apply, Matrix.smul_apply]
  split_ifs <;> simp

private lemma ite_true_of {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by
  split_ifs; rfl

@[simp]
lemma siteOp_mul (j : V) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteOp j (A * B) = siteOp j A * siteOp j B := by
  ext s t
  set S₀ : Finset (V → Fin 2) := {Function.update s j 0, Function.update s j 1}
  have hsub : (siteOp j A * siteOp j B) s t = ∑ u ∈ S₀, siteOp j A s u * siteOp j B u t := by
    rw [Matrix.mul_apply]
    symm
    refine Finset.sum_subset (Finset.subset_univ S₀) fun u _ hu ↦ ?_
    have hnot : ¬∀ k ≠ j, s k = u k := by
      intro hall
      have hueq : u = Function.update s j (u j) := by
        ext k
        by_cases hk : k = j
        · subst hk; simp
        · simp [hk, hall k hk]
      match h : u j with
      | 0 =>
        rw [hueq, h] at hu
        exact hu (by simp [S₀])
      | 1 =>
        rw [hueq, h] at hu
        exact hu (by simp [S₀])
    simp [siteOp_apply, hnot]
  by_cases hst : ∀ k ≠ j, s k = t k
  · rw [siteOp_apply, ite_true_of hst, hsub]
    by_cases h01 : Function.update s j 0 = Function.update s j 1
    · exfalso
      have h := congr_fun h01 j
      simp at h
    · rw [Finset.sum_pair h01]
      have h1_0 : ∀ k ≠ j, s k = Function.update s j 0 k := fun k hk ↦ by simp [hk]
      have h2_0 : ∀ k ≠ j, Function.update s j 0 k = t k := fun k hk ↦ by simp [hk, hst k hk]
      have h1_1 : ∀ k ≠ j, s k = Function.update s j 1 k := fun k hk ↦ by simp [hk]
      have h2_1 : ∀ k ≠ j, Function.update s j 1 k = t k := fun k hk ↦ by simp [hk, hst k hk]
      rw [siteOp_apply, siteOp_apply, siteOp_apply, siteOp_apply,
        ite_true_of h1_0, ite_true_of h2_0, ite_true_of h1_1, ite_true_of h2_1]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [siteOp_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hst), Matrix.mul_apply]
    symm
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases hsu : ∀ k ≠ j, s k = u k
    · have hut : ¬∀ k ≠ j, u k = t k := fun hut ↦ hst fun k hk ↦ (hsu k hk).trans (hut k hk)
      simp only [siteOp_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hut), mul_zero]
    · simp only [siteOp_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hsu), zero_mul]

lemma siteOp_conjTranspose (j : V) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (siteOp j A)ᴴ = siteOp j Aᴴ := by
  ext s t
  simp only [Matrix.conjTranspose_apply, siteOp_apply]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (fun k hk ↦ (h₁ k hk).symm) h₂
  · exact absurd (fun k hk ↦ (h₂ k hk).symm) h₁
  · simp

lemma siteOp_isHermitian {j : V} {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    (siteOp j A).IsHermitian := by
  rw [Matrix.IsHermitian, siteOp_conjTranspose, hA.eq]

lemma siteOp_mem_unitary {j : V} {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
    siteOp j U ∈ unitary (Matrix (V → Fin 2) (V → Fin 2) ℂ) := by
  rw [Unitary.mem_iff] at hU ⊢
  simp only [Matrix.star_eq_conjTranspose] at hU ⊢
  constructor
  · rw [siteOp_conjTranspose, ← siteOp_mul, hU.1, siteOp_one]
  · rw [siteOp_conjTranspose, ← siteOp_mul, hU.2, siteOp_one]

/-- Single-site embedding `siteOp j` packaged as a unital `ℂ`-algebra homomorphism. -/
noncomputable def siteOpAlgHom (j : V) :
    Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] Matrix (V → Fin 2) (V → Fin 2) ℂ where
  toFun := siteOp j
  map_one' := siteOp_one j
  map_mul' := siteOp_mul j
  map_zero' := siteOp_zero j
  map_add' := siteOp_add j
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, siteOp_smul, siteOp_one]

lemma siteOp_mul_siteOp_of_ne_apply {j k : V} (hjk : j ≠ k)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) (s t : V → Fin 2) :
    (siteOp j A * siteOp k B) s t =
      if ∀ l, l ≠ j → l ≠ k → s l = t l then A (s j) (t j) * B (s k) (t k) else 0 := by
  simp only [Matrix.mul_apply]
  split_ifs with hst
  · have hu_eq : ∀ u : V → Fin 2,
        (∀ l ≠ j, s l = u l) ∧ (∀ l ≠ k, u l = t l) ↔ u = Function.update s j (t j) := by
      intro u
      constructor
      · rintro ⟨h1, h2⟩
        ext l
        by_cases hlj : l = j
        · subst l
          simp [h2 j hjk]
        · simp [hlj, h1 l hlj]
      · rintro rfl
        refine ⟨fun l hlj ↦ by simp [hlj], fun l hlk ↦ ?_⟩
        by_cases hlj : l = j
        · subst l; simp
        · simp [hlj, hst l hlj hlk]
    rw [Finset.sum_eq_single (Function.update s j (t j))]
    · have h1 : ∀ l ≠ j, s l = Function.update s j (t j) l := fun l hlj ↦ by simp [hlj]
      have h2 : ∀ l ≠ k, Function.update s j (t j) l = t l :=
        ((hu_eq (Function.update s j (t j))).mpr rfl).2
      rw [siteOp_apply, siteOp_apply, ite_true_of h1, ite_true_of h2]
      simp [Function.update_of_ne hjk.symm]
    · intro u _ hne
      have hnot : ¬((∀ l ≠ j, s l = u l) ∧ (∀ l ≠ k, u l = t l)) := fun h ↦ hne ((hu_eq u).mp h)
      by_cases h1 : ∀ l ≠ j, s l = u l
      · have h2 : ¬∀ l ≠ k, u l = t l := fun h2 ↦ hnot ⟨h1, h2⟩
        simp only [siteOp_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h2), mul_zero]
      · simp only [siteOp_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun u _ ↦ ?_
    by_cases h1 : ∀ l ≠ j, s l = u l
    · have h2 : ¬∀ l ≠ k, u l = t l := fun h2 ↦
        hst fun l hlj hlk ↦ (h1 l hlj).trans (h2 l hlk)
      simp only [siteOp_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h2), mul_zero]
    · simp only [siteOp_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul]

/-- Single-site operators supported on distinct sites commute. -/
theorem commute_siteOp_of_ne {j k : V} (hjk : j ≠ k) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (siteOp j A) (siteOp k B) := by
  ext s t
  rw [siteOp_mul_siteOp_of_ne_apply hjk, siteOp_mul_siteOp_of_ne_apply hjk.symm]
  split_ifs with h₁ h₂ h₂
  · exact mul_comm _ _
  · exact absurd (fun l hlk hlj ↦ h₁ l hlj hlk) h₂
  · exact absurd (fun l hlj hlk ↦ h₂ l hlk hlj) h₁
  · rfl

/-- Multi-site Pauli-$X$ operator $\sigma_j^x$ at site `j : V`. -/
noncomputable def sigmaX (j : V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  siteOp j pauliX

/-- Multi-site Pauli-$Y$ operator $\sigma_j^y$ at site `j : V`. -/
noncomputable def sigmaY (j : V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  siteOp j pauliY

/-- Multi-site Pauli-$Z$ operator $\sigma_j^z$ at site `j : V`. -/
noncomputable def sigmaZ (j : V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  siteOp j pauliZ

@[simp]
lemma sigmaX_isHermitian (j : V) : (sigmaX j).IsHermitian :=
  siteOp_isHermitian pauliX_isHermitian

@[simp]
lemma sigmaY_isHermitian (j : V) : (sigmaY j).IsHermitian :=
  siteOp_isHermitian pauliY_isHermitian

@[simp]
lemma sigmaZ_isHermitian (j : V) : (sigmaZ j).IsHermitian :=
  siteOp_isHermitian pauliZ_isHermitian

@[simp]
lemma sigmaX_mul_self (j : V) : sigmaX j * sigmaX j = 1 := by
  rw [sigmaX, ← siteOp_mul, pauliX_mul_self, siteOp_one]

@[simp]
lemma sigmaY_mul_self (j : V) : sigmaY j * sigmaY j = 1 := by
  rw [sigmaY, ← siteOp_mul, pauliY_mul_self, siteOp_one]

@[simp]
lemma sigmaZ_mul_self (j : V) : sigmaZ j * sigmaZ j = 1 := by
  rw [sigmaZ, ← siteOp_mul, pauliZ_mul_self, siteOp_one]

lemma sigmaZ_mem_unitary (j : V) : sigmaZ j ∈ unitary (Matrix (V → Fin 2) (V → Fin 2) ℂ) :=
  siteOp_mem_unitary pauliZ_mem_unitary

lemma commute_sigmaZ (j k : V) : Commute (sigmaZ j) (sigmaZ k) := by
  by_cases hjk : j = k
  · subst hjk; rfl
  · exact commute_siteOp_of_ne hjk _ _

lemma pairwise_commute_siteOp_single (s t : V → Fin 2) (S : Set V) :
    S.Pairwise (Function.onFun Commute fun j ↦ siteOp j (Matrix.single (s j) (t j) (1 : ℂ))) :=
  fun _ _ _ _ hab ↦ commute_siteOp_of_ne hab _ _

lemma finset_noncommProd_siteOp_single_apply (S : Finset V) (s t s' t' : V → Fin 2) :
    (S.noncommProd (fun j ↦ siteOp j (Matrix.single (s j) (t j) (1 : ℂ)))
      (pairwise_commute_siteOp_single s t S)) s' t' =
      if (∀ j ∈ S, s' j = s j ∧ t' j = t j) ∧ (∀ j ∉ S, s' j = t' j) then 1 else 0 := by
  induction S using Finset.induction_on generalizing s' with
  | empty =>
    rw [Finset.noncommProd_empty]
    simp only [Matrix.one_apply, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, not_false_eq_true, true_and]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd (fun j _ ↦ congr_fun h₁ j) h₂
    · exact absurd (funext fun j ↦ h₂ j trivial) h₁
    · rfl
  | @insert a S ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Matrix.mul_apply]
    have hu_uniq : ∀ u : V → Fin 2,
        ((∀ k ≠ a, s' k = u k) ∧ s' a = s a ∧ u a = t a) ∧
          ((∀ j ∈ S, u j = s j ∧ t' j = t j) ∧ (∀ j ∉ S, u j = t' j)) ↔
        u = Function.update s' a (t a) ∧
          ((∀ j ∈ insert a S, s' j = s j ∧ t' j = t j) ∧ (∀ j ∉ insert a S, s' j = t' j)) := by
      intro u
      constructor
      · rintro ⟨⟨h1, hsa, hua⟩, ⟨h2, h3⟩⟩
        have hu : u = Function.update s' a (t a) := by
          ext k
          by_cases hka : k = a
          · subst k; simp [hua]
          · simp [hka, h1 k hka]
        refine ⟨hu, ?_, ?_⟩
        · intro j hj
          rcases Finset.mem_insert.mp hj with hja | hjS
          · rw [hja]
            exact ⟨hsa, hua ▸ (h3 a ha).symm⟩
          · have hja : j ≠ a := fun h ↦ ha (h ▸ hjS)
            exact ⟨(h1 j hja).trans (h2 j hjS).1, (h2 j hjS).2⟩
        · intro j hj
          have hja : j ≠ a := fun h ↦ hj (h ▸ Finset.mem_insert_self a S)
          have hjS : j ∉ S := fun hjS ↦ hj (Finset.mem_insert_of_mem hjS)
          exact (h1 j hja).trans (h3 j hjS)
      · rintro ⟨rfl, ⟨hins, hnot⟩⟩
        have ha_mem := hins a (Finset.mem_insert_self a S)
        refine ⟨⟨fun k hka ↦ by simp [hka], ha_mem.1, by simp⟩, ⟨?_, ?_⟩⟩
        · intro j hjS
          have hja : j ≠ a := fun h ↦ ha (h ▸ hjS)
          simpa [hja] using hins j (Finset.mem_insert_of_mem hjS)
        · intro j hjS
          by_cases hja : j = a
          · rw [hja]; simp [ha_mem.2]
          · have hjins : j ∉ insert a S := by simp [hja, hjS]
            simpa [hja] using hnot j hjins
    split_ifs with hcond
    · rw [Finset.sum_eq_single (Function.update s' a (t a))]
      · have hprod := (hu_uniq (Function.update s' a (t a))).mpr ⟨rfl, hcond⟩
        rw [ih, siteOp_apply, ite_true_of hprod.1.1, ite_true_of hprod.2]
        simp [hprod.1.2]
      · intro u _ hne
        have hnot : ¬(((∀ k ≠ a, s' k = u k) ∧ s' a = s a ∧ u a = t a) ∧
            ((∀ j ∈ S, u j = s j ∧ t' j = t j) ∧ (∀ j ∉ S, u j = t' j))) :=
          fun h ↦ hne ((hu_uniq u).mp h).1
        rw [ih, siteOp_apply]
        by_cases h1 : (∀ k ≠ a, s' k = u k) ∧ s' a = s a ∧ u a = t a
        · have h2 : ¬((∀ j ∈ S, u j = s j ∧ t' j = t j) ∧ (∀ j ∉ S, u j = t' j)) :=
            fun h2 ↦ hnot ⟨h1, h2⟩
          simp [h2]
        · simp [Matrix.single_apply, eq_comm] at h1 ⊢
          tauto
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · refine Finset.sum_eq_zero fun u _ ↦ ?_
      have hnot : ¬(((∀ k ≠ a, s' k = u k) ∧ s' a = s a ∧ u a = t a) ∧
          ((∀ j ∈ S, u j = s j ∧ t' j = t j) ∧ (∀ j ∉ S, u j = t' j))) :=
        fun h ↦ hcond ((hu_uniq u).mp h).2
      rw [ih, siteOp_apply]
      by_cases h1 : (∀ k ≠ a, s' k = u k) ∧ s' a = s a ∧ u a = t a
      · have h2 : ¬((∀ j ∈ S, u j = s j ∧ t' j = t j) ∧ (∀ j ∉ S, u j = t' j)) :=
          fun h2 ↦ hnot ⟨h1, h2⟩
        simp [h2]
      · simp [Matrix.single_apply, eq_comm] at h1 ⊢
        tauto

/-- Every standard matrix unit `Matrix.single s t 1` on `V → Fin 2` factors as the product of
single-site matrix units across all sites `j : V`. -/
theorem single_eq_noncommProd_siteOp (s t : V → Fin 2) :
    Matrix.single s t (1 : ℂ) =
      Finset.univ.noncommProd (fun j ↦ siteOp j (Matrix.single (s j) (t j) 1))
        (pairwise_commute_siteOp_single s t _) := by
  ext s' t'
  rw [finset_noncommProd_siteOp_single_apply, Matrix.single_apply]
  simp only [Finset.mem_univ, forall_true_left, not_true_eq_false, IsEmpty.forall_iff]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd ⟨fun j ↦ ⟨(congr_fun h₁.1 j).symm, (congr_fun h₁.2 j).symm⟩, fun _ ↦ trivial⟩ h₂
  · exact absurd ⟨funext fun j ↦ (h₂.1 j).1.symm, funext fun j ↦ (h₂.1 j).2.symm⟩ h₁
  · rfl

/-- The multi-site Pauli operators $\{\sigma_j^y, \sigma_j^z\}_{j \in V}$ generate the full
complex matrix algebra `Matrix (V → Fin 2) (V → Fin 2) ℂ`. -/
theorem adjoin_sigmaY_sigmaZ_eq_top :
    Algebra.adjoin ℂ (Set.range (sigmaY (V := V)) ∪ Set.range (sigmaZ (V := V))) = ⊤ := by
  rw [eq_top_iff]
  set T := Algebra.adjoin ℂ (Set.range (sigmaY (V := V)) ∪ Set.range (sigmaZ (V := V)))
  have hSite : ∀ (j : V) (A : Matrix (Fin 2) (Fin 2) ℂ), siteOp j A ∈ T := by
    intro j A
    have hle : Algebra.adjoin ℂ ({pauliY, pauliZ} : Set (Matrix (Fin 2) (Fin 2) ℂ)) ≤
        T.comap (siteOpAlgHom j) := by
      refine Algebra.adjoin_le ?_
      rintro x (rfl | rfl)
      · exact Algebra.subset_adjoin (Or.inl ⟨j, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)
    rw [adjoin_pauliY_pauliZ_eq_top] at hle
    exact hle trivial
  have hSingle : ∀ s t : V → Fin 2, Matrix.single s t (1 : ℂ) ∈ T := by
    intro s t
    rw [single_eq_noncommProd_siteOp]
    exact T.toSubmonoid.noncommProd_mem Finset.univ _ _ fun j _ ↦ hSite j _
  intro M _
  have hdecomp : M = ∑ s : V → Fin 2, ∑ t : V → Fin 2, M s t • Matrix.single s t (1 : ℂ) := by
    ext s' t'
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single s']
    · rw [Finset.sum_eq_single t']
      · simp
      · intro b _ hb
        simp [hb]
      · intro h
        exact absurd (Finset.mem_univ t') h
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [ha]
    · intro h
      exact absurd (Finset.mem_univ s') h
  rw [hdecomp]
  exact T.sum_mem fun s _ ↦ T.sum_mem fun t _ ↦ T.smul_mem (hSingle s t) (M s t)

end MultiSitePauli

section JordanWigner

variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]

omit [LinearOrder V] in
lemma pairwise_commute_sigmaZ (S : Set V) :
    S.Pairwise (Function.onFun Commute sigmaZ) :=
  fun _ _ _ _ _ ↦ commute_sigmaZ _ _

omit [LinearOrder V] in
lemma isHermitian_noncommProd_sigmaZ (S : Finset V) :
    (S.noncommProd sigmaZ (pairwise_commute_sigmaZ _)).IsHermitian := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty]
    exact Matrix.isHermitian_one
  | @insert a S ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Matrix.IsHermitian,
      Matrix.conjTranspose_mul, ih.eq, (sigmaZ_isHermitian a).eq]
    exact (Finset.noncommProd_commute _ _ _ _ fun k _ ↦ commute_sigmaZ a k).symm.eq

/-- The Jordan-Wigner string operator $\prod_{k < j} \sigma_k^z$ at site `j : V`. -/
noncomputable def jwString (j : V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  (Finset.univ.filter (· < j)).noncommProd sigmaZ (pairwise_commute_sigmaZ _)

/-- The Jordan-Wigner fermionic creation operator
$c_j^\dagger = (\prod_{k < j} \sigma_k^z) \sigma_j^+$ at site `j : V`. -/
noncomputable def fermionCreate (j : V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  jwString j * siteOp j pauliPlus

/-- The Jordan-Wigner fermionic annihilation operator
$c_j = (\prod_{k < j} \sigma_k^z) \sigma_j^-$ at site `j : V`. -/
noncomputable def fermionAnnihilate (j : V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  jwString j * siteOp j pauliMinus

/-- The fermionic occupation number operator $n_j = c_j^\dagger c_j$ at site `j : V`. -/
noncomputable def fermionNumber (j : V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  fermionCreate j * fermionAnnihilate j

lemma jwString_isHermitian (j : V) : (jwString j).IsHermitian :=
  isHermitian_noncommProd_sigmaZ _

@[simp]
lemma jwString_conjTranspose (j : V) : (jwString j)ᴴ = jwString j :=
  (jwString_isHermitian j).eq

@[simp]
lemma jwString_mul_self (j : V) : jwString j * jwString j = 1 := by
  unfold jwString
  rw [← Finset.noncommProd_mul_distrib _ _ _ _ (pairwise_commute_sigmaZ _)]
  exact (Finset.noncommProd_eq_pow_card _ _ _ 1 fun k _ ↦ sigmaZ_mul_self k).trans (one_pow _)

lemma commute_jwString (j k : V) : Commute (jwString j) (jwString k) := by
  unfold jwString
  refine Finset.noncommProd_commute _ _ _ _ fun a _ ↦ ?_
  exact (Finset.noncommProd_commute _ _ _ _ fun b _ ↦ commute_sigmaZ a b).symm

lemma commute_jwString_siteOp_of_le {j k : V} (hjk : j ≤ k) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (jwString j) (siteOp k A) := by
  unfold jwString
  refine (Finset.noncommProd_commute _ _ _ _ fun l hl ↦ ?_).symm
  exact commute_siteOp_of_ne (ne_of_gt (lt_of_lt_of_le (Finset.mem_filter.mp hl).2 hjk)) _ _

lemma jwString_mul_siteOp_pauliPlus_of_lt {j k : V} (hjk : j < k) :
    jwString k * siteOp j pauliPlus = -(siteOp j pauliPlus * jwString k) := by
  unfold jwString
  set S := Finset.univ.filter (· < k)
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩
  rw [← Finset.mul_noncommProd_erase S hjS]
  set P := (S.erase j).noncommProd sigmaZ (pairwise_commute_sigmaZ _)
  have hcomm : Commute P (siteOp j pauliPlus) :=
    (Finset.noncommProd_commute _ _ _ _ fun l hl ↦
      commute_siteOp_of_ne (Finset.ne_of_mem_erase hl).symm _ _).symm
  calc
    (sigmaZ j * P) * siteOp j pauliPlus
        = sigmaZ j * (P * siteOp j pauliPlus) := Matrix.mul_assoc _ _ _
    _ = (sigmaZ j * siteOp j pauliPlus) * P := by rw [hcomm.eq, ← Matrix.mul_assoc]
    _ = (-(siteOp j pauliPlus * sigmaZ j)) * P := by
        simp [sigmaZ, ← siteOp_mul, ← siteOp_neg]
    _ = -(siteOp j pauliPlus * (sigmaZ j * P)) := by rw [Matrix.neg_mul, Matrix.mul_assoc]

lemma jwString_mul_siteOp_pauliMinus_of_lt {j k : V} (hjk : j < k) :
    jwString k * siteOp j pauliMinus = -(siteOp j pauliMinus * jwString k) := by
  unfold jwString
  set S := Finset.univ.filter (· < k)
  have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩
  rw [← Finset.mul_noncommProd_erase S hjS]
  set P := (S.erase j).noncommProd sigmaZ (pairwise_commute_sigmaZ _)
  have hcomm : Commute P (siteOp j pauliMinus) :=
    (Finset.noncommProd_commute _ _ _ _ fun l hl ↦
      commute_siteOp_of_ne (Finset.ne_of_mem_erase hl).symm _ _).symm
  calc
    (sigmaZ j * P) * siteOp j pauliMinus
        = sigmaZ j * (P * siteOp j pauliMinus) := Matrix.mul_assoc _ _ _
    _ = (sigmaZ j * siteOp j pauliMinus) * P := by rw [hcomm.eq, ← Matrix.mul_assoc]
    _ = (-(siteOp j pauliMinus * sigmaZ j)) * P := by
        simp [sigmaZ, ← siteOp_mul, ← siteOp_neg]
    _ = -(siteOp j pauliMinus * (sigmaZ j * P)) := by rw [Matrix.neg_mul, Matrix.mul_assoc]

lemma commute_siteOp_pauliNumber_jwString (l j : V) :
    Commute (siteOp l pauliNumber) (jwString j) := by
  unfold jwString
  refine Finset.noncommProd_commute _ _ _ _ fun m _ ↦ ?_
  by_cases hlm : l = m
  · subst hlm
    have hcomm : Commute pauliNumber pauliZ := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [pauliNumber, pauliZ, Matrix.mul_apply, Matrix.single_apply]
    simpa [Commute, SemiconjBy, sigmaZ, ← siteOp_mul] using congr_arg (siteOp l) hcomm.eq
  · exact commute_siteOp_of_ne hlm _ _

attribute [local irreducible] jwString

@[simp]
lemma fermionAnnihilate_conjTranspose (j : V) : (fermionAnnihilate j)ᴴ = fermionCreate j := by
  rw [fermionAnnihilate, fermionCreate, Matrix.conjTranspose_mul, jwString_conjTranspose,
    siteOp_conjTranspose, pauliMinus_conjTranspose,
    (commute_jwString_siteOp_of_le le_rfl pauliPlus).eq]

@[simp]
lemma fermionCreate_conjTranspose (j : V) : (fermionCreate j)ᴴ = fermionAnnihilate j := by
  rw [← fermionAnnihilate_conjTranspose, Matrix.conjTranspose_conjTranspose]

lemma fermionNumber_eq_siteOp (j : V) : fermionNumber j = siteOp j pauliNumber := by
  have hcomm := commute_jwString_siteOp_of_le (le_refl j) pauliPlus
  calc
    fermionNumber j
        = (jwString j * siteOp j pauliPlus) * (jwString j * siteOp j pauliMinus) := rfl
    _ = (siteOp j pauliPlus * jwString j) * (jwString j * siteOp j pauliMinus) := by
        rw [hcomm.eq]
    _ = siteOp j pauliPlus * ((jwString j * jwString j) * siteOp j pauliMinus) := by
        simp only [Matrix.mul_assoc]
    _ = siteOp j pauliNumber := by
        rw [jwString_mul_self, Matrix.one_mul, ← siteOp_mul, pauliPlus_mul_pauliMinus]

@[simp]
lemma fermionNumber_isHermitian (j : V) : (fermionNumber j).IsHermitian := by
  rw [fermionNumber_eq_siteOp]
  exact siteOp_isHermitian pauliNumber_isHermitian

@[simp]
lemma fermionNumber_mul_self (j : V) : fermionNumber j * fermionNumber j = fermionNumber j := by
  rw [fermionNumber_eq_siteOp, ← siteOp_mul, pauliNumber_mul_self]

lemma commute_fermionNumber (j k : V) : Commute (fermionNumber j) (fermionNumber k) := by
  by_cases hjk : j = k
  · subst hjk; rfl
  · simp only [fermionNumber_eq_siteOp]
    exact commute_siteOp_of_ne hjk _ _

/-- Same-site canonical anticommutation relation $\{c_j, c_j^\dagger\} = 1$. -/
@[simp]
theorem fermionAnnihilate_mul_create_add_self (j : V) :
    fermionAnnihilate j * fermionCreate j + fermionCreate j * fermionAnnihilate j = 1 := by
  have hcomm := commute_jwString_siteOp_of_le (le_refl j) pauliMinus
  have h1 : fermionAnnihilate j * fermionCreate j = siteOp j (pauliMinus * pauliPlus) := by
    calc
      (jwString j * siteOp j pauliMinus) * (jwString j * siteOp j pauliPlus)
          = (siteOp j pauliMinus * jwString j) * (jwString j * siteOp j pauliPlus) := by
            rw [hcomm.eq]
      _ = siteOp j pauliMinus * ((jwString j * jwString j) * siteOp j pauliPlus) := by
          simp only [Matrix.mul_assoc]
      _ = siteOp j (pauliMinus * pauliPlus) := by
          rw [jwString_mul_self, Matrix.one_mul, ← siteOp_mul]
  rw [h1, show fermionCreate j * fermionAnnihilate j = fermionNumber j from rfl,
    fermionNumber_eq_siteOp, ← siteOp_add, ← pauliPlus_mul_pauliMinus,
    pauliMinus_mul_pauliPlus_add_self, siteOp_one]

private lemma jw_anticomm_of_lt {j k : V} (hjk : j < k)
    {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hAnticomm : jwString k * siteOp j A = -(siteOp j A * jwString k)) :
    (jwString j * siteOp j A) * (jwString k * siteOp k B) +
      (jwString k * siteOp k B) * (jwString j * siteOp j A) = 0 := by
  have hcomm_jw : Commute (jwString j) (jwString k) := commute_jwString j k
  have hcomm_B_jw : Commute (siteOp k B) (jwString j) :=
    (commute_jwString_siteOp_of_le (le_of_lt hjk) B).symm
  have hcomm_B_A : Commute (siteOp k B) (siteOp j A) :=
    commute_siteOp_of_ne (ne_of_gt hjk) B A
  have hterm1 : (jwString j * siteOp j A) * (jwString k * siteOp k B) =
      -(jwString j * jwString k * siteOp j A * siteOp k B) := by
    calc
      (jwString j * siteOp j A) * (jwString k * siteOp k B)
          = jwString j * (siteOp j A * jwString k) * siteOp k B := by
            simp only [Matrix.mul_assoc]
      _ = jwString j * (-(jwString k * siteOp j A)) * siteOp k B := by
          have h := congr_arg Neg.neg hAnticomm
          rw [neg_neg] at h
          rw [h]
      _ = -(jwString j * jwString k * siteOp j A * siteOp k B) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have hterm2 : (jwString k * siteOp k B) * (jwString j * siteOp j A) =
      jwString j * jwString k * siteOp j A * siteOp k B := by
    calc
      (jwString k * siteOp k B) * (jwString j * siteOp j A)
          = jwString k * (siteOp k B * jwString j) * siteOp j A := by
            simp only [Matrix.mul_assoc]
      _ = jwString k * jwString j * (siteOp k B * siteOp j A) := by
          rw [hcomm_B_jw.eq]
          simp only [Matrix.mul_assoc]
      _ = jwString j * jwString k * siteOp j A * siteOp k B := by
          rw [hcomm_jw.eq, hcomm_B_A.eq]
          simp only [Matrix.mul_assoc]
  rw [hterm1, hterm2, neg_add_cancel]

/-- Off-site canonical anticommutation relation $\{c_j, c_k^\dagger\} = 0$ for $j \neq k$. -/
theorem fermionAnnihilate_mul_create_add_of_ne {j k : V} (hjk : j ≠ k) :
    fermionAnnihilate j * fermionCreate k + fermionCreate k * fermionAnnihilate j = 0 := by
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact jw_anticomm_of_lt hlt (jwString_mul_siteOp_pauliMinus_of_lt hlt)
  · rw [add_comm]
    exact jw_anticomm_of_lt hgt (jwString_mul_siteOp_pauliPlus_of_lt hgt)

/-- Canonical anticommutation relation $\{c_j, c_k\} = 0$ for all sites $j, k \in V$. -/
theorem fermionAnnihilate_anticomm (j k : V) :
    fermionAnnihilate j * fermionAnnihilate k + fermionAnnihilate k * fermionAnnihilate j = 0 := by
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact jw_anticomm_of_lt hlt (jwString_mul_siteOp_pauliMinus_of_lt hlt)
  · have hcomm := commute_jwString_siteOp_of_le (le_refl j) pauliMinus
    have hsq : fermionAnnihilate j * fermionAnnihilate j = 0 := by
      calc
        (jwString j * siteOp j pauliMinus) * (jwString j * siteOp j pauliMinus)
            = (siteOp j pauliMinus * jwString j) * (jwString j * siteOp j pauliMinus) := by
              rw [hcomm.eq]
        _ = siteOp j pauliMinus * ((jwString j * jwString j) * siteOp j pauliMinus) := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by
            rw [jwString_mul_self, Matrix.one_mul, ← siteOp_mul, pauliMinus_mul_pauliMinus,
              siteOp_zero]
    rw [hsq, add_zero]
  · rw [add_comm]
    exact jw_anticomm_of_lt hgt (jwString_mul_siteOp_pauliMinus_of_lt hgt)

/-- Canonical anticommutation relation $\{c_j^\dagger, c_k^\dagger\} = 0$ for all $j, k \in V$. -/
theorem fermionCreate_anticomm (j k : V) :
    fermionCreate j * fermionCreate k + fermionCreate k * fermionCreate j = 0 := by
  have h := congr_arg Matrix.conjTranspose (fermionAnnihilate_anticomm j k)
  simpa [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, add_comm] using h

@[simp]
lemma fermionAnnihilate_mul_self (j : V) :
    fermionAnnihilate j * fermionAnnihilate j = 0 := by
  have h := fermionAnnihilate_anticomm j j
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

@[simp]
lemma fermionCreate_mul_self (j : V) :
    fermionCreate j * fermionCreate j = 0 := by
  have h := fermionCreate_anticomm j j
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

/-- Commutator $[n_j, c_j^\dagger c_k] = c_j^\dagger c_k$ for $j \neq k$. -/
theorem comm_fermionNumber_hop_left {j k : V} (hjk : j ≠ k) :
    fermionNumber j * (fermionCreate j * fermionAnnihilate k) -
      (fermionCreate j * fermionAnnihilate k) * fermionNumber j =
        fermionCreate j * fermionAnnihilate k := by
  rw [fermionNumber_eq_siteOp]
  have hcomm_jw : Commute (siteOp j pauliNumber) (jwString j) :=
    commute_siteOp_pauliNumber_jwString j j
  have hcomm_k : Commute (siteOp j pauliNumber) (fermionAnnihilate k) := by
    rw [fermionAnnihilate]
    exact (commute_siteOp_pauliNumber_jwString j k).mul_right (commute_siteOp_of_ne hjk _ _)
  have hleft : siteOp j pauliNumber * (fermionCreate j * fermionAnnihilate k) =
      fermionCreate j * fermionAnnihilate k := by
    rw [fermionCreate]
    calc
      siteOp j pauliNumber * ((jwString j * siteOp j pauliPlus) * fermionAnnihilate k)
          = ((siteOp j pauliNumber * jwString j) * siteOp j pauliPlus) * fermionAnnihilate k := by
            simp only [Matrix.mul_assoc]
      _ = (jwString j * (siteOp j pauliNumber * siteOp j pauliPlus)) * fermionAnnihilate k := by
          rw [hcomm_jw.eq]
          simp only [Matrix.mul_assoc]
      _ = (jwString j * siteOp j pauliPlus) * fermionAnnihilate k := by
          rw [← siteOp_mul, pauliNumber_mul_pauliPlus]
  have hright : (fermionCreate j * fermionAnnihilate k) * siteOp j pauliNumber = 0 := by
    rw [fermionCreate]
    calc
      ((jwString j * siteOp j pauliPlus) * fermionAnnihilate k) * siteOp j pauliNumber
          = (jwString j * siteOp j pauliPlus) * (fermionAnnihilate k * siteOp j pauliNumber) :=
              Matrix.mul_assoc _ _ _
      _ = (jwString j * siteOp j pauliPlus) * (siteOp j pauliNumber * fermionAnnihilate k) := by
          rw [hcomm_k.eq]
      _ = jwString j * ((siteOp j pauliPlus * siteOp j pauliNumber) * fermionAnnihilate k) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by
          rw [← siteOp_mul, pauliPlus_mul_pauliNumber, siteOp_zero, Matrix.zero_mul,
            Matrix.mul_zero]
  rw [hleft, hright, sub_zero]

/-- Commutator $[n_j, c_k^\dagger c_j] = -c_k^\dagger c_j$ for $j \neq k$. -/
theorem comm_fermionNumber_hop_right {j k : V} (hjk : j ≠ k) :
    fermionNumber j * (fermionCreate k * fermionAnnihilate j) -
      (fermionCreate k * fermionAnnihilate j) * fermionNumber j =
        -(fermionCreate k * fermionAnnihilate j) := by
  have h := congr_arg Matrix.conjTranspose (comm_fermionNumber_hop_left hjk)
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, fermionCreate_conjTranspose,
    fermionAnnihilate_conjTranspose, (fermionNumber_isHermitian j).eq] at h
  rw [← neg_sub, h]

/-- The number operator $n_l$ commutes with $c_j^\dagger c_k$ whenever $l \notin \{j, k\}$. -/
theorem commute_fermionNumber_hop_of_ne {l j k : V} (hlj : l ≠ j) (hlk : l ≠ k) :
    Commute (fermionNumber l) (fermionCreate j * fermionAnnihilate k) := by
  rw [fermionNumber_eq_siteOp, fermionCreate, fermionAnnihilate]
  refine ((commute_siteOp_pauliNumber_jwString l j).mul_right
    (commute_siteOp_of_ne hlj _ _)).mul_right ?_
  exact (commute_siteOp_pauliNumber_jwString l k).mul_right (commute_siteOp_of_ne hlk _ _)

/-- Hopping commutator $[c_l^\dagger c_m, c_m^\dagger c_n] = c_l^\dagger c_n$ for $l \neq n$. -/
theorem comm_hop_hop_of_ne {l m n : V} (hln : l ≠ n) :
    (fermionCreate l * fermionAnnihilate m) * (fermionCreate m * fermionAnnihilate n) -
      (fermionCreate m * fermionAnnihilate n) * (fermionCreate l * fermionAnnihilate m) =
        fermionCreate l * fermionAnnihilate n := by
  have h_nl : fermionAnnihilate n * fermionCreate l = -(fermionCreate l * fermionAnnihilate n) :=
    eq_neg_of_add_eq_zero_left (fermionAnnihilate_mul_create_add_of_ne hln.symm)
  rcases eq_or_ne m l with rfl | hml
  · have h1 : (fermionCreate m * fermionAnnihilate m) * (fermionCreate m * fermionAnnihilate n) =
        fermionCreate m * fermionAnnihilate n := by
      have h_cm : fermionAnnihilate m * fermionCreate m =
          1 - fermionCreate m * fermionAnnihilate m :=
        eq_sub_of_add_eq (fermionAnnihilate_mul_create_add_self m)
      calc
        (fermionCreate m * fermionAnnihilate m) * (fermionCreate m * fermionAnnihilate n)
            = (fermionCreate m * (fermionAnnihilate m * fermionCreate m)) *
                fermionAnnihilate n := by simp only [Matrix.mul_assoc]
        _ = (fermionCreate m * (1 - fermionCreate m * fermionAnnihilate m)) *
              fermionAnnihilate n := by rw [h_cm]
        _ = fermionCreate m * fermionAnnihilate n := by
            rw [Matrix.mul_sub, Matrix.mul_one,
              ← Matrix.mul_assoc (fermionCreate m) (fermionCreate m), fermionCreate_mul_self,
              Matrix.zero_mul, sub_zero]
    have h2 : (fermionCreate m * fermionAnnihilate n) * (fermionCreate m * fermionAnnihilate m) =
        0 := by
      calc
        (fermionCreate m * fermionAnnihilate n) * (fermionCreate m * fermionAnnihilate m)
            = (fermionCreate m * (fermionAnnihilate n * fermionCreate m)) *
                fermionAnnihilate m := by simp only [Matrix.mul_assoc]
        _ = (fermionCreate m * (-(fermionCreate m * fermionAnnihilate n))) *
              fermionAnnihilate m := by rw [h_nl]
        _ = 0 := by
            rw [Matrix.mul_neg, ← Matrix.mul_assoc (fermionCreate m) (fermionCreate m),
              fermionCreate_mul_self, Matrix.zero_mul, Matrix.neg_mul, Matrix.zero_mul, neg_zero]
    rw [h1, h2, sub_zero]
  · rcases eq_or_ne m n with rfl | hmn
    · have h1 : (fermionCreate l * fermionAnnihilate m) * (fermionCreate m * fermionAnnihilate m) =
          fermionCreate l * fermionAnnihilate m := by
        have h_cm : fermionAnnihilate m * fermionCreate m =
            1 - fermionCreate m * fermionAnnihilate m :=
          eq_sub_of_add_eq (fermionAnnihilate_mul_create_add_self m)
        calc
          (fermionCreate l * fermionAnnihilate m) * (fermionCreate m * fermionAnnihilate m)
              = fermionCreate l * ((fermionAnnihilate m * fermionCreate m) *
                  fermionAnnihilate m) := by simp only [Matrix.mul_assoc]
          _ = fermionCreate l * ((1 - fermionCreate m * fermionAnnihilate m) *
                fermionAnnihilate m) := by rw [h_cm]
          _ = fermionCreate l * fermionAnnihilate m := by
              rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc (fermionCreate m),
                fermionAnnihilate_mul_self, Matrix.mul_zero, sub_zero]
      have h2 : (fermionCreate m * fermionAnnihilate m) * (fermionCreate l * fermionAnnihilate m) =
          0 := by
        calc
          (fermionCreate m * fermionAnnihilate m) * (fermionCreate l * fermionAnnihilate m)
              = (fermionCreate m * (fermionAnnihilate m * fermionCreate l)) *
                  fermionAnnihilate m := by simp only [Matrix.mul_assoc]
          _ = (fermionCreate m * (-(fermionCreate l * fermionAnnihilate m))) *
                fermionAnnihilate m := by rw [h_nl]
          _ = 0 := by
              rw [Matrix.mul_neg, Matrix.neg_mul,
                Matrix.mul_assoc (fermionCreate m) (fermionCreate l * fermionAnnihilate m),
                Matrix.mul_assoc (fermionCreate l), fermionAnnihilate_mul_self, Matrix.mul_zero,
                Matrix.mul_zero, neg_zero]
      rw [h1, h2, sub_zero]
    · have h_cm : fermionAnnihilate m * fermionCreate m =
          1 - fermionCreate m * fermionAnnihilate m :=
        eq_sub_of_add_eq (fermionAnnihilate_mul_create_add_self m)
      have h_ml : fermionCreate m * fermionCreate l = -(fermionCreate l * fermionCreate m) :=
        eq_neg_of_add_eq_zero_left (fermionCreate_anticomm m l)
      have h_nm : fermionAnnihilate n * fermionAnnihilate m =
          -(fermionAnnihilate m * fermionAnnihilate n) :=
        eq_neg_of_add_eq_zero_left (fermionAnnihilate_anticomm n m)
      have h1 : (fermionCreate l * fermionAnnihilate m) * (fermionCreate m * fermionAnnihilate n) =
          fermionCreate l * fermionAnnihilate n -
            fermionCreate l * fermionCreate m * fermionAnnihilate m * fermionAnnihilate n := by
        calc
          (fermionCreate l * fermionAnnihilate m) * (fermionCreate m * fermionAnnihilate n)
              = fermionCreate l * (fermionAnnihilate m * fermionCreate m) *
                  fermionAnnihilate n := by simp only [Matrix.mul_assoc]
          _ = fermionCreate l * (1 - fermionCreate m * fermionAnnihilate m) *
                fermionAnnihilate n := by rw [h_cm]
          _ = fermionCreate l * fermionAnnihilate n -
                fermionCreate l * fermionCreate m * fermionAnnihilate m * fermionAnnihilate n := by
              rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
              simp only [Matrix.mul_assoc]
      have h2 : (fermionCreate m * fermionAnnihilate n) * (fermionCreate l * fermionAnnihilate m) =
          -(fermionCreate l * fermionCreate m * fermionAnnihilate m * fermionAnnihilate n) := by
        calc
          (fermionCreate m * fermionAnnihilate n) * (fermionCreate l * fermionAnnihilate m)
              = (fermionCreate m * (fermionAnnihilate n * fermionCreate l)) *
                  fermionAnnihilate m := by simp only [Matrix.mul_assoc]
          _ = (fermionCreate m * (-(fermionCreate l * fermionAnnihilate n))) *
                fermionAnnihilate m := by rw [h_nl]
          _ = -((fermionCreate m * fermionCreate l) *
                (fermionAnnihilate n * fermionAnnihilate m)) := by
              simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
          _ = -((-(fermionCreate l * fermionCreate m)) *
                (-(fermionAnnihilate m * fermionAnnihilate n))) := by
              rw [h_ml, h_nm]
          _ = -(fermionCreate l * fermionCreate m * fermionAnnihilate m * fermionAnnihilate n) := by
              simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      rw [h1, h2, sub_neg_eq_add, sub_add_cancel]

end JordanWigner

end Papers.arxiv_2309_00335
