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

public import TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic
public import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic
public import TauCeti.Algebra.AddCircle

import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Abelian MTC Invariants: Topological Spins, $S$-Matrix, Cyclic Bases, and $F$- and $R$-Symbols

Formalization of the bulk 3d Abelian Chern-Simons / Abelian modular tensor category invariants from
Section 2.2.1 (`Qudit_codes_and_CFTs_arXiv.tex`, lines 460–511) of Matthew Buican and Rajath
Radhakrishnan, *Qudit Stabilizer Codes, CFTs, and Topological Surfaces* (`arXiv:2311.13680v1`),
proved from standard Lean axioms.

## Main declarations

- `topSpin`, `sMatrix`: topological spins $\theta_p$ and unnormalized modular $S$-matrix $S_{h,p}$
  on `TauCeti.FiniteQuadraticModule`.
- `CyclicBasis`, `basisElem`, `coord`: cyclic-product presentations $\prod_{i < m} \mathbb{Z}_{n_i}$
  of a finite quadratic module.
- `fPhase`, `rPhase`, `fSymbol`, `rSymbol`: additive phases and complex $F$- and $R$-symbols
  with pentagon, hexagon, and braiding-spin identities (`fSymbol_pentagon`, `rSymbol_self`,
  `rSymbol_mul_swap`, `rSymbol_add_right`, `rSymbol_add_left`).
-/

public section

open TauCeti

universe u

namespace Papers.arxiv_2311_13680

section

variable {A : FiniteQuadraticModule.{u}}

/-! ### 1. Topological Spins and Unnormalized Modular $S$-Matrix -/

/-- Topological spin $\theta_p = \exp(2\pi i q(p))$ of a line operator $p$ in $A$. -/
noncomputable def topSpin (A : FiniteQuadraticModule.{u}) (p : A) : ℂ := expCircle (A.quadratic p)

theorem topSpin_def (A : FiniteQuadraticModule.{u}) :
    topSpin A = fun p ↦ expCircle (A.quadratic p) := by rfl

theorem topSpin_apply (A : FiniteQuadraticModule.{u}) (p : A) :
    topSpin A p = expCircle (A.quadratic p) := by rfl

@[simp]
theorem topSpin_zero (A : FiniteQuadraticModule.{u}) : topSpin A 0 = 1 := by
  simp [topSpin_apply]

@[simp]
theorem topSpin_neg (A : FiniteQuadraticModule.{u}) (p : A) :
    topSpin A (-p) = topSpin A p := by rw [topSpin_apply, topSpin_apply, A.quadratic.map_neg]

theorem topSpin_zsmul (A : FiniteQuadraticModule.{u}) (k : ℤ) (p : A) :
    topSpin A (k • p) = topSpin A p ^ (k * k) := by
  rw [topSpin_apply, A.quadratic.map_smul, AddChar.map_zsmul_eq_zpow, topSpin_apply]

theorem topSpin_nsmul (A : FiniteQuadraticModule.{u}) (n : ℕ) (p : A) :
    topSpin A (n • p) = topSpin A p ^ (n * n) := by
  have h := topSpin_zsmul A (n : ℤ) p; rw [Nat.cast_smul_eq_nsmul] at h; exact_mod_cast h

theorem topSpin_ne_zero (A : FiniteQuadraticModule.{u}) (p : A) : topSpin A p ≠ 0 := fun h ↦
  zero_ne_one <| by
    have hn := norm_expCircle (A.quadratic p); rwa [← topSpin_apply, h, norm_zero] at hn

/-- Unnormalized modular $S$-matrix $S_{h, p} = \exp(2\pi i B(h, p))$ of $A$. -/
noncomputable def sMatrix (A : FiniteQuadraticModule.{u}) (h p : A) : ℂ :=
  expCircle (A.toFiniteBilinearModule.pairing h p)

theorem sMatrix_def (A : FiniteQuadraticModule.{u}) :
    sMatrix A = fun h p ↦ expCircle (A.toFiniteBilinearModule.pairing h p) := by rfl

theorem sMatrix_apply (A : FiniteQuadraticModule.{u}) (h p : A) :
    sMatrix A h p = expCircle (A.toFiniteBilinearModule.pairing h p) := by rfl

theorem sMatrix_ne_zero (A : FiniteQuadraticModule.{u}) (h p : A) : sMatrix A h p ≠ 0 := fun z ↦
  zero_ne_one <| by
    have hn := norm_expCircle (A.pairing h p); rwa [← sMatrix_apply, z, norm_zero] at hn

theorem sMatrix_comm (A : FiniteQuadraticModule.{u}) (h p : A) :
    sMatrix A h p = sMatrix A p h := by rw [sMatrix_apply, sMatrix_apply, A.pairing_comm]

@[simp]
theorem sMatrix_zero_left (A : FiniteQuadraticModule.{u}) (p : A) :
    sMatrix A 0 p = 1 := by rw [sMatrix_apply, A.pairing_zero_left, AddChar.map_zero_eq_one]

@[simp]
theorem sMatrix_zero_right (A : FiniteQuadraticModule.{u}) (h : A) :
    sMatrix A h 0 = 1 := by rw [sMatrix_apply, A.pairing_zero_right, AddChar.map_zero_eq_one]

theorem sMatrix_add_left (A : FiniteQuadraticModule.{u}) (h₁ h₂ p : A) :
    sMatrix A (h₁ + h₂) p = sMatrix A h₁ p * sMatrix A h₂ p := by
  rw [sMatrix_apply, A.pairing_add_left, AddChar.map_add_eq_mul, ← sMatrix_apply, ← sMatrix_apply]

theorem sMatrix_add_right (A : FiniteQuadraticModule.{u}) (h p₁ p₂ : A) :
    sMatrix A h (p₁ + p₂) = sMatrix A h p₁ * sMatrix A h p₂ := by
  rw [sMatrix_apply, A.pairing_add_right, AddChar.map_add_eq_mul]; simp only [sMatrix_apply]

theorem sMatrix_nsmul_left (A : FiniteQuadraticModule.{u}) (n : ℕ) (h p : A) :
    sMatrix A (n • h) p = sMatrix A h p ^ n := by
  rw [sMatrix_apply, A.pairing_nsmul_left, AddChar.map_nsmul_eq_pow, ← sMatrix_apply]

theorem sMatrix_nsmul_right (A : FiniteQuadraticModule.{u}) (n : ℕ) (h p : A) :
    sMatrix A h (n • p) = sMatrix A h p ^ n := by
  rw [sMatrix_comm, sMatrix_nsmul_left, sMatrix_comm]

@[simp]
theorem sMatrix_neg_right (A : FiniteQuadraticModule.{u}) (h p : A) :
    sMatrix A h (-p) = (sMatrix A h p)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← sMatrix_add_right, neg_add_cancel, sMatrix_zero_right])

@[simp]
theorem sMatrix_neg_left (A : FiniteQuadraticModule.{u}) (h p : A) :
    sMatrix A (-h) p = (sMatrix A h p)⁻¹ := by rw [sMatrix_comm, sMatrix_neg_right, sMatrix_comm]

theorem sMatrix_self (A : FiniteQuadraticModule.{u}) (p : A) :
    sMatrix A p p = topSpin A p ^ 2 := by
  rw [sMatrix_apply, ← A.polar_eq_pairing, QuadraticMap.polar_self, two_nsmul,
    AddChar.map_add_eq_mul, ← sq, ← topSpin_apply]

theorem sMatrix_eq_topSpin_ratio (A : FiniteQuadraticModule.{u}) (h p : A) :
    sMatrix A h p = topSpin A (h + p) / (topSpin A h * topSpin A p) := by
  have hp := A.polar_eq_pairing h p; simp only [QuadraticMap.polar] at hp
  have hq : A.quadratic (h + p) = A.quadratic h + A.quadratic p + A.pairing h p := by
    rw [← hp]; abel
  rw [topSpin_apply, hq, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, ← topSpin_apply,
    ← topSpin_apply, ← sMatrix_apply]
  exact (mul_div_cancel_left₀ _ (mul_ne_zero (topSpin_ne_zero A h) (topSpin_ne_zero A p))).symm

/-! ### 2. Cyclic Basis Presentations and Explicit $F$- and $R$-Symbols -/

/-- A cyclic basis presentation of $A$ as a finite product $\prod_{i < m} \mathbb{Z}_{n_i}$. -/
structure CyclicBasis (A : FiniteQuadraticModule.{u}) where
  /-- Number of cyclic factors. -/
  m : ℕ
  /-- Order of each cyclic factor. -/
  n : Fin m → ℕ
  /-- Every cyclic factor has positive order. -/
  [neZero : ∀ i, NeZero (n i)]
  /-- Additive equivalence from the product of cyclic groups onto $A$. -/
  equiv : (∀ i : Fin m, ZMod (n i)) ≃+ A

attribute [local instance] CyclicBasis.neZero

/-- Any finite additive commutative group is additively isomorphic to a finite product of
cyclic groups `ZMod (n i)` with positive orders. -/
theorem nonempty_cyclicBasis_of_finite (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ (m : ℕ) (n : Fin m → ℕ) (_ : ∀ i, NeZero (n i)),
      Nonempty ((∀ i : Fin m, ZMod (n i)) ≃+ G) := by
  classical
  obtain ⟨ι, _, n₀, hn₀, ⟨e₀⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let eFin := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i ↦ n₀ (eFin.symm i),
    fun i ↦ ⟨Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one (hn₀ (eFin.symm i)))⟩, ⟨?_⟩⟩
  let eDF : DirectSum ι (fun j ↦ ZMod (n₀ j)) ≃+ (∀ j : ι, ZMod (n₀ j)) :=
    { DFinsupp.equivFunOnFintype with map_add' := fun _ _ ↦ rfl }
  let eIdx : (∀ j : ι, ZMod (n₀ j)) ≃+ (∀ i : Fin (Fintype.card ι), ZMod (n₀ (eFin.symm i))) :=
    { Equiv.piCongrLeft' (fun j ↦ ZMod (n₀ j)) eFin with map_add' := fun _ _ ↦ rfl }
  exact (e₀.trans (eDF.trans eIdx)).symm

theorem CyclicBasis.nonempty (A : FiniteQuadraticModule.{u}) : Nonempty (CyclicBasis A) := by
  obtain ⟨m, n, _, ⟨e⟩⟩ := nonempty_cyclicBasis_of_finite A; exact ⟨⟨m, n, e⟩⟩

private theorem piSingle_nsmul_eq_zero {m : ℕ} {n : Fin m → ℕ} (i : Fin m) :
    n i • (Pi.single i 1 : ∀ j : Fin m, ZMod (n j)) = 0 := by
  ext j; simp only [Pi.smul_apply, Pi.zero_apply]
  by_cases hij : j = i
  · subst hij; rw [Pi.single_eq_same, nsmul_one, CharP.cast_eq_zero]
  · rw [Pi.single_eq_of_ne hij, smul_zero]

/-- The $i$-th cyclic basis generator $e_i \in A$. -/
def basisElem (B : CyclicBasis A) (i : Fin B.m) : A := B.equiv (Pi.single i 1)

theorem basisElem_def (B : CyclicBasis A) :
    basisElem B = fun i ↦ B.equiv (Pi.single i 1) := by rfl

theorem basisElem_apply (B : CyclicBasis A) (i : Fin B.m) :
    basisElem B i = B.equiv (Pi.single i 1) := by rfl

@[simp]
theorem nsmul_basisElem (B : CyclicBasis A) (i : Fin B.m) :
    B.n i • basisElem B i = 0 := by
  rw [basisElem_apply, ← map_nsmul, piSingle_nsmul_eq_zero, map_zero]

/-- Canonical representative $g_i \in \{0, \dots, n_i - 1\}$ of the $i$-th coordinate of $g$. -/
def coord (B : CyclicBasis A) (g : A) (i : Fin B.m) : ℕ := (B.equiv.symm g i).val

theorem coord_def (B : CyclicBasis A) : coord B = fun g i ↦ (B.equiv.symm g i).val := by rfl

theorem coord_apply (B : CyclicBasis A) (g : A) (i : Fin B.m) :
    coord B g i = (B.equiv.symm g i).val := by rfl

@[simp]
theorem coord_zero (B : CyclicBasis A) (i : Fin B.m) : coord B 0 i = 0 := by simp [coord_apply]

theorem coord_lt (B : CyclicBasis A) (g : A) (i : Fin B.m) :
    coord B g i < B.n i := ZMod.val_lt (B.equiv.symm g i)

theorem sum_coord_nsmul_basisElem (B : CyclicBasis A) (g : A) :
    ∑ i : Fin B.m, coord B g i • basisElem B i = g := by
  apply B.equiv.symm.injective; rw [map_sum]; ext j; rw [Finset.sum_apply]
  have hs : ∀ i, B.equiv.symm (coord B g i • basisElem B i) j =
      if i = j then B.equiv.symm g j else 0 := fun i ↦ by
    rw [map_nsmul, basisElem_apply, B.equiv.symm_apply_apply, Pi.smul_apply]
    by_cases hij : i = j
    · subst hij; simp [Pi.single_eq_same, coord_apply]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, Pi.single_eq_of_ne (Ne.symm hij), smul_zero]
  simp_rw [hs]; simp

private theorem expCircle_sum {ι : Type*} (s : Finset ι) (f : ι → AddCircle (1 : ℚ)) :
    expCircle (∑ i ∈ s, f i) = ∏ i ∈ s, expCircle (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, AddChar.map_add_eq_mul, ih, Finset.prod_insert ha]

private theorem pairing_sum_left {ι : Type*} (s : Finset ι) (f : ι → A) (y : A) :
    A.pairing (∑ i ∈ s, f i) y = ∑ i ∈ s, A.pairing (f i) y := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, A.pairing_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, A.pairing_add_left, ih, Finset.sum_insert ha]

/-- Explicit Verlinde line $F$-symbol in a cyclic basis $B$. -/
noncomputable def fSymbol (B : CyclicBasis A) (g h k : A) : ℂ :=
  ∏ i : Fin B.m, if coord B h i + coord B k i < B.n i then 1
    else topSpin A (basisElem B i) ^ (coord B g i * B.n i)

theorem fSymbol_def (B : CyclicBasis A) :
    fSymbol B = fun g h k ↦ ∏ i : Fin B.m, if coord B h i + coord B k i < B.n i then 1
      else topSpin A (basisElem B i) ^ (coord B g i * B.n i) := by rfl

theorem fSymbol_apply (B : CyclicBasis A) (g h k : A) :
    fSymbol B g h k = ∏ i : Fin B.m, if coord B h i + coord B k i < B.n i then 1
      else topSpin A (basisElem B i) ^ (coord B g i * B.n i) := by rfl

/-- Explicit braiding $R$-symbol in a cyclic basis $B$. -/
noncomputable def rSymbol (B : CyclicBasis A) (h g : A) : ℂ :=
  (∏ i : Fin B.m, topSpin A (basisElem B i) ^ (coord B h i * coord B g i)) *
    ∏ p ∈ Finset.univ.filter (fun p : Fin B.m × Fin B.m ↦ p.1 < p.2),
      sMatrix A (basisElem B p.1) (basisElem B p.2) ^ (coord B h p.1 * coord B g p.2)

theorem rSymbol_def (B : CyclicBasis A) : rSymbol B = fun h g ↦
    (∏ i : Fin B.m, topSpin A (basisElem B i) ^ (coord B h i * coord B g i)) *
      ∏ p ∈ Finset.univ.filter (fun p : Fin B.m × Fin B.m ↦ p.1 < p.2),
        sMatrix A (basisElem B p.1) (basisElem B p.2) ^ (coord B h p.1 * coord B g p.2) := by rfl

theorem rSymbol_apply (B : CyclicBasis A) (h g : A) :
    rSymbol B h g = (∏ i : Fin B.m, topSpin A (basisElem B i) ^ (coord B h i * coord B g i)) *
      ∏ p ∈ Finset.univ.filter (fun p : Fin B.m × Fin B.m ↦ p.1 < p.2),
        sMatrix A (basisElem B p.1) (basisElem B p.2) ^ (coord B h p.1 * coord B g p.2) := by rfl

private def coordCarry (B : CyclicBasis A) (h k : A) (i : Fin B.m) : ℕ :=
  if coord B h i + coord B k i < B.n i then 0 else B.n i

private theorem coord_add_coordCarry (B : CyclicBasis A) (h k : A) (i : Fin B.m) :
    coord B (h + k) i + coordCarry B h k i = coord B h i + coord B k i := by
  have hh := coord_lt B h i; have hk := coord_lt B k i
  have hv : coord B (h + k) i = (coord B h i + coord B k i) % B.n i := by
    simp only [coord_apply, map_add, Pi.add_apply, ZMod.val_add]
  dsimp only [coordCarry]; split_ifs with hlt
  · rw [hv, Nat.mod_eq_of_lt hlt, add_zero]
  · rw [hv, Nat.mod_eq_sub_mod (Nat.le_of_not_lt hlt), Nat.mod_eq_of_lt (by omega)]; omega

private theorem coordCarry_comm (B : CyclicBasis A) (h k : A) (i : Fin B.m) :
    coordCarry B h k i = coordCarry B k h i := by dsimp only [coordCarry]; rw [add_comm]

private theorem coordCarry_cocycle (B : CyclicBasis A) (h₁ h₂ h₃ : A) (i : Fin B.m) :
    coordCarry B h₂ h₃ i + coordCarry B h₁ (h₂ + h₃) i =
      coordCarry B (h₁ + h₂) h₃ i + coordCarry B h₁ h₂ i := by
  have e1 := coord_add_coordCarry B h₂ h₃ i; have e2 := coord_add_coordCarry B h₁ (h₂ + h₃) i
  have e3 := coord_add_coordCarry B (h₁ + h₂) h₃ i; have e4 := coord_add_coordCarry B h₁ h₂ i
  have e5 : coord B (h₁ + (h₂ + h₃)) i = coord B (h₁ + h₂ + h₃) i := by rw [add_assoc]
  omega

private theorem sq_nsmul_quadratic_basisElem (B : CyclicBasis A) (i : Fin B.m) :
    (B.n i * B.n i) • A.quadratic (basisElem B i) = 0 := by
  have h := A.quadratic.map_smul (B.n i : ℤ) (basisElem B i)
  rw [Nat.cast_smul_eq_nsmul, nsmul_basisElem, A.quadratic.map_zero, ← Nat.cast_mul,
    Nat.cast_smul_eq_nsmul] at h; exact h.symm

private theorem coordCarry_mul_nsmul_quadratic (B : CyclicBasis A) (g₁ g₂ h k : A) (i : Fin B.m) :
    (coordCarry B g₁ g₂ i * coordCarry B h k i) • A.quadratic (basisElem B i) = 0 := by
  dsimp only [coordCarry]; split_ifs <;>
    first | simp only [zero_mul, mul_zero, zero_smul] | exact sq_nsmul_quadratic_basisElem B i

private theorem two_mul_coordCarry_nsmul_quadratic (B : CyclicBasis A) (g h k : A) (i : Fin B.m) :
    2 • ((coord B g i * coordCarry B h k i) • A.quadratic (basisElem B i)) = 0 := by
  dsimp only [coordCarry]; split_ifs
  · simp
  · rw [← mul_nsmul', show 2 * (coord B g i * B.n i) = coord B g i * (2 * B.n i) by ring,
      mul_nsmul', A.two_mul_nsmul_quadratic_of_nsmul_eq_zero _ (nsmul_basisElem B i), smul_zero]

/-- Additive `AddCircle (1 : ℚ)` phase underlying `fSymbol B g h k`. -/
def fPhase (B : CyclicBasis A) (g h k : A) : AddCircle (1 : ℚ) :=
  ∑ i : Fin B.m, (coord B g i * coordCarry B h k i) • A.quadratic (basisElem B i)

theorem fPhase_def (B : CyclicBasis A) :
    fPhase B = fun g h k ↦ ∑ i : Fin B.m,
      (coord B g i * (if coord B h i + coord B k i < B.n i then 0 else B.n i)) •
        A.quadratic (basisElem B i) := by rfl

@[simp]
theorem expCircle_fPhase (B : CyclicBasis A) (g h k : A) :
    expCircle (fPhase B g h k) = fSymbol B g h k := by
  dsimp only [fPhase]; rw [expCircle_sum, fSymbol_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; dsimp only [coordCarry]; split_ifs
  · simp
  · rw [AddChar.map_nsmul_eq_pow, topSpin_apply]

/-- Additive `AddCircle (1 : ℚ)` phase underlying `rSymbol B h g`. -/
def rPhase (B : CyclicBasis A) (h g : A) : AddCircle (1 : ℚ) :=
  (∑ i : Fin B.m, (coord B h i * coord B g i) • A.quadratic (basisElem B i)) +
    ∑ p ∈ Finset.univ.filter (fun p : Fin B.m × Fin B.m ↦ p.1 < p.2),
      (coord B h p.1 * coord B g p.2) • A.pairing (basisElem B p.1) (basisElem B p.2)

theorem rPhase_def (B : CyclicBasis A) : rPhase B = fun h g ↦
    (∑ i : Fin B.m, (coord B h i * coord B g i) • A.quadratic (basisElem B i)) +
      ∑ p ∈ Finset.univ.filter (fun p : Fin B.m × Fin B.m ↦ p.1 < p.2),
        (coord B h p.1 * coord B g p.2) • A.pairing (basisElem B p.1) (basisElem B p.2) := by rfl

@[simp]
theorem expCircle_rPhase (B : CyclicBasis A) (h g : A) :
    expCircle (rPhase B h g) = rSymbol B h g := by
  dsimp only [rPhase]; rw [AddChar.map_add_eq_mul, expCircle_sum, expCircle_sum, rSymbol_apply]
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun i _ ↦ by rw [AddChar.map_nsmul_eq_pow, topSpin_apply])
    (Finset.prod_congr rfl fun p _ ↦ by rw [AddChar.map_nsmul_eq_pow, sMatrix_apply])

@[simp]
theorem fPhase_zero_left (B : CyclicBasis A) (h k : A) :
    fPhase B 0 h k = 0 := by simp [fPhase]

@[simp]
theorem fPhase_zero_mid (B : CyclicBasis A) (g k : A) : fPhase B g 0 k = 0 := by
  dsimp only [fPhase]; exact Finset.sum_eq_zero fun i _ ↦ by
    dsimp only [coordCarry]
    rw [coord_zero, zero_add, ite_eq_left_iff.mpr fun h ↦ absurd (coord_lt B k i) h, mul_zero,
      zero_smul]

@[simp]
theorem fPhase_zero_right (B : CyclicBasis A) (g h : A) : fPhase B g h 0 = 0 := by
  dsimp only [fPhase]; exact Finset.sum_eq_zero fun i _ ↦ by
    dsimp only [coordCarry]
    rw [coord_zero, add_zero, ite_eq_left_iff.mpr fun hh ↦ absurd (coord_lt B h i) hh, mul_zero,
      zero_smul]

theorem fPhase_comm (B : CyclicBasis A) (g h k : A) : fPhase B g h k = fPhase B g k h :=
  Finset.sum_congr rfl fun i _ ↦ by rw [coordCarry_comm]

theorem two_nsmul_fPhase (B : CyclicBasis A) (g h k : A) : 2 • fPhase B g h k = 0 := by
  dsimp only [fPhase]; rw [Finset.smul_sum]
  exact Finset.sum_eq_zero fun i _ ↦ two_mul_coordCarry_nsmul_quadratic B g h k i

theorem fPhase_add_left (B : CyclicBasis A) (g₁ g₂ h k : A) :
    fPhase B (g₁ + g₂) h k = fPhase B g₁ h k + fPhase B g₂ h k := by
  dsimp only [fPhase]; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hadd : (coord B (g₁ + g₂) i * coordCarry B h k i) • A.quadratic (basisElem B i) +
      (coordCarry B g₁ g₂ i * coordCarry B h k i) • A.quadratic (basisElem B i) =
      (coord B g₁ i * coordCarry B h k i) • A.quadratic (basisElem B i) +
      (coord B g₂ i * coordCarry B h k i) • A.quadratic (basisElem B i) := by
    rw [← add_nsmul, ← add_nsmul, ← add_mul, ← add_mul, coord_add_coordCarry]
  rwa [coordCarry_mul_nsmul_quadratic, add_zero] at hadd

theorem fPhase_cocycle_right (B : CyclicBasis A) (g h₁ h₂ h₃ : A) :
    fPhase B g h₂ h₃ + fPhase B g h₁ (h₂ + h₃) =
      fPhase B g (h₁ + h₂) h₃ + fPhase B g h₁ h₂ := by
  dsimp only [fPhase]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← add_nsmul, ← add_nsmul, ← mul_add, ← mul_add, coordCarry_cocycle]

@[simp]
theorem fSymbol_zero_left (B : CyclicBasis A) (h k : A) :
    fSymbol B 0 h k = 1 := by rw [← expCircle_fPhase, fPhase_zero_left, AddChar.map_zero_eq_one]

@[simp]
theorem fSymbol_zero_mid (B : CyclicBasis A) (g k : A) :
    fSymbol B g 0 k = 1 := by rw [← expCircle_fPhase, fPhase_zero_mid, AddChar.map_zero_eq_one]

@[simp]
theorem fSymbol_zero_right (B : CyclicBasis A) (g h : A) :
    fSymbol B g h 0 = 1 := by rw [← expCircle_fPhase, fPhase_zero_right, AddChar.map_zero_eq_one]

theorem fSymbol_comm (B : CyclicBasis A) (g h k : A) : fSymbol B g h k = fSymbol B g k h := by
  rw [← expCircle_fPhase, ← expCircle_fPhase, fPhase_comm]

theorem fSymbol_sq_eq_one (B : CyclicBasis A) (g h k : A) : fSymbol B g h k ^ 2 = 1 := by
  rw [← expCircle_fPhase, ← AddChar.map_nsmul_eq_pow, two_nsmul_fPhase, AddChar.map_zero_eq_one]

theorem fSymbol_ne_zero (B : CyclicBasis A) (g h k : A) : fSymbol B g h k ≠ 0 := fun hz ↦ by
  have h := fSymbol_sq_eq_one B g h k; rw [hz, zero_pow two_ne_zero] at h; exact zero_ne_one h

theorem fSymbol_inv_eq_self (B : CyclicBasis A) (g h k : A) :
    (fSymbol B g h k)⁻¹ = fSymbol B g h k :=
  inv_eq_of_mul_eq_one_right (by rw [← sq]; exact fSymbol_sq_eq_one B g h k)

theorem fSymbol_add_left (B : CyclicBasis A) (g₁ g₂ h k : A) :
    fSymbol B (g₁ + g₂) h k = fSymbol B g₁ h k * fSymbol B g₂ h k := by
  rw [← expCircle_fPhase, ← expCircle_fPhase, ← expCircle_fPhase, ← AddChar.map_add_eq_mul,
    fPhase_add_left]

theorem fSymbol_cocycle_right (B : CyclicBasis A) (g h₁ h₂ h₃ : A) :
    fSymbol B g h₂ h₃ * fSymbol B g h₁ (h₂ + h₃) =
      fSymbol B g (h₁ + h₂) h₃ * fSymbol B g h₁ h₂ := by
  rw [← expCircle_fPhase, ← expCircle_fPhase, ← expCircle_fPhase, ← expCircle_fPhase,
    ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, fPhase_cocycle_right]

theorem fSymbol_pentagon (B : CyclicBasis A) (h₁ h₂ h₃ h₄ : A) :
    fSymbol B h₂ h₃ h₄ * fSymbol B h₁ (h₂ + h₃) h₄ * fSymbol B h₁ h₂ h₃ =
      fSymbol B (h₁ + h₂) h₃ h₄ * fSymbol B h₁ h₂ (h₃ + h₄) := by
  rw [fSymbol_add_left B h₁ h₂ h₃ h₄, mul_assoc (fSymbol B h₂ h₃ h₄),
    ← fSymbol_cocycle_right B h₁ h₂ h₃ h₄]; ring

private theorem sum_filter_lt_prod {α M : Type*} [LinearOrder α] [Fintype α] [AddCommMonoid M]
    (g : α × α → M) : ∑ p ∈ Finset.univ.filter (fun p : α × α ↦ p.1 < p.2), g p =
      ∑ i : α, ∑ j : α, if i < j then g (i, j) else 0 := by
  rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]

private theorem quadratic_sum_fin :
    ∀ (m : ℕ) (x : Fin m → A), A.quadratic (∑ i : Fin m, x i) = (∑ i : Fin m, A.quadratic (x i)) +
      ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2), A.pairing (x p.1) (x p.2)
  | 0, _ => by simp
  | m + 1, x => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hp := A.polar_eq_pairing (∑ i : Fin m, x i.castSucc) (x (Fin.last m))
    simp only [QuadraticMap.polar] at hp
    have hq : A.quadratic ((∑ i : Fin m, x i.castSucc) + x (Fin.last m)) =
        A.quadratic (∑ i : Fin m, x i.castSucc) + A.quadratic (x (Fin.last m)) +
          A.pairing (∑ i : Fin m, x i.castSucc) (x (Fin.last m)) := by rw [← hp]; abel
    rw [hq, quadratic_sum_fin m (fun i ↦ x i.castSucc), pairing_sum_left, sum_filter_lt_prod,
      sum_filter_lt_prod, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun j _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge j.le_last), add_zero]
    have hinit : ∀ i : Fin m, (∑ j : Fin (m + 1), if i.castSucc < j then
          A.pairing (x i.castSucc) (x j) else 0) =
        (∑ j : Fin m, if i < j then A.pairing (x i.castSucc) (x j.castSucc) else 0) +
          A.pairing (x i.castSucc) (x (Fin.last m)) := fun i ↦ by
      rw [Fin.sum_univ_castSucc, ite_eq_left_iff.mpr fun h ↦ absurd (Fin.castSucc_lt_last i) h]
      simp only [Fin.castSucc_lt_castSucc_iff]
    rw [Finset.sum_congr rfl fun i _ ↦ hinit i, Finset.sum_add_distrib]; abel

@[simp]
theorem rPhase_self (B : CyclicBasis A) (g : A) :
    rPhase B g g = A.quadratic g := by
  conv_rhs => rw [← sum_coord_nsmul_basisElem B g]
  rw [quadratic_sum_fin]; dsimp only [rPhase]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h := A.quadratic.map_smul (coord B g i : ℤ) (basisElem B i)
    rw [Nat.cast_smul_eq_nsmul] at h; rw [h, ← Nat.cast_mul, Nat.cast_smul_eq_nsmul]
  · exact Finset.sum_congr rfl fun p _ ↦ by rw [A.pairing_nsmul_left, map_nsmul, mul_nsmul']

@[simp]
theorem rSymbol_self (B : CyclicBasis A) (g : A) :
    rSymbol B g g = topSpin A g := by rw [← expCircle_rPhase, rPhase_self, topSpin_apply]

theorem rPhase_mul_swap (B : CyclicBasis A) (h g : A) :
    rPhase B h g + rPhase B g h = A.toFiniteBilinearModule.pairing h g := by
  conv_rhs => rw [← sum_coord_nsmul_basisElem B h, ← sum_coord_nsmul_basisElem B g]
  rw [pairing_sum_left]; simp_rw [map_sum]; dsimp only [rPhase]
  let f : Fin B.m → Fin B.m → AddCircle (1 : ℚ) := fun i j ↦
    A.pairing (coord B h i • basisElem B i) (coord B g j • basisElem B j)
  have hdiag : ∀ i : Fin B.m, (coord B h i * coord B g i) • A.quadratic (basisElem B i) +
      (coord B g i * coord B h i) • A.quadratic (basisElem B i) =
      ∑ j : Fin B.m, if i = j then f i j else 0 := fun i ↦ by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, f]
    rw [mul_comm (coord B g i), ← two_nsmul, ← mul_nsmul', mul_nsmul, ← QuadraticMap.polar_self,
      A.polar_eq_pairing, A.pairing_nsmul_left, map_nsmul, mul_nsmul']
  have hlt : ∀ a b : A, ∑ p ∈ Finset.univ.filter (fun p : Fin B.m × Fin B.m ↦ p.1 < p.2),
        (coord B a p.1 * coord B b p.2) • A.pairing (basisElem B p.1) (basisElem B p.2) =
      ∑ i : Fin B.m, ∑ j : Fin B.m, if i < j then
        A.pairing (coord B a i • basisElem B i) (coord B b j • basisElem B j) else 0 :=
    fun a b ↦ by
      rw [sum_filter_lt_prod]; refine Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by rw [A.pairing_nsmul_left, map_nsmul, mul_nsmul']
  have hgt : (∑ i : Fin B.m, ∑ j : Fin B.m, if i < j then
        A.pairing (coord B g i • basisElem B i) (coord B h j • basisElem B j) else 0) =
      ∑ i : Fin B.m, ∑ j : Fin B.m, if j < i then f i j else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [f]; rw [A.pairing_comm, A.pairing_nsmul_left, map_nsmul]
  rw [hlt h g, hlt g h, hgt, add_add_add_comm, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun i _ ↦ hdiag i, ← add_assoc, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (if i = j then f i j else 0) + (if i < j then f i j else 0) +
    (if j < i then f i j else 0) = f i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [ne_of_lt hij, hij, not_lt_of_gt hij]
  · simp
  · simp [ne_of_gt hji, not_lt_of_gt hji, hji]

theorem rSymbol_mul_swap (B : CyclicBasis A) (h g : A) :
    rSymbol B h g * rSymbol B g h = sMatrix A h g := by
  rw [← expCircle_rPhase, ← expCircle_rPhase, ← AddChar.map_add_eq_mul, rPhase_mul_swap,
    sMatrix_apply]

theorem rSymbol_ne_zero (B : CyclicBasis A) (h g : A) : rSymbol B h g ≠ 0 := fun hz ↦
  sMatrix_ne_zero A h g <| by
    have hm := rSymbol_mul_swap B h g; rw [hz, zero_mul] at hm; exact hm.symm

@[simp]
theorem rPhase_zero_left (B : CyclicBasis A) (g : A) :
    rPhase B 0 g = 0 := by simp [rPhase]

@[simp]
theorem rPhase_zero_right (B : CyclicBasis A) (h : A) :
    rPhase B h 0 = 0 := by simp [rPhase]

@[simp]
theorem rSymbol_zero_left (B : CyclicBasis A) (g : A) :
    rSymbol B 0 g = 1 := by rw [← expCircle_rPhase, rPhase_zero_left, AddChar.map_zero_eq_one]

@[simp]
theorem rSymbol_zero_right (B : CyclicBasis A) (h : A) :
    rSymbol B h 0 = 1 := by rw [← expCircle_rPhase, rPhase_zero_right, AddChar.map_zero_eq_one]

theorem rPhase_add_right (B : CyclicBasis A) (h g₁ g₂ : A) :
    rPhase B h (g₁ + g₂) = rPhase B h g₁ + rPhase B h g₂ + fPhase B h g₁ g₂ := by
  suffices hadd : rPhase B h g₁ + rPhase B h g₂ = rPhase B h (g₁ + g₂) + fPhase B h g₁ g₂ by
    have h2 : fPhase B h g₁ g₂ + fPhase B h g₁ g₂ = 0 :=
      two_nsmul (fPhase B h g₁ g₂) ▸ two_nsmul_fPhase B h g₁ g₂
    have heq : rPhase B h (g₁ + g₂) - (rPhase B h g₁ + rPhase B h g₂ + fPhase B h g₁ g₂) =
        (rPhase B h (g₁ + g₂) + fPhase B h g₁ g₂) - (rPhase B h g₁ + rPhase B h g₂) -
        (fPhase B h g₁ g₂ + fPhase B h g₁ g₂) := by abel
    exact eq_of_sub_eq_zero <| by rw [heq, ← hadd, sub_self, h2, zero_sub, neg_zero]
  dsimp only [rPhase, fPhase]
  have hcross : ∀ p : Fin B.m × Fin B.m,
      (coord B h p.1 * coord B g₁ p.2) • A.pairing (basisElem B p.1) (basisElem B p.2) +
      (coord B h p.1 * coord B g₂ p.2) • A.pairing (basisElem B p.1) (basisElem B p.2) =
      (coord B h p.1 * coord B (g₁ + g₂) p.2) •
        A.pairing (basisElem B p.1) (basisElem B p.2) := fun p ↦ by
    have hkill : (coord B h p.1 * coordCarry B g₁ g₂ p.2) •
        A.pairing (basisElem B p.1) (basisElem B p.2) = 0 := by
      dsimp only [coordCarry]; split_ifs
      · simp
      · rw [mul_nsmul', ← map_nsmul, nsmul_basisElem, map_zero, smul_zero]
    rw [← add_nsmul, ← mul_add, ← coord_add_coordCarry B g₁ g₂ p.2, mul_add, add_nsmul, hkill,
      add_zero]
  have hdiag : ∀ i : Fin B.m, (coord B h i * coord B g₁ i) • A.quadratic (basisElem B i) +
      (coord B h i * coord B g₂ i) • A.quadratic (basisElem B i) =
      (coord B h i * coord B (g₁ + g₂) i) • A.quadratic (basisElem B i) +
        (coord B h i * coordCarry B g₁ g₂ i) • A.quadratic (basisElem B i) := fun i ↦ by
    rw [← add_nsmul, ← add_nsmul, ← mul_add, ← mul_add, coord_add_coordCarry]
  rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun i _ ↦ hdiag i, Finset.sum_congr rfl fun p _ ↦ hcross p,
    Finset.sum_add_distrib]; abel

theorem rSymbol_add_right (B : CyclicBasis A) (h g₁ g₂ : A) :
    rSymbol B h (g₁ + g₂) = rSymbol B h g₁ * rSymbol B h g₂ * fSymbol B h g₁ g₂ := by
  rw [← expCircle_rPhase, ← expCircle_rPhase, ← expCircle_rPhase, ← expCircle_fPhase,
    ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, rPhase_add_right]

theorem rPhase_add_left (B : CyclicBasis A) (g₁ g₂ h : A) :
    rPhase B (g₁ + g₂) h = rPhase B g₁ h + rPhase B g₂ h + fPhase B h g₁ g₂ := by
  have hswap := rPhase_mul_swap B h (g₁ + g₂)
  have hswap₁ := rPhase_mul_swap B h g₁
  have hswap₂ := rPhase_mul_swap B h g₂
  have hr := rPhase_add_right B h g₁ g₂
  have hpair : A.pairing h (g₁ + g₂) = A.pairing h g₁ + A.pairing h g₂ := map_add _ _ _
  have h2 : fPhase B h g₁ g₂ + fPhase B h g₁ g₂ = 0 :=
    two_nsmul (fPhase B h g₁ g₂) ▸ two_nsmul_fPhase B h g₁ g₂
  exact eq_of_sub_eq_zero <| by
    have hcalc : rPhase B (g₁ + g₂) h - (rPhase B g₁ h + rPhase B g₂ h + fPhase B h g₁ g₂) =
        ((rPhase B h (g₁ + g₂) + rPhase B (g₁ + g₂) h) - A.pairing h (g₁ + g₂)) -
        ((rPhase B h g₁ + rPhase B g₁ h) - A.pairing h g₁) -
        ((rPhase B h g₂ + rPhase B g₂ h) - A.pairing h g₂) -
        (rPhase B h (g₁ + g₂) - (rPhase B h g₁ + rPhase B h g₂ + fPhase B h g₁ g₂)) +
        (A.pairing h (g₁ + g₂) - (A.pairing h g₁ + A.pairing h g₂)) -
        (fPhase B h g₁ g₂ + fPhase B h g₁ g₂) := by abel
    rw [hcalc, hswap, hswap₁, hswap₂, hr, hpair, h2]
    simp only [sub_self, add_zero]

theorem rSymbol_add_left (B : CyclicBasis A) (g₁ g₂ h : A) :
    rSymbol B (g₁ + g₂) h = rSymbol B g₁ h * rSymbol B g₂ h * fSymbol B h g₁ g₂ := by
  rw [← expCircle_rPhase, ← expCircle_rPhase, ← expCircle_rPhase, ← expCircle_fPhase,
    ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, rPhase_add_left]

end

end Papers.arxiv_2311_13680
