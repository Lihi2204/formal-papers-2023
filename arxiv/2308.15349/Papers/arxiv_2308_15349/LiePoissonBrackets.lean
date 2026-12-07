module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Eldred, François Gay-Balmaz,
   Sofiia Huraka, Vakhtang Putkaradze, "Lie-Poisson Neural Networks (LPNets): Data-Based
   Computing of Hamiltonian Systems with Symmetries", arXiv:2308.15349 (v1),
   https://arxiv.org/abs/2308.15349v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.CrossProduct
public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.PoissonMap
public import PaperLib.Dynamics.RigidBody.EulerEquations
public import PaperLib.Geometry.Manifold.PoissonManifold.Flow
public import Papers.arxiv_2308_15349.CoadjointReduction

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Canonical, Rigid-Body, and Lie–Poisson Brackets and Smooth Poisson Flows

Formalization of Sections 1.1, 2.1, 2.2, and 3 of Eldred, Gay-Balmaz, Huraka, and Putkaradze,
*Lie-Poisson Neural Networks (LPNets): Data-Based Computing of Hamiltonian Systems with
Symmetries* (`arXiv:2308.15349v1`), under standard Lean axioms: canonical `(q, p)` phase space,
`canonicalJMatrix`, Legendre gradient identities, canonical Hamilton equations and Poisson
bracket properties, the `n = 1` sign counterexample and repaired identity for Eq. (10),
symplectic maps (`isSymplecticCoordMap_iff_isPoissonMap`), Casimir level-set invariance, `SO(3)`
rigid-body momentum reduction, Lie structure constants and `(±)` Lie–Poisson operator fields
bridged to `plusLiePoissonBracket` and `minusLiePoissonBracket` via `lieDualCoordCLE`, and
smooth Hamiltonian flows (`hamiltonianFlow_solves_and_preserves_bracket`).

## Formalization Notes

- Section 2.1, Eq. (10) (`Main_Elsarticle.tex:524-536`): writing `J⁻¹` instead of `J` reverses the
  canonical bracket and Hamilton ODE sign relative to Eqs. (2), (8), and (9)
  (`canonicalJMatrix_inv_bracket_counterexample`, `canonicalJMatrix_repaired_bracket_and_ode`).
- Section 3, Theorem 3.2 (`Main_Elsarticle.tex:614-622`):
  `hamiltonianFlow_solves_and_preserves_bracket` makes explicit the standard Marsden–Ratiu Theorem
  10.3.1 global-flow manifold hypotheses (`FiniteDimensional ℝ E`, `T2Space P`,
  `BoundarylessManifold I P`, and `IsCompleteVectorField (hB.hamiltonianVectorField H)`).
-/

public section
noncomputable section

namespace Papers.arxiv_2308_15349

open PaperLib PaperLib.Dynamics
open Asymptotics Bundle Dynamics Filter Function Manifold Matrix Module TauCeti
open scoped ContDiff Manifold Matrix Topology

private theorem partialDeriv_coord_ite {m : ℕ} (i j : Fin m) (x : Fin m → ℝ) :
    partialDeriv i (fun y : Fin m → ℝ ↦ y j) x = if i = j then 1 else 0 := by
  split_ifs with hij; · subst hij; exact partialDeriv_coord_self i x
  · exact partialDeriv_coord_of_ne hij x

private theorem partialDeriv_sum_const_mul {m d : ℕ} (c : Fin d → ℝ)
    {f : Fin d → (Fin m → ℝ) → ℝ} {x : Fin m → ℝ} (i : Fin m)
    (hf : ∀ j, DifferentiableAt ℝ (f j) x) :
    partialDeriv i (fun y ↦ ∑ j, c j * f j y) x = ∑ j, c j * partialDeriv i (f j) x := by
  rw [partialDeriv_finset_sum Finset.univ i (fun j _ ↦ (hf j).const_mul (c j))]
  exact Finset.sum_congr rfl fun j _ ↦ partialDeriv_const_mul i (c j) (f j) x

section CanonicalHamiltonian
variable {n : ℕ}

private theorem sum_fin_add (f : Fin (n + n) → ℝ) : (∑ k : Fin (n + n), f k) =
    (∑ i : Fin n, f (Fin.castAdd n i)) + ∑ i : Fin n, f (i.addNat n) := by
  rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]; simp
private theorem natAdd_eq_addNat (i : Fin n) : Fin.natAdd n i = i.addNat n :=
  Fin.ext (Nat.add_comm n i.1)
private theorem finSumFinEquiv_symm_addNat (i : Fin n) :
    finSumFinEquiv.symm (i.addNat n) = Sum.inr i :=
  finSumFinEquiv.symm_apply_eq.mpr (((finSumFinEquiv_apply_right i).trans
    (natAdd_eq_addNat i)).symm)

/-- Configuration projection `q : Fin n → ℝ` of `u : Fin (n + n) → ℝ`. -/
def canonicalPos (u : Fin (n + n) → ℝ) : Fin n → ℝ := fun i ↦ u (Fin.castAdd n i)
@[simp, grind =] theorem canonicalPos_apply (u : Fin (n + n) → ℝ) (i : Fin n) :
    canonicalPos u i = u (Fin.castAdd n i) := by rfl
/-- Momentum projection `p : Fin n → ℝ` of `u : Fin (n + n) → ℝ`. -/
def canonicalMom (u : Fin (n + n) → ℝ) : Fin n → ℝ := fun i ↦ u (i.addNat n)
@[simp, grind =] theorem canonicalMom_apply (u : Fin (n + n) → ℝ) (i : Fin n) :
    canonicalMom u i = u (i.addNat n) := by rfl
/-- Phase-space concatenation `u = (q, p) : Fin (n + n) → ℝ` of `q, p : Fin n → ℝ`. -/
def canonicalPhase (q p : Fin n → ℝ) : Fin (n + n) → ℝ :=
  fun k ↦ Sum.elim q p (finSumFinEquiv.symm k)
@[simp, grind =] theorem canonicalPhase_castAdd (q p : Fin n → ℝ) (i : Fin n) :
    canonicalPhase q p (Fin.castAdd n i) = q i := by simp [canonicalPhase]
@[simp, grind =] theorem canonicalPhase_addNat (q p : Fin n → ℝ) (i : Fin n) :
    canonicalPhase q p (i.addNat n) = p i := by simp [canonicalPhase, finSumFinEquiv_symm_addNat]
@[simp, grind =] theorem canonicalPos_canonicalPhase (q p : Fin n → ℝ) :
    canonicalPos (canonicalPhase q p) = q := funext <| canonicalPhase_castAdd q p
@[simp, grind =] theorem canonicalMom_canonicalPhase (q p : Fin n → ℝ) :
    canonicalMom (canonicalPhase q p) = p := funext <| canonicalPhase_addNat q p
@[simp, grind =] theorem canonicalPhase_pos_mom (u : Fin (n + n) → ℝ) :
    canonicalPhase (canonicalPos u) (canonicalMom u) = u := by
  ext k; obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective k <;> simp
/-- Dot product on `Fin (n + n) → ℝ` splits into configuration plus momentum dot products. -/
theorem dotProduct_canonicalPhase (q₁ p₁ q₂ p₂ : Fin n → ℝ) :
    canonicalPhase q₁ p₁ ⬝ᵥ canonicalPhase q₂ p₂ = q₁ ⬝ᵥ q₂ + p₁ ⬝ᵥ p₂ := by
  simp [dotProduct, sum_fin_add]
/-- Partial gradient in `q` of `F (canonicalPhase q p)` equals `canonicalPos (grad F u)`. -/
theorem grad_comp_canonicalPhase_left {F : (Fin (n + n) → ℝ) → ℝ} {q p : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F (canonicalPhase q p)) :
    grad (fun q' ↦ F (canonicalPhase q' p)) q = canonicalPos (grad F (canonicalPhase q p)) := by
  ext i; rw [grad_apply, canonicalPos_apply, grad_apply]
  change partialDeriv i (F ∘ fun q' ↦ canonicalPhase q' p) q = _
  rw [partialDeriv_comp_vec (φ := fun q' ↦ canonicalPhase q' p) hF
      (differentiableAt_pi.mpr fun k ↦ by
        obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective k
        · simp only [finSumFinEquiv_apply_left, canonicalPhase_castAdd]
          exact differentiableAt_apply j q
        · simp only [finSumFinEquiv_apply_right, natAdd_eq_addNat, canonicalPhase_addNat]
          exact differentiableAt_const (p j)) i, sum_fin_add]
  simp only [canonicalPhase_castAdd, canonicalPhase_addNat, partialDeriv_coord_ite,
    partialDeriv_const, mul_zero, Finset.sum_const_zero, add_zero, mul_ite, mul_one,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
/-- Partial gradient in `p` of `F (canonicalPhase q p)` equals `canonicalMom (grad F u)`. -/
theorem grad_comp_canonicalPhase_right {F : (Fin (n + n) → ℝ) → ℝ} {q p : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F (canonicalPhase q p)) :
    grad (fun p' ↦ F (canonicalPhase q p')) p = canonicalMom (grad F (canonicalPhase q p)) := by
  ext i; rw [grad_apply, canonicalMom_apply, grad_apply]
  change partialDeriv i (F ∘ fun p' ↦ canonicalPhase q p') p = _
  rw [partialDeriv_comp_vec (φ := fun p' ↦ canonicalPhase q p') hF
      (differentiableAt_pi.mpr fun k ↦ by
        obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective k
        · simp only [finSumFinEquiv_apply_left, canonicalPhase_castAdd]
          exact differentiableAt_const (q j)
        · simp only [finSumFinEquiv_apply_right, natAdd_eq_addNat, canonicalPhase_addNat]
          exact differentiableAt_apply j p) i, sum_fin_add]
  simp only [canonicalPhase_castAdd, canonicalPhase_addNat, partialDeriv_coord_ite,
    partialDeriv_const, mul_zero, Finset.sum_const_zero, zero_add, mul_ite, mul_one,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
/-- Canonical `2n × 2n` block symplectic matrix `[[0, I_n], [-I_n, 0]]` on `Fin (n + n)`. -/
def canonicalJMatrix (n : ℕ) : Matrix (Fin (n + n)) (Fin (n + n)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 1 (-1) 0)
@[simp] private theorem canonicalJMatrix_castAdd_castAdd (i j : Fin n) :
    canonicalJMatrix n (Fin.castAdd n i) (Fin.castAdd n j) = 0 := by simp [canonicalJMatrix]
@[simp] private theorem canonicalJMatrix_castAdd_addNat (i j : Fin n) :
    canonicalJMatrix n (Fin.castAdd n i) (j.addNat n) = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  simp [canonicalJMatrix, finSumFinEquiv_symm_addNat]
@[simp] private theorem canonicalJMatrix_addNat_castAdd (i j : Fin n) :
    canonicalJMatrix n (i.addNat n) (Fin.castAdd n j) = -(1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  simp [canonicalJMatrix, finSumFinEquiv_symm_addNat]
@[simp] private theorem canonicalJMatrix_addNat_addNat (i j : Fin n) :
    canonicalJMatrix n (i.addNat n) (j.addNat n) = 0 := by
  simp [canonicalJMatrix, finSumFinEquiv_symm_addNat]
/-- Skew-symmetry `Jᵀ = -J` of `canonicalJMatrix n`. -/
theorem canonicalJMatrix_transpose (n : ℕ) : (canonicalJMatrix n)ᵀ = -canonicalJMatrix n := by
  ext a b; obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective a <;>
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective b <;> simp [Matrix.one_apply, eq_comm]
/-- Right inverse identity `J * (-J) = 1` for `canonicalJMatrix n`. -/
theorem canonicalJMatrix_mul_neg (n : ℕ) : canonicalJMatrix n * (-canonicalJMatrix n) = 1 := by
  let e := Matrix.reindexAlgEquiv ℝ ℝ (finSumFinEquiv (m := n) (n := n))
  let J₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.fromBlocks 0 1 (-1) 0
  have hblk : J₀ * -J₀ = 1 := by
    dsimp [J₀]; rw [Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply]; simp [fromBlocks_one]
  change e J₀ * -e J₀ = 1; rw [← map_neg, ← map_mul, hblk, map_one]
private theorem canonicalJMatrix_neg_mul (n : ℕ) :
    (-canonicalJMatrix n) * canonicalJMatrix n = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (canonicalJMatrix_mul_neg n)
/-- Nonsingular matrix inverse identity `J⁻¹ = -J` for `canonicalJMatrix n`. -/
theorem canonicalJMatrix_inv (n : ℕ) : (canonicalJMatrix n)⁻¹ = -canonicalJMatrix n :=
  Matrix.inv_eq_right_inv (canonicalJMatrix_mul_neg n)
/-- Orthogonal skew-involution identity `J⁻¹ = Jᵀ` for `canonicalJMatrix n`. -/
theorem canonicalJMatrix_inv_eq_transpose (n : ℕ) :
    (canonicalJMatrix n)⁻¹ = (canonicalJMatrix n)ᵀ :=
  (canonicalJMatrix_inv n).trans (canonicalJMatrix_transpose n).symm
@[simp] theorem canonicalJMatrix_mulVec (u : Fin (n + n) → ℝ) :
    canonicalJMatrix n *ᵥ u = canonicalPhase (canonicalMom u) (-canonicalPos u) := by
  ext k; obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective k <;>
    simp [Matrix.mulVec, dotProduct, sum_fin_add, Matrix.one_apply]
/-- Action of `canonicalJMatrix n` on `canonicalPhase q p` gives `canonicalPhase p (-q)`. -/
theorem canonicalJMatrix_mulVec_canonicalPhase (q p : Fin n → ℝ) :
    canonicalJMatrix n *ᵥ canonicalPhase q p = canonicalPhase p (-q) := by simp
/-- Legendre Hamiltonian `H(q, p) = p ⬝ᵥ v(q, p) - L(q, v(q, p))`. -/
def legendreHamiltonian (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (v : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) (q p : Fin n → ℝ) : ℝ := p ⬝ᵥ v q p - L q (v q p)
@[simp, grind =] theorem legendreHamiltonian_apply (L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (v : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ) (q p : Fin n → ℝ) :
    legendreHamiltonian L v q p = p ⬝ᵥ v q p - L q (v q p) := by rfl
/-- Legendre momentum-gradient identity: `grad (L q) (v q p) = p → grad (H q) p = v q p`. -/
theorem grad_legendreHamiltonian_mom {L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {v : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ} {q p : Fin n → ℝ}
    (hL : DifferentiableAt ℝ (L q) (v q p)) (hv : DifferentiableAt ℝ (v q) p)
    (hMom : grad (L q) (v q p) = p) : grad (legendreHamiltonian L v q) p = v q p := by
  have hvi := differentiableAt_pi.mp hv
  ext i; rw [grad_apply]
  change partialDeriv i (fun p' ↦ p' ⬝ᵥ v q p' - ((L q) ∘ (v q)) p') p = v q p i
  rw [partialDeriv_sub (f := fun p' ↦ p' ⬝ᵥ v q p') i (DifferentiableAt.fun_sum fun j _ ↦
    (differentiableAt_apply j p).mul (hvi j)) (hL.comp p hv), partialDeriv_comp_vec hL hv i]
  have hpv : partialDeriv i (fun p' : Fin n → ℝ ↦ p' ⬝ᵥ v q p') p =
      v q p i + ∑ j, p j * partialDeriv i (fun p' ↦ v q p' j) p := by
    simp only [dotProduct]; rw [partialDeriv_finset_sum Finset.univ
      (f := fun j p' ↦ p' j * v q p' j) i (fun j _ ↦ (differentiableAt_apply j p).mul (hvi j))]
    have ht : ∀ j, partialDeriv i (fun p' : Fin n → ℝ ↦ p' j * v q p' j) p =
        (if i = j then 1 else 0) * v q p j + p j * partialDeriv i (fun p' ↦ v q p' j) p := fun j ↦
      by rw [partialDeriv_mul i (differentiableAt_apply j p) (hvi j), partialDeriv_coord_ite]
    simp only [ht, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  rw [hpv, show (∑ j, partialDeriv j (L q) (v q p) * partialDeriv i (fun p' ↦ v q p' j) p) =
      ∑ j, p j * partialDeriv i (fun p' ↦ v q p' j) p from
    Finset.sum_congr rfl fun j _ ↦ by rw [← grad_apply, hMom]]; ring
/-- Legendre configuration-gradient identity: `grad_q H(q, p) = -grad_q L(q, v(q, p))`. -/
theorem grad_legendreHamiltonian_pos {L : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    {v : (Fin n → ℝ) → (Fin n → ℝ) → Fin n → ℝ} {q p : Fin n → ℝ}
    (hL : DifferentiableAt ℝ (fun u : Fin (n + n) → ℝ ↦ L (canonicalPos u) (canonicalMom u))
      (canonicalPhase q (v q p)))
    (hv : DifferentiableAt ℝ (fun q' ↦ v q' p) q) (hMom : grad (L q) (v q p) = p) :
    grad (fun q' ↦ legendreHamiltonian L v q' p) q = -grad (fun q' ↦ L q' (v q p)) q := by
  let Lu : (Fin (n + n) → ℝ) → ℝ := fun u ↦ L (canonicalPos u) (canonicalMom u)
  let ψ : (Fin n → ℝ) → Fin (n + n) → ℝ := fun q' ↦ canonicalPhase q' (v q' p)
  have hvi := differentiableAt_pi.mp hv
  have hψ : DifferentiableAt ℝ ψ q := differentiableAt_pi.mpr fun k ↦ by
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective k
    · simp only [ψ, finSumFinEquiv_apply_left, canonicalPhase_castAdd]
      exact differentiableAt_apply j q
    · simp only [ψ, finSumFinEquiv_apply_right, natAdd_eq_addNat, canonicalPhase_addNat]
      exact hvi j
  have hqL : grad (fun q' ↦ L q' (v q p)) q = canonicalPos (grad Lu (ψ q)) :=
    (show (fun q' ↦ L q' (v q p)) = fun q' ↦ Lu (canonicalPhase q' (v q p)) from
      funext fun _ ↦ by simp [Lu]) ▸ grad_comp_canonicalPhase_left (F := Lu) hL
  have hpL : canonicalMom (grad Lu (ψ q)) = p :=
    (grad_comp_canonicalPhase_right (F := Lu) hL).symm.trans
      ((show L q = fun p' ↦ Lu (canonicalPhase q p') from funext fun _ ↦ by simp [Lu]) ▸ hMom)
  ext i; rw [grad_apply, Pi.neg_apply, hqL, canonicalPos_apply, grad_apply,
    show (fun q' ↦ legendreHamiltonian L v q' p) = fun q' ↦ p ⬝ᵥ v q' p - (Lu ∘ ψ) q' from
      funext fun _ ↦ by simp [legendreHamiltonian, Lu, ψ],
    partialDeriv_sub (f := fun q' ↦ p ⬝ᵥ v q' p) i
      (DifferentiableAt.fun_sum fun j _ ↦ (hvi j).const_mul (p j))
      (hL.comp q hψ), partialDeriv_comp_vec (g := Lu) (φ := ψ) hL hψ i, sum_fin_add,
    show partialDeriv i (fun q' : Fin n → ℝ ↦ p ⬝ᵥ v q' p) q =
      ∑ j, p j * partialDeriv i (fun q' ↦ v q' p j) q from partialDeriv_sum_const_mul p i hvi,
    show (∑ j, partialDeriv (Fin.castAdd n j) Lu (ψ q) *
        partialDeriv i (fun y ↦ ψ y (Fin.castAdd n j)) q) =
      partialDeriv (Fin.castAdd n i) Lu (ψ q) by
      simp only [ψ, canonicalPhase_castAdd, partialDeriv_coord_ite, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte],
    show (∑ j : Fin n, partialDeriv (j.addNat n) Lu (ψ q) *
        partialDeriv i (fun y ↦ ψ y (j.addNat n)) q) =
      ∑ j, p j * partialDeriv i (fun q' ↦ v q' p j) q from Finset.sum_congr rfl fun j _ ↦ by
      have hpj := congrFun hpL j; simp only [canonicalMom_apply, grad_apply] at hpj
      simp only [ψ, canonicalPhase_addNat, hpj]]; ring
/-- Canonical Hamiltonian vector field `J ∇H(u) = (∂H/∂p, -∂H/∂q)` on `Fin (n + n) → ℝ`. -/
theorem noncanonicalHamiltonianVec_canonicalJMatrix (H : (Fin (n + n) → ℝ) → ℝ)
    (u : Fin (n + n) → ℝ) : noncanonicalHamiltonianVec (fun _ ↦ canonicalJMatrix n) H u =
      canonicalPhase (canonicalMom (grad H u)) (-canonicalPos (grad H u)) := by
  rw [noncanonicalHamiltonianVec_def, canonicalJMatrix_mulVec]
/-- Equivalence of `u'(t) = J ∇H(u(t))` with `q' = ∂_p H` and `p' = -∂_q H`. -/
theorem hasDerivAt_canonicalPhase_hamiltonianVec_iff {H : (Fin (n + n) → ℝ) → ℝ}
    {q p : ℝ → Fin n → ℝ} {t : ℝ} :
    let u := canonicalPhase (q t) (p t)
    HasDerivAt (fun s ↦ canonicalPhase (q s) (p s))
        (noncanonicalHamiltonianVec (fun _ ↦ canonicalJMatrix n) H u) t ↔
      HasDerivAt q (canonicalMom (grad H u)) t ∧ HasDerivAt p (-canonicalPos (grad H u)) t := by
  intro u; rw [noncanonicalHamiltonianVec_canonicalJMatrix, hasDerivAt_pi, hasDerivAt_pi,
    hasDerivAt_pi]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun ⟨hq, hp⟩ k ↦ ?_⟩
  · have hi := h (Fin.castAdd n i); simp only [canonicalPhase_castAdd] at hi; exact hi
  · have hi := h (i.addNat n); simp only [canonicalPhase_addNat] at hi; exact hi
  · obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective k
    · simp only [finSumFinEquiv_apply_left, canonicalPhase_castAdd]; exact hq i
    · simp only [finSumFinEquiv_apply_right, natAdd_eq_addNat, canonicalPhase_addNat]; exact hp i
/-- Coordinate formula `{F, H}(u) = ∂_q F ⬝ᵥ ∂_p H - ∂_p F ⬝ᵥ ∂_q H` for the canonical bracket. -/
theorem noncanonicalBracket_canonicalJMatrix (F H : (Fin (n + n) → ℝ) → ℝ)
    (u : Fin (n + n) → ℝ) : noncanonicalBracket (fun _ ↦ canonicalJMatrix n) F H u =
      canonicalPos (grad F u) ⬝ᵥ canonicalMom (grad H u) -
        canonicalMom (grad F u) ⬝ᵥ canonicalPos (grad H u) := by
  rw [noncanonicalBracket_apply, canonicalJMatrix_mulVec, ← canonicalPhase_pos_mom (grad F u),
    dotProduct_canonicalPhase]; simp [dotProduct_neg, sub_eq_add_neg]
/-- Sliced-gradient formula `{F, H}(q, p) = ∇_q F ⬝ᵥ ∇_p H - ∇_p F ⬝ᵥ ∇_q H`. -/
theorem noncanonicalBracket_canonicalJMatrix_phase {F H : (Fin (n + n) → ℝ) → ℝ} {q p : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F (canonicalPhase q p))
    (hH : DifferentiableAt ℝ H (canonicalPhase q p)) :
    noncanonicalBracket (fun _ ↦ canonicalJMatrix n) F H (canonicalPhase q p) =
      grad (fun q' ↦ F (canonicalPhase q' p)) q ⬝ᵥ grad (fun p' ↦ H (canonicalPhase q p')) p -
        grad (fun p' ↦ F (canonicalPhase q p')) p ⬝ᵥ
          grad (fun q' ↦ H (canonicalPhase q' p)) q := by
  rw [noncanonicalBracket_canonicalJMatrix, grad_comp_canonicalPhase_left hF,
    grad_comp_canonicalPhase_right hF, grad_comp_canonicalPhase_left hH,
    grad_comp_canonicalPhase_right hH]
/-- Time evolution `(d/dt) F(u(t)) = {F, H}(u(t))` along any canonical Hamiltonian trajectory. -/
theorem hasDerivAt_comp_canonicalHamiltonianVec {F H : (Fin (n + n) → ℝ) → ℝ}
    {u : ℝ → Fin (n + n) → ℝ} {t : ℝ} (hF : DifferentiableAt ℝ F (u t))
    (hu : HasDerivAt u (noncanonicalHamiltonianVec (fun _ ↦ canonicalJMatrix n) H (u t)) t) :
    HasDerivAt (F ∘ u) (noncanonicalBracket (fun _ ↦ canonicalJMatrix n) F H (u t)) t :=
  hasDerivAt_comp_noncanonicalHamiltonianVec hF hu
/-- The constant block matrix `canonicalJMatrix n` defines a genuine Poisson operator field. -/
theorem isPoissonOperatorField_canonicalJMatrix (n : ℕ) :
    IsPoissonOperatorField (fun _ : Fin (n + n) → ℝ ↦ canonicalJMatrix n) :=
  isPoissonOperatorField_const_of_transpose_eq_neg (canonicalJMatrix_transpose n)
/-- Antisymmetry, linearity, Leibniz rule, and Jacobi identity of the canonical bracket. -/
theorem canonicalBracket_properties (n : ℕ) :
    let PB := noncanonicalBracket (fun _ : Fin (n + n) → ℝ ↦ canonicalJMatrix n)
    (∀ F H u, PB F H u = -PB H F u) ∧
    (∀ (a b : ℝ) F G H u, DifferentiableAt ℝ F u → DifferentiableAt ℝ G u →
      PB (fun v ↦ a * F v + b * G v) H u = a * PB F H u + b * PB G H u) ∧
    (∀ F G H u, DifferentiableAt ℝ F u → DifferentiableAt ℝ G u →
      PB (fun v ↦ F v * G v) H u = F u * PB G H u + G u * PB F H u) ∧
    (∀ F G H, ContDiff ℝ 2 F → ContDiff ℝ 2 G → ContDiff ℝ 2 H → ∀ u,
      PB F (PB G H) u + PB H (PB F G) u + PB G (PB H F) u = 0) := by
  intro PB; have hP := isPoissonOperatorField_canonicalJMatrix n
  refine ⟨hP.1.noncanonicalBracket_swap, fun a b F G H u hF hG ↦ ?_,
    fun F G H u hF hG ↦ ?_, fun F G H hF hG hH u ↦ ?_⟩
  · dsimp only [PB]; rw [noncanonicalBracket_apply, grad_add (hF.const_mul a) (hG.const_mul b),
      grad_const_smul, grad_const_smul, add_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, noncanonicalBracket_apply, noncanonicalBracket_apply]
  · dsimp only [PB]; rw [noncanonicalBracket_mul_left _ hF hG]; ring
  · have hJ := hP.2 F G H hF hG hH u; rw [jacobiator_apply] at hJ; dsimp only [PB]; linarith
/-- Counterexample for `n = 1` (`F u = u 0`, `H u = u 1`): `(canonicalJMatrix 1)⁻¹` yields `-1`,
whereas `{q, p}` equals `+1`. -/
theorem canonicalJMatrix_inv_bracket_counterexample (u : Fin (1 + 1) → ℝ) :
    let F : (Fin (1 + 1) → ℝ) → ℝ := fun v ↦ v 0
    let H : (Fin (1 + 1) → ℝ) → ℝ := fun v ↦ v 1
    let cbr := canonicalPos (grad F u) ⬝ᵥ canonicalMom (grad H u) -
      canonicalMom (grad F u) ⬝ᵥ canonicalPos (grad H u)
    grad F u ⬝ᵥ ((canonicalJMatrix 1)⁻¹ *ᵥ grad H u) = -1 ∧ cbr = 1 ∧
      grad F u ⬝ᵥ ((canonicalJMatrix 1)⁻¹ *ᵥ grad H u) ≠ cbr := by
  dsimp only
  rw [show grad (fun v : Fin (1 + 1) → ℝ ↦ v 0) u = canonicalPhase 1 0 by
      rw [grad_coord]; ext k; fin_cases k <;> rfl,
    show grad (fun v : Fin (1 + 1) → ℝ ↦ v 1) u = canonicalPhase 0 1 by
      rw [grad_coord]; ext k; fin_cases k <;> rfl,
    canonicalJMatrix_inv 1, neg_mulVec, canonicalJMatrix_mulVec_canonicalPhase, dotProduct_neg,
    dotProduct_canonicalPhase, canonicalPos_canonicalPhase, canonicalMom_canonicalPhase,
    canonicalMom_canonicalPhase, canonicalPos_canonicalPhase]; simp [dotProduct]; norm_num
/-- Repaired coordinate canonical bracket and Hamilton ODE using `canonicalJMatrix n`. -/
theorem canonicalJMatrix_repaired_bracket_and_ode (n : ℕ) (F H : (Fin (n + n) → ℝ) → ℝ)
    (u : Fin (n + n) → ℝ) : -(canonicalJMatrix n)⁻¹ = canonicalJMatrix n ∧
      grad F u ⬝ᵥ (canonicalJMatrix n *ᵥ grad H u) =
        canonicalPos (grad F u) ⬝ᵥ canonicalMom (grad H u) -
          canonicalMom (grad F u) ⬝ᵥ canonicalPos (grad H u) ∧
      canonicalJMatrix n *ᵥ grad H u =
        canonicalPhase (canonicalMom (grad H u)) (-canonicalPos (grad H u)) :=
  ⟨by rw [canonicalJMatrix_inv, neg_neg], noncanonicalBracket_canonicalJMatrix F H u,
    canonicalJMatrix_mulVec (grad H u)⟩
/-- Coordinate symplecticity condition `(Dφ(u))ᵀ J (Dφ(u)) = J` on `Fin (n + n) → ℝ`. -/
def IsSymplecticCoordMap (φ : (Fin (n + n) → ℝ) → Fin (n + n) → ℝ) : Prop :=
  ∀ u, (coordJacobianMatrix φ u)ᵀ * canonicalJMatrix n * coordJacobianMatrix φ u =
    canonicalJMatrix n
@[simp, grind =] theorem isSymplecticCoordMap_iff {φ : (Fin (n + n) → ℝ) → Fin (n + n) → ℝ} :
    IsSymplecticCoordMap φ ↔ ∀ u, (coordJacobianMatrix φ u)ᵀ * canonicalJMatrix n *
      coordJacobianMatrix φ u = canonicalJMatrix n := Iff.rfl
private theorem symplecticMatrix_congr_transpose {M : Matrix (Fin (n + n)) (Fin (n + n)) ℝ}
    (h : Mᵀ * canonicalJMatrix n * M = canonicalJMatrix n) :
    M * canonicalJMatrix n * Mᵀ = canonicalJMatrix n := by
  have h1 : (Mᵀ * canonicalJMatrix n) * (M * -canonicalJMatrix n) = 1 := by
    rw [← Matrix.mul_assoc (Mᵀ * canonicalJMatrix n), Matrix.mul_assoc Mᵀ,
      ← Matrix.mul_assoc Mᵀ, h, canonicalJMatrix_mul_neg]
  have h2 := congrArg (· * -canonicalJMatrix n)
    ((Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp h1)
  refine neg_inj.mp (?_ : -(M * canonicalJMatrix n * Mᵀ) = -canonicalJMatrix n)
  calc -(M * canonicalJMatrix n * Mᵀ)
      = (M * -canonicalJMatrix n) * (Mᵀ * canonicalJMatrix n) * -canonicalJMatrix n := by
        rw [← Matrix.mul_one (-(M * canonicalJMatrix n * Mᵀ)), ← canonicalJMatrix_mul_neg n]
        simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
    _ = -canonicalJMatrix n := h2.trans (Matrix.one_mul _)
/-- Explicit Jacobian inverse formula `(Dφ(u))⁻¹ = -J (Dφ(u))ᵀ J` for any symplectic map `φ`. -/
theorem IsSymplecticCoordMap.coordJacobianMatrix_inv {φ : (Fin (n + n) → ℝ) → Fin (n + n) → ℝ}
    (hφ : IsSymplecticCoordMap φ) (u : Fin (n + n) → ℝ) : (coordJacobianMatrix φ u)⁻¹ =
      -canonicalJMatrix n * (coordJacobianMatrix φ u)ᵀ * canonicalJMatrix n :=
  Matrix.inv_eq_left_inv <| by
    rw [Matrix.mul_assoc (-canonicalJMatrix n * _), Matrix.mul_assoc (-canonicalJMatrix n),
      ← Matrix.mul_assoc (coordJacobianMatrix φ u)ᵀ, hφ u, canonicalJMatrix_neg_mul]
/-- A differentiable map `φ` is symplectic iff it is a Poisson map for `canonicalJMatrix n`. -/
theorem isSymplecticCoordMap_iff_isPoissonMap {φ : (Fin (n + n) → ℝ) → Fin (n + n) → ℝ}
    (hφ : Differentiable ℝ φ) : IsSymplecticCoordMap φ ↔
      IsPoissonMap (fun _ ↦ canonicalJMatrix n) (fun _ ↦ canonicalJMatrix n) φ := by
  rw [isSymplecticCoordMap_iff, isPoissonMap_iff_coordJacobianMatrix hφ]
  exact ⟨fun h u ↦ symplecticMatrix_congr_transpose (h u),
    fun h u ↦ Matrix.transpose_transpose (coordJacobianMatrix φ u) ▸
      symplecticMatrix_congr_transpose (M := (coordJacobianMatrix φ u)ᵀ) (by
        simpa only [Matrix.transpose_transpose] using h u)⟩
end CanonicalHamiltonian

section NoncanonicalAndLiePoisson
/-- Under skew-symmetric `B`, `{F, C}_B = 0` for all `F` iff `Dynamics.IsCasimirInvariant B C`. -/
theorem forall_noncanonicalBracket_eq_zero_iff_isCasimirInvariant {n : ℕ}
    {B : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hB : IsSkewSymmetricOperatorField B)
    (C : (Fin n → ℝ) → ℝ) :
    (∀ (F : (Fin n → ℝ) → ℝ) (u : Fin n → ℝ), noncanonicalBracket B F C u = 0) ↔
      IsCasimirInvariant B C :=
  ⟨fun h H u ↦ neg_eq_zero.mp ((hB.noncanonicalBracket_swap H C u).symm.trans (h H u)),
   fun h F u ↦ (hB.noncanonicalBracket_swap F C u).trans (by rw [h F u, neg_zero])⟩
/-- Along any trajectory `u' = B(u) ∇H(u)` of skew-symmetric `B`, differentiable Casimirs confine
`u(t)` to the intersection of their initial level sets. -/
theorem casimir_levelSet_invariant_of_hasDerivAt {n : ℕ}
    {B : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hB : IsSkewSymmetricOperatorField B)
    {H : (Fin n → ℝ) → ℝ} {u : ℝ → Fin n → ℝ}
    (hu : ∀ t : ℝ, HasDerivAt u (noncanonicalHamiltonianVec B H (u t)) t)
    {S : Set ((Fin n → ℝ) → ℝ)} (hCd : ∀ C ∈ S, Differentiable ℝ C)
    (hCas : ∀ C ∈ S, ∀ (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ), noncanonicalBracket B F C x = 0)
    (t : ℝ) : u t ∈ ⋂ C ∈ S, {x : Fin n → ℝ | C x = C (u 0)} :=
  Set.mem_iInter₂.mpr fun C hCS ↦
    ((forall_noncanonicalBracket_eq_zero_iff_isCasimirInvariant hB C).mp
      (hCas C hCS)).eq_of_hasDerivAt (hCd C hCS) hu t
/-- Reduced rigid-body rotational kinetic energy `H(m) = (1/2) (m ⬝ᵥ (I⁻¹ *ᵥ m))`. -/
def rigidBodyMomentumHamiltonian (I : Matrix (Fin 3) (Fin 3) ℝ) (m : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (m ⬝ᵥ (I⁻¹ *ᵥ m))
@[simp, grind =] theorem rigidBodyMomentumHamiltonian_apply (I : Matrix (Fin 3) (Fin 3) ℝ)
    (m : Fin 3 → ℝ) : rigidBodyMomentumHamiltonian I m = (1 / 2 : ℝ) * (m ⬝ᵥ (I⁻¹ *ᵥ m)) := by rfl
/-- Gradient of `rigidBodyMomentumHamiltonian I` for symmetric `I` equals `I⁻¹ *ᵥ m`. -/
theorem grad_rigidBodyMomentumHamiltonian {I : Matrix (Fin 3) (Fin 3) ℝ} (hIsym : Iᵀ = I)
    (m : Fin 3 → ℝ) : grad (rigidBodyMomentumHamiltonian I) m = I⁻¹ *ᵥ m := by
  let A := I⁻¹; have hAsym : Aᵀ = A := by rw [transpose_nonsing_inv, hIsym]
  have hquad : ∀ k : Fin 3, partialDeriv k (fun x : Fin 3 → ℝ ↦ x ⬝ᵥ (A *ᵥ x)) m =
      2 * (A *ᵥ m) k := fun k ↦ by
    have hinner : ∀ i : Fin 3, DifferentiableAt ℝ (fun x : Fin 3 → ℝ ↦ ∑ j, A i j * x j) m :=
      fun i ↦ DifferentiableAt.fun_sum fun j _ ↦ (differentiableAt_apply j m).const_mul (A i j)
    simp only [dotProduct, mulVec]; rw [partialDeriv_finset_sum Finset.univ
      (f := fun i (x : Fin 3 → ℝ) ↦ x i * ∑ j, A i j * x j) k
      (fun i _ ↦ (differentiableAt_apply i m).mul (hinner i))]
    have hstep : ∀ i : Fin 3, partialDeriv k (fun x : Fin 3 → ℝ ↦ x i * ∑ j, A i j * x j) m =
        (if k = i then 1 else 0) * (∑ j, A i j * m j) + m i * A i k := fun i ↦ by
      rw [partialDeriv_mul k (differentiableAt_apply i m) (hinner i), partialDeriv_coord_ite,
        partialDeriv_sum_const_mul (A i) k (fun j ↦ differentiableAt_apply j m)]
      simp only [partialDeriv_coord_ite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    have hAik : ∀ i, A i k = A k i := fun i ↦ by
      simpa only [transpose_apply] using congrFun (congrFun hAsym k) i
    simp only [hstep, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, hAik]
    rw [show (∑ i, m i * A k i) = ∑ i, A k i * m i from
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]; ring
  ext k; rw [grad_apply, show rigidBodyMomentumHamiltonian I =
      fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x)) from rfl, partialDeriv_const_mul, hquad k]; ring
/-- Moving-frame `SO(3)` kinematic reconstruction and equivalence with `IsMatrixEulerSolution`. -/
theorem so3_bodySkewMat_and_euler_iff {I : Matrix (Fin 3) (Fin 3) ℝ}
    {Λ Λ' : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {Ω : ℝ → Fin 3 → ℝ}
    (hSO : ∀ t, Λ t ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hΛ : ∀ t i j, HasDerivAt (fun s ↦ Λ s i j) (Λ' t i j) t)
    (hΩ : ∀ t, Ω t = bodyAngularVel (Λ t) (Λ' t)) :
    (∀ t, bodySkewMat (Λ t) (Λ' t) = crossProductMatrix ℝ (Ω t)) ∧
      ((∀ t, HasDerivAt (fun s ↦ Λ s *ᵥ (I *ᵥ Ω s)) 0 t) ↔ IsMatrixEulerSolution I Ω) :=
  ⟨fun t ↦ hΩ t ▸ (crossProductMatrix_bodyAngularVel
      (Filter.Eventually.of_forall fun s ↦ (mem_orthogonalGroup_iff' _ _).mp (hSO s).1)
      (hΛ t)).symm,
   isMatrixEulerSolution_iff_spatialAngularMomentum_const (fun t ↦ (hSO t).1) hΛ hΩ⟩
/-- Equivalence of `IsMatrixEulerSolution I Ω` with `m' = -(∇H(m) ⨯₃ m)` for `m = I *ᵥ Ω`. -/
theorem isMatrixEulerSolution_iff_momentum_ode {I : Matrix (Fin 3) (Fin 3) ℝ}
    (hIsym : Iᵀ = I) (hIdet : I.det ≠ 0) (Ω : ℝ → Fin 3 → ℝ) :
    IsMatrixEulerSolution I Ω ↔ ∀ t : ℝ, HasDerivAt (fun s ↦ I *ᵥ Ω s)
      (-(grad (rigidBodyMomentumHamiltonian I) (I *ᵥ Ω t) ⨯₃ (I *ᵥ Ω t))) t := by
  have hinv : I⁻¹ * I = 1 := nonsing_inv_mul I (isUnit_iff_ne_zero.mpr hIdet)
  exact forall_congr' fun t ↦ by
    rw [grad_rigidBodyMomentumHamiltonian hIsym, mulVec_mulVec, hinv, one_mulVec]
/-- Rigid-body bracket `{F, H}(m) = -(m ⬝ᵥ (∇F(m) ⨯₃ ∇H(m)))`, ODE, and Poisson property. -/
theorem rigidBody_noncanonicalBracket_and_isPoisson :
    (∀ (F H : (Fin 3 → ℝ) → ℝ) (m : Fin 3 → ℝ),
      noncanonicalBracket (crossProductOperatorField id) F H m =
        -(m ⬝ᵥ (grad F m ⨯₃ grad H m))) ∧
    (∀ (H : (Fin 3 → ℝ) → ℝ) (m : Fin 3 → ℝ),
      noncanonicalHamiltonianVec (crossProductOperatorField id) H m = -(grad H m ⨯₃ m)) ∧
    IsPoissonOperatorField (crossProductOperatorField id) :=
  ⟨fun _ _ _ ↦ by rw [noncanonicalBracket_crossProductOperatorField, crossBracket_apply, id_eq,
      triple_product_permutation, ← cross_anticomm, dotProduct_neg],
   fun _ _ ↦ by rw [noncanonicalHamiltonianVec_crossProductOperatorField,
     crossHamiltonianVec_apply, id_eq, ← cross_anticomm],
   isPoissonOperatorField_rigidBody⟩
section StructureConstants
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {n : ℕ}
/-- Structure constants `C^d_{ac} = (b.repr ⁅b a, b c⁆) d` of Lie algebra `L` in basis `b`. -/
def lieStructureConstants (b : Basis (Fin n) ℝ L) (a c d : Fin n) : ℝ := b.repr ⁅b a, b c⁆ d
@[simp, grind =] theorem lieStructureConstants_apply (b : Module.Basis (Fin n) ℝ L)
    (a c d : Fin n) : lieStructureConstants b a c d = b.repr ⁅b a, b c⁆ d := by rfl
/-- Basis Lie-bracket expansion `⁅b a, b c⁆ = ∑ d, lieStructureConstants b a c d • b d`. -/
theorem lie_basis_eq_sum_lieStructureConstants (b : Module.Basis (Fin n) ℝ L) (a c : Fin n) :
    ⁅b a, b c⁆ = ∑ d : Fin n, lieStructureConstants b a c d • b d := (b.sum_repr ⁅b a, b c⁆).symm
/-- Skew-symmetry `C^d_{ac} = -C^d_{ca}` of Lie algebra structure constants. -/
theorem lieStructureConstants_skew (b : Module.Basis (Fin n) ℝ L) (a c d : Fin n) :
    lieStructureConstants b a c d = -lieStructureConstants b c a d := by
  rw [lieStructureConstants_apply, lieStructureConstants_apply, ← b.coord_apply, ← b.coord_apply,
    ← lie_skew (b a) (b c), map_neg]
omit [LieAlgebra ℝ L] in
private theorem lie_jacobi_three (x y z : L) : ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0 := by
  rw [leibniz_lie x y z, show ⁅y, ⁅z, x⁆⁆ = -⁅y, ⁅x, z⁆⁆ by rw [← lie_skew z x, lie_neg],
    ← lie_skew ⁅x, y⁆ z]; abel
/-- Structure-constant Jacobi identity in basis `b`. -/
theorem lieStructureConstants_jacobi (b : Module.Basis (Fin n) ℝ L) (a c e m : Fin n) :
    (∑ k : Fin n, (lieStructureConstants b a k m * lieStructureConstants b c e k +
      lieStructureConstants b c k m * lieStructureConstants b e a k +
      lieStructureConstants b e k m * lieStructureConstants b a c k)) = 0 := by
  have hexp : ∀ x y z : Fin n, b.coord m ⁅b x, ⁅b y, b z⁆⁆ =
      ∑ k, lieStructureConstants b x k m * lieStructureConstants b y z k := fun x y z ↦ by
    conv_lhs => rw [lie_basis_eq_sum_lieStructureConstants b y z, lie_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [lie_smul, map_smul, smul_eq_mul, mul_comm, b.coord_apply]; rfl
  have hm := congrArg (b.coord m) (lie_jacobi_three (b a) (b c) (b e))
  simp only [map_add, map_zero, hexp, ← Finset.sum_add_distrib] at hm; exact hm

/-- Coordinate `(+)` Lie–Poisson operator matrix `B^+_{ac}(μ) = ∑ d, C^d_{ac} μ_d`. -/
def plusLiePoissonMatrix (b : Module.Basis (Fin n) ℝ L) (μ : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a c ↦ ∑ d, lieStructureConstants b a c d * μ d
@[simp, grind =] theorem plusLiePoissonMatrix_apply (b : Module.Basis (Fin n) ℝ L)
    (μ : Fin n → ℝ) (a c : Fin n) :
    plusLiePoissonMatrix b μ a c = ∑ d : Fin n, lieStructureConstants b a c d * μ d := by rfl
/-- Coordinate `(-)` Lie–Poisson operator matrix `B^-_{ac}(μ) = -B^+_{ac}(μ)`. -/
def minusLiePoissonMatrix (b : Module.Basis (Fin n) ℝ L) (μ : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := -plusLiePoissonMatrix b μ
@[simp, grind =] theorem minusLiePoissonMatrix_apply (b : Module.Basis (Fin n) ℝ L)
    (μ : Fin n → ℝ) (a c : Fin n) :
    minusLiePoissonMatrix b μ a c = -∑ d : Fin n, lieStructureConstants b a c d * μ d := by rfl
/-- Coordinate `(±)` Lie–Poisson equations of motion `μ'_a = ± ∑ c, d, C^d_{ac} μ_d ∂_c H`. -/
theorem noncanonicalHamiltonianVec_liePoissonMatrix (b : Module.Basis (Fin n) ℝ L)
    (H : (Fin n → ℝ) → ℝ) (μ : Fin n → ℝ) (a : Fin n) :
    noncanonicalHamiltonianVec (plusLiePoissonMatrix b) H μ a =
        ∑ c, ∑ d, lieStructureConstants b a c d * μ d * partialDeriv c H μ ∧
      noncanonicalHamiltonianVec (minusLiePoissonMatrix b) H μ a =
        -∑ c, ∑ d, lieStructureConstants b a c d * μ d * partialDeriv c H μ :=
  ⟨by simp only [noncanonicalHamiltonianVec_apply, Matrix.mulVec, dotProduct,
      plusLiePoissonMatrix_apply, grad_apply, Finset.sum_mul],
   by simp only [noncanonicalHamiltonianVec_apply, Matrix.mulVec, dotProduct,
      minusLiePoissonMatrix_apply, grad_apply, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]⟩
/-- Pointwise skew-symmetry of `plusLiePoissonMatrix b`. -/
theorem isSkewSymmetricOperatorField_plusLiePoissonMatrix (b : Module.Basis (Fin n) ℝ L) :
    IsSkewSymmetricOperatorField (plusLiePoissonMatrix b) := fun μ ↦ by
  ext a c; simp only [Matrix.transpose_apply, Matrix.neg_apply, plusLiePoissonMatrix_apply,
    lieStructureConstants_skew b c a, neg_mul, Finset.sum_neg_distrib]
/-- Pointwise skew-symmetry of `minusLiePoissonMatrix b`. -/
theorem isSkewSymmetricOperatorField_minusLiePoissonMatrix (b : Module.Basis (Fin n) ℝ L) :
    IsSkewSymmetricOperatorField (minusLiePoissonMatrix b) := fun μ ↦ by
  rw [minusLiePoissonMatrix, Matrix.transpose_neg,
    isSkewSymmetricOperatorField_plusLiePoissonMatrix b μ, neg_neg]
private theorem partialDeriv_plusLiePoissonMatrix_entry (b : Module.Basis (Fin n) ℝ L)
    (i j k : Fin n) (μ : Fin n → ℝ) :
    partialDeriv k (fun ν ↦ plusLiePoissonMatrix b ν i j) μ = lieStructureConstants b i j k := by
  rw [show (fun ν ↦ plusLiePoissonMatrix b ν i j) =
      fun ν : Fin n → ℝ ↦ ∑ d, lieStructureConstants b i j d * ν d from rfl,
    partialDeriv_sum_const_mul (lieStructureConstants b i j) k fun d ↦ differentiableAt_apply d μ]
  simp only [partialDeriv_coord_ite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- `plusLiePoissonMatrix b` is a genuine Poisson operator field on `Fin n → ℝ`. -/
theorem isPoissonOperatorField_plusLiePoissonMatrix (b : Module.Basis (Fin n) ℝ L) :
    IsPoissonOperatorField (plusLiePoissonMatrix b) := by
  refine ⟨isSkewSymmetricOperatorField_plusLiePoissonMatrix b, fun f g h hf hg hh μ ↦ ?_⟩
  let A := plusLiePoissonMatrix b μ
  let vec (p : Fin n → ℝ) : L := ∑ i, p i • b i
  let covec : L →ₗ[ℝ] ℝ := ∑ d, μ d • b.coord d
  have hgrad : ∀ (v w : (Fin n → ℝ) → ℝ), ContDiff ℝ 2 v → ContDiff ℝ 2 w →
      grad (noncanonicalBracket (plusLiePoissonMatrix b) v w) μ =
        (fun k ↦ b.coord k ⁅vec (grad v μ), vec (grad w μ)⁆) +
          grad (noncanonicalBracket (fun _ ↦ A) v w) μ := fun v w hv hw ↦ by
    ext k; rw [grad_apply, Pi.add_apply, grad_apply]
    have hfn : ∀ B : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ, noncanonicalBracket B v w =
        fun ν ↦ ∑ i, ∑ j, B ν i j * (partialDeriv i v ν * partialDeriv j w ν) := fun B ↦
      funext fun ν ↦ by
        simp only [noncanonicalBracket_apply, dotProduct, mulVec, grad_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hB : ∀ i j, DifferentiableAt ℝ (fun ν ↦ plusLiePoissonMatrix b ν i j) μ := fun i j ↦
      DifferentiableAt.fun_sum (u := Finset.univ) (A := fun d (ν : Fin n → ℝ) ↦
        lieStructureConstants b i j d * ν d) fun d _ ↦ (differentiableAt_apply d μ).const_mul _
    have hvw : ∀ i j, DifferentiableAt ℝ (fun ν ↦ partialDeriv i v ν * partialDeriv j w ν) μ :=
      fun i j ↦ (differentiableAt_partialDeriv hv.contDiffAt i).fun_mul
        (differentiableAt_partialDeriv hw.contDiffAt j)
    rw [hfn (plusLiePoissonMatrix b), hfn (fun _ ↦ A), show b.coord k ⁅vec (grad v μ),
        vec (grad w μ)⁆ = ∑ i, ∑ j, lieStructureConstants b i j k *
        (partialDeriv i v μ * partialDeriv j w μ) by
      dsimp only [vec]; rw [sum_lie, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [lie_sum, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_lie, lie_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, b.coord_apply,
        ← lieStructureConstants_apply, grad_apply, grad_apply]; ring,
      partialDeriv_finset_sum Finset.univ (f := fun i ν ↦ ∑ j, plusLiePoissonMatrix b ν i j *
        (partialDeriv i v ν * partialDeriv j w ν)) k
        (fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ (hB i j).fun_mul (hvw i j)),
      partialDeriv_finset_sum Finset.univ (f := fun i ν ↦ ∑ j, A i j *
        (partialDeriv i v ν * partialDeriv j w ν)) k
        (fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦ (hvw i j).const_mul (A i j)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partialDeriv_finset_sum Finset.univ (f := fun j ν ↦ plusLiePoissonMatrix b ν i j *
        (partialDeriv i v ν * partialDeriv j w ν)) k (fun j _ ↦ (hB i j).fun_mul (hvw i j)),
      partialDeriv_sum_const_mul (A i) k (hvw i), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [partialDeriv_mul k (hB i j) (hvw i j), partialDeriv_plusLiePoissonMatrix_entry]
  have hpair : ∀ (p : Fin n → ℝ) (η : L),
      p ⬝ᵥ (A *ᵥ fun k ↦ b.coord k η) = covec ⁅vec p, η⁆ := fun p η ↦ by
    rw [show covec ⁅vec p, η⁆ =
        ∑ i, p i * ∑ j, (∑ d, lieStructureConstants b i j d * μ d) * b.coord j η by
      dsimp only [vec]; rw [sum_lie, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_lie, map_smul, smul_eq_mul]; congr 1
      conv_lhs => rw [← b.sum_repr η, lie_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [lie_smul, map_smul, smul_eq_mul,
        b.coord_apply, mul_comm]; congr 1
      simp only [covec, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, b.coord_apply,
        lieStructureConstants_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _,
      dotProduct]; simp only [mulVec, dotProduct, A, plusLiePoissonMatrix_apply]
  have hexp : ∀ u v w : (Fin n → ℝ) → ℝ, ContDiff ℝ 2 v → ContDiff ℝ 2 w →
      noncanonicalBracket (plusLiePoissonMatrix b) u
        (noncanonicalBracket (plusLiePoissonMatrix b) v w) μ =
      covec ⁅vec (grad u μ), ⁅vec (grad v μ), vec (grad w μ)⁆⁆ +
        noncanonicalBracket (fun _ ↦ A) u (noncanonicalBracket (fun _ ↦ A) v w) μ := fun u v w hv
    hw ↦ by rw [noncanonicalBracket_apply, hgrad v w hv hw, mulVec_add, dotProduct_add,
      hpair, noncanonicalBracket_apply]
  have hconst := satisfiesJacobiIdentity_const_of_transpose_eq_neg
    (isSkewSymmetricOperatorField_plusLiePoissonMatrix b μ) f g h hf hg hh μ
  have hlie : covec ⁅vec (grad f μ), ⁅vec (grad g μ), vec (grad h μ)⁆⁆ +
      covec ⁅vec (grad g μ), ⁅vec (grad h μ), vec (grad f μ)⁆⁆ +
      covec ⁅vec (grad h μ), ⁅vec (grad f μ), vec (grad g μ)⁆⁆ = 0 := by
    rw [← map_add, ← map_add, lie_jacobi_three, map_zero]
  rw [jacobiator_apply, hexp f g h hg hh, hexp g h f hh hf, hexp h f g hf hg]
  rw [jacobiator_apply] at hconst; linarith
/-- `minusLiePoissonMatrix b` is also a genuine Poisson operator field (`B^- = -B^+`). -/
theorem isPoissonOperatorField_minusLiePoissonMatrix (b : Module.Basis (Fin n) ℝ L) :
    IsPoissonOperatorField (minusLiePoissonMatrix b) := by
  refine ⟨isSkewSymmetricOperatorField_minusLiePoissonMatrix b, fun f g h hf hg hh μ ↦ ?_⟩
  have hneg : ∀ u v : (Fin n → ℝ) → ℝ, noncanonicalBracket (minusLiePoissonMatrix b) u v =
      fun x ↦ -noncanonicalBracket (plusLiePoissonMatrix b) u v x := fun u v ↦ funext fun x ↦ by
    rw [noncanonicalBracket_apply, minusLiePoissonMatrix, neg_mulVec, dotProduct_neg,
      noncanonicalBracket_apply]
  have hnest : ∀ u v w : (Fin n → ℝ) → ℝ, noncanonicalBracket (minusLiePoissonMatrix b) u
        (noncanonicalBracket (minusLiePoissonMatrix b) v w) μ =
      noncanonicalBracket (plusLiePoissonMatrix b) u
        (noncanonicalBracket (plusLiePoissonMatrix b) v w) μ := fun u v w ↦ by
    rw [hneg v w, hneg u _]; dsimp only; rw [noncanonicalBracket_apply, grad_neg,
      mulVec_neg, dotProduct_neg, neg_neg, ← noncanonicalBracket_apply]
  rw [jacobiator_apply, hnest f g h, hnest g h f, hnest h f g, ← jacobiator_apply]
  exact (isPoissonOperatorField_plusLiePoissonMatrix b).2 f g h hf hg hh μ
section IntrinsicBridge
variable [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
  [FiniteDimensional ℝ L]
/-- Continuous linear equivalence `(Fin n → ℝ) ≃L[ℝ] StrongDual ℝ L` induced by basis `b`. -/
def lieDualCoordCLE (b : Module.Basis (Fin n) ℝ L) : (Fin n → ℝ) ≃L[ℝ] StrongDual ℝ L :=
  let _ : IsNormableSpace ℝ L := isNormableSpace_of_finiteDimensional
  let fwd : (Fin n → ℝ) →ₗ[ℝ] StrongDual ℝ L :=
    { toFun := fun μ ↦ (∑ a : Fin n, μ a • b.coord a).toContinuousLinearMap
      map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp [mul_smul, Finset.smul_sum] }
  let invCLM : StrongDual ℝ L →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun a : Fin n ↦ ContinuousLinearMap.apply ℝ ℝ (b a)
  { toLinearEquiv := LinearEquiv.ofLinearMap fwd invCLM.toLinearMap
      (LinearMap.ext fun ν ↦ ContinuousLinearMap.ext fun ξ ↦ by
        dsimp [fwd, invCLM]; conv_rhs => rw [← b.sum_repr ξ, map_sum]
        simp [b.coord_apply, mul_comm])
      (LinearMap.ext fun μ ↦ funext fun a ↦ by
        dsimp [fwd, invCLM]; simp [b.coord_apply, b.repr_self, Finsupp.single_apply])
    continuous_toFun := fwd.continuous_of_finiteDimensional
    continuous_invFun := invCLM.continuous }
@[simp] theorem lieDualCoordCLE_apply (b : Module.Basis (Fin n) ℝ L) (μ : Fin n → ℝ) :
    lieDualCoordCLE b μ = (∑ a : Fin n, μ a • b.coord a).toContinuousLinearMap := by rfl
@[simp] theorem lieDualCoordCLE_symm_apply (b : Module.Basis (Fin n) ℝ L)
    (ν : StrongDual ℝ L) (a : Fin n) : (lieDualCoordCLE b).symm ν a = ν (b a) := by rfl
private theorem hasFDerivAt_comp_lieDualCoordCLE (b : Module.Basis (Fin n) ℝ L)
    {f : StrongDual ℝ L → ℝ} {μ : Fin n → ℝ} (hf : DifferentiableAt ℝ f (lieDualCoordCLE b μ)) :
    HasFDerivAt (f ∘ lieDualCoordCLE b)
      ((fderiv ℝ f (lieDualCoordCLE b μ)).comp (lieDualCoordCLE b).toContinuousLinearMap) μ := by
  let _ : IsNormableSpace ℝ L := isNormableSpace_of_finiteDimensional
  let e := lieDualCoordCLE b; have _ : Module.Finite ℝ (StrongDual ℝ L) := Module.Finite.equiv e.1
  let _ : IsNormableSpace ℝ (StrongDual ℝ L) := isNormableSpace_of_finiteDimensional
  set Φ : (Fin n → ℝ) →L[ℝ] StrongDual ℝ L := e.toContinuousLinearMap
  have hg := hf.hasFDerivAt; have hΦ := Φ.hasFDerivAt (x := μ); set g' := fderiv ℝ f (Φ μ)
  change HasFDerivAt (f ∘ Φ) (g'.comp Φ) μ; refine HasFDerivAtFilter.of_isLittleOTVS ?_
  rw [show (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (f ∘ Φ) p.1 - (f ∘ Φ) p.2 -
      (g'.comp Φ) (p.1 - p.2)) = fun p ↦ f (Φ p.1) - f (Φ p.2) - g' (Φ p.1 - Φ p.2) by
    ext p; simp [map_sub]]
  exact ((HasFDerivAtFilter.isLittleOTVS hg).comp_tendsto
    (hΦ.continuousAt.tendsto.prodMap (tendsto_pure_pure Φ μ))).trans_isBigOTVS
    (HasFDerivAtFilter.isBigOTVS_sub hΦ)
/-- Coordinate expansion of `dualFunctionalDeriv f (lieDualCoordCLE b μ)` along basis `b`. -/
theorem dualFunctionalDeriv_at_lieDualCoordCLE (b : Module.Basis (Fin n) ℝ L)
    {f : StrongDual ℝ L → ℝ} {μ : Fin n → ℝ} (hf : DifferentiableAt ℝ f (lieDualCoordCLE b μ)) :
    dualFunctionalDeriv f (lieDualCoordCLE b μ) =
      ∑ a : Fin n, partialDeriv a (f ∘ lieDualCoordCLE b) μ • b a := by
  apply b.repr.injective; ext a; rw [← b.coord_apply, ← b.coord_apply, map_sum,
    show (∑ k, b.coord a (partialDeriv k (f ∘ lieDualCoordCLE b) μ • b k)) =
      partialDeriv a (f ∘ lieDualCoordCLE b) μ by
      simp [b.coord_apply, b.repr_self, Finsupp.single_apply],
    partialDeriv_apply, (hasFDerivAt_comp_lieDualCoordCLE b hf).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ← apply_dualFunctionalDeriv,
    show lieDualCoordCLE b (Pi.single a 1) = (b.coord a).toContinuousLinearMap by
      ext ξ; simp [lieDualCoordCLE_apply, Pi.single_apply],
    LinearMap.coe_toContinuousLinearMap']
/-- Pulling back `plusLiePoissonBracket` along `lieDualCoordCLE` gives `plusLiePoissonMatrix`. -/
theorem noncanonicalBracket_plusLiePoissonMatrix_eq_intrinsic (b : Module.Basis (Fin n) ℝ L)
    {f h : StrongDual ℝ L → ℝ} {μ : Fin n → ℝ} (hf : DifferentiableAt ℝ f (lieDualCoordCLE b μ))
    (hh : DifferentiableAt ℝ h (lieDualCoordCLE b μ)) :
    noncanonicalBracket (plusLiePoissonMatrix b) (f ∘ lieDualCoordCLE b)
        (h ∘ lieDualCoordCLE b) μ = plusLiePoissonBracket f h (lieDualCoordCLE b μ) := by
  rw [plusLiePoissonBracket_apply, dualFunctionalDeriv_at_lieDualCoordCLE b hf,
    dualFunctionalDeriv_at_lieDualCoordCLE b hh, sum_lie]
  simp only [lie_sum, smul_lie, lie_smul, map_sum, map_smul, smul_eq_mul,
    noncanonicalBracket_apply, dotProduct, Matrix.mulVec, plusLiePoissonMatrix_apply, grad_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl
    fun c _ ↦ ?_; rw [show (lieDualCoordCLE b μ) ⁅b a, b c⁆ =
      ∑ d, lieStructureConstants b a c d * μ d by
    rw [lieDualCoordCLE_apply, LinearMap.coe_toContinuousLinearMap']
    simp [b.coord_apply, lieStructureConstants_apply, mul_comm]]; ring
/-- Pulling back `minusLiePoissonBracket` via `lieDualCoordCLE` gives `minusLiePoissonMatrix`. -/
theorem noncanonicalBracket_minusLiePoissonMatrix_eq_intrinsic (b : Module.Basis (Fin n) ℝ L)
    {f h : StrongDual ℝ L → ℝ} {μ : Fin n → ℝ} (hf : DifferentiableAt ℝ f (lieDualCoordCLE b μ))
    (hh : DifferentiableAt ℝ h (lieDualCoordCLE b μ)) :
    noncanonicalBracket (minusLiePoissonMatrix b) (f ∘ lieDualCoordCLE b)
        (h ∘ lieDualCoordCLE b) μ = minusLiePoissonBracket f h (lieDualCoordCLE b μ) := by
  rw [noncanonicalBracket_apply, minusLiePoissonMatrix, Matrix.neg_mulVec, dotProduct_neg,
    ← noncanonicalBracket_apply, noncanonicalBracket_plusLiePoissonMatrix_eq_intrinsic b hf hh,
    minusLiePoissonBracket_eq_neg_plusLiePoissonBracket]
end IntrinsicBridge
end StructureConstants
end NoncanonicalAndLiePoisson

section SmoothPoissonFlows
/-- Smooth map `f` is a Poisson map iff `(B₂ F G) ∘ f = B₁ (F ∘ f) (G ∘ f)`. -/
theorem isPoissonSmoothMap_iff_bracket_comp {E₁ H₁ P₁ E₂ H₂ P₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace P₁] [ChartedSpace H₁ P₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace P₂] [ChartedSpace H₂ P₂]
    (B₁ : C^∞⟮I₁, P₁; ℝ⟯ →ₗ[ℝ] C^∞⟮I₁, P₁; ℝ⟯ →ₗ[ℝ] C^∞⟮I₁, P₁; ℝ⟯)
    (B₂ : C^∞⟮I₂, P₂; ℝ⟯ →ₗ[ℝ] C^∞⟮I₂, P₂; ℝ⟯ →ₗ[ℝ] C^∞⟮I₂, P₂; ℝ⟯)
    (f : C^∞⟮I₁, P₁; I₂, P₂⟯) : LinearMap.IsPoissonSmoothMap B₂ B₁ f ↔
      ∀ F G : C^∞⟮I₂, P₂; ℝ⟯, (B₂ F G).comp f = B₁ (F.comp f) (G.comp f) :=
  (LinearMap.isPoissonSmoothMap_iff B₂ B₁ f).trans <| forall₂_congr fun _ _ ↦ eq_comm
/-- Complete smooth Hamiltonian flows solve the Hamiltonian ODE, preserve Casimirs, and preserve
Poisson brackets (`B (F ∘ φ_t) (G ∘ φ_t) = (B F G) ∘ φ_t`) at every time `t`. -/
theorem hamiltonianFlow_solves_and_preserves_bracket
    {E H_m P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H_m] {I : ModelWithCorners ℝ E H_m} [TopologicalSpace P]
    [ChartedSpace H_m P] [IsManifold I ∞ P] [T2Space P] [BoundarylessManifold I P]
    {B : C^∞⟮I, P; ℝ⟯ →ₗ[ℝ] C^∞⟮I, P; ℝ⟯ →ₗ[ℝ] C^∞⟮I, P; ℝ⟯} (hB : B.IsPoissonBracket)
    (H : C^∞⟮I, P; ℝ⟯) (hc : IsCompleteVectorField (hB.hamiltonianVectorField H)) :
    let φ := hB.hamiltonianFlowMap H hc
    (∀ u₀ : P, φ 0 u₀ = u₀ ∧ IsMIntegralCurve (fun t ↦ φ t u₀) (hB.hamiltonianVectorField H)) ∧
    (∀ t : ℝ, LinearMap.IsPoissonSmoothMap B B (φ t)) ∧
    (∀ (t : ℝ) (F G : C^∞⟮I, P; ℝ⟯), B (F.comp (φ t)) (G.comp (φ t)) = (B F G).comp (φ t)) ∧
    (∀ (t : ℝ) {C : C^∞⟮I, P; ℝ⟯}, C ∈ hB.poissonCenter → C.comp (φ t) = C) :=
  ⟨fun u₀ ↦ ⟨by rw [hB.hamiltonianFlowMap_zero]; rfl,
     hB.isMIntegralCurve_hamiltonianFlowMap H hc u₀⟩,
   fun t ↦ hB.isPoissonSmoothMap_hamiltonianFlowMap H hc t,
   fun t F G ↦ hB.poissonBracket_comp_hamiltonianFlowMap H hc F G t,
   fun t _ hC ↦ hB.comp_hamiltonianFlowMap_of_mem_poissonCenter H hc hC t⟩
/-- Complete Hamiltonian flows on a smooth symplectic manifold `(M, σ)` are smooth Poisson maps
preserving `σ.poissonBracket` at every time `t`. -/
theorem symplecticHamiltonianFlow_isPoissonSmoothMap
    {E H_m M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H_m] {I : ModelWithCorners ℝ E H_m} [TopologicalSpace M]
    [ChartedSpace H_m M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
    (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic) (H : C^∞⟮I, M; ℝ⟯)
    (hc : IsCompleteVectorField
      ((SmoothTwoForm.isPoissonBracket_symplecticPoissonBracket σ hσ.isClosed
        hσ.isNondegenerate).hamiltonianVectorField H)) (t : ℝ) :
    let B := SmoothTwoForm.symplecticPoissonBracket σ hσ.isNondegenerate
    let hB := SmoothTwoForm.isPoissonBracket_symplecticPoissonBracket σ hσ.isClosed
      hσ.isNondegenerate
    let φ := hB.hamiltonianFlowMap H hc t
    LinearMap.IsPoissonSmoothMap B B φ ∧ ∀ (F G : C^∞⟮I, M; ℝ⟯) (u₀ : M),
      σ.poissonBracket (F.comp φ) (G.comp φ) u₀ = σ.poissonBracket F G (φ u₀) := by
  intro B hB φ; refine ⟨hB.isPoissonSmoothMap_hamiltonianFlowMap H hc t, fun F G u₀ ↦ ?_⟩
  simpa only [B, φ, SmoothTwoForm.symplecticPoissonBracket_apply, ContMDiffMap.comp_apply] using
    congrArg (· u₀) (hB.poissonBracket_comp_hamiltonianFlowMap H hc F G t)
end SmoothPoissonFlows

end Papers.arxiv_2308_15349
