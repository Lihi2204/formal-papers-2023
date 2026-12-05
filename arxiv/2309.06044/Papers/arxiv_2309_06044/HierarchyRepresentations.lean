module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiğit Can Acar, Lorena Acevedo, Şengül
   Kuru, "Unusual isospectral factorizations of shape invariant Hamiltonians with Scarf II
   potential", arXiv:2309.06044, https://arxiv.org/abs/2309.06044v2, DOI:
   https://doi.org/10.1088/1402-4896/ad081c. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06044.LeftHierarchy
public import Papers.arxiv_2309_06044.RealForms

/-!
# Scarf II Hierarchy Representations, Ladder Representations, and Mirror Duality

Formalization of the `HierarchySpace` eigenstate representations, lowest-bounded ($\nu = \beta/2$)
and upper-bounded ($\nu = -\tilde{\beta}/2$) $\mathfrak{su}(1,1)$ ladder representations, and
mirror duality of Sections 3.1–3.3 of Acar, Acevedo, and Kuru (`arXiv:2309.06044v2`).

## Main declarations

* **Hamiltonian potential-algebra commutation**: `lie_hierarchyHamiltonian_realGenPlus`,
  `lie_hierarchyHamiltonian_realGenMinus`, `lie_hierarchyHamiltonian_realGenZero`,
  `lie_hierarchyHamiltonian_complexGenPlus`, `lie_hierarchyHamiltonian_complexGenMinus`,
  `lie_hierarchyHamiltonian_complexGenZero`,
  `lie_hierarchyHamiltonian_eq_zero_of_mem_totalPotentialLieAlg`.
* **Sector eigenstates & lowest-bounded $\nu = \beta/2$ representation**: `hierarchyEigenstate`,
  `hierarchyEigenstate_def`, `hierarchyEigenstate_ne_zero`,
  `hierarchyHamiltonian_hierarchyEigenstate`, `realGenZero_hierarchyEigenstate`,
  `realGenMinus_hierarchyEigenstate_zero`, `realGenMinus_hierarchyEigenstate_succ`,
  `realGenPlus_hierarchyEigenstate`, `complexGenZero_hierarchyEigenstate`,
  `complexGenMinus_hierarchyEigenstate`, `complexGenPlus_hierarchyEigenstate`,
  `realCasimir_hierarchyEigenstate`, `complexCasimir_hierarchyEigenstate`,
  `realCasimir_hierarchyEigenstate_eq_eigenvalue`, `realGenZero_lowestLadder`,
  `hierarchyHamiltonian_lowestLadder`, `realCasimir_lowestLadder`, `complexCasimir_lowestLadder`,
  `lowestLadder_ne_zero_and_regular`.
* **Upper-bounded $\nu = -\tilde{\beta}/2$ representation & mirror duality**:
  `hierarchyLeftEigenstate`, `hierarchyLeftEigenstate_def`, `hierarchyLeftEigenstate_ne_zero`,
  `realGenPlus_hierarchyLeftEigenstate_zero`, `realGenPlus_hierarchyLeftEigenstate_succ`,
  `hierarchyHamiltonian_hierarchyLeftEigenstate`, `realGenPlus_upperLadder`,
  `realGenMinus_upperLadder`, `realGenZero_upperLadder`, `hierarchyHamiltonian_upperLadder`,
  `realCasimir_upperLadder`, `complexCasimir_upperLadder`, `upperLadder_ne_zero_and_regular`,
  `mirror_ladder_eigenvalues_eq`.

## Source correspondence

- `scarf2_arxiv_23v2.tex`, `\label{cas2b}` (lines 365–395): generator actions on
  eigenstates, Hamiltonian commuting with potential algebra, and lowest-bounded $\nu = \beta/2$
  representation (`hierarchyEigenstate`,
  `lie_hierarchyHamiltonian_eq_zero_of_mem_totalPotentialLieAlg`, `realCasimir_lowestLadder`).
- `\label{cas3}` (lines 397–407): upper-bounded $\nu = -\tilde{\beta}/2$ representation and mirror
  duality (`hierarchyLeftEigenstate`, `realGenPlus_hierarchyLeftEigenstate_zero`,
  `realGenPlus_upperLadder`, `realGenMinus_upperLadder`, `mirror_ladder_eigenvalues_eq`).

## Formalization Notes

None (see `ComplexPotentialAlgebra.lean` for Section 3.2 errata).
-/

public section

open MeasureTheory
open scoped DirectSum

namespace Papers.arxiv_2309_06044

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Commutation of `hierarchyHamiltonian` with the 6D Potential Algebra -/

/-- The bigraded Hamiltonian `hierarchyHamiltonian` commutes with `realGenPlus`. -/
theorem lie_hierarchyHamiltonian_realGenPlus : ⁅hierarchyHamiltonian, realGenPlus⁆ = 0 :=
  hierarchyEnd_ext fun α β f ↦ by
    change hierarchyHamiltonian (realGenPlus (hierarchySector α β f)) -
      realGenPlus (hierarchyHamiltonian (hierarchySector α β f)) = 0
    simp only [realGenPlus_hierarchySector, hierarchyHamiltonian_hierarchySector, map_smul,
      sub_eq_zero]
    congr 2
    have hint := LinearMap.congr_fun (realShiftPlus_mul_scarfHamiltonian α (β + 2)) f
    rw [show β + 2 - 2 = β by ring, mul_apply_eq_comp, mul_apply_eq_comp] at hint
    exact hint.symm

/-- The bigraded Hamiltonian `hierarchyHamiltonian` commutes with `realGenMinus`. -/
theorem lie_hierarchyHamiltonian_realGenMinus : ⁅hierarchyHamiltonian, realGenMinus⁆ = 0 :=
  hierarchyEnd_ext fun α β f ↦ by
    change hierarchyHamiltonian (realGenMinus (hierarchySector α β f)) -
      realGenMinus (hierarchyHamiltonian (hierarchySector α β f)) = 0
    simp only [realGenMinus_hierarchySector, hierarchyHamiltonian_hierarchySector, map_smul,
      sub_eq_zero]
    congr 2
    have hint := LinearMap.congr_fun (realShiftMinus_mul_scarfHamiltonian α β) f
    rw [mul_apply_eq_comp, mul_apply_eq_comp] at hint
    exact hint.symm

/-- The bigraded Hamiltonian `hierarchyHamiltonian` commutes with `realGenZero`. -/
theorem lie_hierarchyHamiltonian_realGenZero : ⁅hierarchyHamiltonian, realGenZero⁆ = 0 :=
  hierarchyEnd_ext fun α β f ↦ by
    change hierarchyHamiltonian (realGenZero (hierarchySector α β f)) -
      realGenZero (hierarchyHamiltonian (hierarchySector α β f)) = 0
    simp only [realGenZero_hierarchySector, hierarchyHamiltonian_hierarchySector, map_smul,
      sub_self]

/-- The bigraded Hamiltonian `hierarchyHamiltonian` commutes with `complexGenPlus`. -/
theorem lie_hierarchyHamiltonian_complexGenPlus : ⁅hierarchyHamiltonian, complexGenPlus⁆ = 0 :=
  hierarchyEnd_ext fun α β f ↦ by
    change hierarchyHamiltonian (complexGenPlus (hierarchySector α β f)) -
      complexGenPlus (hierarchyHamiltonian (hierarchySector α β f)) = 0
    simp only [complexGenPlus_hierarchySector, hierarchyHamiltonian_hierarchySector, map_smul,
      sub_eq_zero]
    congr 2
    have hint :=
      LinearMap.congr_fun (complexShiftPlus_mul_scarfHamiltonian (α + 2 * Complex.I) β) f
    rw [show α + 2 * Complex.I - 2 * Complex.I = α by ring, mul_apply_eq_comp,
      mul_apply_eq_comp] at hint
    exact hint.symm

/-- The bigraded Hamiltonian `hierarchyHamiltonian` commutes with `complexGenMinus`. -/
theorem lie_hierarchyHamiltonian_complexGenMinus : ⁅hierarchyHamiltonian, complexGenMinus⁆ = 0 :=
  hierarchyEnd_ext fun α β f ↦ by
    change hierarchyHamiltonian (complexGenMinus (hierarchySector α β f)) -
      complexGenMinus (hierarchyHamiltonian (hierarchySector α β f)) = 0
    simp only [complexGenMinus_hierarchySector, hierarchyHamiltonian_hierarchySector, map_smul,
      sub_eq_zero]
    congr 2
    have hint := LinearMap.congr_fun (complexShiftMinus_mul_scarfHamiltonian α β) f
    rw [mul_apply_eq_comp, mul_apply_eq_comp] at hint
    exact hint.symm

/-- The bigraded Hamiltonian `hierarchyHamiltonian` commutes with `complexGenZero`. -/
theorem lie_hierarchyHamiltonian_complexGenZero : ⁅hierarchyHamiltonian, complexGenZero⁆ = 0 :=
  hierarchyEnd_ext fun α β f ↦ by
    change hierarchyHamiltonian (complexGenZero (hierarchySector α β f)) -
      complexGenZero (hierarchyHamiltonian (hierarchySector α β f)) = 0
    simp only [complexGenZero_hierarchySector, hierarchyHamiltonian_hierarchySector, map_smul,
      sub_self]

private lemma end_lie_smul_comm {T : Module.End ℂ HierarchySpace} (c : ℂ)
    (hT : ⁅hierarchyHamiltonian, T⁆ = 0) : ⁅hierarchyHamiltonian, c • T⁆ = 0 := by
  change hierarchyHamiltonian * (c • T) - (c • T) * hierarchyHamiltonian = 0
  change hierarchyHamiltonian * T - T * hierarchyHamiltonian = 0 at hT
  have hT' : hierarchyHamiltonian * T = T * hierarchyHamiltonian := sub_eq_zero.mp hT
  rw [mul_smul_comm, smul_mul_assoc, hT', sub_self]

private lemma end_lie_add {x a b : Module.End ℂ HierarchySpace}
    (ha : ⁅x, a⁆ = 0) (hb : ⁅x, b⁆ = 0) : ⁅x, a + b⁆ = 0 := by
  change x * a - a * x = 0 at ha
  change x * b - b * x = 0 at hb
  change x * (a + b) - (a + b) * x = 0
  rw [mul_add, add_mul, sub_eq_zero.mp ha, sub_eq_zero.mp hb, sub_self]

private lemma end_lie_sub {x a b : Module.End ℂ HierarchySpace}
    (ha : ⁅x, a⁆ = 0) (hb : ⁅x, b⁆ = 0) : ⁅x, a - b⁆ = 0 := by
  change x * a - a * x = 0 at ha
  change x * b - b * x = 0 at hb
  change x * (a - b) - (a - b) * x = 0
  rw [mul_sub, sub_mul, sub_eq_zero.mp ha, sub_eq_zero.mp hb, sub_self]

private lemma end_lie_comm_zero {x a b : Module.End ℂ HierarchySpace}
    (ha : ⁅x, a⁆ = 0) (hb : ⁅x, b⁆ = 0) : ⁅x, ⁅a, b⁆⁆ = 0 := by
  change x * a - a * x = 0 at ha
  change x * b - b * x = 0 at hb
  change x * (a * b - b * a) - (a * b - b * a) * x = 0
  have hxa : x * a = a * x := sub_eq_zero.mp ha
  have hxb : x * b = b * x := sub_eq_zero.mp hb
  rw [mul_sub, sub_mul, ← mul_assoc, hxa, mul_assoc a x b, hxb, ← mul_assoc a b x,
    ← mul_assoc x b a, hxb, mul_assoc b x a, hxa, ← mul_assoc b a x, sub_self]

/-- Every element of the 6-dimensional $\mathfrak{su}(1,1) \oplus \mathfrak{su}(1,1)$ potential
algebra `totalPotentialLieAlg` commutes with `hierarchyHamiltonian`. -/
theorem lie_hierarchyHamiltonian_eq_zero_of_mem_totalPotentialLieAlg
    {X : Module.End ℂ HierarchySpace} (hX : X ∈ totalPotentialLieAlg) :
    ⁅hierarchyHamiltonian, X⁆ = 0 := by
  rw [totalPotentialLieAlg_eq_lieSpan] at hX
  induction hX using LieSubalgebra.lieSpan_induction with
  | mem u hu =>
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [realSu11K0_def]
      exact end_lie_smul_comm _ lie_hierarchyHamiltonian_realGenZero
    · rw [realSu11K1_def]
      exact end_lie_smul_comm _
        (end_lie_sub lie_hierarchyHamiltonian_realGenPlus lie_hierarchyHamiltonian_realGenMinus)
    · rw [realSu11K2_def]
      exact end_lie_smul_comm _
        (end_lie_add lie_hierarchyHamiltonian_realGenPlus lie_hierarchyHamiltonian_realGenMinus)
    · rw [complexSu11K0_def]
      exact end_lie_smul_comm _
        (end_lie_add lie_hierarchyHamiltonian_complexGenPlus
          lie_hierarchyHamiltonian_complexGenMinus)
    · rw [complexSu11K1_def]
      exact end_lie_smul_comm _
        (end_lie_sub lie_hierarchyHamiltonian_complexGenPlus
          lie_hierarchyHamiltonian_complexGenMinus)
    · rw [complexSu11K2_def]
      exact end_lie_smul_comm _ lie_hierarchyHamiltonian_complexGenZero
  | zero =>
    change hierarchyHamiltonian * 0 - 0 * hierarchyHamiltonian = 0
    simp
  | add _ _ _ _ ih₁ ih₂ => exact end_lie_add ih₁ ih₂
  | smul r u _ ih =>
    have hc : r • u = (r : ℂ) • u := (algebraMap_smul ℂ r u).symm
    rw [hc]
    exact end_lie_smul_comm _ ih
  | lie a b _ _ iha ihb => exact end_lie_comm_zero iha ihb

/-! ### 2. Sector Eigenstates & Lowest-Bounded $\nu = \beta/2$ Representation -/

/-- Sector-embedded Scarf II excited eigenstate $\psi_{\alpha,\beta}^n$ inside
`HierarchySpace`. -/
noncomputable def hierarchyEigenstate (α β : ℂ) (n : ℕ) (N : ℂ) : HierarchySpace :=
  hierarchySector α β (scarfEigenfun α β n N)

/-- Definitional unfolding of `hierarchyEigenstate`. -/
theorem hierarchyEigenstate_def (α β : ℂ) (n : ℕ) (N : ℂ) :
    hierarchyEigenstate α β n N = hierarchySector α β (scarfEigenfun α β n N) := by rfl

/-- Nonvanishing of `hierarchyEigenstate α β n N` in `HierarchySpace` whenever
$0 < \beta - 2n - 1$ ($\beta \in \mathbb{R}$) and $N \neq 0$. -/
theorem hierarchyEigenstate_ne_zero (α : ℂ) {β : ℝ} {n : ℕ} {N : ℂ} (hN : N ≠ 0)
    (hβ : 0 < β - 2 * (n : ℝ) - 1) :
    hierarchyEigenstate α β n N ≠ 0 := by
  intro hz
  rw [hierarchyEigenstate_def, ← (hierarchySector α (β : ℂ)).map_zero] at hz
  exact scarfEigenfun_ne_zero α hN hβ (hierarchySector_injective α (β : ℂ) hz)

/-- Eigenvalue action of `hierarchyHamiltonian` on `hierarchyEigenstate α β n N`. -/
@[simp, grind =] theorem hierarchyHamiltonian_hierarchyEigenstate (α β : ℂ) (n : ℕ) (N : ℂ) :
    hierarchyHamiltonian (hierarchyEigenstate α β n N) =
      scarfEigenvalue β n • hierarchyEigenstate α β n N := by
  rw [hierarchyEigenstate_def, hierarchyHamiltonian_hierarchySector,
    scarfHamiltonian_scarfEigenfun, map_smul]

/-- Diagonal real Cartan action $A^0 \psi_{\alpha,\beta}^n = \frac{\beta}{2} \psi_{\alpha,\beta}^n$
on `HierarchySpace`. -/
@[simp, grind =] theorem realGenZero_hierarchyEigenstate (α β : ℂ) (n : ℕ) (N : ℂ) :
    realGenZero (hierarchyEigenstate α β n N) = (β / 2) • hierarchyEigenstate α β n N := by
  rw [hierarchyEigenstate_def, realGenZero_hierarchySector, map_smul]

/-- Lowest-weight annihilation $A^- \psi_{\alpha,\beta}^0 = 0$ on `HierarchySpace`. -/
@[simp, grind =] theorem realGenMinus_hierarchyEigenstate_zero (α β N : ℂ) :
    realGenMinus (hierarchyEigenstate α β 0 N) = 0 := by
  rw [hierarchyEigenstate_def, realGenMinus_hierarchySector, realShiftMinus_scarfEigenfun_zero,
    smul_zero, map_zero]

/-- Real lowering action
$A^- \psi_{\alpha,\beta}^{n+1} = \frac{\beta - 2 - n}{2} \psi_{\alpha,\beta-2}^n$ on
`HierarchySpace`. -/
@[simp, grind =] theorem realGenMinus_hierarchyEigenstate_succ (α β : ℂ) (n : ℕ) (N : ℂ) :
    realGenMinus (hierarchyEigenstate α β (n + 1) N) =
      ((β - 2 - (n : ℂ)) / 2) • hierarchyEigenstate α (β - 2) n N := by
  rw [hierarchyEigenstate_def, realGenMinus_hierarchySector, realShiftMinus_scarfEigenfun_succ,
    smul_smul, map_smul, hierarchyEigenstate_def]
  congr 1; ring

/-- Real raising action
$A^+ \psi_{\alpha,\beta}^n = 2(n + 1) \psi_{\alpha,\beta+2}^{n+1}$ on `HierarchySpace`. -/
@[simp, grind =] theorem realGenPlus_hierarchyEigenstate (α β : ℂ) (n : ℕ) (N : ℂ) :
    realGenPlus (hierarchyEigenstate α β n N) =
      (2 * ((n : ℂ) + 1)) • hierarchyEigenstate α (β + 2) (n + 1) N := by
  rw [hierarchyEigenstate_def, realGenPlus_hierarchySector, realShiftPlus_scarfEigenfun,
    smul_smul, map_smul, hierarchyEigenstate_def]
  congr 1; ring

/-- Diagonal complex Cartan action $C^0 \psi_{\alpha,\beta}^n = \frac{\alpha}{2}
\psi_{\alpha,\beta}^n$ on `HierarchySpace`. -/
@[simp, grind =] theorem complexGenZero_hierarchyEigenstate (α β : ℂ) (n : ℕ) (N : ℂ) :
    complexGenZero (hierarchyEigenstate α β n N) = (α / 2) • hierarchyEigenstate α β n N := by
  rw [hierarchyEigenstate_def, complexGenZero_hierarchySector, map_smul]

/-- Complex lowering action
$C^- \psi_{\alpha,\beta}^n = \frac{-\alpha + i(\beta - 2n)}{2} \psi_{\alpha-2i,\beta}^n$ on
`HierarchySpace`. -/
@[simp, grind =] theorem complexGenMinus_hierarchyEigenstate (α β : ℂ) (n : ℕ) (N : ℂ) :
    complexGenMinus (hierarchyEigenstate α β n N) =
      ((-α + Complex.I * (β - 2 * (n : ℂ))) / 2) •
        hierarchyEigenstate (α - 2 * Complex.I) β n N := by
  rw [hierarchyEigenstate_def, complexGenMinus_hierarchySector, complexShiftMinus_scarfEigenfun,
    smul_smul, map_smul, hierarchyEigenstate_def]
  congr 1; ring

/-- Complex raising action
$C^+ \psi_{\alpha,\beta}^n = \frac{\alpha + i(\beta - 2n)}{2} \psi_{\alpha+2i,\beta}^n$ on
`HierarchySpace`. -/
@[simp, grind =] theorem complexGenPlus_hierarchyEigenstate (α β : ℂ) (n : ℕ) (N : ℂ) :
    complexGenPlus (hierarchyEigenstate α β n N) =
      ((α + Complex.I * (β - 2 * (n : ℂ))) / 2) •
        hierarchyEigenstate (α + 2 * Complex.I) β n N := by
  rw [hierarchyEigenstate_def, complexGenPlus_hierarchySector, complexShiftPlus_scarfEigenfun,
    smul_smul, map_smul, hierarchyEigenstate_def]
  congr 1; ring

/-- Real Casimir eigenvalue on `hierarchyEigenstate α β n N`:
$\mathcal{C}_{\mathrm{real}} \psi_{\alpha,\beta}^n =
-(\beta/2 - n)(\beta/2 - n - 1)\,\psi_{\alpha,\beta}^n =
\frac{E_{\alpha,\beta}^n + 1}{4} \psi_{\alpha,\beta}^n$. -/
@[simp, grind =] theorem realCasimir_hierarchyEigenstate (α β : ℂ) (n : ℕ) (N : ℂ) :
    realCasimir (hierarchyEigenstate α β n N) =
      (-(β / 2 - (n : ℂ)) * (β / 2 - (n : ℂ) - 1)) • hierarchyEigenstate α β n N := by
  rw [realCasimir_eq_quarter_hamiltonian_add_one, LinearMap.smul_apply, LinearMap.add_apply,
    hierarchyHamiltonian_hierarchyEigenstate, one_apply_eq_self]
  nth_rw 2 [← one_smul ℂ (hierarchyEigenstate α β n N)]
  rw [← add_smul, smul_smul]
  congr 1
  rw [scarfEigenvalue_def]
  ring

/-- Complex Casimir eigenvalue on `hierarchyEigenstate α β n N`:
$\mathcal{C}_{\mathrm{complex}} \psi_{\alpha,\beta}^n =
-(\beta/2 - n)(\beta/2 - n - 1)\,\psi_{\alpha,\beta}^n$. -/
@[simp, grind =] theorem complexCasimir_hierarchyEigenstate (α β : ℂ) (n : ℕ) (N : ℂ) :
    complexCasimir (hierarchyEigenstate α β n N) =
      (-(β / 2 - (n : ℂ)) * (β / 2 - (n : ℂ) - 1)) • hierarchyEigenstate α β n N := by
  rw [complexCasimir_eq_realCasimir, realCasimir_hierarchyEigenstate]

/-- Relation $\mathcal{C}_{\mathrm{real}} \psi_{\alpha,\beta}^n =
\frac{E_{\alpha,\beta}^n + 1}{4} \psi_{\alpha,\beta}^n$. -/
theorem realCasimir_hierarchyEigenstate_eq_eigenvalue (α β : ℂ) (n : ℕ) (N : ℂ) :
    realCasimir (hierarchyEigenstate α β n N) =
      ((scarfEigenvalue β n + 1) / 4) • hierarchyEigenstate α β n N := by
  rw [realCasimir_hierarchyEigenstate, scarfEigenvalue_def]
  congr 1
  ring

/-- Diagonal $A^0$ weight along the lowest-bounded $\nu = \beta/2$ ladder
$\psi_{\alpha, \beta + 2n}^n$:
$A^0 \psi_{\alpha,\beta+2n}^n = (\beta/2 + n)\psi_{\alpha,\beta+2n}^n$. -/
theorem realGenZero_lowestLadder (α β : ℂ) (n : ℕ) (N : ℂ) :
    realGenZero (hierarchyEigenstate α (β + 2 * (n : ℂ)) n N) =
      (β / 2 + (n : ℂ)) • hierarchyEigenstate α (β + 2 * (n : ℂ)) n N := by
  rw [realGenZero_hierarchyEigenstate]
  congr 1
  ring

/-- $n$-independent Hamiltonian eigenvalue along the lowest-bounded $\nu = \beta/2$ ladder
$\psi_{\alpha, \beta + 2n}^n$:
$H \psi_{\alpha,\beta+2n}^n = -(\beta - 1)^2 \psi_{\alpha,\beta+2n}^n$. -/
theorem hierarchyHamiltonian_lowestLadder (α β : ℂ) (n : ℕ) (N : ℂ) :
    hierarchyHamiltonian (hierarchyEigenstate α (β + 2 * (n : ℂ)) n N) =
      (-(β - 1) ^ 2) • hierarchyEigenstate α (β + 2 * (n : ℂ)) n N := by
  rw [hierarchyHamiltonian_hierarchyEigenstate, scarfEigenvalue_def]
  congr 1
  ring

/-- $n$-independent real Casimir eigenvalue $-(\beta/2)(\beta/2 - 1)$ along the lowest-bounded
$\nu = \beta/2$ ladder $\psi_{\alpha, \beta + 2n}^n$. -/
theorem realCasimir_lowestLadder (α β : ℂ) (n : ℕ) (N : ℂ) :
    realCasimir (hierarchyEigenstate α (β + 2 * (n : ℂ)) n N) =
      (-(β / 2) * (β / 2 - 1)) • hierarchyEigenstate α (β + 2 * (n : ℂ)) n N := by
  rw [realCasimir_hierarchyEigenstate]
  congr 1
  ring

/-- $n$-independent complex Casimir eigenvalue $-(\beta/2)(\beta/2 - 1)$ along the lowest-bounded
$\nu = \beta/2$ ladder $\psi_{\alpha, \beta + 2n}^n$. -/
theorem complexCasimir_lowestLadder (α β : ℂ) (n : ℕ) (N : ℂ) :
    complexCasimir (hierarchyEigenstate α (β + 2 * (n : ℂ)) n N) =
      (-(β / 2) * (β / 2 - 1)) • hierarchyEigenstate α (β + 2 * (n : ℂ)) n N := by
  rw [complexCasimir_eq_realCasimir, realCasimir_lowestLadder]

/-- For every $1 < \beta \in \mathbb{R}$ and $N \neq 0$, every state $n \in \mathbb{N}$ in the
lowest-bounded $\nu = \beta / 2$ ladder $\psi_{\alpha, \beta + 2n}^n$ is nonzero and its sector
component belongs to $L^2(\mathbb{R}) \cap H^1(\mathbb{R})$. -/
theorem lowestLadder_ne_zero_and_regular (α : ℂ) {β : ℝ} (hβ : 1 < β) {N : ℂ} (hN : N ≠ 0)
    (n : ℕ) :
    hierarchyEigenstate α ((β + 2 * (n : ℝ) : ℝ) : ℂ) n N ≠ 0 ∧
      MemLp (scarfEigenfun α ((β + 2 * (n : ℝ) : ℝ) : ℂ) n N).val 2 volume ∧
      MemLp (deriv (scarfEigenfun α ((β + 2 * (n : ℝ) : ℝ) : ℂ) n N).val) 2 volume := by
  have hcond : 0 < (β + 2 * (n : ℝ)) - 2 * (n : ℝ) - 1 := by linarith
  exact ⟨hierarchyEigenstate_ne_zero α hN hcond,
    memLp_scarfEigenfun α N hcond, memLp_deriv_scarfEigenfun α N hcond⟩

/-! ### 3. Upper-Bounded $\nu = -\tilde{\beta}/2$ Representation & Mirror Duality -/

/-- Sector-embedded left-branch Scarf II eigenstate $\tilde{\psi}_{\tilde{\alpha},\tilde{\beta}}^n$
inside `HierarchySpace`. -/
noncomputable def hierarchyLeftEigenstate (αtilde βtilde : ℂ) (n : ℕ) (N : ℂ) : HierarchySpace :=
  hierarchySector αtilde βtilde (scarfLeftEigenfun αtilde βtilde n N)

/-- Definitional unfolding of `hierarchyLeftEigenstate`. -/
theorem hierarchyLeftEigenstate_def (αtilde βtilde : ℂ) (n : ℕ) (N : ℂ) :
    hierarchyLeftEigenstate αtilde βtilde n N =
      hierarchySector αtilde βtilde (scarfLeftEigenfun αtilde βtilde n N) := by rfl

/-- Nonvanishing of `hierarchyLeftEigenstate αtilde βtilde n N` whenever
$\tilde{\beta} + 2n + 1 < 0$ ($\tilde{\beta} \in \mathbb{R}$) and $N \neq 0$. -/
theorem hierarchyLeftEigenstate_ne_zero (αtilde : ℂ) {βtilde : ℝ} {n : ℕ} {N : ℂ} (hN : N ≠ 0)
    (hβ : βtilde + 2 * (n : ℝ) + 1 < 0) :
    hierarchyLeftEigenstate αtilde βtilde n N ≠ 0 := by
  intro hz
  rw [hierarchyLeftEigenstate_def, ← (hierarchySector αtilde (βtilde : ℂ)).map_zero] at hz
  exact scarfLeftEigenfun_ne_zero αtilde hN hβ (hierarchySector_injective αtilde (βtilde : ℂ) hz)

/-- Highest-weight annihilation $A^+ \tilde{\psi}_{\tilde{\alpha},\tilde{\beta}}^0 = 0$ on
`HierarchySpace`. -/
@[simp, grind =] theorem realGenPlus_hierarchyLeftEigenstate_zero (αtilde βtilde N : ℂ) :
    realGenPlus (hierarchyLeftEigenstate αtilde βtilde 0 N) = 0 := by
  rw [hierarchyLeftEigenstate_def, scarfLeftEigenfun_zero, realGenPlus_hierarchySector,
    realShiftPlus_add_two_scarfLeftGroundState, smul_zero, map_zero]

/-- Real raising action on `hierarchyLeftEigenstate`:
$A^+ \tilde{\psi}_{\tilde{\alpha},\tilde{\beta}}^{n+1} =
\frac{\tilde{\beta} + 2 + n}{2} \tilde{\psi}_{\tilde{\alpha},\tilde{\beta}+2}^n$ on
`HierarchySpace`. -/
@[simp, grind =] theorem realGenPlus_hierarchyLeftEigenstate_succ (αtilde βtilde : ℂ) (n : ℕ)
    (N : ℂ) :
    realGenPlus (hierarchyLeftEigenstate αtilde βtilde (n + 1) N) =
      ((βtilde + 2 + (n : ℂ)) / 2) • hierarchyLeftEigenstate αtilde (βtilde + 2) n N := by
  rw [hierarchyLeftEigenstate_def, realGenPlus_hierarchySector, scarfLeftEigenfun_def,
    hierarchyLeftEigenstate_def, scarfLeftEigenfun_def]
  have hneg_op : realShiftPlus αtilde (βtilde + 2) = -realShiftMinus (-αtilde) (-βtilde) := by
    refine LinearMap.ext fun f ↦ smoothFun_ext fun x ↦ ?_
    rw [val_realShiftPlus_apply, LinearMap.neg_apply, Submodule.coe_neg, Pi.neg_apply,
      val_realShiftMinus_apply]
    ring
  rw [hneg_op, LinearMap.neg_apply, realShiftMinus_scarfEigenfun_succ (-αtilde) (-βtilde) n N,
    show -βtilde - 2 = -(βtilde + 2) by ring, smul_neg, smul_smul, ← neg_smul, map_smul]
  congr 1; ring

/-- Eigenvalue action of `hierarchyHamiltonian` on `hierarchyLeftEigenstate`. -/
@[simp, grind =] theorem hierarchyHamiltonian_hierarchyLeftEigenstate
    (αtilde βtilde : ℂ) (n : ℕ) (N : ℂ) :
    hierarchyHamiltonian (hierarchyLeftEigenstate αtilde βtilde n N) =
      scarfLeftEigenvalue βtilde n • hierarchyLeftEigenstate αtilde βtilde n N := by
  rw [hierarchyLeftEigenstate_def, hierarchyHamiltonian_hierarchySector,
    scarfHamiltonian_scarfLeftEigenfun, map_smul]

/-- Along the upper-bounded ladder $\tilde{\psi}_{\tilde{\alpha}, \tilde{\beta} - 2n}^n$, the
operator $A^+$ lowers the excitation index:
$A^+ \tilde{\psi}_{\tilde{\alpha}, \tilde{\beta} - 2(n+1)}^{n+1} =
\frac{\tilde{\beta} - n}{2} \tilde{\psi}_{\tilde{\alpha}, \tilde{\beta} - 2n}^n$. -/
theorem realGenPlus_upperLadder (αtilde βtilde : ℂ) (n : ℕ) (N : ℂ) :
    realGenPlus (hierarchyLeftEigenstate αtilde (βtilde - 2 * ((n + 1 : ℕ) : ℂ)) (n + 1) N) =
      ((βtilde - (n : ℂ)) / 2) •
        hierarchyLeftEigenstate αtilde (βtilde - 2 * (n : ℂ)) n N := by
  rw [realGenPlus_hierarchyLeftEigenstate_succ,
    show βtilde - 2 * ((n + 1 : ℕ) : ℂ) + 2 = βtilde - 2 * (n : ℂ) by push_cast; ring]
  congr 1; ring

/-- Along the upper-bounded ladder $\tilde{\psi}_{\tilde{\alpha}, \tilde{\beta} - 2n}^n$, the
operator $A^-$ steps up in excitation level:
$A^- \tilde{\psi}_{\tilde{\alpha}, \tilde{\beta} - 2n}^n =
-2(n + 1) \tilde{\psi}_{\tilde{\alpha}, \tilde{\beta} - 2(n + 1)}^{n + 1}$. -/
theorem realGenMinus_upperLadder (αtilde βtilde : ℂ) (n : ℕ) (N : ℂ) :
    realGenMinus (hierarchyLeftEigenstate αtilde (βtilde - 2 * (n : ℂ)) n N) =
      (-2 * ((n : ℂ) + 1)) •
        hierarchyLeftEigenstate αtilde (βtilde - 2 * ((n + 1 : ℕ) : ℂ)) (n + 1) N := by
  rw [hierarchyLeftEigenstate_def, realGenMinus_hierarchySector, scarfLeftEigenfun_def,
    hierarchyLeftEigenstate_def, scarfLeftEigenfun_def]
  have harg : (βtilde - 2 * (n : ℂ)) - 2 = βtilde - 2 * ((n + 1 : ℕ) : ℂ) := by
    push_cast; ring
  have hneg_op : realShiftMinus αtilde (βtilde - 2 * (n : ℂ)) =
      -realShiftPlus (-αtilde) (-(βtilde - 2 * (n : ℂ)) + 2) := by
    refine LinearMap.ext fun f ↦ smoothFun_ext fun x ↦ ?_
    rw [val_realShiftMinus_apply, LinearMap.neg_apply, Submodule.coe_neg, Pi.neg_apply,
      val_realShiftPlus_apply]
    ring
  rw [harg, hneg_op, LinearMap.neg_apply,
    realShiftPlus_scarfEigenfun (-αtilde) (-(βtilde - 2 * (n : ℂ))) n N,
    show -(βtilde - 2 * (n : ℂ)) + 2 = -(βtilde - 2 * ((n + 1 : ℕ) : ℂ)) by push_cast; ring,
    smul_neg, smul_smul, ← neg_smul, map_smul]
  congr 1; ring

/-- Diagonal $A^0$ weight along the upper-bounded $\nu = -\tilde{\beta}/2$ ladder
$\tilde{\psi}_{\tilde{\alpha}, \tilde{\beta} - 2n}^n$:
$A^0 \tilde{\psi}_{\tilde{\alpha}, \tilde{\beta} - 2n}^n =
(\tilde{\beta}/2 - n) \tilde{\psi}_{\tilde{\alpha}, \tilde{\beta} - 2n}^n$. -/
theorem realGenZero_upperLadder (αtilde βtilde : ℂ) (n : ℕ) (N : ℂ) :
    realGenZero (hierarchyLeftEigenstate αtilde (βtilde - 2 * (n : ℂ)) n N) =
      (βtilde / 2 - (n : ℂ)) • hierarchyLeftEigenstate αtilde (βtilde - 2 * (n : ℂ)) n N := by
  rw [hierarchyLeftEigenstate_def, realGenZero_hierarchySector, map_smul]
  congr 1; ring

/-- $n$-independent Hamiltonian eigenvalue $-(\tilde{\beta} + 1)^2$ along the upper-bounded
$\nu = -\tilde{\beta}/2$ ladder $\tilde{\psi}_{\tilde{\alpha}, \tilde{\beta} - 2n}^n$. -/
theorem hierarchyHamiltonian_upperLadder (αtilde βtilde : ℂ) (n : ℕ) (N : ℂ) :
    hierarchyHamiltonian (hierarchyLeftEigenstate αtilde (βtilde - 2 * (n : ℂ)) n N) =
      (-(βtilde + 1) ^ 2) • hierarchyLeftEigenstate αtilde (βtilde - 2 * (n : ℂ)) n N := by
  rw [hierarchyHamiltonian_hierarchyLeftEigenstate, scarfLeftEigenvalue_def]
  congr 1; ring

/-- $n$-independent real Casimir eigenvalue $-(\tilde{\beta}/2)(\tilde{\beta}/2 + 1)$ along the
upper-bounded $\nu = -\tilde{\beta}/2$ ladder
$\tilde{\psi}_{\tilde{\alpha}, \tilde{\beta} - 2n}^n$. -/
theorem realCasimir_upperLadder (αtilde βtilde : ℂ) (n : ℕ) (N : ℂ) :
    realCasimir (hierarchyLeftEigenstate αtilde (βtilde - 2 * (n : ℂ)) n N) =
      (-(βtilde / 2) * (βtilde / 2 + 1)) •
        hierarchyLeftEigenstate αtilde (βtilde - 2 * (n : ℂ)) n N := by
  rw [realCasimir_eq_quarter_hamiltonian_add_one, LinearMap.smul_apply, LinearMap.add_apply,
    hierarchyHamiltonian_upperLadder, one_apply_eq_self]
  nth_rw 2 [← one_smul ℂ (hierarchyLeftEigenstate αtilde (βtilde - 2 * (n : ℂ)) n N)]
  rw [← add_smul, smul_smul]
  congr 1; ring

/-- $n$-independent complex Casimir eigenvalue $-(\tilde{\beta}/2)(\tilde{\beta}/2 + 1)$ along the
upper-bounded $\nu = -\tilde{\beta}/2$ ladder
$\tilde{\psi}_{\tilde{\alpha}, \tilde{\beta} - 2n}^n$. -/
theorem complexCasimir_upperLadder (αtilde βtilde : ℂ) (n : ℕ) (N : ℂ) :
    complexCasimir (hierarchyLeftEigenstate αtilde (βtilde - 2 * (n : ℂ)) n N) =
      (-(βtilde / 2) * (βtilde / 2 + 1)) •
        hierarchyLeftEigenstate αtilde (βtilde - 2 * (n : ℂ)) n N := by
  rw [complexCasimir_eq_realCasimir, realCasimir_upperLadder]

/-- For every $\tilde{\beta} < -1$ ($\tilde{\beta} \in \mathbb{R}$) and $N \neq 0$, every state
$n \in \mathbb{N}$ in the upper-bounded $\nu = -\tilde{\beta}/2$ ladder
$\tilde{\psi}_{\tilde{\alpha}, \tilde{\beta} - 2n}^n$ is nonzero and its sector component
belongs to $L^2(\mathbb{R}) \cap H^1(\mathbb{R})$. -/
theorem upperLadder_ne_zero_and_regular (αtilde : ℂ) {βtilde : ℝ} (hβ : βtilde < -1) {N : ℂ}
    (hN : N ≠ 0) (n : ℕ) :
    hierarchyLeftEigenstate αtilde ((βtilde - 2 * (n : ℝ) : ℝ) : ℂ) n N ≠ 0 ∧
      MemLp (scarfLeftEigenfun αtilde ((βtilde - 2 * (n : ℝ) : ℝ) : ℂ) n N).val 2 volume ∧
      MemLp (deriv (scarfLeftEigenfun αtilde ((βtilde - 2 * (n : ℝ) : ℝ) : ℂ) n N).val)
        2 volume := by
  have hcond : (βtilde - 2 * (n : ℝ)) + 2 * (n : ℝ) + 1 < 0 := by linarith
  have hneg : 0 < (-βtilde + 2 * (n : ℝ)) - 2 * (n : ℝ) - 1 := by linarith
  refine ⟨hierarchyLeftEigenstate_ne_zero αtilde hN hcond,
    memLp_scarfLeftEigenfun αtilde N hcond, ?_⟩
  rw [scarfLeftEigenfun_def, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_natCast, show -((βtilde : ℂ) - 2 * (n : ℂ)) =
      ((-βtilde + 2 * (n : ℝ) : ℝ) : ℂ) by push_cast; ring]
  exact memLp_deriv_scarfEigenfun (-αtilde) N hneg

/-- Mirror duality (`\label{cas3}`, lines 406–407): at $\tilde{\beta} = -\beta$, the upper-bounded
ladder $\tilde{\psi}_{-\alpha, -\beta - 2n}^n$ shares the exact same Hamiltonian eigenvalue
$-(\beta - 1)^2$ and Casimir eigenvalue $-(\beta/2)(\beta/2 - 1)$ as the lowest-bounded ladder
$\psi_{\alpha, \beta + 2n}^n$. -/
theorem mirror_ladder_eigenvalues_eq (α β : ℂ) (n : ℕ) (N : ℂ) :
    hierarchyHamiltonian (hierarchyLeftEigenstate (-α) (-β - 2 * (n : ℂ)) n N) =
        (-(β - 1) ^ 2) • hierarchyLeftEigenstate (-α) (-β - 2 * (n : ℂ)) n N ∧
      realCasimir (hierarchyLeftEigenstate (-α) (-β - 2 * (n : ℂ)) n N) =
        (-(β / 2) * (β / 2 - 1)) • hierarchyLeftEigenstate (-α) (-β - 2 * (n : ℂ)) n N ∧
      complexCasimir (hierarchyLeftEigenstate (-α) (-β - 2 * (n : ℂ)) n N) =
        (-(β / 2) * (β / 2 - 1)) • hierarchyLeftEigenstate (-α) (-β - 2 * (n : ℂ)) n N := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hierarchyHamiltonian_upperLadder]
    congr 1; ring
  · rw [realCasimir_upperLadder]
    congr 1; ring
  · rw [complexCasimir_upperLadder]
    congr 1; ring

end Papers.arxiv_2309_06044
