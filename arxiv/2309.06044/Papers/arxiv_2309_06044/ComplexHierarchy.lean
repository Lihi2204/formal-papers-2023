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

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Scarf II Complex Potential Hierarchy, Broken SUSY, and Iterated $C^\mp$ Ladders

Formalization of the complex-factorization hierarchy from Section 2.2 (lines 224–292 and 346–348)
of Acar, Acevedo, and Kuru (`arXiv:2309.06044v2`):
* exact operator reductions expressing $C_{\alpha,\beta}^\pm$ via
  $A_{\pm i\beta, \mp i\alpha(+2)}^-$, complete smooth kernels on `SmoothFun`, universal
  $L^2(\mathbb{R})$ kernel criteria, spontaneous breaking of complex supersymmetry, sharp
  lattice $L^2(\mathbb{R})$ kernel thresholds ($m \ge 1$ vs. $m \le 0$),
  and concrete $L^2(\mathbb{R})$ kernel eigenstates refuting the overbroad claim on line 347
  (**Erratum 6**);
* isospectrality, nonvanishing, and $L^2(\mathbb{R}) \cap H^1(\mathbb{R})$ regularity of
  $\psi_{\alpha + 2ki, \beta}^n$, the raising identity and its critical kernel
  locus $(\alpha, \beta) = (0, 2n + 2)$, the iterated ladders `iteratedComplexShiftMinus` and
  `iteratedComplexShiftPlus`, and disproof of the off-by-two index typo in `\label{complex2}`
  (**Erratum 4**).

## Main declarations

* **Operator reductions, kernels, broken SUSY & Erratum 6**:
  `complexShiftMinus_eq_realShiftMinus`, `complexShiftPlus_eq_neg_realShiftMinus`,
  `complexShiftMinus_eq_zero_iff`, `complexShiftPlus_eq_zero_iff`,
  `exists_memLp_complexShiftMinus_eq_zero_iff`, `exists_memLp_complexShiftPlus_eq_zero_iff`,
  `eq_zero_of_memLp_of_complexShiftMinus_ofReal_eq_zero`,
  `eq_zero_of_memLp_of_complexShiftPlus_add_two_I_ofReal_eq_zero`,
  `broken_complex_susy_ofReal`, `exists_memLp_complexShiftMinus_lattice_eq_zero_iff`,
  `exists_memLp_complexShiftPlus_lattice_eq_zero_iff`,
  `complexShiftMinus_add_two_I_kernel_eigenstate`, `complexShiftPlus_ofReal_kernel_eigenstate`.
* **Complex hierarchy eigenstates & iterated $C^\mp$ ladders (Erratum 4)**:
  `scarfEigenfun_lattice_boundState`, `complexShiftPlus_scarfEigenfun_sub_two_I`,
  `complexShiftPlus_sub_two_I_coeff_eq_zero_iff`,
  `complexShiftPlus_scarfEigenfun_sub_two_I_zero_at_critical`, `iteratedComplexShiftMinus`,
  `iteratedComplexShiftMinus_zero`, `iteratedComplexShiftMinus_succ`, `iteratedComplexShiftPlus`,
  `iteratedComplexShiftPlus_zero`, `iteratedComplexShiftPlus_succ`,
  `iteratedComplexShiftMinus_mul_scarfHamiltonian`,
  `iteratedComplexShiftPlus_mul_scarfHamiltonian`, `iteratedComplexShiftMinus_scarfEigenfun`,
  `iteratedComplexShiftPlus_scarfEigenfun`, `iteratedComplexShiftMinus_coeff_ne_zero`,
  `exists_smul_iteratedComplexShiftMinus_scarfEigenfun`,
  `not_exists_smul_iteratedComplexShiftMinus_add_two`.

## Source correspondence

- `scarf2_arxiv_23v2.tex`, `\label{cpm1}`–`\label{psi0cm}` (lines
  225–278) and lines 346–348: complex shift reductions, smooth/$L^2(\mathbb{R})$ kernels, and
  spontaneous breaking of complex supersymmetry (`complexShiftMinus_eq_realShiftMinus`,
  `complexShiftPlus_eq_neg_realShiftMinus`, `broken_complex_susy_ofReal`).
- `\label{complex1}`–`\label{complex2}` (lines 279–292): complex-hierarchy bound states, raising and
  lowering relations, and iterated $C^-$ ladder (`scarfEigenfun_lattice_boundState`,
  `complexShiftPlus_scarfEigenfun_sub_two_I`, `iteratedComplexShiftMinus_scarfEigenfun`,
  `exists_smul_iteratedComplexShiftMinus_scarfEigenfun`).

## Formalization Notes

1. **Erratum 4 (Eq. `\label{complex2}`, line 289)**: the printed product
   $C_{\alpha-(2k+2)i,\beta}^- \cdots C_{\alpha,\beta}^-$ has $k + 2$ factors and lands in sector
   $\alpha - (2k + 4)i$, not $\alpha - 2ki$; the $k$-fold product is
   $C_{\alpha-(2k-2)i,\beta}^- \cdots C_{\alpha,\beta}^-$
   (`not_exists_smul_iteratedComplexShiftMinus_add_two`,
   `exists_smul_iteratedComplexShiftMinus_scarfEigenfun`).
2. **Erratum 6 (line 347)**: the blanket claim that $C_{\alpha \pm 2ki, \beta}^\pm$ annihilate no
   square-integrable states fails on half the lattice: $C_{\alpha_0 + 2mi, \beta}^-$ has a nonzero
   $L^2(\mathbb{R})$ kernel iff $m \ge 1$ and $C_{\alpha_0 + 2mi, \beta}^+$ has a nonzero
   $L^2(\mathbb{R})$ kernel iff $m \le 0$ (`exists_memLp_complexShiftMinus_lattice_eq_zero_iff`,
   `exists_memLp_complexShiftPlus_lattice_eq_zero_iff`,
   `complexShiftMinus_add_two_I_kernel_eigenstate`, `complexShiftPlus_ofReal_kernel_eigenstate`).
3. See `ComplexBilinearOrthogonality.lean` for **Erratum 5** (Eq. `\label{prod5}`).
-/

public section

open MeasureTheory Finset Polynomial
open scoped ContDiff

namespace Papers.arxiv_2309_06044

/-! ### 1. Operator Reductions, Smooth/$L^2(\mathbb{R})$ Kernels, Broken SUSY & Erratum 6 -/

/-- Exact operator reduction $C_{\alpha,\beta}^- = A_{i\beta, -i\alpha}^-$ for all
$\alpha, \beta \in \mathbb{C}$. -/
theorem complexShiftMinus_eq_realShiftMinus (α β : ℂ) :
    complexShiftMinus α β = realShiftMinus (Complex.I * β) (-Complex.I * α) := by
  refine LinearMap.ext fun f ↦ smoothFun_ext fun x ↦ ?_
  rw [val_complexShiftMinus_apply, val_realShiftMinus_apply]
  linear_combination (Real.tanh (2 * x) : ℂ) * f.val x * Complex.I_sq

/-- Exact operator reduction $C_{\alpha,\beta}^+ = -A_{-i\beta, i\alpha + 2}^-$ for all
$\alpha, \beta \in \mathbb{C}$. -/
theorem complexShiftPlus_eq_neg_realShiftMinus (α β : ℂ) :
    complexShiftPlus α β = -realShiftMinus (-Complex.I * β) (Complex.I * α + 2) := by
  refine LinearMap.ext fun f ↦ smoothFun_ext fun x ↦ ?_
  rw [val_complexShiftPlus_apply, LinearMap.neg_apply, Submodule.coe_neg, Pi.neg_apply,
    val_realShiftMinus_apply]
  linear_combination (Real.tanh (2 * x) : ℂ) * f.val x * Complex.I_sq

/-- Complete characterization of the smooth kernel of $C_{\alpha,\beta}^-$: for arbitrary
$\alpha, \beta \in \mathbb{C}$, $C_{\alpha,\beta}^- f = 0$ if and only if
$f = \psi_{i\beta, -i\alpha}^0$ with normalization $f(0)$. -/
theorem complexShiftMinus_eq_zero_iff (α β : ℂ) (f : SmoothFun) :
    complexShiftMinus α β f = 0 ↔
      f = scarfGroundState (Complex.I * β) (-Complex.I * α) (f.val 0) := by
  rw [complexShiftMinus_eq_realShiftMinus]
  exact ⟨eq_scarfGroundState_of_realShiftMinus_eq_zero,
    fun hf ↦ by rw [hf, realShiftMinus_scarfGroundState]⟩

/-- Complete characterization of the smooth kernel of $C_{\alpha,\beta}^+$: for arbitrary
$\alpha, \beta \in \mathbb{C}$, $C_{\alpha,\beta}^+ f = 0$ if and only if
$f = \psi_{-i\beta, i\alpha + 2}^0$ with normalization $f(0)$. -/
theorem complexShiftPlus_eq_zero_iff (α β : ℂ) (f : SmoothFun) :
    complexShiftPlus α β f = 0 ↔
      f = scarfGroundState (-Complex.I * β) (Complex.I * α + 2) (f.val 0) := by
  rw [complexShiftPlus_eq_neg_realShiftMinus, LinearMap.neg_apply, neg_eq_zero]
  exact ⟨eq_scarfGroundState_of_realShiftMinus_eq_zero,
    fun hf ↦ by rw [hf, realShiftMinus_scarfGroundState]⟩

private lemma scarfGroundState_zero_norm (α β : ℂ) : scarfGroundState α β 0 = 0 :=
  smoothFun_ext fun x ↦ by rw [val_scarfGroundState_apply]; simp

/-- Universal $L^2(\mathbb{R})$ kernel criterion for $C_{\alpha,\beta}^-$: a nonzero smooth
square-integrable solution of $C_{\alpha,\beta}^- f = 0$ exists if and only if
$1 < \mathrm{Im}\,\alpha$. -/
theorem exists_memLp_complexShiftMinus_eq_zero_iff (α β : ℂ) :
    (∃ f : SmoothFun, f ≠ 0 ∧ MemLp f.val 2 volume ∧ complexShiftMinus α β f = 0) ↔
      1 < α.im := by
  have hre : (-Complex.I * α).re = α.im := by simp
  constructor
  · rintro ⟨f, hf_ne, hmem, hker⟩
    have hf_eq := (complexShiftMinus_eq_zero_iff α β f).mp hker
    have hf0 : f.val 0 ≠ 0 := fun h0 ↦ hf_ne (by rw [hf_eq, h0, scarfGroundState_zero_norm])
    rw [hf_eq] at hmem
    rw [← hre]
    exact (memLp_scarfGroundState_iff_re hf0).mp hmem
  · intro him
    refine ⟨scarfGroundState (Complex.I * β) (-Complex.I * α) 1,
      scarfGroundState_ne_zero _ _ one_ne_zero,
      (memLp_scarfGroundState_iff_re one_ne_zero).mpr (by rwa [hre]), ?_⟩
    rw [complexShiftMinus_eq_realShiftMinus, realShiftMinus_scarfGroundState]

/-- Universal $L^2(\mathbb{R})$ kernel criterion for $C_{\alpha,\beta}^+$: a nonzero smooth
square-integrable solution of $C_{\alpha,\beta}^+ f = 0$ exists if and only if
$\mathrm{Im}\,\alpha < 1$. -/
theorem exists_memLp_complexShiftPlus_eq_zero_iff (α β : ℂ) :
    (∃ f : SmoothFun, f ≠ 0 ∧ MemLp f.val 2 volume ∧ complexShiftPlus α β f = 0) ↔
      α.im < 1 := by
  have hre : (Complex.I * α + 2).re = -α.im + 2 := by simp
  constructor
  · rintro ⟨f, hf_ne, hmem, hker⟩
    have hf_eq := (complexShiftPlus_eq_zero_iff α β f).mp hker
    have hf0 : f.val 0 ≠ 0 := fun h0 ↦ hf_ne (by rw [hf_eq, h0, scarfGroundState_zero_norm])
    rw [hf_eq] at hmem
    have h1 := (memLp_scarfGroundState_iff_re hf0).mp hmem
    linarith
  · intro him
    refine ⟨scarfGroundState (-Complex.I * β) (Complex.I * α + 2) 1,
      scarfGroundState_ne_zero _ _ one_ne_zero,
      (memLp_scarfGroundState_iff_re one_ne_zero).mpr (by linarith), ?_⟩
    rw [complexShiftPlus_eq_neg_realShiftMinus, LinearMap.neg_apply,
      realShiftMinus_scarfGroundState, neg_zero]

/-- Spontaneous breaking of the standard complex factorization of $H_{\alpha_0,\beta}$ for real
$\alpha_0, \beta \in \mathbb{R}$: the only smooth $L^2(\mathbb{R})$ function satisfying
$C_{\alpha_0,\beta}^- f = 0$ is $f = 0$. -/
theorem eq_zero_of_memLp_of_complexShiftMinus_ofReal_eq_zero {α₀ β : ℝ} {f : SmoothFun}
    (hmem : MemLp f.val 2 volume) (hf : complexShiftMinus α₀ β f = 0) :
    f = 0 := by
  by_contra hf_ne
  have him := (exists_memLp_complexShiftMinus_eq_zero_iff (α₀ : ℂ) (β : ℂ)).mp ⟨f, hf_ne, hmem, hf⟩
  simp at him
  linarith

/-- Spontaneous breaking of the partner complex factorization of $H_{\alpha_0,\beta}$ for real
$\alpha_0, \beta \in \mathbb{R}$: the only smooth $L^2(\mathbb{R})$ function satisfying
$C_{\alpha_0 + 2i, \beta}^+ f = 0$ is $f = 0$. -/
theorem eq_zero_of_memLp_of_complexShiftPlus_add_two_I_ofReal_eq_zero {α₀ β : ℝ} {f : SmoothFun}
    (hmem : MemLp f.val 2 volume) (hf : complexShiftPlus ((α₀ : ℂ) + 2 * Complex.I) β f = 0) :
    f = 0 := by
  by_contra hf_ne
  have him := (exists_memLp_complexShiftPlus_eq_zero_iff ((α₀ : ℂ) + 2 * Complex.I) (β : ℂ)).mp
    ⟨f, hf_ne, hmem, hf⟩
  simp at him

/-- Combined spontaneous complex supersymmetry breaking for real Scarf II Hamiltonians
$H_{\alpha_0,\beta}$: neither $C_{\alpha_0,\beta}^-$ nor $C_{\alpha_0+2i,\beta}^+$ admits a nonzero
smooth $L^2(\mathbb{R})$ zero mode. -/
theorem broken_complex_susy_ofReal (α₀ β : ℝ) :
    (∀ f : SmoothFun, MemLp f.val 2 volume → complexShiftMinus α₀ β f = 0 → f = 0) ∧
      (∀ f : SmoothFun, MemLp f.val 2 volume →
        complexShiftPlus ((α₀ : ℂ) + 2 * Complex.I) β f = 0 → f = 0) :=
  ⟨fun _ hmem hf ↦ eq_zero_of_memLp_of_complexShiftMinus_ofReal_eq_zero hmem hf,
   fun _ hmem hf ↦ eq_zero_of_memLp_of_complexShiftPlus_add_two_I_ofReal_eq_zero hmem hf⟩

/-- Sharp lattice $L^2(\mathbb{R})$ kernel threshold for $C_{\alpha_0 + 2mi, \beta}^-$
($\alpha_0, \beta \in \mathbb{R}, m \in \mathbb{Z}$): a nonzero smooth $L^2(\mathbb{R})$ kernel
element exists if and only if $1 \le m$. -/
theorem exists_memLp_complexShiftMinus_lattice_eq_zero_iff (α₀ β : ℝ) (m : ℤ) :
    (∃ f : SmoothFun, f ≠ 0 ∧ MemLp f.val 2 volume ∧
      complexShiftMinus ((α₀ : ℂ) + 2 * (m : ℂ) * Complex.I) β f = 0) ↔ 1 ≤ m := by
  rw [exists_memLp_complexShiftMinus_eq_zero_iff]
  have him : ((α₀ : ℂ) + 2 * (m : ℂ) * Complex.I).im = 2 * (m : ℝ) := by simp
  rw [him]
  constructor
  · intro h
    by_contra hm
    have hm0 : (m : ℝ) ≤ 0 := by exact_mod_cast (show m ≤ 0 by omega)
    linarith
  · intro hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith

/-- Sharp lattice $L^2(\mathbb{R})$ kernel threshold for $C_{\alpha_0 + 2mi, \beta}^+$
($\alpha_0, \beta \in \mathbb{R}, m \in \mathbb{Z}$): a nonzero smooth $L^2(\mathbb{R})$ kernel
element exists if and only if $m \le 0$. -/
theorem exists_memLp_complexShiftPlus_lattice_eq_zero_iff (α₀ β : ℝ) (m : ℤ) :
    (∃ f : SmoothFun, f ≠ 0 ∧ MemLp f.val 2 volume ∧
      complexShiftPlus ((α₀ : ℂ) + 2 * (m : ℂ) * Complex.I) β f = 0) ↔ m ≤ 0 := by
  rw [exists_memLp_complexShiftPlus_eq_zero_iff]
  have him : ((α₀ : ℂ) + 2 * (m : ℂ) * Complex.I).im = 2 * (m : ℝ) := by simp
  rw [him]
  constructor
  · intro h
    by_contra hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    linarith
  · intro hm
    have hm0 : (m : ℝ) ≤ 0 := by exact_mod_cast hm
    linarith

/-- Concrete $L^2(\mathbb{R})$ kernel eigenstate of $C_{\alpha_0+2i,\beta}^-$ for all
$\alpha_0, \beta \in \mathbb{R}$: $\varphi = \psi_{i\beta, 2 - i\alpha_0}^0$ is nonzero, lies in
$L^2(\mathbb{R})$, satisfies $C_{\alpha_0+2i,\beta}^- \varphi = 0$, and is an eigenstate of
$H_{\alpha_0+2i,\beta}$ with eigenvalue $(\alpha_0 + i)^2$ (whose imaginary part is $2\alpha_0$). -/
theorem complexShiftMinus_add_two_I_kernel_eigenstate (α₀ β : ℝ) :
    let φ := scarfGroundState (Complex.I * (β : ℂ)) (2 - Complex.I * (α₀ : ℂ)) 1
    φ ≠ 0 ∧ MemLp φ.val 2 volume ∧
      complexShiftMinus ((α₀ : ℂ) + 2 * Complex.I) β φ = 0 ∧
      scarfHamiltonian ((α₀ : ℂ) + 2 * Complex.I) β φ = ((α₀ : ℂ) + Complex.I) ^ 2 • φ ∧
      (((α₀ : ℂ) + Complex.I) ^ 2).im = 2 * α₀ := by
  dsimp only
  set φ := scarfGroundState (Complex.I * (β : ℂ)) (2 - Complex.I * (α₀ : ℂ)) 1
  have hker : complexShiftMinus ((α₀ : ℂ) + 2 * Complex.I) β φ = 0 := by
    rw [complexShiftMinus_eq_realShiftMinus,
      show -Complex.I * ((α₀ : ℂ) + 2 * Complex.I) = 2 - Complex.I * (α₀ : ℂ) by
        linear_combination -2 * Complex.I_sq]
    exact realShiftMinus_scarfGroundState _ _ _
  refine ⟨scarfGroundState_ne_zero _ _ one_ne_zero,
    (memLp_scarfGroundState_iff_re one_ne_zero).mpr (by simp), hker, ?_, ?_⟩
  · rw [scarfHamiltonian_eq_complexShift, LinearMap.add_apply, mul_apply_eq_comp, hker, map_zero,
      zero_add, Module.algebraMap_end_apply, complexFactorEnergy_def]
    congr 1; ring
  · rw [sq]; simp [two_mul]

/-- Concrete $L^2(\mathbb{R})$ kernel eigenstate of $C_{\alpha_0,\beta}^+$ for all
$\alpha_0, \beta \in \mathbb{R}$: $\psi = \psi_{-i\beta, 2 + i\alpha_0}^0$ is nonzero, lies in
$L^2(\mathbb{R})$, satisfies $C_{\alpha_0,\beta}^+ \psi = 0$, and is an eigenstate of
$H_{\alpha_0-2i,\beta}$ with eigenvalue $(\alpha_0 - i)^2$ (imaginary part $-2\alpha_0$). -/
theorem complexShiftPlus_ofReal_kernel_eigenstate (α₀ β : ℝ) :
    let ψ := scarfGroundState (-Complex.I * (β : ℂ)) (2 + Complex.I * (α₀ : ℂ)) 1
    ψ ≠ 0 ∧ MemLp ψ.val 2 volume ∧
      complexShiftPlus α₀ β ψ = 0 ∧
      scarfHamiltonian ((α₀ : ℂ) - 2 * Complex.I) β ψ = ((α₀ : ℂ) - Complex.I) ^ 2 • ψ ∧
      (((α₀ : ℂ) - Complex.I) ^ 2).im = -2 * α₀ := by
  dsimp only
  set ψ := scarfGroundState (-Complex.I * (β : ℂ)) (2 + Complex.I * (α₀ : ℂ)) 1
  have hker : complexShiftPlus α₀ β ψ = 0 := by
    rw [complexShiftPlus_eq_neg_realShiftMinus, LinearMap.neg_apply, neg_eq_zero,
      show Complex.I * (α₀ : ℂ) + 2 = 2 + Complex.I * (α₀ : ℂ) by ring]
    exact realShiftMinus_scarfGroundState _ _ _
  refine ⟨scarfGroundState_ne_zero _ _ one_ne_zero,
    (memLp_scarfGroundState_iff_re one_ne_zero).mpr (by simp), hker, ?_, ?_⟩
  · have hH := scarfHamiltonian_eq_complexShift_add_two_I ((α₀ : ℂ) - 2 * Complex.I) (β : ℂ)
    rw [show (α₀ : ℂ) - 2 * Complex.I + 2 * Complex.I = (α₀ : ℂ) by ring] at hH
    rw [hH, LinearMap.add_apply, mul_apply_eq_comp, hker, map_zero, zero_add,
      Module.algebraMap_end_apply, complexFactorEnergy_def]
  · rw [sq]; simp; ring

/-! ### 2. Complex Hierarchy Eigenstates & Iterated $C^\mp$ Ladders (Erratum 4) -/

/-- Bound-state regularity and real-eigenvalue isospectrality across the entire complex hierarchy
$H_{\alpha + 2ki, \beta}$ ($\alpha, \beta \in \mathbb{R}, k \in \mathbb{Z}$) whenever
$0 < \beta - 2n - 1$ and $N \neq 0$. -/
theorem scarfEigenfun_lattice_boundState (α : ℝ) {β : ℝ} (k : ℤ) {n : ℕ} {N : ℂ}
    (hN : N ≠ 0) (hβ : 0 < β - 2 * (n : ℝ) - 1) :
    let ψ := scarfEigenfun ((α : ℂ) + 2 * (k : ℂ) * Complex.I) β n N
    ψ ≠ 0 ∧ MemLp ψ.val 2 volume ∧ MemLp (deriv ψ.val) 2 volume ∧
      scarfHamiltonian ((α : ℂ) + 2 * (k : ℂ) * Complex.I) β ψ = scarfEigenvalue β n • ψ ∧
      (scarfEigenvalue (β : ℂ) n).im = 0 :=
  ⟨scarfEigenfun_ne_zero _ hN hβ,
   memLp_scarfEigenfun _ N hβ,
   memLp_deriv_scarfEigenfun _ N hβ,
   scarfHamiltonian_scarfEigenfun _ _ n N,
   by rw [scarfEigenvalue_def, sq]; simp⟩

/-- Complex raising action from sector $\alpha - 2i$ back to sector $\alpha$:
$C_{\alpha,\beta}^+ \psi_{\alpha-2i,\beta}^n =
(\alpha + i(\beta - 2n - 2)) \psi_{\alpha,\beta}^n$ for all $\alpha, \beta, N \in \mathbb{C}$
and $n \in \mathbb{N}$. -/
theorem complexShiftPlus_scarfEigenfun_sub_two_I (α β : ℂ) (n : ℕ) (N : ℂ) :
    complexShiftPlus α β (scarfEigenfun (α - 2 * Complex.I) β n N) =
      (α + Complex.I * (β - 2 * (n : ℂ) - 2)) • scarfEigenfun α β n N := by
  have h := complexShiftPlus_scarfEigenfun (α - 2 * Complex.I) β n N
  rw [show α - 2 * Complex.I + 2 * Complex.I = α by ring] at h
  rw [h]; congr 1; ring

/-- Vanishing criterion for the raising scalar $\alpha + i(\beta - 2n - 2)$ at real parameters
$\alpha, \beta \in \mathbb{R}$: it vanishes if and only if $\alpha = 0$ and $\beta = 2n + 2$. -/
theorem complexShiftPlus_sub_two_I_coeff_eq_zero_iff (α β : ℝ) (n : ℕ) :
    (α : ℂ) + Complex.I * ((β : ℂ) - 2 * (n : ℂ) - 2) = 0 ↔
      α = 0 ∧ β = 2 * (n : ℝ) + 2 := by
  rw [Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im,
    Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.zero_re, Complex.zero_im]
  constructor
  · rintro ⟨hα, hβ⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨by ring, by ring⟩

/-- At the critical bound-state parameter $(\alpha, \beta) = (0, 2n + 2)$, the bound-state
condition $0 < \beta - 2n - 1$ holds yet $C_{0, 2n+2}^+$ annihilates
$\psi_{-2i, 2n+2}^n$. -/
theorem complexShiftPlus_scarfEigenfun_sub_two_I_zero_at_critical (n : ℕ) (N : ℂ) :
    0 < (2 * (n : ℝ) + 2) - 2 * (n : ℝ) - 1 ∧
      complexShiftPlus 0 (2 * (n : ℂ) + 2)
        (scarfEigenfun (-2 * Complex.I) (2 * (n : ℂ) + 2) n N) = 0 := by
  refine ⟨by linarith, ?_⟩
  have h := complexShiftPlus_scarfEigenfun_sub_two_I 0 (2 * (n : ℂ) + 2) n N
  rw [show (0 : ℂ) - 2 * Complex.I = -2 * Complex.I by ring] at h
  rw [h, show (0 : ℂ) + Complex.I * (2 * (n : ℂ) + 2 - 2 * (n : ℂ) - 2) = 0 by ring, zero_smul]

/-- Iterated complex lowering operator
$C_{\alpha - (2k - 2)i, \beta}^- \cdots C_{\alpha,\beta}^-$ ($k$ factors) mapping sector
$(\alpha, \beta)$ to $(\alpha - 2ki, \beta)$. -/
noncomputable def iteratedComplexShiftMinus (α β : ℂ) : ℕ → Module.End ℂ SmoothFun
  | 0 => 1
  | k + 1 => complexShiftMinus (α - 2 * (k : ℂ) * Complex.I) β * iteratedComplexShiftMinus α β k

/-- Base case $k = 0$ of `iteratedComplexShiftMinus`. -/
@[simp, grind =]
theorem iteratedComplexShiftMinus_zero (α β : ℂ) : iteratedComplexShiftMinus α β 0 = 1 := by
  unfold iteratedComplexShiftMinus; rfl

/-- Step recurrence for `iteratedComplexShiftMinus`. -/
@[simp, grind =]
theorem iteratedComplexShiftMinus_succ (α β : ℂ) (k : ℕ) :
    iteratedComplexShiftMinus α β (k + 1) =
      complexShiftMinus (α - 2 * (k : ℂ) * Complex.I) β * iteratedComplexShiftMinus α β k := by
  rw [iteratedComplexShiftMinus.eq_2]

/-- Iterated complex raising operator
$C_{\alpha + 2ki, \beta}^+ \cdots C_{\alpha + 2i, \beta}^+$ ($k$ factors) mapping sector
$(\alpha, \beta)$ to $(\alpha + 2ki, \beta)$. -/
noncomputable def iteratedComplexShiftPlus (α β : ℂ) : ℕ → Module.End ℂ SmoothFun
  | 0 => 1
  | k + 1 =>
      complexShiftPlus (α + 2 * ((k + 1 : ℕ) : ℂ) * Complex.I) β * iteratedComplexShiftPlus α β k

/-- Base case $k = 0$ of `iteratedComplexShiftPlus`. -/
@[simp, grind =]
theorem iteratedComplexShiftPlus_zero (α β : ℂ) : iteratedComplexShiftPlus α β 0 = 1 := by
  unfold iteratedComplexShiftPlus; rfl

/-- Step recurrence for `iteratedComplexShiftPlus`. -/
@[simp, grind =]
theorem iteratedComplexShiftPlus_succ (α β : ℂ) (k : ℕ) :
    iteratedComplexShiftPlus α β (k + 1) =
      complexShiftPlus (α + 2 * ((k + 1 : ℕ) : ℂ) * Complex.I) β *
        iteratedComplexShiftPlus α β k := by
  rw [iteratedComplexShiftPlus.eq_2]

/-- Intertwining of `iteratedComplexShiftMinus` with `scarfHamiltonian`:
$(C_{\alpha-(2k-2)i,\beta}^- \cdots C_{\alpha,\beta}^-) H_{\alpha,\beta} =
H_{\alpha-2ki,\beta} (C_{\alpha-(2k-2)i,\beta}^- \cdots C_{\alpha,\beta}^-)$. -/
theorem iteratedComplexShiftMinus_mul_scarfHamiltonian (α β : ℂ) (k : ℕ) :
    iteratedComplexShiftMinus α β k * scarfHamiltonian α β =
      scarfHamiltonian (α - 2 * (k : ℂ) * Complex.I) β * iteratedComplexShiftMinus α β k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [iteratedComplexShiftMinus_succ, mul_assoc, ih, ← mul_assoc,
      complexShiftMinus_mul_scarfHamiltonian, mul_assoc]
    congr 2; push_cast; ring

/-- Intertwining of `iteratedComplexShiftPlus` with `scarfHamiltonian`:
$(C_{\alpha+2ki,\beta}^+ \cdots C_{\alpha+2i,\beta}^+) H_{\alpha,\beta} =
H_{\alpha+2ki,\beta} (C_{\alpha+2ki,\beta}^+ \cdots C_{\alpha+2i,\beta}^+)$. -/
theorem iteratedComplexShiftPlus_mul_scarfHamiltonian (α β : ℂ) (k : ℕ) :
    iteratedComplexShiftPlus α β k * scarfHamiltonian α β =
      scarfHamiltonian (α + 2 * (k : ℂ) * Complex.I) β * iteratedComplexShiftPlus α β k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [iteratedComplexShiftPlus_succ, mul_assoc, ih, ← mul_assoc]
    have hint := complexShiftPlus_mul_scarfHamiltonian
      (α + 2 * ((m + 1 : ℕ) : ℂ) * Complex.I) β
    rw [show α + 2 * ((m + 1 : ℕ) : ℂ) * Complex.I - 2 * Complex.I =
      α + 2 * (m : ℂ) * Complex.I by push_cast; ring] at hint
    rw [hint, mul_assoc]

/-- Action of the $k$-fold complex lowering ladder `iteratedComplexShiftMinus` on
`scarfEigenfun` for arbitrary $\alpha, \beta, N \in \mathbb{C}$ and $k, n \in \mathbb{N}$. -/
theorem iteratedComplexShiftMinus_scarfEigenfun (α β : ℂ) (k n : ℕ) (N : ℂ) :
    iteratedComplexShiftMinus α β k (scarfEigenfun α β n N) =
      (∏ j ∈ range k, (-(α - 2 * (j : ℂ) * Complex.I) + Complex.I * (β - 2 * (n : ℂ)))) •
        scarfEigenfun (α - 2 * (k : ℂ) * Complex.I) β n N := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [iteratedComplexShiftMinus_succ, mul_apply_eq_comp, ih, map_smul,
      complexShiftMinus_scarfEigenfun, smul_smul, prod_range_succ,
      show α - 2 * (m : ℂ) * Complex.I - 2 * Complex.I =
        α - 2 * ((m + 1 : ℕ) : ℂ) * Complex.I by push_cast; ring]

/-- Action of the $k$-fold complex raising ladder `iteratedComplexShiftPlus` on
`scarfEigenfun` for arbitrary $\alpha, \beta, N \in \mathbb{C}$ and $k, n \in \mathbb{N}$. -/
theorem iteratedComplexShiftPlus_scarfEigenfun (α β : ℂ) (k n : ℕ) (N : ℂ) :
    iteratedComplexShiftPlus α β k (scarfEigenfun α β n N) =
      (∏ j ∈ range k, ((α + 2 * (j : ℂ) * Complex.I) + Complex.I * (β - 2 * (n : ℂ)))) •
        scarfEigenfun (α + 2 * (k : ℂ) * Complex.I) β n N := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [iteratedComplexShiftPlus_succ, mul_apply_eq_comp, ih, map_smul]
    have hstep := complexShiftPlus_scarfEigenfun (α + 2 * (m : ℂ) * Complex.I) β n N
    rw [show α + 2 * (m : ℂ) * Complex.I + 2 * Complex.I =
      α + 2 * ((m + 1 : ℕ) : ℂ) * Complex.I by push_cast; ring] at hstep
    rw [hstep, smul_smul, prod_range_succ]

/-- Nonvanishing of the $k$-fold complex lowering proportionality constant for all
$\alpha \in \mathbb{R}$, $k \in \mathbb{N}$, and bound-state parameters $0 < \beta - 2n - 1$. -/
theorem iteratedComplexShiftMinus_coeff_ne_zero (α : ℝ) {β : ℝ} {n : ℕ} (k : ℕ)
    (hβ : 0 < β - 2 * (n : ℝ) - 1) :
    (∏ j ∈ range k,
      (-((α : ℂ) - 2 * (j : ℂ) * Complex.I) + Complex.I * ((β : ℂ) - 2 * (n : ℂ)))) ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun j _ h0 ↦ ?_
  have him := congr_arg Complex.im h0
  simp only [Complex.add_im, Complex.neg_im, Complex.sub_im, Complex.ofReal_im,
    Complex.mul_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_re,
    Complex.natCast_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.ofReal_re,
    Complex.zero_im] at him
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  linarith

/-- **Erratum 4 repair**: for $\alpha \in \mathbb{R}$ and $0 < \beta - 2n - 1$, the $k$-factor
product `iteratedComplexShiftMinus` maps $\psi_{\alpha,\beta}^n$ to a nonzero scalar multiple of
$\psi_{\alpha - 2ki, \beta}^n$. -/
theorem exists_smul_iteratedComplexShiftMinus_scarfEigenfun (α : ℝ) {β : ℝ} {n : ℕ} (k : ℕ)
    (N : ℂ) (hβ : 0 < β - 2 * (n : ℝ) - 1) :
    ∃ c : ℂ, c ≠ 0 ∧
      iteratedComplexShiftMinus α β k (scarfEigenfun α β n N) =
        c • scarfEigenfun ((α : ℂ) - 2 * (k : ℂ) * Complex.I) β n N :=
  ⟨_, iteratedComplexShiftMinus_coeff_ne_zero α k hβ,
    iteratedComplexShiftMinus_scarfEigenfun (α : ℂ) (β : ℂ) k n N⟩

/-- **Erratum 4 disproof**: the literal printed $(k + 2)$-factor product
$C_{\alpha-(2k+2)i,\beta}^- \cdots C_{\alpha,\beta}^-$
(`iteratedComplexShiftMinus α β (k + 2)`) applied to $\psi_{\alpha,\beta}^0$ is never
proportional to $\psi_{\alpha-2ki,\beta}^0$ for $\alpha \in \mathbb{R}$, $1 < \beta$,
$k \in \mathbb{N}$, and $N \neq 0$. -/
theorem not_exists_smul_iteratedComplexShiftMinus_add_two (α : ℝ) {β : ℝ} (k : ℕ) {N : ℂ}
    (hβ : 1 < β) (hN : N ≠ 0) :
    ¬ ∃ c : ℂ, iteratedComplexShiftMinus α β (k + 2) (scarfEigenfun α β 0 N) =
      c • scarfEigenfun ((α : ℂ) - 2 * (k : ℂ) * Complex.I) β 0 N := by
  rintro ⟨c, hc⟩
  let γ₁ : ℂ := (α : ℂ) - 2 * ((k + 2 : ℕ) : ℂ) * Complex.I
  let γ₂ : ℂ := (α : ℂ) - 2 * (k : ℂ) * Complex.I
  set P : ℂ := ∏ j ∈ range (k + 2),
    (-((α : ℂ) - 2 * (j : ℂ) * Complex.I) + Complex.I * ((β : ℂ) - 2 * (0 : ℕ)))
  have hP : P ≠ 0 := iteratedComplexShiftMinus_coeff_ne_zero α (k + 2) (by simp; linarith)
  rw [iteratedComplexShiftMinus_scarfEigenfun, scarfEigenfun_zero, scarfEigenfun_zero] at hc
  have happ := congr_arg (realShiftMinus γ₂ (β : ℂ)) hc
  rw [map_smul, map_smul, realShiftMinus_scarfGroundState, smul_zero] at happ
  have hker1 := congr_fun (congr_arg Subtype.val
    (realShiftMinus_scarfGroundState γ₁ (β : ℂ) N)) 0
  change (realShiftMinus γ₁ (β : ℂ) (scarfGroundState γ₁ (β : ℂ) N)).val 0 = 0 at hker1
  rw [val_realShiftMinus_apply, val_scarfGroundState_zero] at hker1
  simp only [mul_zero, Real.cosh_zero, Complex.ofReal_one, div_one, Real.tanh_zero,
    Complex.ofReal_zero, add_zero] at hker1
  have hdiff : (realShiftMinus γ₂ (β : ℂ) (scarfGroundState γ₁ (β : ℂ) N)).val 0 =
      4 * Complex.I * N := by
    rw [val_realShiftMinus_apply, val_scarfGroundState_zero]
    simp only [mul_zero, Real.cosh_zero, Complex.ofReal_one, div_one, Real.tanh_zero,
      Complex.ofReal_zero, add_zero]
    have hγ : γ₂ - γ₁ = 4 * Complex.I := by dsimp [γ₁, γ₂]; push_cast; ring
    linear_combination hker1 + hγ * N
  have h4N : P * (4 * Complex.I * N) = 0 := by
    have hv := congr_fun (congr_arg Subtype.val happ) 0
    change P * (realShiftMinus γ₂ (β : ℂ) (scarfGroundState γ₁ (β : ℂ) N)).val 0 = 0 at hv
    rwa [hdiff] at hv
  exact mul_ne_zero hP (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hN) h4N

end Papers.arxiv_2309_06044
