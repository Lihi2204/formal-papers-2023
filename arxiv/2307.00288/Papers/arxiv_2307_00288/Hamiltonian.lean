module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrey Osipov, "Miura-like transformations between Bogoyavlensky lattices and inverse spectral
problems for band operators", arXiv:2307.00288, https://arxiv.org/abs/2307.00288. Original paper
copyright (c) 2023 Andrey Osipov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2307_00288.Defs
public import Papers.arxiv_2307_00288.FiniteMiura
public import Papers.arxiv_2307_00288.Miura

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Quadratic Hamiltonian Structures, Miura Compatibility, and Third Bogoyavlensky Lattice

Formalization of Section 5 ("Concluding remarks and open issues") of `arXiv:2307.00288`
(`lines 1342–1414`): quadratic Poisson brackets `\{\cdot, \cdot\}_2^a` and `\{\cdot, \cdot\}_2^b`
for `\eqref{probf}` and `\eqref{sumbf}` at `p = 2`, Miura pullback compatibility under
`b_i = a_i a_{i+1}`, and the third Bogoyavlensky lattice `\eqref{bog3}` with Miura map
`b_i = c_i c_{i+1} \cdots c_{i+r}`.

## Main declarations

- **Nonlocal Bracket (`\eqref{probf}`, `p = 2`)**: `piCoeff`, `piCoeff_self`, `piCoeff_skew`,
  `piCoeff_of_ge`, `hamProb2`, `poissonProb2`, `poissonProb2_coord`, `poissonProb2_skew`,
  `poissonProb2_hamProb2_coord`.
- **Local Bracket (`\eqref{sumbf}`, `p = 2`)**: `piSumbCoeff`, `piSumbCoeff_skew`, `hamSumb1`,
  `poissonSumb2`, `poissonSumb2_coord`, `poissonSumb2_coord_succ`, `poissonSumb2_coord_succ_two`,
  `poissonSumb2_coord_zero_of_two_lt_dist`, `poissonSumb2_skew`, `poissonSumb2_hamSumb1_coord`.
- **Miura Pullback Compatibility**: `hamSumb1_miuraForwardFin`,
  `poissonProb2_miuraForwardFin_coord`, `poissonProb2_pullback_miuraForwardFin`.
- **Third Bogoyavlensky Lattice (`\eqref{bog3}`)**: `bog3Rhs`, `bog3RhsInt`, `bog3Miura`,
  `bog3MiuraInt`, `bog3Rhs_eq_bog3Miura`, `bog3RhsInt_eq_bog3MiuraInt`,
  `hasDerivWithinAt_bog3MiuraInt`, `hasDerivWithinAt_bog3Miura`.

## Source correspondence

Corresponds to `main.tex` (`lines 1342–1414`):
- Hamiltonian form of `\eqref{probf}` at `p = 2` (`lines 1350–1368`): `piCoeff`, `hamProb2`,
  `poissonProb2`, `poissonProb2_coord`, `poissonProb2_skew`, `poissonProb2_hamProb2_coord`.
- Hamiltonian form of `\eqref{sumbf}` at `p = 2` (`lines 1369–1383`): `piSumbCoeff`, `hamSumb1`,
  `poissonSumb2`, `poissonSumb2_coord`, `poissonSumb2_coord_succ`, `poissonSumb2_coord_succ_two`,
  `poissonSumb2_coord_zero_of_two_lt_dist`, `poissonSumb2_skew`, `poissonSumb2_hamSumb1_coord`.
- Miura transformation of `H_2^a` and `\{\cdot, \cdot\}_2^a` (`lines 1383–1387`):
  `hamSumb1_miuraForwardFin`, `poissonProb2_miuraForwardFin_coord`,
  `poissonProb2_pullback_miuraForwardFin`.
- Third Bogoyavlensky lattice `\eqref{bog3}` (`lines 1395–1414`): `bog3Rhs`, `bog3RhsInt`,
  `bog3Miura`, `bog3MiuraInt`, `bog3Rhs_eq_bog3Miura`, `bog3RhsInt_eq_bog3MiuraInt`,
  `hasDerivWithinAt_bog3MiuraInt`, `hasDerivWithinAt_bog3Miura`.

## Formalization Notes

- On line 1372 of `main.tex`, the Hamiltonian equation for
  `\eqref{sumbf}` at `p = 2` prints `\overset \cdot b_1 = \{H_1^b, b_i\}_2^b` where
  `\overset \cdot b_i` is intended, formalized in `poissonSumb2_hamSumb1_coord`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_00288

section Helpers

private lemma diffAt_coord (N : ℕ) (i : Fin (N + 1)) (a : Fin (N + 1) → ℂ) :
    DifferentiableAt ℂ (fun x : Fin (N + 1) → ℂ ↦ x i) a :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (N + 1) ↦ ℂ) i).differentiableAt

private lemma fderiv_coord_single (N : ℕ) (i k : Fin (N + 1)) (a : Fin (N + 1) → ℂ) :
    fderiv ℂ (fun x : Fin (N + 1) → ℂ ↦ x i) a (Pi.single k 1) = if i = k then 1 else 0 := by
  have hproj : (fun x : Fin (N + 1) → ℂ ↦ x i) =
      ⇑(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (N + 1) ↦ ℂ) i) := rfl
  rw [hproj, ContinuousLinearMap.fderiv]; simp [Pi.single_apply]

private lemma fderiv_coord_mul_single (N : ℕ) (i j k : Fin (N + 1)) (a : Fin (N + 1) → ℂ) :
    fderiv ℂ (fun x : Fin (N + 1) → ℂ ↦ x i * x j) a (Pi.single k 1) =
      (if i = k then 1 else 0) * a j + a i * (if j = k then 1 else 0) := by
  rw [fderiv_fun_mul (diffAt_coord N i a) (diffAt_coord N j a)]
  simp only [add_apply, smul_apply, smul_eq_mul, fderiv_coord_single]; ring

private lemma fderiv_apply_eq_sum_single {N : ℕ} {F : (Fin (N + 1) → ℂ) → ℂ}
    {b : Fin (N + 1) → ℂ} (v : Fin (N + 1) → ℂ) :
    fderiv ℂ F b v = ∑ i : Fin (N + 1), v i * fderiv ℂ F b (Pi.single i 1) := by
  have hv : (∑ i : Fin (N + 1), v i • Pi.single i (1 : ℂ)) = v := by ext k; simp [Pi.single_apply]
  conv_lhs => rw [← hv]; simp [map_sum, map_smul, smul_eq_mul]

private lemma quadraticBracket_skew (π : ℕ → ℕ → ℂ) (hπ : ∀ i j, π i j = -π j i)
    (N : ℕ) (F G : (Fin (N + 1) → ℂ) → ℂ) (a : Fin (N + 1) → ℂ) :
    (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      π i.1 j.1 * a i * a j * fderiv ℂ F a (Pi.single i 1) * fderiv ℂ G a (Pi.single j 1)) =
    -(∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      π i.1 j.1 * a i * a j * fderiv ℂ G a (Pi.single i 1) * fderiv ℂ F a (Pi.single j 1)) := by
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hπ i.1 j.1]; ring

private lemma sum_fin_ite_val (M m : ℕ) (f : Fin M → ℂ) :
    (∑ k : Fin M, if k.1 = m then f k else 0) = if h : m < M then f ⟨m, h⟩ else 0 := by
  split_ifs with hm
  · simp [show ∀ k : Fin M, (k.1 = m) ↔ k = ⟨m, hm⟩ from
      fun k ↦ ⟨fun h ↦ Fin.ext h, fun h ↦ Fin.ext_iff.mp h⟩]
  · exact Finset.sum_eq_zero fun k _ ↦ by simp [show k.1 ≠ m from fun h ↦ hm (h ▸ k.isLt)]

private lemma sum_fin_ite_add_val (M d m : ℕ) (f : Fin M → ℂ) :
    (∑ k : Fin M, if k.1 + d = m then f k else 0) =
      if h : d ≤ m ∧ m - d < M then f ⟨m - d, h.2⟩ else 0 := by
  by_cases hd : d ≤ m
  · simp_rw [show ∀ k : Fin M, (k.1 + d = m) ↔ k.1 = m - d from fun k ↦ by omega]
    rw [sum_fin_ite_val]
    by_cases hm : m - d < M <;> simp [hd, hm]
  · simp only [hd, false_and, ↓reduceDIte]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [show k.1 + d ≠ m by omega]

private lemma sum_fin_min2 (d : ℕ) (f : ℕ → ℂ) :
    (∑ j : Fin (min 2 d), f j.1) = (if 1 ≤ d then f 0 else 0) + (if 2 ≤ d then f 1 else 0) := by
  rcases le_or_gt 2 d with h2 | h2
  · simp only [show 1 ≤ d by omega, h2, ↓reduceIte]
    rw [Fin.sum_univ_eq_sum_range, min_eq_left h2, Finset.sum_range_succ, Finset.sum_range_one]
  · interval_cases d <;> (rw [Fin.sum_univ_eq_sum_range]; simp)

private lemma prod_range_shift_one (g : ℕ → ℂ) (r : ℕ) :
    ∏ s ∈ Finset.range r, g (s + 1) = ∏ j ∈ Finset.Icc 1 r, g j :=
  Finset.prod_nbij' (fun s ↦ s + 1) (fun j ↦ j - 1)
    (fun s hs ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hs; omega))
    (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
    (fun _ _ ↦ by omega) (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega) (fun _ _ ↦ rfl)

private lemma sum_range_shift_one (g : ℕ → ℂ) (r : ℕ) :
    ∑ s ∈ Finset.range r, g (s + 1) = ∑ j ∈ Finset.Icc 1 r, g j :=
  Finset.sum_nbij' (fun s ↦ s + 1) (fun j ↦ j - 1)
    (fun s hs ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hs; omega))
    (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
    (fun _ _ ↦ by omega) (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega) (fun _ _ ↦ rfl)

private lemma prod_range_rev (g : ℕ → ℂ) (r : ℕ) :
    ∏ s ∈ Finset.range r, g (r - s) = ∏ j ∈ Finset.Icc 1 r, g j :=
  Finset.prod_nbij' (fun s ↦ r - s) (fun j ↦ r - j)
    (fun s hs ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hs; omega))
    (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
    (fun s hs ↦ by rw [Finset.mem_range] at hs; omega)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega) (fun _ _ ↦ rfl)

private lemma sum_range_rev (g : ℕ → ℂ) (r : ℕ) :
    ∑ s ∈ Finset.range r, g (r - s) = ∑ j ∈ Finset.Icc 1 r, g j :=
  Finset.sum_nbij' (fun s ↦ r - s) (fun j ↦ r - j)
    (fun s hs ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hs; omega))
    (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
    (fun s hs ↦ by rw [Finset.mem_range] at hs; omega)
    (fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega) (fun _ _ ↦ rfl)

end Helpers

/-! ### Nonlocal Quadratic Poisson Bracket for `\eqref{probf}` (`p = 2`) -/

section NonlocalPoissonProb2

/-- Skew-symmetric coefficient matrix `\pi_{ij}` of `\{\cdot, \cdot\}_2^a` at `p = 2`. -/
def piCoeff (i j : ℕ) : ℂ :=
  if j + 2 ≤ i then if (i - j) % 2 = 0 then 1 else -1
  else if i + 2 ≤ j then if (j - i) % 2 = 0 then -1 else 1 else 0
theorem piCoeff_def (i j : ℕ) : piCoeff i j =
    if j + 2 ≤ i then if (i - j) % 2 = 0 then 1 else -1
    else if i + 2 ≤ j then if (j - i) % 2 = 0 then -1 else 1 else 0 := by rfl
@[simp, grind =] theorem piCoeff_apply (i j : ℕ) : piCoeff i j =
    if j + 2 ≤ i then if (i - j) % 2 = 0 then 1 else -1
    else if i + 2 ≤ j then if (j - i) % 2 = 0 then -1 else 1 else 0 := by rfl

/-- Diagonal vanishing `\pi_{ii} = 0`. -/
theorem piCoeff_self (i : ℕ) : piCoeff i i = 0 := by simp [piCoeff]

/-- Skew-symmetry `\pi_{ij} = -\pi_{ji}`. -/
theorem piCoeff_skew (i j : ℕ) : piCoeff i j = -piCoeff j i := by
  simp only [piCoeff]
  by_cases h1 : j + 2 ≤ i <;> by_cases h2 : i + 2 ≤ j
  · omega
  · simp only [h1, h2, ↓reduceIte]; split_ifs <;> ring1
  · simp only [h1, h2, ↓reduceIte]; split_ifs <;> ring1
  · simp only [h1, h2, ↓reduceIte]; ring1

/-- Explicit piecewise formula for `\pi_{ij}` when `j ≤ i`. -/
theorem piCoeff_of_ge {i j : ℕ} (hij : j ≤ i) :
    piCoeff i j = if i - j ≤ 1 then 0 else if (i - j) % 2 = 0 then 1 else -1 := by
  simp only [piCoeff, show ¬(i + 2 ≤ j) by omega, ↓reduceIte]
  by_cases h2 : j + 2 ≤ i <;> simp [h2, show (i - j ≤ 1) ↔ ¬(j + 2 ≤ i) by omega]

/-- Hamiltonian `H_2^a = \sum_{i=0}^{N-1} a_i a_{i+1}` for `\eqref{probf}` at `p = 2`. -/
def hamProb2 (N : ℕ) (a : Fin (N + 1) → ℂ) : ℂ := ∑ i : Fin N, a i.castSucc * a i.succ
theorem hamProb2_def (N : ℕ) (a : Fin (N + 1) → ℂ) :
    hamProb2 N a = ∑ i : Fin N, a i.castSucc * a i.succ := by rfl
@[simp, grind =] theorem hamProb2_apply (N : ℕ) (a : Fin (N + 1) → ℂ) :
    hamProb2 N a = ∑ i : Fin N, a i.castSucc * a i.succ := by rfl

/-- Nonlocal quadratic Poisson bracket `\{F, G\}_2^a` for `\eqref{probf}` at `p = 2`. -/
def poissonProb2 (N : ℕ) (F G : (Fin (N + 1) → ℂ) → ℂ) (a : Fin (N + 1) → ℂ) : ℂ :=
  ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
    piCoeff i.1 j.1 * a i * a j * fderiv ℂ F a (Pi.single i 1) * fderiv ℂ G a (Pi.single j 1)
theorem poissonProb2_def (N : ℕ) (F G : (Fin (N + 1) → ℂ) → ℂ) (a : Fin (N + 1) → ℂ) :
    poissonProb2 N F G a = ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      piCoeff i.1 j.1 * a i * a j * fderiv ℂ F a (Pi.single i 1) *
        fderiv ℂ G a (Pi.single j 1) := by rfl
@[simp, grind =] theorem poissonProb2_apply (N : ℕ) (F G : (Fin (N + 1) → ℂ) → ℂ)
    (a : Fin (N + 1) → ℂ) : poissonProb2 N F G a = ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      piCoeff i.1 j.1 * a i * a j * fderiv ℂ F a (Pi.single i 1) *
        fderiv ℂ G a (Pi.single j 1) := by rfl

/-- Coordinate bracket `\{a_i, a_j\}_2^a = \pi_{ij} a_i a_j`. -/
theorem poissonProb2_coord (N : ℕ) (i j : Fin (N + 1)) (a : Fin (N + 1) → ℂ) :
    poissonProb2 N (fun x ↦ x i) (fun x ↦ x j) a = piCoeff i.1 j.1 * a i * a j := by
  simp [poissonProb2, fderiv_coord_single, Finset.sum_ite_eq]

/-- Skew-symmetry `\{F, G\}_2^a = -\{G, F\}_2^a`. -/
theorem poissonProb2_skew (N : ℕ) (F G : (Fin (N + 1) → ℂ) → ℂ) (a : Fin (N + 1) → ℂ) :
    poissonProb2 N F G a = -poissonProb2 N G F a :=
  quadraticBracket_skew piCoeff piCoeff_skew N F G a

private lemma piCoeff_telescope (m i : ℕ) :
    piCoeff m i + piCoeff (m + 1) i =
      (if m = i + 1 then 1 else 0) - (if m + 2 = i then 1 else 0) := by
  by_cases h1 : i + 2 ≤ m
  · have hpar : ((m + 1 - i) % 2 = 0) ↔ ¬((m - i) % 2 = 0) := by omega
    simp only [piCoeff, h1, show i + 2 ≤ m + 1 by omega, hpar, ↓reduceIte,
      show m ≠ i + 1 by omega, show m + 2 ≠ i by omega]
    by_cases hp : (m - i) % 2 = 0 <;> simp [hp]
  · by_cases h2 : m + 2 ≤ i
    · by_cases h2' : m + 2 = i
      · obtain rfl : i = m + 2 := h2'.symm
        simp only [piCoeff]; split_ifs <;> (first | ring1 | (exfalso; omega))
      · have hpar : ((i - (m + 1)) % 2 = 0) ↔ ¬((i - m) % 2 = 0) := by omega
        simp only [piCoeff, h1, show ¬(i + 2 ≤ m + 1) by omega, h2,
          show m + 1 + 2 ≤ i by omega, hpar, ↓reduceIte, show m ≠ i + 1 by omega, h2']
        by_cases hp : (i - m) % 2 = 0 <;> simp [hp]
    · simp only [piCoeff, h1, h2, ↓reduceIte]
      split_ifs <;> (first | ring1 | (exfalso; omega))

/-- Hamiltonian representation `\dot a_i = \{H_2^a, a_i\}_2^a` of the finite multiplicative
Bogoyavlensky lattice `\eqref{probf}` at `p = 2`. -/
theorem poissonProb2_hamProb2_coord (N : ℕ) (i : Fin (N + 1)) (a : Fin (N + 1) → ℂ) :
    poissonProb2 N (hamProb2 N) (fun a ↦ a i) a = probFinRhs 2 N a i := by
  have hdiff : ∀ m ∈ (Finset.univ : Finset (Fin N)),
      DifferentiableAt ℂ (fun x : Fin (N + 1) → ℂ ↦ x m.castSucc * x m.succ) a := fun m _ ↦
    (diffAt_coord N m.castSucc a).mul (diffAt_coord N m.succ a)
  have hham : hamProb2 N = fun x ↦ ∑ m : Fin N, x m.castSucc * x m.succ := rfl
  simp only [poissonProb2, fderiv_coord_single, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hham]
  simp_rw [fderiv_fun_sum hdiff, sum_apply, fderiv_coord_mul_single]
  have hswap : (∑ k : Fin (N + 1), piCoeff k.1 i.1 * a k * a i *
        ∑ m : Fin N, ((if m.castSucc = k then 1 else 0) * a m.succ +
          a m.castSucc * (if m.succ = k then 1 else 0))) =
      a i * ∑ m : Fin N, (piCoeff m.1 i.1 + piCoeff (m.1 + 1) i.1) *
        (a m.castSucc * a m.succ) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsplit : (∑ k : Fin (N + 1), piCoeff k.1 i.1 * a k * a i *
          ((if m.castSucc = k then 1 else 0) * a m.succ +
            a m.castSucc * (if m.succ = k then 1 else 0))) =
        (∑ k : Fin (N + 1),
          if m.castSucc = k then piCoeff k.1 i.1 * a k * a i * a m.succ else 0) +
        (∑ k : Fin (N + 1),
          if m.succ = k then piCoeff k.1 i.1 * a k * a i * a m.castSucc else 0) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    rw [hsplit]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Fin.val_castSucc, Fin.val_succ]; ring
  rw [hswap]
  simp_rw [piCoeff_telescope _ i.1, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  rw [sum_fin_ite_val, sum_fin_ite_add_val, probFinRhs_apply]; congr 1; congr 1
  · by_cases hi : i.1 + 2 ≤ N
    · simp [hi, show i.1 + 1 < N by omega, Fin.prod_univ_two]
    · simp [hi, show ¬(i.1 + 1 < N) by omega]
  · by_cases hi : 2 ≤ i.1
    · simp only [hi, show i.1 - 2 < N by omega, and_self, ↓reduceDIte, Fin.prod_univ_two,
        Fin.val_zero, Fin.val_one]
      rw [mul_comm]; congr 2; ext; simp; omega
    · simp [hi]

end NonlocalPoissonProb2

/-! ### Local Quadratic Poisson Bracket for `\eqref{sumbf}` (`p = 2`) -/

section LocalPoissonSumb2

/-- Skew-symmetric coefficient matrix `\pi_{ij}^b` of `\{\cdot, \cdot\}_2^b` at `p = 2`. -/
def piSumbCoeff (i j : ℕ) : ℂ :=
  if i = j + 1 then 1 else if i = j + 2 then 1
  else if j = i + 1 then -1 else if j = i + 2 then -1 else 0
theorem piSumbCoeff_def (i j : ℕ) : piSumbCoeff i j =
    if i = j + 1 then 1 else if i = j + 2 then 1
    else if j = i + 1 then -1 else if j = i + 2 then -1 else 0 := by rfl
@[simp, grind =] theorem piSumbCoeff_apply (i j : ℕ) : piSumbCoeff i j =
    if i = j + 1 then 1 else if i = j + 2 then 1
    else if j = i + 1 then -1 else if j = i + 2 then -1 else 0 := by rfl

/-- Skew-symmetry `\pi_{ij}^b = -\pi_{ji}^b`. -/
theorem piSumbCoeff_skew (i j : ℕ) : piSumbCoeff i j = -piSumbCoeff j i := by
  simp only [piSumbCoeff]; split_ifs <;> (first | ring1 | (exfalso; omega))

/-- Hamiltonian `H_1^b = \sum_{i=0}^N b_i` for `\eqref{sumbf}` at `p = 2`. -/
def hamSumb1 (N : ℕ) (b : Fin (N + 1) → ℂ) : ℂ := ∑ i : Fin (N + 1), b i
theorem hamSumb1_def (N : ℕ) (b : Fin (N + 1) → ℂ) :
    hamSumb1 N b = ∑ i : Fin (N + 1), b i := by rfl
@[simp, grind =] theorem hamSumb1_apply (N : ℕ) (b : Fin (N + 1) → ℂ) :
    hamSumb1 N b = ∑ i : Fin (N + 1), b i := by rfl

/-- Local quadratic Poisson bracket `\{F, G\}_2^b` for `\eqref{sumbf}` at `p = 2`. -/
def poissonSumb2 (N : ℕ) (F G : (Fin (N + 1) → ℂ) → ℂ) (b : Fin (N + 1) → ℂ) : ℂ :=
  ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
    piSumbCoeff i.1 j.1 * b i * b j * fderiv ℂ F b (Pi.single i 1) * fderiv ℂ G b (Pi.single j 1)
theorem poissonSumb2_def (N : ℕ) (F G : (Fin (N + 1) → ℂ) → ℂ) (b : Fin (N + 1) → ℂ) :
    poissonSumb2 N F G b = ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      piSumbCoeff i.1 j.1 * b i * b j * fderiv ℂ F b (Pi.single i 1) *
        fderiv ℂ G b (Pi.single j 1) := by rfl
@[simp, grind =] theorem poissonSumb2_apply (N : ℕ) (F G : (Fin (N + 1) → ℂ) → ℂ)
    (b : Fin (N + 1) → ℂ) : poissonSumb2 N F G b = ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
      piSumbCoeff i.1 j.1 * b i * b j * fderiv ℂ F b (Pi.single i 1) *
        fderiv ℂ G b (Pi.single j 1) := by rfl

/-- Coordinate bracket `\{b_i, b_j\}_2^b = \pi_{ij}^b b_i b_j`. -/
theorem poissonSumb2_coord (N : ℕ) (i j : Fin (N + 1)) (b : Fin (N + 1) → ℂ) :
    poissonSumb2 N (fun x ↦ x i) (fun x ↦ x j) b = piSumbCoeff i.1 j.1 * b i * b j := by
  simp [poissonSumb2, fderiv_coord_single, Finset.sum_ite_eq]

/-- Nearest-neighbor coordinate bracket `\{b_{i+1}, b_i\}_2^b = b_{i+1} b_i`. -/
theorem poissonSumb2_coord_succ (N : ℕ) (i : ℕ) (hi : i + 1 ≤ N) (b : Fin (N + 1) → ℂ) :
    poissonSumb2 N (fun x ↦ x ⟨i + 1, by omega⟩) (fun x ↦ x ⟨i, by omega⟩) b =
      b ⟨i + 1, by omega⟩ * b ⟨i, by omega⟩ := by
  rw [poissonSumb2_coord]; simp [piSumbCoeff]

/-- Next-nearest-neighbor coordinate bracket `\{b_{i+2}, b_i\}_2^b = b_{i+2} b_i`. -/
theorem poissonSumb2_coord_succ_two (N : ℕ) (i : ℕ) (hi : i + 2 ≤ N) (b : Fin (N + 1) → ℂ) :
    poissonSumb2 N (fun x ↦ x ⟨i + 2, by omega⟩) (fun x ↦ x ⟨i, by omega⟩) b =
      b ⟨i + 2, by omega⟩ * b ⟨i, by omega⟩ := by
  rw [poissonSumb2_coord]; simp [piSumbCoeff]

/-- Locality of `\{\cdot, \cdot\}_2^b`: `\{b_i, b_j\}_2^b = 0` whenever `|i - j| > 2`. -/
theorem poissonSumb2_coord_zero_of_two_lt_dist (N : ℕ) (i j : Fin (N + 1))
    (hij : 2 < Int.natAbs ((i.1 : ℤ) - j.1)) (b : Fin (N + 1) → ℂ) :
    poissonSumb2 N (fun x ↦ x i) (fun x ↦ x j) b = 0 := by
  rw [poissonSumb2_coord]; simp only [piSumbCoeff]
  split_ifs <;> (first | ring1 | (exfalso; omega))

/-- Skew-symmetry `\{F, G\}_2^b = -\{G, F\}_2^b`. -/
theorem poissonSumb2_skew (N : ℕ) (F G : (Fin (N + 1) → ℂ) → ℂ) (b : Fin (N + 1) → ℂ) :
    poissonSumb2 N F G b = -poissonSumb2 N G F b :=
  quadraticBracket_skew piSumbCoeff piSumbCoeff_skew N F G b

/-- Hamiltonian representation `\dot b_i = \{H_1^b, b_i\}_2^b` of the finite additive
Bogoyavlensky lattice `\eqref{sumbf}` at `p = 2` (correcting the `\dot b_1` print typo on
line 1372 of `main.tex`). -/
theorem poissonSumb2_hamSumb1_coord (N : ℕ) (i : Fin (N + 1)) (b : Fin (N + 1) → ℂ) :
    poissonSumb2 N (hamSumb1 N) (fun b ↦ b i) b = sumbFinRhs 2 N b i := by
  have hham : hamSumb1 N = fun x ↦ ∑ m : Fin (N + 1), x m := rfl
  simp only [poissonSumb2, fderiv_coord_single, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hham]
  simp_rw [fderiv_fun_sum (fun m _ ↦ diffAt_coord N m b), sum_apply, fderiv_coord_single]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
  have hfactor : (∑ k : Fin (N + 1), piSumbCoeff k.1 i.1 * b k * b i) =
      b i * ∑ k : Fin (N + 1), piSumbCoeff k.1 i.1 * b k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfactor, sumbFinRhs_apply]; congr 1
  have hsplit : ∀ k : Fin (N + 1), piSumbCoeff k.1 i.1 * b k =
      ((if k.1 = i.1 + 1 then b k else 0) + (if k.1 = i.1 + 2 then b k else 0)) -
        ((if k.1 + 1 = i.1 then b k else 0) + (if k.1 + 2 = i.1 then b k else 0)) := fun k ↦ by
    simp only [piSumbCoeff]; split_ifs <;> (first | ring1 | (exfalso; omega))
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_fin_ite_val, sum_fin_ite_add_val]
  congr 1
  · let fR : ℕ → ℂ := fun u ↦ if h : i.1 + u + 1 < N + 1 then b ⟨i.1 + u + 1, h⟩ else 0
    have hR : (∑ j : Fin (min 2 (N - i.1)), b ⟨i.1 + j.1 + 1, by omega⟩) =
        ∑ j : Fin (min 2 (N - i.1)), fR j.1 := Finset.sum_congr rfl fun j _ ↦ by
      have hj := lt_min_iff.mp j.isLt; have hlt : i.1 + j.1 + 1 < N + 1 := by omega
      simp only [fR, hlt, ↓reduceDIte]
    rw [hR, sum_fin_min2]; simp only [fR, show 1 ≤ N - i.1 ↔ i.1 + 1 < N + 1 by omega,
      show 2 ≤ N - i.1 ↔ i.1 + 2 < N + 1 by omega]; split_ifs <;> rfl
  · let fL : ℕ → ℂ := fun u ↦ if h : u + 1 ≤ i.1 then b ⟨i.1 - (u + 1), by omega⟩ else 0
    have hL : (∑ j : Fin (min 2 i.1), b ⟨i.1 - (j.1 + 1), by omega⟩) =
        ∑ j : Fin (min 2 i.1), fL j.1 := Finset.sum_congr rfl fun j _ ↦ by
      have hj := lt_min_iff.mp j.isLt; have hle : j.1 + 1 ≤ i.1 := by omega
      simp only [fL, hle, ↓reduceDIte]
    rw [hL, sum_fin_min2]; simp only [fL, show (1 ≤ i.1 ∧ i.1 - 1 < N + 1) ↔ 1 ≤ i.1 by omega,
      show (2 ≤ i.1 ∧ i.1 - 2 < N + 1) ↔ 2 ≤ i.1 by omega]; split_ifs <;> rfl

end LocalPoissonSumb2

/-! ### Miura Compatibility of Hamiltonians and Poisson Brackets (`p = 2`) -/

section MiuraHamiltonianCompat

/-- The finite Miura transformation `b_i = a_i a_{i+1}` sends `H_2^a` to `H_1^b`. -/
theorem hamSumb1_miuraForwardFin (n₀ : ℕ) (a : Fin (n₀ + 2) → ℂ) :
    hamSumb1 n₀ (miuraForwardFin 2 n₀ a) = hamProb2 (n₀ + 1) a := by
  simp only [hamSumb1_apply, miuraForwardFin_apply, Fin.prod_univ_two, hamProb2_apply]; rfl

private lemma piCoeff_four_sum_eq_piSumbCoeff (i j : ℕ) :
    piCoeff i j + piCoeff i (j + 1) + piCoeff (i + 1) j + piCoeff (i + 1) (j + 1) =
      piSumbCoeff i j := by
  have hsum : piCoeff i j + piCoeff i (j + 1) + piCoeff (i + 1) j + piCoeff (i + 1) (j + 1) =
      (piCoeff i j + piCoeff (i + 1) j) + (piCoeff i (j + 1) + piCoeff (i + 1) (j + 1)) := by ring
  rw [hsum, piCoeff_telescope i j, piCoeff_telescope i (j + 1)]
  simp only [piSumbCoeff]; split_ifs <;> (first | ring1 | (exfalso; omega))

private lemma differentiableAt_miuraForwardFin_coord (n₀ : ℕ) (i : Fin (n₀ + 1))
    (a : Fin (n₀ + 2) → ℂ) :
    DifferentiableAt ℂ (fun x : Fin (n₀ + 2) → ℂ ↦ miuraForwardFin 2 n₀ x i) a := by
  have heq : (fun x : Fin (n₀ + 2) → ℂ ↦ miuraForwardFin 2 n₀ x i) =
      fun x ↦ x ⟨i.1, by omega⟩ * x ⟨i.1 + 1, by omega⟩ := by
    ext x; simp [miuraForwardFin_apply, Fin.prod_univ_two]
  rw [heq]; exact (diffAt_coord (n₀ + 1) ⟨i.1, by omega⟩ a).mul
    (diffAt_coord (n₀ + 1) ⟨i.1 + 1, by omega⟩ a)

private lemma fderiv_miuraForwardFin_coord_single (n₀ : ℕ) (i : Fin (n₀ + 1))
    (k : Fin (n₀ + 2)) (a : Fin (n₀ + 2) → ℂ) :
    fderiv ℂ (fun x : Fin (n₀ + 2) → ℂ ↦ miuraForwardFin 2 n₀ x i) a (Pi.single k 1) =
      (if i.1 = k.1 then 1 else 0) * a ⟨i.1 + 1, by omega⟩ +
        a ⟨i.1, by omega⟩ * (if i.1 + 1 = k.1 then 1 else 0) := by
  have heq : (fun x : Fin (n₀ + 2) → ℂ ↦ miuraForwardFin 2 n₀ x i) =
      fun x ↦ x ⟨i.1, by omega⟩ * x ⟨i.1 + 1, by omega⟩ := by
    ext x; simp [miuraForwardFin_apply, Fin.prod_univ_two]
  rw [heq, fderiv_coord_mul_single]
  simp [show ((⟨i.1, by omega⟩ : Fin (n₀ + 2)) = k) ↔ i.1 = k.1 from Fin.ext_iff,
    show ((⟨i.1 + 1, by omega⟩ : Fin (n₀ + 2)) = k) ↔ i.1 + 1 = k.1 from Fin.ext_iff]

/-- Coordinate Poisson bracket compatibility under `b_i = a_i a_{i+1}`. -/
theorem poissonProb2_miuraForwardFin_coord (n₀ : ℕ) (i j : Fin (n₀ + 1))
    (a : Fin (n₀ + 2) → ℂ) :
    poissonProb2 (n₀ + 1) (fun x ↦ miuraForwardFin 2 n₀ x i)
      (fun x ↦ miuraForwardFin 2 n₀ x j) a =
      poissonSumb2 n₀ (fun b ↦ b i) (fun b ↦ b j) (miuraForwardFin 2 n₀ a) := by
  rw [poissonSumb2_coord]; simp only [poissonProb2, fderiv_miuraForwardFin_coord_single]
  set bi0 : Fin (n₀ + 2) := ⟨i.1, by omega⟩; set bi1 : Fin (n₀ + 2) := ⟨i.1 + 1, by omega⟩
  set bj0 : Fin (n₀ + 2) := ⟨j.1, by omega⟩; set bj1 : Fin (n₀ + 2) := ⟨j.1 + 1, by omega⟩
  have hexpand : ∀ k l : Fin (n₀ + 2),
      piCoeff k.1 l.1 * a k * a l *
        ((if i.1 = k.1 then 1 else 0) * a bi1 + a bi0 * (if i.1 + 1 = k.1 then 1 else 0)) *
        ((if j.1 = l.1 then 1 else 0) * a bj1 + a bj0 * (if j.1 + 1 = l.1 then 1 else 0)) =
      (if k = bi0 then (if l = bj0 then piCoeff i.1 j.1 * a bi0 * a bi1 * a bj0 * a bj1 else 0) +
        (if l = bj1 then piCoeff i.1 (j.1 + 1) * a bi0 * a bi1 * a bj0 * a bj1 else 0) else 0) +
      (if k = bi1 then
        (if l = bj0 then piCoeff (i.1 + 1) j.1 * a bi0 * a bi1 * a bj0 * a bj1 else 0) +
        (if l = bj1 then piCoeff (i.1 + 1) (j.1 + 1) * a bi0 * a bi1 * a bj0 * a bj1 else 0)
        else 0) := by
    intro k l
    simp only [
      show (i.1 = k.1) ↔ k = bi0 from ⟨fun h ↦ Fin.ext h.symm, fun h ↦ (Fin.ext_iff.mp h).symm⟩,
      show (i.1 + 1 = k.1) ↔ k = bi1 from ⟨fun h ↦ Fin.ext h.symm, fun h ↦ (Fin.ext_iff.mp h).symm⟩,
      show (j.1 = l.1) ↔ l = bj0 from ⟨fun h ↦ Fin.ext h.symm, fun h ↦ (Fin.ext_iff.mp h).symm⟩,
      show (j.1 + 1 = l.1) ↔ l = bj1 from ⟨fun h ↦ Fin.ext h.symm, fun h ↦ (Fin.ext_iff.mp h).symm⟩]
    have hbi : bi0 ≠ bi1 := by simp [bi0, bi1, Fin.ext_iff]
    have hbj : bj0 ≠ bj1 := by simp [bj0, bj1, Fin.ext_iff]
    split_ifs <;> subst_vars <;> first | ring1 | contradiction
  simp only [hexpand, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hmiura_i : miuraForwardFin 2 n₀ a i = a bi0 * a bi1 := by
    simp [miuraForwardFin_apply, Fin.prod_univ_two, bi0, bi1]
  have hmiura_j : miuraForwardFin 2 n₀ a j = a bj0 * a bj1 := by
    simp [miuraForwardFin_apply, Fin.prod_univ_two, bj0, bj1]
  rw [hmiura_i, hmiura_j, ← piCoeff_four_sum_eq_piSumbCoeff i.1 j.1]; ring

private lemma mul_sum_mul_sum {N : ℕ} (c : ℂ) (f g : Fin N → ℂ) :
    c * (∑ i : Fin N, f i) * (∑ j : Fin N, g j) = ∑ i : Fin N, ∑ j : Fin N, c * f i * g j := by
  calc c * (∑ i : Fin N, f i) * (∑ j : Fin N, g j)
      = (∑ i : Fin N, c * f i) * ∑ j : Fin N, g j := by rw [Finset.mul_sum Finset.univ f c]
    _ = ∑ i : Fin N, c * f i * ∑ j : Fin N, g j := Finset.sum_mul _ _ _
    _ = ∑ i : Fin N, ∑ j : Fin N, c * f i * g j :=
      Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _

private lemma four_sum_swap {M N : ℕ} (f : Fin M → Fin M → Fin N → Fin N → ℂ) :
    (∑ k : Fin M, ∑ l : Fin M, ∑ i : Fin N, ∑ j : Fin N, f k l i j) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin M, ∑ l : Fin M, f k l i j := by
  have h1 : ∀ k : Fin M, (∑ l : Fin M, ∑ i : Fin N, ∑ j : Fin N, f k l i j) =
      ∑ i : Fin N, ∑ j : Fin N, ∑ l : Fin M, f k l i j := fun k ↦ by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  simp_rw [h1]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

/-- General Poisson morphism property of `\Phi = \mathrm{miuraForwardFin}\ 2\ n_0`:
`\{F \circ \Phi, G \circ \Phi\}_2^a(a) = \{F, G\}_2^b(\Phi(a))`. -/
theorem poissonProb2_pullback_miuraForwardFin (n₀ : ℕ) {F G : (Fin (n₀ + 1) → ℂ) → ℂ}
    {a : Fin (n₀ + 2) → ℂ}
    (hF : DifferentiableAt ℂ F (miuraForwardFin 2 n₀ a))
    (hG : DifferentiableAt ℂ G (miuraForwardFin 2 n₀ a)) :
    poissonProb2 (n₀ + 1) (F ∘ miuraForwardFin 2 n₀) (G ∘ miuraForwardFin 2 n₀) a =
      poissonSumb2 n₀ F G (miuraForwardFin 2 n₀ a) := by
  have hPhi : DifferentiableAt ℂ (miuraForwardFin 2 n₀) a :=
    differentiableAt_pi.mpr fun i ↦ differentiableAt_miuraForwardFin_coord n₀ i a
  have hchain : ∀ (H : (Fin (n₀ + 1) → ℂ) → ℂ),
      DifferentiableAt ℂ H (miuraForwardFin 2 n₀ a) → ∀ k : Fin (n₀ + 2),
      fderiv ℂ (H ∘ miuraForwardFin 2 n₀) a (Pi.single k 1) =
        ∑ i : Fin (n₀ + 1), fderiv ℂ (fun x ↦ miuraForwardFin 2 n₀ x i) a (Pi.single k 1) *
          fderiv ℂ H (miuraForwardFin 2 n₀ a) (Pi.single i 1) := fun H hH k ↦ by
    rw [fderiv_comp a hH hPhi, ContinuousLinearMap.comp_apply, fderiv_apply_eq_sum_single]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [fderiv_pi fun m ↦ differentiableAt_miuraForwardFin_coord n₀ m a,
        ContinuousLinearMap.pi_apply]
  simp only [poissonProb2, hchain F hF, hchain G hG]
  simp_rw [mul_sum_mul_sum]; rw [four_sum_swap]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← poissonSumb2_coord, ← poissonProb2_miuraForwardFin_coord, poissonProb2_apply]
  simp_rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

end MiuraHamiltonianCompat

/-! ### Third Bogoyavlensky Lattice `\eqref{bog3}` and its Miura Transformation -/

section ThirdBogoyavlensky

/-- Right-hand side of the semi-infinite third Bogoyavlensky lattice `\eqref{bog3}`. -/
def bog3Rhs (r : ℕ) (c : ℕ → ℂ) (i : ℕ) : ℂ :=
  c i ^ 2 * ((∏ j ∈ Finset.Icc 1 r, c (i + j)) -
    if r ≤ i then ∏ j ∈ Finset.Icc 1 r, c (i - j) else 0)
theorem bog3Rhs_def (r : ℕ) (c : ℕ → ℂ) (i : ℕ) : bog3Rhs r c i =
    c i ^ 2 * ((∏ j ∈ Finset.Icc 1 r, c (i + j)) -
      if r ≤ i then ∏ j ∈ Finset.Icc 1 r, c (i - j) else 0) := by rfl
@[simp, grind =] theorem bog3Rhs_apply (r : ℕ) (c : ℕ → ℂ) (i : ℕ) : bog3Rhs r c i =
    c i ^ 2 * ((∏ j ∈ Finset.Icc 1 r, c (i + j)) -
      if r ≤ i then ∏ j ∈ Finset.Icc 1 r, c (i - j) else 0) := by rfl

/-- Right-hand side of the bi-infinite third Bogoyavlensky lattice `\eqref{bog3}` on
`\mathbb{Z}`. -/
def bog3RhsInt (r : ℕ) (c : ℤ → ℂ) (i : ℤ) : ℂ :=
  c i ^ 2 * ((∏ j ∈ Finset.Icc 1 r, c (i + j)) - ∏ j ∈ Finset.Icc 1 r, c (i - j))
theorem bog3RhsInt_def (r : ℕ) (c : ℤ → ℂ) (i : ℤ) : bog3RhsInt r c i =
    c i ^ 2 * ((∏ j ∈ Finset.Icc 1 r, c (i + j)) - ∏ j ∈ Finset.Icc 1 r, c (i - j)) := by rfl
@[simp, grind =] theorem bog3RhsInt_apply (r : ℕ) (c : ℤ → ℂ) (i : ℤ) : bog3RhsInt r c i =
    c i ^ 2 * ((∏ j ∈ Finset.Icc 1 r, c (i + j)) - ∏ j ∈ Finset.Icc 1 r, c (i - j)) := by rfl

/-- Semi-infinite Bogoyavlensky Miura transformation `b_i = c_i c_{i+1} \cdots c_{i+r}`. -/
def bog3Miura (r : ℕ) (c : ℕ → ℂ) (i : ℕ) : ℂ := ∏ s ∈ Finset.range (r + 1), c (i + s)
theorem bog3Miura_def : bog3Miura = fun r c i ↦ ∏ s ∈ Finset.range (r + 1), c (i + s) := by rfl
@[simp, grind =] theorem bog3Miura_apply (r : ℕ) (c : ℕ → ℂ) (i : ℕ) :
    bog3Miura r c i = ∏ s ∈ Finset.range (r + 1), c (i + s) := by rfl

/-- Bi-infinite Bogoyavlensky Miura transformation `b_i = c_i c_{i+1} \cdots c_{i+r}` on
`\mathbb{Z}`. -/
def bog3MiuraInt (r : ℕ) (c : ℤ → ℂ) (i : ℤ) : ℂ := ∏ s ∈ Finset.range (r + 1), c (i + s)
theorem bog3MiuraInt_def :
    bog3MiuraInt = fun r c i ↦ ∏ s ∈ Finset.range (r + 1), c (i + s) := by rfl
@[simp, grind =] theorem bog3MiuraInt_apply (r : ℕ) (c : ℤ → ℂ) (i : ℤ) :
    bog3MiuraInt r c i = ∏ s ∈ Finset.range (r + 1), c (i + s) := by rfl

/-- Expressing `bog3Rhs r c i` via `b := bog3Miura r c`. -/
theorem bog3Rhs_eq_bog3Miura (r : ℕ) (c : ℕ → ℂ) (i : ℕ) :
    bog3Rhs r c i = c i * (bog3Miura r c i - if r ≤ i then bog3Miura r c (i - r) else 0) := by
  rw [bog3Rhs_apply, sq, mul_assoc, mul_sub]; congr 1
  have h1 : c i * ∏ j ∈ Finset.Icc 1 r, c (i + j) = bog3Miura r c i := by
    rw [bog3Miura_apply, Finset.prod_range_succ', prod_range_shift_one (fun j ↦ c (i + j)) r,
      add_zero, mul_comm]
  rw [h1]; congr 1; split_ifs with hri
  · rw [bog3Miura_apply, Finset.prod_range_succ]
    have hsub : ∏ s ∈ Finset.range r, c (i - r + s) = ∏ s ∈ Finset.range r, c (i - (r - s)) :=
      Finset.prod_congr rfl fun s hs ↦ by rw [Finset.mem_range] at hs; congr 1; omega
    rw [hsub, prod_range_rev (fun j ↦ c (i - j)) r, show i - r + r = i by omega, mul_comm]
  · ring

/-- Expressing `bog3RhsInt r c i` via `b := bog3MiuraInt r c`. -/
theorem bog3RhsInt_eq_bog3MiuraInt (r : ℕ) (c : ℤ → ℂ) (i : ℤ) :
    bog3RhsInt r c i = c i * (bog3MiuraInt r c i - bog3MiuraInt r c (i - r)) := by
  rw [bog3RhsInt_apply, sq, mul_assoc, mul_sub, bog3MiuraInt_apply, bog3MiuraInt_apply,
    Finset.prod_range_succ', Finset.prod_range_succ, Nat.cast_zero, add_zero, sub_add_cancel]
  have hs2 : ∏ s ∈ Finset.range r, c (i - r + s) =
      ∏ s ∈ Finset.range r, c (i - ((r - s : ℕ) : ℤ)) :=
    Finset.prod_congr rfl fun s hs ↦ by rw [Finset.mem_range] at hs; congr 1; omega
  rw [prod_range_shift_one (fun j : ℕ ↦ c (i + j)) r, hs2,
    prod_range_rev (fun j : ℕ ↦ c (i - j)) r]; ring

/-- Differentiating `b_i = c_i c_{i+1} \cdots c_{i+r}` sends `bog3RhsInt r` to `sumbRhsInt r`. -/
theorem hasDerivWithinAt_bog3MiuraInt {r : ℕ} {c : ℝ → ℤ → ℂ} {s : Set ℝ} {t : ℝ}
    (hc : ∀ j : ℤ, HasDerivWithinAt (fun τ ↦ c τ j) (bog3RhsInt r (c t) j) s t) (i : ℤ) :
    HasDerivWithinAt (fun τ ↦ bog3MiuraInt r (c τ) i)
      (sumbRhsInt r (bog3MiuraInt r (c t)) i) s t := by
  simp only [bog3MiuraInt_apply]
  refine (HasDerivWithinAt.fun_finsetProd (u := Finset.range (r + 1))
    fun u _ ↦ hc (i + u)).congr_deriv ?_
  have hterm : ∀ u ∈ Finset.range (r + 1),
      (∏ v ∈ (Finset.range (r + 1)).erase u, c t (i + v)) • bog3RhsInt r (c t) (i + u) =
        bog3MiuraInt r (c t) i *
          (bog3MiuraInt r (c t) (i + u) - bog3MiuraInt r (c t) (i + u - r)) := fun u hu ↦ by
    rw [smul_eq_mul, bog3RhsInt_eq_bog3MiuraInt, ← mul_assoc, mul_comm _ (c t (i + u)),
      Finset.mul_prod_erase (Finset.range (r + 1)) (fun v : ℕ ↦ c t (i + (v : ℤ))) hu,
      ← bog3MiuraInt_apply]
  have hs2 : ∑ u ∈ Finset.range r, bog3MiuraInt r (c t) (i + u - r) =
      ∑ u ∈ Finset.range r, bog3MiuraInt r (c t) (i - ((r - u : ℕ) : ℤ)) :=
    Finset.sum_congr rfl fun u hu ↦ by rw [Finset.mem_range] at hu; congr 1; omega
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_range_succ' (fun u ↦ bog3MiuraInt r (c t) (i + u)),
    Finset.sum_range_succ (fun u ↦ bog3MiuraInt r (c t) (i + u - r)),
    Nat.cast_zero, add_zero, add_sub_cancel_right,
    sum_range_shift_one (fun j : ℕ ↦ bog3MiuraInt r (c t) (i + j)) r, hs2,
    sum_range_rev (fun j : ℕ ↦ bog3MiuraInt r (c t) (i - j)) r, sumbRhsInt_apply]; ring

/-- Differentiating `b_i = c_i c_{i+1} \cdots c_{i+r}` sends `bog3Rhs r` to `sumbRhs r`. -/
theorem hasDerivWithinAt_bog3Miura {r : ℕ} {c : ℝ → ℕ → ℂ} {s : Set ℝ} {t : ℝ}
    (hc : ∀ j : ℕ, HasDerivWithinAt (fun τ ↦ c τ j) (bog3Rhs r (c t) j) s t) (i : ℕ) :
    HasDerivWithinAt (fun τ ↦ bog3Miura r (c τ) i)
      (sumbRhs r (bog3Miura r (c t)) i) s t := by
  simp only [bog3Miura_apply]
  refine (HasDerivWithinAt.fun_finsetProd (u := Finset.range (r + 1))
    fun u _ ↦ hc (i + u)).congr_deriv ?_
  have hterm : ∀ u ∈ Finset.range (r + 1),
      (∏ v ∈ (Finset.range (r + 1)).erase u, c t (i + v)) • bog3Rhs r (c t) (i + u) =
        bog3Miura r (c t) i * (bog3Miura r (c t) (i + u) -
          if r ≤ i + u then bog3Miura r (c t) (i + u - r) else 0) := fun u hu ↦ by
    rw [smul_eq_mul, bog3Rhs_eq_bog3Miura, ← mul_assoc, mul_comm _ (c t (i + u)),
      Finset.mul_prod_erase (Finset.range (r + 1)) (fun v ↦ c t (i + v)) hu,
      ← bog3Miura_apply]
  have hs2 : ∑ u ∈ Finset.range r, (if r ≤ i + u then bog3Miura r (c t) (i + u - r) else 0) =
      ∑ j ∈ Finset.Icc 1 (min r i), bog3Miura r (c t) (i - j) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun u ↦ r - u) (fun j ↦ r - j) ?_ ?_ ?_ ?_ ?_
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_range] at hu; rw [Finset.mem_Icc]; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; simp only [Finset.mem_filter, Finset.mem_range]; omega
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_range] at hu; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; omega
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_range] at hu; congr 1; omega
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_range_succ' (fun u ↦ bog3Miura r (c t) (i + u)),
    Finset.sum_range_succ (fun u ↦ if r ≤ i + u then bog3Miura r (c t) (i + u - r) else 0),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Nat.le_add_left r i))),
    add_zero, Nat.add_sub_cancel,
    sum_range_shift_one (fun j ↦ bog3Miura r (c t) (i + j)) r, hs2, sumbRhs_apply]; ring

end ThirdBogoyavlensky

end Papers.arxiv_2307_00288
