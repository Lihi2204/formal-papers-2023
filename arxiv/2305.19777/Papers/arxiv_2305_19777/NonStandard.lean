module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yael Eisenberg, Itamar Rot, and Muli Safra, "On the Shortest Lattice Vector vs. the Shortest
Basis", arXiv:2305.19777 (v2), https://arxiv.org/abs/2305.19777v2. Original paper copyright (c) 2023
Yael Eisenberg, Itamar Rot, and Muli Safra, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2305_19777.LatticeBases

/-!
# Characterization of $\ell^q$-Non-Standard Lattices

This module formalizes Section 3 (`Our characterization of non-standard lattices`,
`main.tex:375–470`) of Yael Eisenberg, Itamar Rot, and Muli Safra, *On the Shortest Lattice Vector
vs. the Shortest Basis*, `arXiv:2305.19777v2`: $\ell^q$-standard lattices (`IsLqStandard`) and their
shortest-basis properties; van der Waerden's $n$-dimensional non-standard lattice example
(`vanDerWaerdenBasis`, `vanDerWaerdenLattice`) for $n \ge 2^q + 1$; the structural
characterization of full-rank non-standard lattices over a standard sublattice attaining all
successive minima (`exists_scaled_span_of_not_isLqStandard`); and the Euclidean covering-radius
refinement via Babai's nearest-plane rounding (`exists_mem_colSubmodule_lqNorm_two_sub_le`,
`exists_scaled_span_of_not_isLqStandard_two_le`).

## Main declarations

- **$\ell^q$-standard lattices**: `IsLqStandard`, `isLqStandard_def`, `isLqStandard_iff`,
  `isLqStandard_iff_exists_basis`, `isShortestBasis_of_lqNorm_eq_lqSuccessiveMin`,
  `IsLqStandard.shortestBasisLength_eq_lqSuccessiveMin`,
  `IsLqStandard.exists_isShortestBasis_contains_shortest`,
  `not_isLqStandard_of_forall_isShortestBasis_gt`.
- **Van der Waerden's non-standard lattice**: `vanDerWaerdenBasis`, `vanDerWaerdenBasis_def`,
  `vanDerWaerdenBasis_apply`, `vanDerWaerdenBasis_det`, `linearIndependent_vanDerWaerdenBasis`,
  `vanDerWaerdenLattice`, `vanDerWaerdenLattice_def`, `isLatticeBasis_vanDerWaerdenBasis`,
  `discreteTopology_vanDerWaerdenLattice`, `instDiscreteTopologyVanDerWaerdenLattice`,
  `isZLattice_vanDerWaerdenLattice`, `finrank_vanDerWaerdenLattice`,
  `mem_vanDerWaerdenLattice_iff`, `half_mul_rpow_le_lqNorm_of_half_odd`, `one_lt_half_mul_rpow`,
  `lqNorm_eq_one_iff_mem_vanDerWaerdenLattice`, `lqSuccessiveMin_vanDerWaerdenLattice`,
  `exists_col_half_odd_of_isLatticeBasis_vanDerWaerdenLattice`,
  `shortestBasisLength_vanDerWaerdenLattice`,
  `lqSuccessiveMin_lt_shortestBasisLength_vanDerWaerdenLattice`,
  `not_isLqStandard_vanDerWaerdenLattice`.
- **Characterization of non-standard lattices**: `colSubmodule_le_of_cols_mem`,
  `lqSuccessiveMin_colSubmodule_eq`, `isLqStandard_colSubmodule`,
  `exists_scaled_span_of_not_isLqStandard`.
- **Euclidean covering bound**: `exists_mem_colSubmodule_lqNorm_two_sub_le`,
  `exists_scaled_span_of_not_isLqStandard_two_le`.

## Source correspondence

Corresponds to Section 3 of `main.tex` (`arXiv:2305.19777v2`):
- `main.tex:380–396, 406–407`: `vanDerWaerdenBasis`,
  `vanDerWaerdenLattice`, `mem_vanDerWaerdenLattice_iff`,
  `lqNorm_eq_one_iff_mem_vanDerWaerdenLattice`, `lqSuccessiveMin_vanDerWaerdenLattice`,
  `exists_col_half_odd_of_isLatticeBasis_vanDerWaerdenLattice`,
  `shortestBasisLength_vanDerWaerdenLattice`, `not_isLqStandard_vanDerWaerdenLattice`.
- `main.tex:400–405` ($\ell^q$-standard lattices): `IsLqStandard`,
  `isShortestBasis_of_lqNorm_eq_lqSuccessiveMin`,
  `IsLqStandard.shortestBasisLength_eq_lqSuccessiveMin`,
  `not_isLqStandard_of_forall_isShortestBasis_gt`.
- `main.tex:412–463`:
  `lqSuccessiveMin_colSubmodule_eq`, `isLqStandard_colSubmodule`,
  `exists_scaled_span_of_not_isLqStandard`.
- `main.tex:466–469` (Euclidean covering bound remark):
  `exists_mem_colSubmodule_lqNorm_two_sub_le`,
  `exists_scaled_span_of_not_isLqStandard_two_le`.

## Formalization Notes

Minor statement and notation clarifications in Section 3 of `arXiv:2305.19777v2`:
- On `main.tex:414, 434`, `\|W_i\|^q = \lambda_i^{(q)}(\mathcal{L})` is a typographical variant for
  the $\ell^q$ norm `\|W_i\|_q = \lambda_i^{(q)}(\mathcal{L})` used on `main.tex:372, 401, 439`.
- On `main.tex:414–416`, the Minkowski sum
  $\mathrm{span}_{\mathbb{Z}}(\mathcal{L}_{\mathrm{std}} + \{\boldsymbol{u}_1/n_1, \dots,
  \boldsymbol{u}_\ell/n_\ell\})$ requires $\ell \ge 1$ (guaranteed because $\mathcal{L}$ is
  non-standard, so $\mathcal{L}_{\mathrm{std}} \subsetneq \mathcal{L}$) and denominators $n_j \ge 2$
  (`exists_scaled_span_of_not_isLqStandard`).
- On `main.tex:434–450, 467–468`, the proof and remark interchange the ambient/rank indices $k$,
  $n$, and $\ell$, and write row indices on $C^{-1}$ in $M = W C^{-1}$ where column indices express
  each column of $M$ as a rational combination of the columns of $W$.
-/

public section

open Finset Module Submodule
open scoped ENNReal Matrix NNReal Pointwise Topology

namespace Papers.arxiv_2305_19777

/-! ## $\ell^q$-Standard Lattices -/

/-- For `1 ≤ q`, any matrix basis of `L` whose column $\ell^q$ norms equal the $\ell^q$ successive
minima of `L` is a shortest $\ell^q$-basis of `L`. -/
theorem isShortestBasis_of_lqNorm_eq_lqSuccessiveMin {q n k : ℕ} (hq : 1 ≤ q)
    {L : Submodule ℤ (Fin n → ℝ)} {M : Matrix (Fin n) (Fin k) ℝ} (hM : IsLatticeBasis M L)
    (hcol : ∀ i : Fin k, lqNorm q (M.col i) = lqSuccessiveMin q L i) :
    IsShortestBasis q M L := by
  refine (isShortestBasis_iff q M L).mpr ⟨hM, fun M' hM' ↦ ?_⟩
  rw [maxColLqNorm_le_iff q M (maxColLqNorm_nonneg q M')]
  exact fun i ↦ (hcol i).trans_le
    (lqSuccessiveMin_le_maxColLqNorm hq hM' (hM.card_eq_finrank ▸ i.isLt))

/-- A lattice `L ≤ ℝⁿ` is $\ell^q$-standard if it admits a matrix basis whose column $\ell^q$
norms equal the $\ell^q$ successive minima of `L` in order. -/
def IsLqStandard (q : ℕ) {n : ℕ} (L : Submodule ℤ (Fin n → ℝ)) : Prop :=
  ∃ M : Matrix (Fin n) (Fin (Module.finrank ℤ L)) ℝ,
    IsLatticeBasis M L ∧
      ∀ i : Fin (Module.finrank ℤ L), lqNorm q (M.col i) = lqSuccessiveMin q L i

theorem isLqStandard_def (q : ℕ) {n : ℕ} (L : Submodule ℤ (Fin n → ℝ)) :
    IsLqStandard q L = ∃ M : Matrix (Fin n) (Fin (Module.finrank ℤ L)) ℝ,
      IsLatticeBasis M L ∧
        ∀ i : Fin (Module.finrank ℤ L), lqNorm q (M.col i) = lqSuccessiveMin q L i := by rfl

@[simp, grind =]
theorem isLqStandard_iff (q : ℕ) {n : ℕ} (L : Submodule ℤ (Fin n → ℝ)) :
    IsLqStandard q L ↔ ∃ M : Matrix (Fin n) (Fin (Module.finrank ℤ L)) ℝ,
      IsLatticeBasis M L ∧
        ∀ i : Fin (Module.finrank ℤ L), lqNorm q (M.col i) = lqSuccessiveMin q L i := by rfl

/-- Characterization of `IsLqStandard` allowing a matrix basis with an arbitrary column
count `k` (automatically forced to equal `Module.finrank ℤ L`). -/
theorem isLqStandard_iff_exists_basis (q : ℕ) {n : ℕ} (L : Submodule ℤ (Fin n → ℝ)) :
    IsLqStandard q L ↔
      ∃ (k : ℕ) (M : Matrix (Fin n) (Fin k) ℝ),
        IsLatticeBasis M L ∧ ∀ i : Fin k, lqNorm q (M.col i) = lqSuccessiveMin q L i := by
  rw [isLqStandard_iff]
  refine ⟨fun ⟨M, hM, hi⟩ ↦ ⟨Module.finrank ℤ L, M, hM, hi⟩, ?_⟩
  rintro ⟨k, M, hM, hi⟩; obtain rfl := hM.card_eq_finrank; exact ⟨M, hM, hi⟩

/-- In a positive-rank $\ell^q$-standard lattice (`1 ≤ q`), the shortest $\ell^q$-basis length
equals the top successive minimum `lqSuccessiveMin q L (Module.finrank ℤ L - 1)`. -/
theorem IsLqStandard.shortestBasisLength_eq_lqSuccessiveMin {q n : ℕ} (hq : 1 ≤ q)
    {L : Submodule ℤ (Fin n → ℝ)} (hpos : 0 < Module.finrank ℤ L) (hStd : IsLqStandard q L) :
    shortestBasisLength q L = lqSuccessiveMin q L (Module.finrank ℤ L - 1) := by
  obtain ⟨M, hM, hcol⟩ := (isLqStandard_iff q L).mp hStd
  obtain ⟨hM_lin, hM_span⟩ := (isLatticeBasis_iff M L).mp hM
  let _ : DiscreteTopology L := hM_span ▸ discreteTopology_colSubmodule hM_lin
  have hlt : Module.finrank ℤ L - 1 < Module.finrank ℤ L := Nat.sub_lt hpos zero_lt_one
  refine le_antisymm ((shortestBasisLength_le_maxColLqNorm q hM).trans ?_)
    (lqSuccessiveMin_le_shortestBasisLength hq hlt)
  rw [maxColLqNorm_le_iff q M (lqSuccessiveMin_pos hq hlt).le]
  exact fun i ↦ (hcol i).trans_le (lqSuccessiveMin_mono hq (Nat.le_sub_one_of_lt i.isLt) hlt)

/-- Every positive-rank $\ell^q$-standard lattice (`1 ≤ q`) admits a shortest $\ell^q$-basis
containing a vector of $\ell^q$ norm equal to the first successive minimum. -/
theorem IsLqStandard.exists_isShortestBasis_contains_shortest {q n : ℕ} (hq : 1 ≤ q)
    {L : Submodule ℤ (Fin n → ℝ)} (hpos : 0 < Module.finrank ℤ L) (hStd : IsLqStandard q L) :
    ∃ M : Matrix (Fin n) (Fin (Module.finrank ℤ L)) ℝ,
      IsShortestBasis q M L ∧
        ∃ j : Fin (Module.finrank ℤ L), lqNorm q (M.col j) = lqSuccessiveMin q L 0 := by
  obtain ⟨M, hM, hcol⟩ := (isLqStandard_iff q L).mp hStd
  exact ⟨M, isShortestBasis_of_lqNorm_eq_lqSuccessiveMin hq hM hcol, ⟨0, hpos⟩, hcol ⟨0, hpos⟩⟩

/-- If `1 ≤ q`, `0 < Module.finrank ℤ L`, and every shortest $\ell^q$-basis of `L` has all columns
strictly longer than `lqSuccessiveMin q L 0`, then `L` is not $\ell^q$-standard. -/
theorem not_isLqStandard_of_forall_isShortestBasis_gt {q n : ℕ} (hq : 1 ≤ q)
    {L : Submodule ℤ (Fin n → ℝ)} (hpos : 0 < Module.finrank ℤ L)
    (hgt : ∀ M : Matrix (Fin n) (Fin (Module.finrank ℤ L)) ℝ,
      IsShortestBasis q M L →
        ∀ j : Fin (Module.finrank ℤ L), lqSuccessiveMin q L 0 < lqNorm q (M.col j)) :
    ¬ IsLqStandard q L := fun hStd ↦
  let ⟨M, hM, j, hj⟩ := hStd.exists_isShortestBasis_contains_shortest hq hpos
  (hgt M hM j).ne hj.symm

/-! ## Van der Waerden's Non-Standard Lattice -/

/-- Van der Waerden's `n × n` lattice basis matrix whose first `n - 1` columns are the standard
basis vectors and whose last column has all entries equal to `1 / 2`. -/
noncomputable def vanDerWaerdenBasis (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j.val + 1 = n then (1 : ℝ) / 2 else if i = j then 1 else 0

theorem vanDerWaerdenBasis_def (n : ℕ) :
    vanDerWaerdenBasis n =
      Matrix.of fun i j ↦ if j.val + 1 = n then (1 : ℝ) / 2 else if i = j then 1 else 0 := by rfl

@[simp, grind =]
theorem vanDerWaerdenBasis_apply {n : ℕ} (i j : Fin n) :
    vanDerWaerdenBasis n i j =
      if j.val + 1 = n then (1 : ℝ) / 2 else if i = j then 1 else 0 := by rfl

/-- For `1 ≤ n`, van der Waerden's `n × n` basis matrix has determinant `1 / 2`. -/
theorem vanDerWaerdenBasis_det {n : ℕ} (hn : 1 ≤ n) :
    (vanDerWaerdenBasis n).det = 1 / 2 := by
  have htri : (vanDerWaerdenBasis n).IsUpperTriangular := fun i j hij ↦ by
    have hlt : j.val < i.val := hij
    simp [show j.val + 1 ≠ n by omega, Fin.ne_of_gt hlt]
  let last : Fin n := ⟨n - 1, by omega⟩
  rw [Matrix.det_of_isUpperTriangular htri, Finset.prod_eq_single last]
  · simp [show last.val + 1 = n by dsimp [last]; omega]
  · exact fun i _ hi ↦ by
      simp [show i.val + 1 ≠ n from fun h ↦ hi (Fin.ext (by dsimp [last]; omega))]
  · exact fun h ↦ absurd (Finset.mem_univ last) h

/-- The columns of `vanDerWaerdenBasis n` are `ℝ`-linearly independent. -/
theorem linearIndependent_vanDerWaerdenBasis (n : ℕ) :
    LinearIndependent ℝ (vanDerWaerdenBasis n).col := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact linearIndependent_empty_type
  · rw [← Matrix.mulVec_injective_iff, Matrix.mulVec_injective_iff_isUnit,
      Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, vanDerWaerdenBasis_det hn]
    norm_num

/-- Van der Waerden's `n`-dimensional lattice generated over `ℤ` by the columns of
`vanDerWaerdenBasis n`. -/
noncomputable def vanDerWaerdenLattice (n : ℕ) : Submodule ℤ (Fin n → ℝ) :=
  colSubmodule (vanDerWaerdenBasis n)

theorem vanDerWaerdenLattice_def (n : ℕ) :
    vanDerWaerdenLattice n = colSubmodule (vanDerWaerdenBasis n) := by rfl

/-- `vanDerWaerdenBasis n` is a matrix basis of `vanDerWaerdenLattice n`. -/
theorem isLatticeBasis_vanDerWaerdenBasis (n : ℕ) :
    IsLatticeBasis (vanDerWaerdenBasis n) (vanDerWaerdenLattice n) :=
  (isLatticeBasis_iff _ _).mpr ⟨linearIndependent_vanDerWaerdenBasis n,
    (vanDerWaerdenLattice_def n).symm⟩

/-- `vanDerWaerdenLattice n` is discrete in `ℝⁿ`. -/
theorem discreteTopology_vanDerWaerdenLattice (n : ℕ) :
    DiscreteTopology (vanDerWaerdenLattice n) :=
  vanDerWaerdenLattice_def n ▸ discreteTopology_colSubmodule
    (linearIndependent_vanDerWaerdenBasis n)

/-- Discrete-topology instance on `vanDerWaerdenLattice n`. -/
instance instDiscreteTopologyVanDerWaerdenLattice (n : ℕ) :
    DiscreteTopology (vanDerWaerdenLattice n) :=
  discreteTopology_vanDerWaerdenLattice n

/-- `vanDerWaerdenLattice n` is a full-rank `ℤ`-lattice in `ℝⁿ`. -/
theorem isZLattice_vanDerWaerdenLattice (n : ℕ) : IsZLattice ℝ (vanDerWaerdenLattice n) := by
  refine ⟨Submodule.eq_top_of_finrank_eq ?_⟩
  rw [vanDerWaerdenLattice_def,
    finrank_real_span_colSubmodule (linearIndependent_vanDerWaerdenBasis n),
    Module.finrank_fin_fun]

/-- The `ℤ`-rank of `vanDerWaerdenLattice n` equals `n`. -/
theorem finrank_vanDerWaerdenLattice (n : ℕ) : Module.finrank ℤ (vanDerWaerdenLattice n) = n :=
  vanDerWaerdenLattice_def n ▸
    finrank_int_colSubmodule (linearIndependent_vanDerWaerdenBasis n)

private lemma vanDerWaerdenBasis_mulVec_apply {n : ℕ} (hn : 1 ≤ n) (c : Fin n → ℝ) (i : Fin n) :
    (vanDerWaerdenBasis n *ᵥ c) i =
      (if i.val + 1 = n then 0 else c i) + c ⟨n - 1, by omega⟩ / 2 := by
  let last : Fin n := ⟨n - 1, by omega⟩
  have hlast_eq : ∀ j : Fin n, j.val + 1 = n ↔ j = last := fun j ↦
    ⟨fun h ↦ Fin.ext (by dsimp [last]; omega), fun h ↦ by subst h; dsimp [last]; omega⟩
  rw [Matrix.mulVec, dotProduct]; simp only [vanDerWaerdenBasis_apply, hlast_eq]
  by_cases hi : i = last
  · subst hi; simp only [↓reduceIte, zero_add]
    rw [Finset.sum_eq_single last]
    · simp only [↓reduceIte]; dsimp [last]; ring
    · exact fun j _ hj ↦ by simp [hj, hj.symm]
    · exact fun h ↦ absurd (Finset.mem_univ last) h
  · simp only [hi, ↓reduceIte]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]; simp only [↓reduceIte]
    have hrest : ∑ x ∈ Finset.univ.erase last,
        (if x = last then (1 : ℝ) / 2 else if i = x then 1 else 0) * c x = c i := by
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · exact fun j hj hji ↦ by simp [Finset.ne_of_mem_erase hj, Ne.symm hji]
      · exact fun h ↦ absurd (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) h
    rw [hrest]; ring

private lemma vanDerWaerdenBasis_mulVec_coeff {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℤ) (r : ℤ)
    (i : Fin n) :
    (vanDerWaerdenBasis n *ᵥ fun j ↦
      ((if j = ⟨n - 1, by omega⟩ then 2 * z ⟨n - 1, by omega⟩ + r
        else z j - z ⟨n - 1, by omega⟩ : ℤ) : ℝ)) i = (z i : ℝ) + (r : ℝ) / 2 := by
  let last : Fin n := ⟨n - 1, by omega⟩
  rw [vanDerWaerdenBasis_mulVec_apply hn]
  by_cases hi : i.val + 1 = n
  · have hil : i = last := Fin.ext (by dsimp [last]; omega)
    subst hil; dsimp [last] at hi ⊢; simp only [hi, ↓reduceIte]; push_cast; ring
  · have hil : i ≠ last := fun h ↦ hi (by subst h; dsimp [last]; omega)
    dsimp [last] at hil ⊢; simp only [hi, hil, ↓reduceIte]; push_cast; ring

/-- A vector `x : Fin n → ℝ` belongs to `vanDerWaerdenLattice n` if and only if either
all coordinates of `x` are integers or all coordinates of `x` are half-odd-integers. -/
theorem mem_vanDerWaerdenLattice_iff {n : ℕ} (x : Fin n → ℝ) :
    x ∈ vanDerWaerdenLattice n ↔
      (∀ i, ∃ z : ℤ, x i = z) ∨ (∀ i, ∃ z : ℤ, x i = (2 * (z : ℝ) + 1) / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [IsEmpty.forall_iff, or_self, iff_true]
    exact Subsingleton.elim x 0 ▸ Submodule.zero_mem _
  rw [vanDerWaerdenLattice_def, mem_colSubmodule_iff]
  constructor
  · rintro ⟨c, rfl⟩
    rcases Int.even_or_odd (c ⟨n - 1, by omega⟩) with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine .inl fun i ↦ ⟨(if i.val + 1 = n then 0 else c i) + k, ?_⟩
      rw [vanDerWaerdenBasis_mulVec_apply hn, hk]; split_ifs <;> push_cast <;> ring
    · refine .inr fun i ↦ ⟨(if i.val + 1 = n then 0 else c i) + k, ?_⟩
      rw [vanDerWaerdenBasis_mulVec_apply hn, hk]; split_ifs <;> push_cast <;> ring
  · rintro (hz | hz) <;> choose z hz using hz
    · exact ⟨_, funext fun i ↦ by rw [vanDerWaerdenBasis_mulVec_coeff hn z 0 i, hz i]; ring⟩
    · exact ⟨_, funext fun i ↦ by rw [vanDerWaerdenBasis_mulVec_coeff hn z 1 i, hz i]; ring⟩

/-- Every half-odd-integer vector in `ℝⁿ` has $\ell^q$ norm at least `(1 / 2) * n ^ (1 / q)` for
`1 ≤ q`. -/
theorem half_mul_rpow_le_lqNorm_of_half_odd {q n : ℕ} (hq : 1 ≤ q) {x : Fin n → ℝ}
    (hx : ∀ i, ∃ z : ℤ, x i = (2 * (z : ℝ) + 1) / 2) :
    (1 / 2 : ℝ) * (n : ℝ) ^ (1 / (q : ℝ)) ≤ lqNorm q x := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hhalf_coord : ∀ i : Fin n, (1 / 2 : ℝ) ≤ |x i| := fun i ↦ by
    obtain ⟨z, hz⟩ := hx i
    have hodd : (1 : ℝ) ≤ |(2 * (z : ℝ) + 1)| := by
      exact_mod_cast Int.one_le_abs (by omega : 2 * z + 1 ≠ 0)
    rw [hz, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  refine le_of_pow_le_pow_left₀ (by omega : q ≠ 0) (lqNorm_nonneg q x) ?_
  rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg n),
    one_div_mul_cancel hq0, Real.rpow_one, lqNorm_pow_eq_sum hq]
  calc (1 / 2 : ℝ) ^ q * (n : ℝ) = ∑ _ : Fin n, (1 / 2 : ℝ) ^ q := by simp [mul_comm]
    _ ≤ ∑ i : Fin n, |x i| ^ q :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (by positivity) (hhalf_coord i) q

/-- For `1 ≤ q` and `2 ^ q + 1 ≤ n`, `(1 / 2) * n ^ (1 / q)` is strictly greater than `1`. -/
theorem one_lt_half_mul_rpow {q n : ℕ} (hq : 1 ≤ q) (hn : 2 ^ q + 1 ≤ n) :
    1 < (1 / 2 : ℝ) * (n : ℝ) ^ (1 / (q : ℝ)) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine lt_of_pow_lt_pow_left₀ q (by positivity) ?_
  rw [one_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _),
    ← Real.rpow_mul (Nat.cast_nonneg n), one_div_mul_cancel hq0, Real.rpow_one]
  have hn' : (2 : ℝ) ^ q < (n : ℝ) := by exact_mod_cast (by omega : 2 ^ q < n)
  have h2 : (1 / 2 : ℝ) ^ q * (2 : ℝ) ^ q = 1 := by rw [← mul_pow]; norm_num
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) q]

/-- For `1 ≤ q` and `2 ^ q + 1 ≤ n`, the nonzero vectors in `vanDerWaerdenLattice n` of
$\ell^q$ norm at most `1` are precisely the signed standard basis vectors `± Pi.single i 1`. -/
theorem lqNorm_eq_one_iff_mem_vanDerWaerdenLattice {q n : ℕ} (hq : 1 ≤ q) (hn : 2 ^ q + 1 ≤ n)
    {x : Fin n → ℝ} (hx : x ∈ vanDerWaerdenLattice n) :
    (x ≠ 0 ∧ lqNorm q x ≤ 1) ↔ ∃ i : Fin n, x = Pi.single i 1 ∨ x = -Pi.single i 1 := by
  constructor
  · rintro ⟨hx0, hle⟩
    rcases (mem_vanDerWaerdenLattice_iff x).mp hx with hint | hhalf
    · obtain ⟨i, hi0⟩ := Function.ne_iff.mp hx0
      choose z hz using hint
      have hzi0 : z i ≠ 0 := fun h ↦ hi0 (by rw [hz i, h, Int.cast_zero, Pi.zero_apply])
      have hzi1 : (1 : ℝ) ≤ |x i| ^ q := by
        have h1 : (1 : ℝ) ≤ |x i| := by rw [hz i]; exact_mod_cast Int.one_le_abs hzi0
        simpa using pow_le_pow_left₀ zero_le_one h1 q
      have hsum_le : ∑ j : Fin n, |x j| ^ q ≤ 1 :=
        (lqNorm_pow_eq_sum hq x).symm.trans_le
          ((pow_le_pow_left₀ (lqNorm_nonneg q x) hle q).trans (by simp))
      have hsplit :=
        Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ |x j| ^ q) (Finset.mem_univ i)
      have herase_nonneg : 0 ≤ ∑ j ∈ Finset.univ.erase i, |x j| ^ q :=
        Finset.sum_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) q
      have hxi_pow : |x i| ^ q = 1 := le_antisymm (by linarith) hzi1
      have herase_zero : ∑ j ∈ Finset.univ.erase i, |x j| ^ q = 0 :=
        le_antisymm (by linarith) herase_nonneg
      have hother : ∀ j : Fin n, j ≠ i → x j = 0 := fun j hji ↦ by
        have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ pow_nonneg (abs_nonneg (x k)) q).mp
          herase_zero j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        by_contra hne; exact pow_ne_zero q (abs_ne_zero.mpr hne) hj0
      have hx_eq : x = x i • Pi.single i 1 := funext fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp
        · simp [Pi.single_eq_of_ne hji, hother j hji]
      have hxi_abs : |x i| = 1 :=
        (pow_left_inj₀ (abs_nonneg _) zero_le_one (by omega : q ≠ 0)).mp (by simpa using hxi_pow)
      rcases eq_or_eq_neg_of_abs_eq hxi_abs with hpos | hneg
      · exact ⟨i, .inl (by simpa [hpos] using hx_eq)⟩
      · exact ⟨i, .inr (by simpa [hneg] using hx_eq)⟩
    · exfalso; linarith [half_mul_rpow_le_lqNorm_of_half_odd hq hhalf, one_lt_half_mul_rpow hq hn]
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨fun h ↦ by simpa using congrFun h i, by rw [lqNorm_single hq, abs_one]⟩
    · exact ⟨fun h ↦ by simpa using congrFun h i, by rw [lqNorm_neg, lqNorm_single hq, abs_one]⟩

/-- For `1 ≤ q`, `2 ^ q + 1 ≤ n`, and every `i < n`, the `i`-th $\ell^q$ successive minimum of
`vanDerWaerdenLattice n` equals `1`. -/
theorem lqSuccessiveMin_vanDerWaerdenLattice {q n i : ℕ} (hq : 1 ≤ q) (hn : 2 ^ q + 1 ≤ n)
    (hi : i < n) : lqSuccessiveMin q (vanDerWaerdenLattice n) i = 1 := by
  have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 (2 ^ q)) hn
  have hsingle_mem : ∀ j : Fin n, Pi.single j (1 : ℝ) ∈ vanDerWaerdenLattice n := fun j ↦
    (mem_vanDerWaerdenLattice_iff _).mpr <| .inl fun r ↦
      if hrj : r = j then ⟨1, by subst hrj; simp⟩ else ⟨0, by simp [Pi.single_eq_of_ne hrj]⟩
  have hlin : LinearIndependent ℝ
      (fun j : Fin (i + 1) ↦ (Pi.single (Fin.castLE hi j) (1 : ℝ) : Fin n → ℝ)) :=
    Fintype.linearIndependent_iff.mpr fun g hg j ↦ by
      simpa [Finset.sum_apply, Pi.single_apply, (Fin.castLE_injective hi).eq_iff] using
        congrFun hg (Fin.castLE hi j)
  refine le_antisymm
    (lqSuccessiveMin_le_of_linearIndependent hq hlin (fun _ ↦ hsingle_mem _)
      fun _ ↦ by rw [lqNorm_single hq, abs_one]) ?_
  have hne_bot : vanDerWaerdenLattice n ≠ ⊥ := fun hbot ↦ by
    have hmem := hsingle_mem ⟨0, hn1⟩
    rw [hbot, Submodule.mem_bot] at hmem; simpa using congrFun hmem ⟨0, hn1⟩
  obtain ⟨v, hv_mem, hv0, hv_eq⟩ := exists_mem_lqNorm_eq_lqSuccessiveMin_zero hq hne_bot
  have h0 : 1 ≤ lqSuccessiveMin q (vanDerWaerdenLattice n) 0 := by
    by_contra hlt; push Not at hlt
    obtain ⟨j, rfl | rfl⟩ :=
      (lqNorm_eq_one_iff_mem_vanDerWaerdenLattice hq hn hv_mem).mp ⟨hv0, hv_eq.le.trans hlt.le⟩
    · rw [lqNorm_single hq, abs_one] at hv_eq; linarith
    · rw [lqNorm_neg, lqNorm_single hq, abs_one] at hv_eq; linarith
  exact h0.trans (lqSuccessiveMin_mono hq (Nat.zero_le i) (by rwa [finrank_vanDerWaerdenLattice]))

/-- For `1 ≤ q` and `1 ≤ n`, every matrix basis of `vanDerWaerdenLattice n` has a column
with all half-odd-integer coordinates, hence of $\ell^q$ norm at least `(1 / 2) * n ^ (1 / q)`. -/
theorem exists_col_half_odd_of_isLatticeBasis_vanDerWaerdenLattice {q n k : ℕ} (hq : 1 ≤ q)
    (hn : 1 ≤ n) {M : Matrix (Fin n) (Fin k) ℝ}
    (hM : IsLatticeBasis M (vanDerWaerdenLattice n)) :
    ∃ j : Fin k, (∀ i, ∃ z : ℤ, M.col j i = (2 * (z : ℝ) + 1) / 2) ∧
      (1 / 2 : ℝ) * (n : ℝ) ^ (1 / (q : ℝ)) ≤ lqNorm q (M.col j) := by
  obtain ⟨_, hspan⟩ := (isLatticeBasis_iff M _).mp hM
  by_contra hnone; push Not at hnone
  have hint_col : ∀ j : Fin k, ∀ i : Fin n, ∃ z : ℤ, M.col j i = z := fun j ↦ by
    have hmem : M.col j ∈ vanDerWaerdenLattice n :=
      hspan ▸ colSubmodule_def M ▸ Submodule.subset_span (Set.mem_range_self j)
    exact ((mem_vanDerWaerdenLattice_iff _).mp hmem).resolve_right fun hhalf ↦
      (hnone j hhalf).not_ge (half_mul_rpow_le_lqNorm_of_half_odd hq hhalf)
  have hhalf_mem : (fun _ : Fin n ↦ (1 : ℝ) / 2) ∈ colSubmodule M :=
    hspan.symm ▸ (mem_vanDerWaerdenLattice_iff _).mpr (.inr fun _ ↦ ⟨0, by simp⟩)
  obtain ⟨c, hc⟩ := (mem_colSubmodule_iff_sum M _).mp hhalf_mem
  choose Z hZ using hint_col
  let i0 : Fin n := ⟨0, hn⟩
  have hi0 := congrFun hc i0
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi0
  have hsum_int : ∑ j : Fin k, (c j : ℝ) * M.col j i0 = ((∑ j : Fin k, c j * Z j i0 : ℤ) : ℝ) := by
    push_cast; exact Finset.sum_congr rfl fun j _ ↦ by rw [hZ j i0]
  rw [hsum_int] at hi0
  have htwo : (2 * ∑ j : Fin k, c j * Z j i0 : ℤ) = 1 := by
    exact_mod_cast (by linarith : (2 : ℝ) * ((∑ j : Fin k, c j * Z j i0 : ℤ) : ℝ) = 1)
  omega

/-- For `1 ≤ q` and `2 ^ q + 1 ≤ n`, the shortest $\ell^q$-basis length of
`vanDerWaerdenLattice n` equals `(1 / 2) * n ^ (1 / q)`. -/
theorem shortestBasisLength_vanDerWaerdenLattice {q n : ℕ} (hq : 1 ≤ q) (hn : 2 ^ q + 1 ≤ n) :
    shortestBasisLength q (vanDerWaerdenLattice n) = (1 / 2 : ℝ) * (n : ℝ) ^ (1 / (q : ℝ)) := by
  have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 (2 ^ q)) hn
  have hgt1 : 1 < (1 / 2 : ℝ) * (n : ℝ) ^ (1 / (q : ℝ)) := one_lt_half_mul_rpow hq hn
  refine le_antisymm ?_ ?_
  · refine (shortestBasisLength_le_maxColLqNorm q
      (isLatticeBasis_vanDerWaerdenBasis n)).trans ?_
    rw [maxColLqNorm_le_iff q (vanDerWaerdenBasis n) (by positivity)]; intro j
    by_cases hj : j.val + 1 = n
    · have hcol : (vanDerWaerdenBasis n).col j = fun _ ↦ (1 : ℝ) / 2 := by
        ext i; simp [Matrix.col, hj]
      have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hcol, lqNorm_eq_sum_rpow hq, show (∑ _ : Fin n, |(1 : ℝ) / 2| ^ q) =
        (n : ℝ) * (1 / 2 : ℝ) ^ q by simp, Real.mul_rpow (Nat.cast_nonneg n) (by positivity),
        ← Real.rpow_natCast (1 / 2 : ℝ), ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hq0, Real.rpow_one, mul_comm]
    · have hcol : (vanDerWaerdenBasis n).col j = Pi.single j (1 : ℝ) := by
        ext i; simp [Matrix.col, hj, Pi.single_apply]
      rw [hcol, lqNorm_single hq, abs_one]; exact hgt1.le
  · obtain ⟨M, hM_short, hM_eq⟩ := exists_isShortestBasis hq (vanDerWaerdenLattice n)
    obtain ⟨j, -, hj_le⟩ := exists_col_half_odd_of_isLatticeBasis_vanDerWaerdenLattice hq hn1
      ((isShortestBasis_iff q M _).mp hM_short).1
    exact hj_le.trans ((lqNorm_col_le_maxColLqNorm q M j).trans hM_eq.le)

/-- For `1 ≤ q` and `2 ^ q + 1 ≤ n`, the top successive minimum of
`vanDerWaerdenLattice n` is strictly smaller than its shortest $\ell^q$-basis length. -/
theorem lqSuccessiveMin_lt_shortestBasisLength_vanDerWaerdenLattice {q n : ℕ} (hq : 1 ≤ q)
    (hn : 2 ^ q + 1 ≤ n) :
    lqSuccessiveMin q (vanDerWaerdenLattice n) (n - 1) <
      shortestBasisLength q (vanDerWaerdenLattice n) := by
  have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 (2 ^ q)) hn
  rw [lqSuccessiveMin_vanDerWaerdenLattice hq hn (Nat.sub_lt hn1 zero_lt_one),
    shortestBasisLength_vanDerWaerdenLattice hq hn]
  exact one_lt_half_mul_rpow hq hn

/-- For `1 ≤ q` and `2 ^ q + 1 ≤ n`, `vanDerWaerdenLattice n` is not $\ell^q$-standard. -/
theorem not_isLqStandard_vanDerWaerdenLattice {q n : ℕ} (hq : 1 ≤ q) (hn : 2 ^ q + 1 ≤ n) :
    ¬ IsLqStandard q (vanDerWaerdenLattice n) := fun hStd ↦ by
  have hpos : 0 < Module.finrank ℤ (vanDerWaerdenLattice n) := by
    rw [finrank_vanDerWaerdenLattice]; exact le_trans (Nat.le_add_left 1 (2 ^ q)) hn
  have heq := hStd.shortestBasisLength_eq_lqSuccessiveMin hq hpos
  rw [finrank_vanDerWaerdenLattice] at heq
  exact (lqSuccessiveMin_lt_shortestBasisLength_vanDerWaerdenLattice hq hn).ne heq.symm

/-! ## Characterization of $\ell^q$-Non-Standard Lattices -/

/-- If every column of `W` belongs to a `ℤ`-submodule `L`, then `colSubmodule W ≤ L`. -/
theorem colSubmodule_le_of_cols_mem {n k : ℕ} {W : Matrix (Fin n) (Fin k) ℝ}
    {L : Submodule ℤ (Fin n → ℝ)} (hWL : ∀ i, W.col i ∈ L) : colSubmodule W ≤ L := by
  rwa [colSubmodule_def, Submodule.span_le, Set.range_subset_iff]

/-- If `W` has `ℝ`-linearly independent columns in a discrete lattice `L` whose $\ell^q$ norms
attain the first `k` successive minima of `L` (`1 ≤ q`), then the sublattice `colSubmodule W` has
the same first `k` $\ell^q$ successive minima as `L`. -/
theorem lqSuccessiveMin_colSubmodule_eq {q n k : ℕ} (hq : 1 ≤ q)
    {L : Submodule ℤ (Fin n → ℝ)} [DiscreteTopology L] {W : Matrix (Fin n) (Fin k) ℝ}
    (hW_lin : LinearIndependent ℝ W.col) (hWL : ∀ i, W.col i ∈ L)
    (hW_norm : ∀ i : Fin k, lqNorm q (W.col i) = lqSuccessiveMin q L i) (i : Fin k) :
    lqSuccessiveMin q (colSubmodule W) i = lqSuccessiveMin q L i := by
  have hle_sub : colSubmodule W ≤ L := colSubmodule_le_of_cols_mem hWL
  have hrank_W : Module.finrank ℤ (colSubmodule W) = k := finrank_int_colSubmodule hW_lin
  have hrank_le : k ≤ Module.finrank ℤ L := by
    obtain ⟨B, hB⟩ := exists_isLatticeBasis L
    obtain ⟨hB_lin, hB_span⟩ := (isLatticeBasis_iff B L).mp hB
    have hfin := Submodule.finrank_mono
      (Submodule.span_mono (R := ℝ) (SetLike.coe_subset_coe.mpr (hle_sub.trans hB_span.symm.le)))
    rwa [finrank_real_span_colSubmodule hW_lin, finrank_real_span_colSubmodule hB_lin] at hfin
  refine le_antisymm ?_
    (lqSuccessiveMin_antitone_submodule hq hle_sub (by rw [hrank_W]; exact i.isLt))
  refine lqSuccessiveMin_le_of_linearIndependent hq
    (v := fun j : Fin ((i : ℕ) + 1) ↦ W.col (Fin.castLE i.isLt j))
    (hW_lin.comp _ (Fin.castLE_injective i.isLt))
    (fun _ ↦ colSubmodule_def W ▸ Submodule.subset_span (Set.mem_range_self _)) fun j ↦ ?_
  rw [hW_norm]
  exact lqSuccessiveMin_mono hq (Nat.lt_succ_iff.mp j.isLt) (i.isLt.trans_le hrank_le)

/-- Under the hypotheses of `lqSuccessiveMin_colSubmodule_eq`, the column-generated
sublattice `colSubmodule W` is $\ell^q$-standard. -/
theorem isLqStandard_colSubmodule {q n k : ℕ} (hq : 1 ≤ q)
    {L : Submodule ℤ (Fin n → ℝ)} [DiscreteTopology L] {W : Matrix (Fin n) (Fin k) ℝ}
    (hW_lin : LinearIndependent ℝ W.col) (hWL : ∀ i, W.col i ∈ L)
    (hW_norm : ∀ i : Fin k, lqNorm q (W.col i) = lqSuccessiveMin q L i) :
    IsLqStandard q (colSubmodule W) :=
  (isLqStandard_iff_exists_basis q (colSubmodule W)).mpr
    ⟨k, W, (isLatticeBasis_iff W _).mpr ⟨hW_lin, rfl⟩,
      fun i ↦ (hW_norm i).trans (lqSuccessiveMin_colSubmodule_eq hq hW_lin hWL hW_norm i).symm⟩

private lemma span_add_eq_sup {n : ℕ} (N : Submodule ℤ (Fin n → ℝ)) {S : Set (Fin n → ℝ)}
    (hS : S.Nonempty) :
    Submodule.span ℤ ((N : Set (Fin n → ℝ)) + S) = N ⊔ Submodule.span ℤ S := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le ?_ (Submodule.span_mono ?_))
  · rintro _ ⟨w, hw, s, hs, rfl⟩; exact Submodule.add_mem_sup hw (Submodule.subset_span hs)
  · obtain ⟨s₀, hs₀⟩ := hS; intro w hw
    have hws : w + s₀ ∈ (N : Set (Fin n → ℝ)) + S := ⟨w, hw, s₀, hs₀, rfl⟩
    have h0s : s₀ ∈ (N : Set (Fin n → ℝ)) + S := ⟨0, N.zero_mem, s₀, hs₀, zero_add s₀⟩
    simpa only [add_sub_cancel_right] using
      Submodule.sub_mem _ (Submodule.subset_span hws) (Submodule.subset_span h0s)
  · exact fun s hs ↦ ⟨0, N.zero_mem, s, hs, zero_add s⟩

/-- Structural characterization of full-rank $\ell^q$-non-standard lattices (`1 ≤ q`): given a
full-rank lattice `L ≤ ℝᵏ` that is not $\ell^q$-standard and `k` linearly independent vectors
`W.col i ∈ L` attaining the $\ell^q$ successive minima of `L`, `colSubmodule W` is
$\ell^q$-standard and there exist `1 ≤ ℓ ≤ k` vectors `u j ∈ colSubmodule W` and integer
denominators `2 ≤ d j` such that `L` is spanned over `ℤ` by `colSubmodule W + { (d j)⁻¹ • u j }`. -/
theorem exists_scaled_span_of_not_isLqStandard {q k : ℕ} (hq : 1 ≤ q)
    {L : Submodule ℤ (Fin k → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    (hnot : ¬ IsLqStandard q L) {W : Matrix (Fin k) (Fin k) ℝ}
    (hW_lin : LinearIndependent ℝ W.col) (hWL : ∀ i, W.col i ∈ L)
    (hW_norm : ∀ i : Fin k, lqNorm q (W.col i) = lqSuccessiveMin q L i) :
    ∃ (ℓ : ℕ) (u : Fin ℓ → Fin k → ℝ) (d : Fin ℓ → ℕ),
      1 ≤ ℓ ∧ ℓ ≤ k ∧ (∀ j, u j ∈ colSubmodule W) ∧ (∀ j, 2 ≤ d j) ∧
      IsLqStandard q (colSubmodule W) ∧
      L = Submodule.span ℤ
        ((colSubmodule W : Set (Fin k → ℝ)) +
          Set.range (fun j : Fin ℓ ↦ ((d j : ℝ))⁻¹ • u j)) ∧
      L = colSubmodule W ⊔
        Submodule.span ℤ (Set.range (fun j : Fin ℓ ↦ ((d j : ℝ))⁻¹ • u j)) := by
  classical
  have hrank : Module.finrank ℤ L = k := (ZLattice.rank ℝ L).trans (Module.finrank_fin_fun ℝ)
  obtain ⟨M₀, hM₀⟩ := exists_isLatticeBasis L
  let eRank : Fin k ≃ Fin (Module.finrank ℤ L) := finCongr hrank.symm
  let M : Matrix (Fin k) (Fin k) ℝ := M₀.submatrix id eRank
  have hM_span : colSubmodule M = L := by
    obtain ⟨_, hM₀_span⟩ := (isLatticeBasis_iff M₀ L).mp hM₀
    rw [colSubmodule_def, ← hM₀_span, colSubmodule_def]; congr 1
    ext x; simp only [Set.mem_range]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨eRank y, hy⟩, fun ⟨y, hy⟩ ↦
      ⟨eRank.symm y, by rw [show M.col (eRank.symm y) = M₀.col (eRank (eRank.symm y)) from rfl,
        eRank.apply_symm_apply]; exact hy⟩⟩
  choose c hc using fun i : Fin k ↦ (mem_colSubmodule_iff M (W.col i)).mp (hM_span.symm ▸ hWL i)
  let C : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun r i ↦ c i r
  have hW_eq : W = M * C.map Int.cast := by
    ext r i; simpa [C, Matrix.mul_apply, Matrix.mulVec, dotProduct] using (congrFun (hc i) r).symm
  have hW_det : W.det ≠ 0 := by
    rwa [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.mulVec_injective_iff_isUnit, Matrix.mulVec_injective_iff]
  have hC_det : C.det ≠ 0 := fun h0 ↦ hW_det <| by
    have hC_map : (C.map (Int.cast : ℤ → ℝ)).det = (C.det : ℝ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℝ) C).symm
    rw [hW_eq, Matrix.det_mul, hC_map, h0, Int.cast_zero, mul_zero]
  let D : ℕ := C.det.natAbs
  have hW_ne_L : colSubmodule W ≠ L := fun heq ↦
    hnot ((isLqStandard_iff_exists_basis q L).mpr
      ⟨k, W, (isLatticeBasis_iff W L).mpr ⟨hW_lin, heq⟩, hW_norm⟩)
  have hD_ge2 : 2 ≤ D := by
    have hD_pos : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hC_det)
    by_contra hlt
    let U : GL (Fin k) ℤ :=
      Matrix.GeneralLinearGroup.mk'' C (Int.isUnit_iff_natAbs_eq.mpr (by omega))
    have hWU : W = M * (U : Matrix (Fin k) (Fin k) ℤ).map Int.cast := by simpa [U] using hW_eq
    exact hW_ne_L (by rw [hWU, colSubmodule_mul_gl_eq M U, hM_span])
  let B : Matrix (Fin k) (Fin k) ℤ := (if 0 ≤ C.det then (1 : ℤ) else -1) • C.adjugate
  have hCB : C * B = (D : ℤ) • (1 : Matrix (Fin k) (Fin k) ℤ) := by
    have hs_det : (if 0 ≤ C.det then (1 : ℤ) else -1) * C.det = (D : ℤ) := by
      dsimp [D]; split_ifs with hnonneg
      · simp [Int.natAbs_of_nonneg hnonneg]
      · push Not at hnonneg; linarith [Int.ofNat_natAbs_of_nonpos hnonneg.le]
    dsimp [B]; rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hs_det]
  have hDM_mem : ∀ j : Fin k, (D : ℝ) • M.col j ∈ colSubmodule W := fun j ↦ by
    refine (mem_colSubmodule_iff W _).mpr ⟨fun r ↦ B r j, ?_⟩
    have hCB_col : C.map (Int.cast : ℤ → ℝ) *ᵥ (fun r ↦ (B r j : ℝ)) =
        (D : ℝ) • Pi.single j (1 : ℝ) := funext fun i ↦ by
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply] using
        congrArg (fun X : Matrix (Fin k) (Fin k) ℤ ↦ (X i j : ℝ)) hCB
    rw [hW_eq, ← Matrix.mulVec_mulVec, hCB_col, Matrix.mulVec_smul, Matrix.mulVec_single_one]
  let S : Finset (Fin k) := Finset.univ.filter fun j ↦ M.col j ∉ colSubmodule W
  have hS_ne : S.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine hW_ne_L (le_antisymm (colSubmodule_le_of_cols_mem hWL) ?_)
    rw [← hM_span]; refine colSubmodule_le_of_cols_mem fun j ↦ ?_
    by_contra hj
    exact Finset.notMem_empty j (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  let ℓ : ℕ := S.card
  let e : Fin ℓ ≃ S := S.equivFin.symm
  let u : Fin ℓ → Fin k → ℝ := fun r ↦ (D : ℝ) • M.col (e r).1
  let d : Fin ℓ → ℕ := fun _ ↦ D
  have hdu : ∀ r : Fin ℓ, ((d r : ℝ))⁻¹ • u r = M.col (e r).1 := fun _ ↦
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr (by omega : D ≠ 0)) _
  have hℓ1 : 1 ≤ ℓ := Finset.one_le_card.mpr hS_ne
  have hsup : L = colSubmodule W ⊔
      Submodule.span ℤ (Set.range (fun j : Fin ℓ ↦ ((d j : ℝ))⁻¹ • u j)) := by
    refine le_antisymm ?_ (sup_le (colSubmodule_le_of_cols_mem hWL) ?_)
    · rw [← hM_span]; refine colSubmodule_le_of_cols_mem fun j ↦ ?_
      by_cases hj : M.col j ∈ colSubmodule W
      · exact Submodule.mem_sup_left hj
      · let r : Fin ℓ := e.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
        refine Submodule.mem_sup_right (Submodule.subset_span ⟨r, ?_⟩)
        dsimp only; rw [hdu r]; simp [r]
    · rw [Submodule.span_le, Set.range_subset_iff]
      exact fun r ↦ (hdu r).symm ▸ hM_span ▸ colSubmodule_def M ▸
        Submodule.subset_span (Set.mem_range_self _)
  have hrange_ne : (Set.range (fun j : Fin ℓ ↦ ((d j : ℝ))⁻¹ • u j)).Nonempty :=
    ⟨_, ⟨⟨0, hℓ1⟩, rfl⟩⟩
  exact ⟨ℓ, u, d, hℓ1, (Finset.card_le_univ S).trans_eq (Fintype.card_fin k),
    fun r ↦ hDM_mem (e r).1, fun _ ↦ hD_ge2, isLqStandard_colSubmodule hq hW_lin hWL hW_norm,
    hsup.trans (span_add_eq_sup (colSubmodule W) hrange_ne).symm, hsup⟩

/-! ## Euclidean Covering Bound via Babai Nearest-Plane Rounding -/

private lemma gsoVec_norm_le {k : ℕ} (b : Fin k → EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    ‖ZLattice.gsoVec b i‖ ≤ ‖b i‖ := by
  let rest : EuclideanSpace ℝ (Fin k) :=
    ∑ j ∈ Finset.Iio i, ZLattice.gsoMu b i j • ZLattice.gsoVec b j
  have hortho : inner ℝ (ZLattice.gsoVec b i) rest = 0 := by
    dsimp [rest]; rw [inner_sum]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [inner_smul_right, ZLattice.gsoVec_orthogonal b (Finset.mem_Iio.mp hj).ne.symm, mul_zero]
  refine le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _) ?_
  rw [ZLattice.eq_gsoVec_add_sum b i, norm_add_sq_real, hortho, mul_zero, add_zero]
  linarith [sq_nonneg ‖rest‖]

private lemma sum_add_single_smul {k : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : Fin k → ℝ) (idx : Fin k) (r : ℝ) (v : Fin k → E) :
    (∑ i : Fin k, (f i + (Pi.single idx r : Fin k → ℝ) i) • v i) =
      (∑ i : Fin k, f i • v i) + r • v idx := by
  simp only [add_smul, Finset.sum_add_distrib]; congr 1
  rw [Finset.sum_eq_single idx]
  · simp
  · exact fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]
  · exact fun h ↦ absurd (Finset.mem_univ idx) h

private lemma babai_round_prefix {k : ℕ} (b : Fin k → EuclideanSpace ℝ (Fin k)) :
    ∀ {m : ℕ}, m ≤ k →
      ∀ α : Fin k → ℝ, (∀ i : Fin k, m ≤ (i : ℕ) → α i = 0) →
        ∃ (z : Fin k → ℤ) (c : Fin k → ℝ),
          (∑ i : Fin k, α i • ZLattice.gsoVec b i) - (∑ j : Fin k, (z j : ℝ) • b j) =
            ∑ i : Fin k, c i • ZLattice.gsoVec b i ∧
          (∀ i : Fin k, m ≤ (i : ℕ) → c i = 0) ∧ (∀ i : Fin k, |c i| ≤ 1 / 2)
  | 0, _, α, hα =>
      ⟨0, 0, by simp [fun i ↦ hα i (Nat.zero_le _)], fun _ _ ↦ rfl, fun _ ↦ by norm_num⟩
  | m + 1, hm, α, hα => by
      let idx : Fin k := ⟨m, hm⟩
      let qm : ℤ := ⌊α idx + 1 / 2⌋
      have hrem_abs : |α idx - (qm : ℝ)| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith [Int.floor_le (α idx + 1 / 2)],
          by linarith [Int.lt_floor_add_one (α idx + 1 / 2)]⟩
      let α' : Fin k → ℝ := fun i ↦
        if (i : ℕ) < m then α i - (qm : ℝ) * ZLattice.gsoMu b idx i else 0
      have hα'_zero : ∀ i : Fin k, m ≤ (i : ℕ) → α' i = 0 := fun i hi ↦ by
        simp [α', Nat.not_lt.mpr hi]
      have hstep : (∑ i : Fin k, α i • ZLattice.gsoVec b i) - (qm : ℝ) • b idx =
          (α idx - (qm : ℝ)) • ZLattice.gsoVec b idx + ∑ i : Fin k, α' i • ZLattice.gsoVec b i := by
        have h1 : ∀ r : ℝ, r • ZLattice.gsoVec b idx =
            ∑ i : Fin k, (if i = idx then r else 0) • ZLattice.gsoVec b i := fun r ↦ by
          symm; rw [Finset.sum_eq_single idx]
          · simp
          · exact fun i _ hi ↦ by simp [hi]
          · exact fun h ↦ absurd (Finset.mem_univ idx) h
        have h2 : ∑ j ∈ Finset.Iio idx, (qm : ℝ) • (ZLattice.gsoMu b idx j • ZLattice.gsoVec b j) =
            ∑ i : Fin k, (if (i : ℕ) < m then (qm : ℝ) * ZLattice.gsoMu b idx i else 0) •
              ZLattice.gsoVec b i := by
          have hrew :
              ∑ j ∈ Finset.Iio idx, (qm : ℝ) • (ZLattice.gsoMu b idx j • ZLattice.gsoVec b j) =
              ∑ j ∈ Finset.Iio idx,
                (if (j : ℕ) < m then (qm : ℝ) * ZLattice.gsoMu b idx j else 0) •
                  ZLattice.gsoVec b j :=
            Finset.sum_congr rfl fun j hj ↦ by
              have hlt : (j : ℕ) < m := by simpa [Finset.mem_Iio, Fin.lt_def, idx] using hj
              simp [hlt, smul_smul]
          rw [hrew]; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
          have hlt : ¬ (i : ℕ) < m := by simpa [Finset.mem_Iio, Fin.lt_def, idx] using hi
          simp [hlt]
        rw [ZLattice.eq_gsoVec_add_sum b idx, smul_add, smul_sum, h1 (qm : ℝ), h2,
          h1 (α idx - (qm : ℝ)), ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← add_smul, ← sub_smul, ← add_smul]; congr 1
        by_cases hi : i = idx
        · subst hi; simp [α', idx]
        · by_cases hlt : (i : ℕ) < m
          · simp [α', hi, hlt]
          · have hne : (i : ℕ) ≠ m := fun h ↦ hi (Fin.ext h)
            simp [α', hi, hlt, hα i (by omega)]
      obtain ⟨z', c', hc'_eq, hc'_zero, hc'_abs⟩ :=
        babai_round_prefix b (Nat.le_of_succ_le hm) α' hα'_zero
      let z : Fin k → ℤ := z' + Pi.single idx qm
      let c : Fin k → ℝ := c' + Pi.single idx (α idx - (qm : ℝ))
      refine ⟨z, c, ?_, ?_, ?_⟩
      · have hz_sum : ∑ j : Fin k, (z j : ℝ) • b j =
            (∑ j : Fin k, (z' j : ℝ) • b j) + (qm : ℝ) • b idx := by
          simpa [z, Pi.single_apply, apply_ite (Int.cast : ℤ → ℝ)] using
            sum_add_single_smul (fun j ↦ (z' j : ℝ)) idx (qm : ℝ) b
        have hc_sum : ∑ i : Fin k, c i • ZLattice.gsoVec b i =
            (∑ i : Fin k, c' i • ZLattice.gsoVec b i) +
              (α idx - (qm : ℝ)) • ZLattice.gsoVec b idx :=
          sum_add_single_smul c' idx (α idx - (qm : ℝ)) (ZLattice.gsoVec b)
        rw [hz_sum, ← sub_sub, sub_right_comm, hstep, add_sub_assoc, hc'_eq, hc_sum, add_comm]
      · intro i hi
        have hne : i ≠ idx := Fin.ne_of_val_ne (by dsimp [idx]; omega)
        simp [c, hc'_zero i (by omega), Pi.single_eq_of_ne hne]
      · intro i
        by_cases hi : i = idx
        · subst hi; simpa [c, hc'_zero idx le_rfl] using hrem_abs
        · simpa [c, Pi.single_eq_of_ne hi] using hc'_abs i

/-- Babai's nearest-plane Euclidean covering bound: for any `k × k` real matrix `W` with linearly
independent columns and any target vector `x : Fin k → ℝ`, there exists a lattice vector
`w ∈ colSubmodule W` within $\ell^2$ distance `(Real.sqrt k / 2) * maxColLqNorm 2 W` of `x`. -/
theorem exists_mem_colSubmodule_lqNorm_two_sub_le {k : ℕ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hW_lin : LinearIndependent ℝ W.col) (x : Fin k → ℝ) :
    ∃ w ∈ colSubmodule W, lqNorm 2 (x - w) ≤ (Real.sqrt k / 2) * maxColLqNorm 2 W := by
  let E := EuclideanSpace ℝ (Fin k)
  let toE : (Fin k → ℝ) ≃ₗ[ℝ] E := (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm
  let b : Fin k → E := fun i ↦ toE (W.col i)
  have hb_star_lin : LinearIndependent ℝ (ZLattice.gsoVec b) :=
    linearIndependent_of_ne_zero_of_inner_eq_zero
      (ZLattice.gsoVec_ne_zero (hW_lin.map' toE.toLinearMap toE.ker)) fun _ _ hij ↦
        ZLattice.gsoVec_orthogonal b hij
  have hcard : Fintype.card (Fin k) = Module.finrank ℝ E := by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin]
  let B : Basis (Fin k) ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank' (K := ℝ) (ZLattice.gsoVec b) hb_star_lin hcard
  obtain ⟨z, c, hc_eq, -, hc_abs⟩ := babai_round_prefix b le_rfl (B.repr (toE x))
    fun i hi ↦ absurd hi (Nat.not_le_of_gt i.isLt)
  let w : Fin k → ℝ := ∑ j : Fin k, (z j : ℝ) • W.col j
  refine ⟨w, (mem_colSubmodule_iff_sum W w).mpr ⟨z, rfl⟩, ?_⟩
  have hx_eq : ∑ i : Fin k, B.repr (toE x) i • ZLattice.gsoVec b i = toE x := by
    simpa [B] using B.sum_repr (toE x)
  have hdiff : toE (x - w) = ∑ i : Fin k, c i • ZLattice.gsoVec b i := by
    rw [map_sub, ← hx_eq, show toE w = ∑ j : Fin k, (z j : ℝ) • b j by
      simp [w, b, map_sum, map_smul], hc_eq]
  have hnorm_sq : ‖∑ i : Fin k, c i • ZLattice.gsoVec b i‖ ^ 2 =
      ∑ i : Fin k, c i ^ 2 * ‖ZLattice.gsoVec b i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
      simp only [RCLike.conj_to_real]; ring
    · exact fun j _ hji ↦ by
        rw [inner_smul_left, inner_smul_right, ZLattice.gsoVec_orthogonal b hji.symm]; simp
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  have hterm_le : ∀ i : Fin k,
      c i ^ 2 * ‖ZLattice.gsoVec b i‖ ^ 2 ≤ (1 / 4 : ℝ) * maxColLqNorm 2 W ^ 2 := fun i ↦ by
    have hc2 : c i ^ 2 ≤ 1 / 4 := by
      simpa [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) (hc_abs i) 2).trans (by norm_num)
    have hg2 : ‖ZLattice.gsoVec b i‖ ^ 2 ≤ maxColLqNorm 2 W ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((gsoVec_norm_le b i).trans
        ((lqNorm_two_eq_euclidean (W.col i)).symm.le.trans (lqNorm_col_le_maxColLqNorm 2 W i))) 2
    exact mul_le_mul hc2 hg2 (sq_nonneg _) (by positivity)
  refine le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
    (mul_nonneg (by positivity) (maxColLqNorm_nonneg 2 W)) ?_
  have hlhs : lqNorm 2 (x - w) = ‖toE (x - w)‖ := lqNorm_two_eq_euclidean (x - w)
  rw [hlhs, hdiff, hnorm_sq]
  calc ∑ i : Fin k, c i ^ 2 * ‖ZLattice.gsoVec b i‖ ^ 2
      ≤ ∑ _ : Fin k, (1 / 4 : ℝ) * maxColLqNorm 2 W ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm_le i
    _ = ((Real.sqrt k / 2) * maxColLqNorm 2 W) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg k)]; ring

/-- Euclidean refinement of `exists_scaled_span_of_not_isLqStandard` (`q = 2`, `1 ≤ k`):
each rational shift `(d j)⁻¹ • u j` can additionally be chosen of $\ell^2$ norm at most
`(Real.sqrt k / 2) * lqSuccessiveMin 2 L (k - 1)`. -/
theorem exists_scaled_span_of_not_isLqStandard_two_le {k : ℕ} (hk : 1 ≤ k)
    {L : Submodule ℤ (Fin k → ℝ)} [DiscreteTopology L] [IsZLattice ℝ L]
    (hnot : ¬ IsLqStandard 2 L) {W : Matrix (Fin k) (Fin k) ℝ}
    (hW_lin : LinearIndependent ℝ W.col) (hWL : ∀ i, W.col i ∈ L)
    (hW_norm : ∀ i : Fin k, lqNorm 2 (W.col i) = lqSuccessiveMin 2 L i) :
    ∃ (ℓ : ℕ) (u : Fin ℓ → Fin k → ℝ) (d : Fin ℓ → ℕ),
      1 ≤ ℓ ∧ ℓ ≤ k ∧ (∀ j, u j ∈ colSubmodule W) ∧ (∀ j, 2 ≤ d j) ∧
      IsLqStandard 2 (colSubmodule W) ∧
      (∀ j, lqNorm 2 (((d j : ℝ))⁻¹ • u j) ≤
        (Real.sqrt k / 2) * lqSuccessiveMin 2 L (k - 1)) ∧
      L = Submodule.span ℤ
        ((colSubmodule W : Set (Fin k → ℝ)) +
          Set.range (fun j : Fin ℓ ↦ ((d j : ℝ))⁻¹ • u j)) ∧
      L = colSubmodule W ⊔
        Submodule.span ℤ (Set.range (fun j : Fin ℓ ↦ ((d j : ℝ))⁻¹ • u j)) := by
  have hq2 : 1 ≤ 2 := by decide
  obtain ⟨ℓ, u₀, d, hℓ1, hℓk, hu₀, hd, hStdW, -, hsup₀⟩ :=
    exists_scaled_span_of_not_isLqStandard hq2 hnot hW_lin hWL hW_norm
  have hrank : Module.finrank ℤ L = k := (ZLattice.rank ℝ L).trans (Module.finrank_fin_fun ℝ)
  have hk_lt : k - 1 < Module.finrank ℤ L := by rw [hrank]; omega
  have hmax_le : maxColLqNorm 2 W ≤ lqSuccessiveMin 2 L (k - 1) :=
    (maxColLqNorm_le_iff 2 W (lqSuccessiveMin_pos hq2 hk_lt).le).mpr fun i ↦
      (hW_norm i).trans_le (lqSuccessiveMin_mono hq2 (by omega) hk_lt)
  choose w hw_mem hw_norm using fun j : Fin ℓ ↦
    exists_mem_colSubmodule_lqNorm_two_sub_le hW_lin (((d j : ℝ))⁻¹ • u₀ j)
  let u : Fin ℓ → Fin k → ℝ := fun j ↦ u₀ j - (d j : ℤ) • w j
  have hdu : ∀ j : Fin ℓ, ((d j : ℝ))⁻¹ • u j = ((d j : ℝ))⁻¹ • u₀ j - w j := fun j ↦ by
    have hd0 : (d j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hd j; omega)
    dsimp [u]; rw [smul_sub, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast, inv_smul_smul₀ hd0]
  have hsup : L = colSubmodule W ⊔
      Submodule.span ℤ (Set.range (fun j : Fin ℓ ↦ ((d j : ℝ))⁻¹ • u j)) := by
    rw [hsup₀]; refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
    · rw [Submodule.span_le, Set.range_subset_iff]; intro j
      have hmem : ((d j : ℝ))⁻¹ • u j ∈
          colSubmodule W ⊔ Submodule.span ℤ (Set.range (fun r : Fin ℓ ↦ ((d r : ℝ))⁻¹ • u r)) :=
        Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)
      simpa [hdu j, sub_add_cancel] using
        Submodule.add_mem _ hmem (Submodule.mem_sup_left (hw_mem j))
    · rw [Submodule.span_le, Set.range_subset_iff]; intro j; rw [hdu j]
      exact Submodule.sub_mem _
        (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩))
        (Submodule.mem_sup_left (hw_mem j))
  have hrange_ne : (Set.range (fun j : Fin ℓ ↦ ((d j : ℝ))⁻¹ • u j)).Nonempty :=
    ⟨_, ⟨⟨0, hℓ1⟩, rfl⟩⟩
  refine ⟨ℓ, u, d, hℓ1, hℓk,
    fun j ↦ Submodule.sub_mem _ (hu₀ j) (Submodule.smul_mem _ _ (hw_mem j)), hd, hStdW,
    fun j ↦ (hdu j).symm ▸ (hw_norm j).trans (mul_le_mul_of_nonneg_left hmax_le (by positivity)),
    hsup.trans (span_add_eq_sup (colSubmodule W) hrange_ne).symm, hsup⟩

end Papers.arxiv_2305_19777
