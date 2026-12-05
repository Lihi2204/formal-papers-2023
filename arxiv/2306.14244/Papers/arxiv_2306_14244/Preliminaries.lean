module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongying Lin, Lu Zheng, Bo Zhou, "Largest
   and Least H-Eigenvalues of Symmetric Tensors and Hypergraphs", arXiv:2306.14244,
   https://arxiv.org/abs/2306.14244. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14244.Defs

/-!
# Preliminaries: Perron–Frobenius, Variational Principles, and Subtensor Identities

Formalizes Proposition 1.1 and Section 2 (Lemmas 2.1–2.6) from Hongying Lin, Lu Zheng, and Bo Zhou,
*Largest and Least H-Eigenvalues of Symmetric Tensors and Hypergraphs* (`arXiv:2306.14244v1`).

## Main declarations

- **Proposition 1.1 (`\label{PF}`)**: `perron_frobenius_nonneg_tensor`,
  `perron_frobenius_weakly_irreducible`, `maxHEigenvalue_eq_spectralRadius_of_isNonneg`,
  `minHEigenvalue_le_maxHEigenvalue_le_spectralRadius`, `maxHEigenvalue_adjTensor`.
- **Lemmas 2.1 & 2.2 (`\label{sym}`, `\label{RQ}`)**: `isGreatest_eval_lpNormSphere`,
  `isLeast_eval_lpNormSphere`, `exists_max_isEigenvector`,
  `isGreatest_eval_unitSphereNonneg_maxHEigenvalue`, `isEigenvector_maxHEigenvalue_of_eval_eq`.
- **Lemmas 2.3–2.6 (`\label{1OK}`, `\label{interlacing}`, `\label{S-interl}`, `\label{com}`)**:
  `maxHEigenvalue_nonneg_and_minHEigenvalue_nonpos_of_even`, `maxHEigenvalue_nonneg_of_isNonneg`,
  `hypergraphMinHEigenvalue_nonpos`, `maxHEigenvalue_principalSubtensor_eq_zeroOutside`,
  `minHEigenvalue_principalSubtensor_eq_zeroOutside`, `sum_Icc_choose`.

## Source correspondence

- `main.tex`:
  - Lines 113–135 (`\label{PF}`): `minHEigenvalue_le_maxHEigenvalue_le_spectralRadius`,
    `maxHEigenvalue_eq_spectralRadius_of_isNonneg`, `perron_frobenius_nonneg_tensor`,
    `perron_frobenius_weakly_irreducible`.
  - Lines 219–259 (`\label{sym}`, `\label{RQ}`): `isGreatest_eval_lpNormSphere`,
    `isLeast_eval_lpNormSphere`, `isGreatest_eval_unitSphereNonneg_maxHEigenvalue`,
    `isEigenvector_maxHEigenvalue_of_eval_eq`,
    `hypergraphMinHEigenvalue_le_eval_le_spectralRadius_of_even`.
  - Lines 279–389 (`\label{1OK}`, `\label{interlacing}`, `\label{S-interl}`, `\label{com}`):
    `maxHEigenvalue_nonneg_and_minHEigenvalue_nonpos_of_even`, `maxHEigenvalue_nonneg_of_isNonneg`,
    `hypergraphMinHEigenvalue_nonpos`, `maxHEigenvalue_principalSubtensor_eq_zeroOutside`,
    `minHEigenvalue_principalSubtensor_eq_zeroOutside`, `sum_Icc_choose`.

## Formalization notes

- **Proposition 1.1 (`\label{PF}`, lines 130–135)**: Without weak irreducibility, a nonnegative
  tensor is guaranteed a *nonnegative* (not necessarily positive) H-eigenvector for `ρ(𝒜)` (and
  line 134 writes `ρ(G)` for `ρ(𝒯)`). Formalized accurately as `perron_frobenius_nonneg_tensor`
  and `perron_frobenius_weakly_irreducible`; see `README.md#formalization-notes` Item 1 and
  `Counterexamples.lean`.
- **Lemma 2.3 (`\label{1OK}`, lines 279–281)**: For odd `k ≥ 3`, a zero-diagonal symmetric
  nonnegative tensor can satisfy `λ_min(𝒯) > 0` (line 292 assumes `(𝒯 y^{k-1})_i = 0` at `i ≠ 1`
  for `y = e_1`, overlooking off-diagonal `t_{i 1 … 1}`). We prove `λ_max(𝒯) ≥ 0` and
  `λ_min(𝒯) ≤ 0` for even `k`, `λ_max(𝒯) ≥ 0` for all nonnegative `𝒯`, and `λ(G) ≤ 0` for all
  `k`-uniform hypergraphs (`k ≥ 2`); see `README.md#formalization-notes` Item 2 and
  `Counterexamples.lean`.
-/

public section

namespace Papers.arxiv_2306_14244

open scoped Finset Hypergraph

/-! ### Section 1: Spectral radius, H-eigenvalue bounds, and Proposition 1.1 (`\label{PF}`) -/

section PerronFrobenius

variable {k : ℕ} {V : Type*} [Fintype V]

/-- For `1 ≤ k`, the set of real H-eigenvalues of `A` is bounded above by `A.spectralRadius`. -/
theorem bddAbove_hEigenvalueSet (hk : 1 ≤ k) (A : Hypermatrix k V ℝ) :
    BddAbove A.hEigenvalueSet :=
  ⟨A.spectralRadius, fun _ hμ ↦
    (le_abs_self _).trans (A.abs_le_spectralRadius hk ((A.isHEigenvalue_iff_isEigenvalue _).mp hμ))⟩

/-- For `1 ≤ k`, the set of real H-eigenvalues of `A` is bounded below by `-A.spectralRadius`. -/
theorem bddBelow_hEigenvalueSet (hk : 1 ≤ k) (A : Hypermatrix k V ℝ) :
    BddBelow A.hEigenvalueSet :=
  ⟨-A.spectralRadius, fun _ hμ ↦ neg_le_of_abs_le
    (A.abs_le_spectralRadius hk ((A.isHEigenvalue_iff_isEigenvalue _).mp hμ))⟩

/-- Every real H-eigenvalue of `A` (`1 ≤ k`) is bounded above by `maxHEigenvalue A`. -/
theorem le_maxHEigenvalue_of_isHEigenvalue (hk : 1 ≤ k) {A : Hypermatrix k V ℝ} {lam : ℝ}
    (h : A.IsHEigenvalue lam) : lam ≤ maxHEigenvalue A := by
  rw [maxHEigenvalue_def]
  exact le_csSup (bddAbove_hEigenvalueSet hk A) h

/-- Every real H-eigenvalue of `A` (`1 ≤ k`) is bounded below by `A.minHEigenvalue`. -/
theorem minHEigenvalue_le_of_isHEigenvalue (hk : 1 ≤ k) {A : Hypermatrix k V ℝ} {lam : ℝ}
    (h : A.IsHEigenvalue lam) : A.minHEigenvalue ≤ lam :=
  csInf_le (bddBelow_hEigenvalueSet hk A) h

/-- Whenever `A` (`1 ≤ k`) has at least one real H-eigenvalue,
`λ_min(A) ≤ λ_max(A) ≤ ρ(A)`. -/
theorem minHEigenvalue_le_maxHEigenvalue_le_spectralRadius (hk : 1 ≤ k) {A : Hypermatrix k V ℝ}
    (hne : A.hEigenvalueSet.Nonempty) :
    A.minHEigenvalue ≤ maxHEigenvalue A ∧ maxHEigenvalue A ≤ A.spectralRadius := by
  rcases hne with ⟨lam, hlam⟩
  refine ⟨(minHEigenvalue_le_of_isHEigenvalue hk hlam).trans
    (le_maxHEigenvalue_of_isHEigenvalue hk hlam), ?_⟩
  rw [maxHEigenvalue_def]
  exact csSup_le ⟨lam, hlam⟩ fun _ hμ ↦
    (le_abs_self _).trans
      (A.abs_le_spectralRadius hk ((A.isHEigenvalue_iff_isEigenvalue _).mp hμ))

/-- For any nonnegative tensor `A` (`2 ≤ k`, `[Nonempty V]`), `λ_max(A) = ρ(A)`. -/
theorem maxHEigenvalue_eq_spectralRadius_of_isNonneg [Nonempty V] (hk : 2 ≤ k)
    {A : Hypermatrix k V ℝ} (hA : A.IsNonneg) :
    maxHEigenvalue A = A.spectralRadius := by
  have hmem : A.spectralRadius ∈ A.hEigenvalueSet := by
    rw [Hypermatrix.mem_hEigenvalueSet_iff, Hypermatrix.isHEigenvalue_iff_isEigenvalue]
    exact Hypermatrix.isEigenvalue_spectralRadius_of_isNonneg hk hA
  exact le_antisymm
    ((minHEigenvalue_le_maxHEigenvalue_le_spectralRadius (by omega) ⟨_, hmem⟩).2)
    (le_maxHEigenvalue_of_isHEigenvalue (by omega) hmem)

/-- For any `k`-uniform hypergraph `G` (`2 ≤ k`, `[Nonempty V]`), `λ_max(𝒜(G)) = ρ(G)`. -/
theorem maxHEigenvalue_adjTensor [Nonempty V] (hk : 2 ≤ k)
    (G : TauCeti.UniformHypergraph k V) :
    maxHEigenvalue (adjTensor G) = hypergraphSpectralRadius G := by
  rw [hypergraphSpectralRadius_eq_adjTensor]
  exact maxHEigenvalue_eq_spectralRadius_of_isNonneg hk (isNonneg_adjTensor G)

/-- For a nonnegative tensor `A` of order `k ≥ 2` on a nonempty finite vertex set `V`, `ρ(A)` is
an H-eigenvalue of `A` with an associated unit nonnegative H-eigenvector
(`unitSphereNonneg k V`). -/
theorem perron_frobenius_nonneg_tensor [Nonempty V] (hk : 2 ≤ k) {A : Hypermatrix k V ℝ}
    (hA : A.IsNonneg) :
    A.IsHEigenvalue A.spectralRadius ∧
      ∃ x ∈ Hypermatrix.unitSphereNonneg k V, A.IsEigenvector A.spectralRadius x := by
  obtain ⟨x, hx_sph, hx_eig⟩ :=
    Hypermatrix.exists_isEigenvector_spectralRadius_unitSphereNonneg_of_isNonneg hk hA
  exact ⟨⟨x, hx_eig⟩, x, hx_sph, hx_eig⟩

/-- If a nonnegative tensor `A` (`2 ≤ k`, `[Nonempty V]`) is weakly irreducible, then `A` admits a
unique unit positive H-eigenvector, positive H-eigenvectors are unique up to positive scalar
multiplication, and every H-eigenvalue possessing a positive H-eigenvector equals `ρ(A)`. -/
theorem perron_frobenius_weakly_irreducible [Nonempty V] (hk : 2 ≤ k) {A : Hypermatrix k V ℝ}
    (hA : A.IsNonneg) (hIrr : A.IsWeaklyIrreducible) :
    (∃! x : V → ℝ,
        x ∈ Hypermatrix.unitSphereNonneg k V ∧ x ∈ Hypermatrix.posOrthant V ∧
          ∃ μ : ℝ, A.IsEigenvector μ x) ∧
      (∃ x ∈ Hypermatrix.unitSphereNonneg k V,
        x ∈ Hypermatrix.posOrthant V ∧ A.IsEigenvector A.spectralRadius x) ∧
      (∀ {μ₁ μ₂ : ℝ} {x y : V → ℝ},
        x ∈ Hypermatrix.posOrthant V → y ∈ Hypermatrix.posOrthant V →
          A.IsEigenvector μ₁ x → A.IsEigenvector μ₂ y → ∃ c : ℝ, 0 < c ∧ x = c • y) ∧
      (∀ {lam : ℝ} {x : V → ℝ},
        x ∈ Hypermatrix.posOrthant V → A.IsEigenvector lam x → lam = A.spectralRadius) :=
  ⟨Hypermatrix.existsUnique_isEigenvector_unitSphereNonneg_posOrthant_of_isNonneg hk hA hIrr,
    Hypermatrix.exists_isEigenvector_spectralRadius_posOrthant_of_isWeaklyIrreducible hk hA hIrr,
    fun hx hy he₁ he₂ ↦
      Hypermatrix.exists_pos_smul_eq_of_isEigenvector_of_mem_posOrthant hk hA hIrr hx hy he₁ he₂,
    fun hx he ↦
      Hypermatrix.eq_spectralRadius_of_isEigenvector_of_mem_posOrthant_of_isNonneg (by omega) hA hx
        he⟩

end PerronFrobenius

/-! ### Section 2: Lemmas 2.1 (`\label{sym}`) and 2.2 (`\label{RQ}`) -/

section VariationalLemmas

open scoped Pointwise

variable {k : ℕ} {V : Type*} [Fintype V]

omit [Fintype V] in
private lemma isSymmetric_neg {A : Hypermatrix k V ℝ} (hA : A.IsSymmetric) :
    (-A).IsSymmetric := fun σ m ↦ by simp [hA σ m]

private lemma contract_neg (A : Hypermatrix k V ℝ) (x : V → ℝ) :
    (-A).contract x = -A.contract x := by
  simpa using Hypermatrix.contract_sub (0 : Hypermatrix k V ℝ) A x

private lemma eval_neg (A : Hypermatrix k V ℝ) (x : V → ℝ) :
    (-A).eval x = -A.eval x := by
  simpa using Hypermatrix.eval_sub (0 : Hypermatrix k V ℝ) A x

private lemma isEigenvector_neg_iff (A : Hypermatrix k V ℝ) (lam : ℝ) (x : V → ℝ) :
    (-A).IsEigenvector (-lam) x ↔ A.IsEigenvector lam x := by
  rw [Hypermatrix.isEigenvector_iff, Hypermatrix.isEigenvector_iff, contract_neg, neg_smul,
    neg_inj]

private lemma hEigenvalueSet_neg (A : Hypermatrix k V ℝ) :
    (-A).hEigenvalueSet = -A.hEigenvalueSet := by
  ext μ
  simp only [Hypermatrix.mem_hEigenvalueSet_iff, Set.mem_neg, Hypermatrix.isHEigenvalue_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, (isEigenvector_neg_iff A (-μ) x).mp (by simpa using hx)⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, (isEigenvector_neg_iff A (-μ) x).mpr hx |> fun h ↦ by simpa using h⟩⟩

/-- Duality identity `λ_max(A) = -λ_min(-A)`. -/
theorem maxHEigenvalue_eq_neg_minHEigenvalue_neg (A : Hypermatrix k V ℝ) :
    maxHEigenvalue A = -(-A).minHEigenvalue := by
  rw [maxHEigenvalue_def, Hypermatrix.minHEigenvalue_def, hEigenvalueSet_neg, Real.sInf_def,
    neg_neg, neg_neg]

/-- For an even-order symmetric tensor `A` (`2 ≤ k`, `[Nonempty V]`),
`λ_min(A) = min { A x^k : ‖x‖_k = 1 }`. -/
theorem isLeast_eval_lpNormSphere [Nonempty V] (hk_even : Even k) (hk : 2 ≤ k)
    {A : Hypermatrix k V ℝ} (hA : A.IsSymmetric) :
    IsLeast (A.eval '' lpNormSphere k V) A.minHEigenvalue := by
  rw [lpNormSphere_eq_lpUnitSphere_of_even hk_even]
  obtain ⟨x, hx_sph, _, hx_min⟩ := Hypermatrix.exists_min_isEigenvector hk_even hk hA
  have hleast : IsLeast (A.eval '' Hypermatrix.lpUnitSphere k V) (A.eval x) := by
    refine ⟨⟨x, hx_sph, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hx_min y hy
  rw [Hypermatrix.minHEigenvalue_eq_sInf_lpUnitSphere hk_even hk hA, hleast.csInf_eq]
  exact hleast

/-- For an even-order symmetric tensor `A` (`2 ≤ k`, `[Nonempty V]`),
`λ_max(A) = max { A x^k : ‖x‖_k = 1 }`. -/
theorem isGreatest_eval_lpNormSphere [Nonempty V] (hk_even : Even k) (hk : 2 ≤ k)
    {A : Hypermatrix k V ℝ} (hA : A.IsSymmetric) :
    IsGreatest (A.eval '' lpNormSphere k V) (maxHEigenvalue A) := by
  obtain ⟨⟨x, hx_sph, hx_eq⟩, hmin⟩ :=
    isLeast_eval_lpNormSphere hk_even hk (isSymmetric_neg hA)
  rw [eval_neg] at hx_eq
  rw [maxHEigenvalue_eq_neg_minHEigenvalue_neg]
  refine ⟨⟨x, hx_sph, by linarith⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hy_le : (-A).minHEigenvalue ≤ (-A).eval y := hmin ⟨y, hy, rfl⟩
  rw [eval_neg] at hy_le
  linarith

/-- For an even-order symmetric tensor `A` (`2 ≤ k`, `[Nonempty V]`), `maxHEigenvalue A` is
attained by a unit H-eigenvector `x ∈ lpNormSphere k V` with `A.eval x = maxHEigenvalue A`. -/
theorem exists_max_isEigenvector [Nonempty V] (hk_even : Even k) (hk : 2 ≤ k)
    {A : Hypermatrix k V ℝ} (hA : A.IsSymmetric) :
    ∃ x ∈ lpNormSphere k V,
      A.IsEigenvector (maxHEigenvalue A) x ∧ A.eval x = maxHEigenvalue A := by
  obtain ⟨x, hx_sph, hx_eig, hx_min⟩ :=
    Hypermatrix.exists_min_isEigenvector hk_even hk (isSymmetric_neg hA)
  have hleast : IsLeast ((-A).eval '' Hypermatrix.lpUnitSphere k V) ((-A).eval x) := by
    refine ⟨⟨x, hx_sph, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hx_min y hy
  have hEq : (-A).eval x = (-A).minHEigenvalue := by
    rw [Hypermatrix.minHEigenvalue_eq_sInf_lpUnitSphere hk_even hk (isSymmetric_neg hA),
      hleast.csInf_eq]
  rw [hEq] at hx_eig
  have hx_eig' : A.IsEigenvector (maxHEigenvalue A) x := by
    rw [maxHEigenvalue_eq_neg_minHEigenvalue_neg]
    exact (isEigenvector_neg_iff A (-(-A).minHEigenvalue) x).mp (by simpa using hx_eig)
  refine ⟨x, (lpNormSphere_eq_lpUnitSphere_of_even (V := V) hk_even).symm ▸ hx_sph, hx_eig', ?_⟩
  rw [maxHEigenvalue_eq_neg_minHEigenvalue_neg, ← hEq, eval_neg, neg_neg]

/-- For an even-order symmetric tensor `A` (`2 ≤ k`, `[Nonempty V]`), `maxHEigenvalue A` belongs
to `A.hEigenvalueSet`. -/
theorem maxHEigenvalue_mem_hEigenvalueSet [Nonempty V] (hk_even : Even k) (hk : 2 ≤ k)
    {A : Hypermatrix k V ℝ} (hA : A.IsSymmetric) :
    maxHEigenvalue A ∈ A.hEigenvalueSet := by
  obtain ⟨x, _, hx_eig, _⟩ := exists_max_isEigenvector hk_even hk hA
  exact ⟨x, hx_eig⟩

/-- Upper Rayleigh inequality for even-order symmetric tensors (`2 ≤ k`, `[Nonempty V]`):
`A.eval x ≤ maxHEigenvalue A * ∑ i, x i ^ k`. -/
theorem eval_le_maxHEigenvalue_mul_sum_pow [Nonempty V] (hk_even : Even k) (hk : 2 ≤ k)
    {A : Hypermatrix k V ℝ} (hA : A.IsSymmetric) (x : V → ℝ) :
    A.eval x ≤ maxHEigenvalue A * ∑ i : V, x i ^ k := by
  have h := (-A).minHEigenvalue_mul_sum_pow_le hk_even hk (isSymmetric_neg hA) x
  rw [eval_neg] at h
  rw [maxHEigenvalue_eq_neg_minHEigenvalue_neg]
  linarith

/-- Upper Rayleigh equality characterization for even-order symmetric tensors (`2 ≤ k`,
`[Nonempty V]`): for `x ≠ 0`, `A.eval x = maxHEigenvalue A * ∑ i, x i ^ k` iff `x` is an
H-eigenvector of `A` for `maxHEigenvalue A`. -/
theorem eval_eq_maxHEigenvalue_mul_sum_pow_iff [Nonempty V] (hk_even : Even k) (hk : 2 ≤ k)
    {A : Hypermatrix k V ℝ} (hA : A.IsSymmetric) {x : V → ℝ} (hx : x ≠ 0) :
    A.eval x = maxHEigenvalue A * (∑ i : V, x i ^ k) ↔
      A.IsEigenvector (maxHEigenvalue A) x := by
  rw [maxHEigenvalue_eq_neg_minHEigenvalue_neg, ← isEigenvector_neg_iff, neg_neg,
    ← (-A).eval_eq_minHEigenvalue_mul_sum_pow_iff hk_even hk (isSymmetric_neg hA) hx, eval_neg]
  constructor <;> intro h <;> linarith

/-- For a symmetric nonnegative tensor `A` (`2 ≤ k`, `[Nonempty V]`),
`λ_max(A) = max { A x^k : ‖x‖_k = 1, x ∈ ℝ₊^V }`. -/
theorem isGreatest_eval_unitSphereNonneg_maxHEigenvalue [Nonempty V] (hk : 2 ≤ k)
    {A : Hypermatrix k V ℝ} (hSym : A.IsSymmetric) (hNonneg : A.IsNonneg) :
    IsGreatest (A.eval '' Hypermatrix.unitSphereNonneg k V) (maxHEigenvalue A) := by
  rw [maxHEigenvalue_eq_spectralRadius_of_isNonneg hk hNonneg]
  exact Hypermatrix.isGreatest_eval_unitSphereNonneg hk hSym hNonneg

/-- If `maxHEigenvalue A = A.eval x` for `x ∈ unitSphereNonneg k V` (`2 ≤ k`, `[Nonempty V]`),
then `x` is an H-eigenvector of `A` for `maxHEigenvalue A`. -/
theorem isEigenvector_maxHEigenvalue_of_eval_eq [Nonempty V] (hk : 2 ≤ k)
    {A : Hypermatrix k V ℝ} (hSym : A.IsSymmetric) (hNonneg : A.IsNonneg)
    {x : V → ℝ} (hx : x ∈ Hypermatrix.unitSphereNonneg k V)
    (heq : maxHEigenvalue A = A.eval x) :
    A.IsEigenvector (maxHEigenvalue A) x := by
  rw [maxHEigenvalue_eq_spectralRadius_of_isNonneg hk hNonneg] at heq ⊢
  exact (Hypermatrix.eval_eq_spectralRadius_iff_isEigenvector hk hSym hNonneg hx).mp heq.symm

/-- For an even-order `k`-uniform hypergraph `G` (`2 ≤ k`, `[Nonempty V]`) and
`x ∈ lpNormSphere k V`, `λ(G) ≤ 𝒜(G) x^k ≤ ρ(G)`. -/
theorem hypergraphMinHEigenvalue_le_eval_le_spectralRadius_of_even [Nonempty V] (hk_even : Even k)
    (hk : 2 ≤ k) (G : TauCeti.UniformHypergraph k V) {x : V → ℝ}
    (hx : x ∈ lpNormSphere k V) :
    hypergraphMinHEigenvalue G ≤ (adjTensor G).eval x ∧
      (adjTensor G).eval x ≤ hypergraphSpectralRadius G := by
  rw [hypergraphMinHEigenvalue_eq_adjTensor, ← maxHEigenvalue_adjTensor hk G]
  exact ⟨(isLeast_eval_lpNormSphere hk_even hk (isSymmetric_adjTensor G)).2 ⟨x, hx, rfl⟩,
    (isGreatest_eval_lpNormSphere hk_even hk (isSymmetric_adjTensor G)).2 ⟨x, hx, rfl⟩⟩

end VariationalLemmas

/-! ### Section 3: Sign of extremal H-eigenvalues, subtensor identities, and hockey-stick sum -/

section SubtensorInterlacing

variable {k : ℕ} {V : Type*} [Fintype V]

private lemma single_mem_lpNormSphere (hk : 1 ≤ k) (i₀ : V) :
    (by classical exact Pi.single i₀ (1 : ℝ)) ∈ lpNormSphere k V := by
  classical
  rw [mem_lpNormSphere_iff, Finset.sum_eq_single i₀]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj 1, abs_zero, zero_pow (by omega)]
  · exact fun h ↦ absurd (Finset.mem_univ i₀) h

private lemma eval_single_of_isZeroDiagonal {A : Hypermatrix k V ℝ}
    (hZero : IsZeroDiagonal A) (i₀ : V) :
    A.eval (by classical exact Pi.single i₀ (1 : ℝ)) = 0 := by
  classical
  let s : V → ℝ := Pi.single i₀ 1
  change A.eval s = 0
  rw [Hypermatrix.eval_def, Finset.sum_eq_single (fun _ ↦ i₀)]
  · rw [(isZeroDiagonal_iff A).mp hZero i₀, zero_mul]
  · intro m _ hm
    have hex : ∃ j : Fin k, m j ≠ i₀ := by
      by_contra hall; push Not at hall; exact hm (funext hall)
    obtain ⟨j, hj⟩ := hex
    have hprod : (∏ r : Fin k, s (m r)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (Pi.single_eq_of_ne hj 1)
    rw [hprod, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- For a zero-diagonal symmetric tensor `A` of even order `k ≥ 2` on a nonempty finite vertex set
`V`, `λ_max(A) ≥ 0` and `λ_min(A) ≤ 0`. -/
theorem maxHEigenvalue_nonneg_and_minHEigenvalue_nonpos_of_even [Nonempty V] (hk_even : Even k)
    (hk : 2 ≤ k) {A : Hypermatrix k V ℝ} (hZero : IsZeroDiagonal A) (hSym : A.IsSymmetric) :
    0 ≤ maxHEigenvalue A ∧ A.minHEigenvalue ≤ 0 := by
  let i₀ : V := Classical.arbitrary V
  have hmem := single_mem_lpNormSphere (by omega : 1 ≤ k) i₀
  have hev := eval_single_of_isZeroDiagonal hZero i₀
  exact ⟨hev ▸ (isGreatest_eval_lpNormSphere hk_even hk hSym).2 ⟨_, hmem, rfl⟩,
    hev ▸ (isLeast_eval_lpNormSphere hk_even hk hSym).2 ⟨_, hmem, rfl⟩⟩

/-- For any nonnegative tensor `A` of order `k ≥ 2` on a nonempty finite vertex set `V`,
`0 ≤ λ_max(A)`. -/
theorem maxHEigenvalue_nonneg_of_isNonneg [Nonempty V] (hk : 2 ≤ k) {A : Hypermatrix k V ℝ}
    (hNonneg : A.IsNonneg) :
    0 ≤ maxHEigenvalue A := by
  rw [maxHEigenvalue_eq_spectralRadius_of_isNonneg hk hNonneg]
  exact A.spectralRadius_nonneg

/-- For every `k`-uniform hypergraph `G` (`2 ≤ k`, `[Nonempty V]`), `λ(G) ≤ 0` (holds for both even
and odd `k ≥ 2`). -/
theorem hypergraphMinHEigenvalue_nonpos [Nonempty V] (hk : 2 ≤ k)
    (G : TauCeti.UniformHypergraph k V) :
    hypergraphMinHEigenvalue G ≤ 0 := by
  rw [hypergraphMinHEigenvalue_eq_adjTensor]
  by_cases hk2 : k = 2
  · subst hk2
    exact (maxHEigenvalue_nonneg_and_minHEigenvalue_nonpos_of_even even_two (le_refl 2)
      (isZeroDiagonal_adjTensor (le_refl 2) G) (isSymmetric_adjTensor G)).2
  · classical
    have hk3 : 3 ≤ k := by omega
    let i₀ : V := Classical.arbitrary V
    let y : V → ℝ := Pi.single i₀ 1
    have hy_ne : y ≠ 0 := fun h0 ↦ by simpa [y] using congrFun h0 i₀
    have h0_eig : (adjTensor G).IsEigenvector 0 y := by
      refine ⟨hy_ne, ?_⟩
      funext u
      rw [Pi.smul_apply, zero_smul, contract_adjTensor_eq (by omega)]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      rw [edgeMonomial_apply]
      have hcard : #(e.erase u) = k - 1 := by
        rw [Finset.card_erase_of_mem (TauCeti.UniformHypergraph.mem_incEdges_iff.mp he).2,
          G.edge_card e (TauCeti.UniformHypergraph.mem_incEdges_iff.mp he).1]
      have h2 : 1 < #(e.erase u) := by omega
      obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp h2
      by_cases hw₁0 : w₁ = i₀
      · exact Finset.prod_eq_zero hw₂ (Pi.single_eq_of_ne (Ne.symm (hw₁0 ▸ hne)) 1)
      · exact Finset.prod_eq_zero hw₁ (Pi.single_eq_of_ne hw₁0 1)
    exact minHEigenvalue_le_of_isHEigenvalue (by omega) ⟨y, h0_eig⟩

/-- For a zero-diagonal symmetric tensor `A` (`2 ≤ k`) that is of even order or nonnegative, and
any nonempty index subset `I : Finset V`, `λ_max(A[I]) = λ_max(A_I)`. -/
theorem maxHEigenvalue_principalSubtensor_eq_zeroOutside (hk : 2 ≤ k) {A : Hypermatrix k V ℝ}
    (hZero : IsZeroDiagonal A) (hSym : A.IsSymmetric) (hCond : Even k ∨ A.IsNonneg)
    {I : Finset V} (hI : I.Nonempty) :
    maxHEigenvalue (principalSubtensor A I) = maxHEigenvalue (zeroOutside A I) := by
  have : Nonempty I := hI.to_subtype
  have : Nonempty V := ⟨hI.choose⟩
  have hSymP := isSymmetric_principalSubtensor hSym I
  have hSymZ := isSymmetric_zeroOutside hSym I
  have hZeroP := isZeroDiagonal_principalSubtensor hZero I
  have hle : maxHEigenvalue (principalSubtensor A I) ≤ maxHEigenvalue (zeroOutside A I) := by
    rcases hCond with hk_even | hNonneg
    · obtain ⟨x, hx_sph, _, hx_eq⟩ := exists_max_isEigenvector hk_even hk hSymP
      have hx_lp : x ∈ Hypermatrix.lpUnitSphere k I :=
        (lpNormSphere_eq_lpUnitSphere_of_even (V := I) hk_even) ▸ hx_sph
      have hhat_lp : extendByZero I x ∈ lpNormSphere k V :=
        (lpNormSphere_eq_lpUnitSphere_of_even (V := V) hk_even).symm ▸
          extendByZero_mem_lpUnitSphere (by omega) hx_lp
      calc maxHEigenvalue (principalSubtensor A I)
          = (principalSubtensor A I).eval x := hx_eq.symm
        _ = (zeroOutside A I).eval (extendByZero I x) :=
            (eval_zeroOutside_extendByZero A I x).symm
        _ ≤ maxHEigenvalue (zeroOutside A I) :=
            (isGreatest_eval_lpNormSphere hk_even hk hSymZ).2 ⟨_, hhat_lp, rfl⟩
    · have hNonnegP := isNonneg_principalSubtensor hNonneg I
      have hNonnegZ := isNonneg_zeroOutside hNonneg I
      obtain ⟨⟨x, hx_sph, hx_eq⟩, _⟩ :=
        isGreatest_eval_unitSphereNonneg_maxHEigenvalue hk hSymP hNonnegP
      have hhat_sph := extendByZero_mem_unitSphereNonneg (by omega) hx_sph
      calc maxHEigenvalue (principalSubtensor A I)
          = (principalSubtensor A I).eval x := hx_eq.symm
        _ = (zeroOutside A I).eval (extendByZero I x) :=
            (eval_zeroOutside_extendByZero A I x).symm
        _ ≤ maxHEigenvalue (zeroOutside A I) :=
            (isGreatest_eval_unitSphereNonneg_maxHEigenvalue hk hSymZ hNonnegZ).2
              ⟨_, hhat_sph, rfl⟩
  have hnonnegP : 0 ≤ maxHEigenvalue (principalSubtensor A I) := by
    rcases hCond with hk_even | hNonneg
    · exact (maxHEigenvalue_nonneg_and_minHEigenvalue_nonpos_of_even hk_even hk hZeroP hSymP).1
    · exact maxHEigenvalue_nonneg_of_isNonneg hk (isNonneg_principalSubtensor hNonneg I)
  by_cases hposZ : maxHEigenvalue (zeroOutside A I) ≤ 0
  · linarith
  · push Not at hposZ
    have hmemZ : maxHEigenvalue (zeroOutside A I) ∈ (zeroOutside A I).hEigenvalueSet := by
      rcases hCond with hk_even | hNonneg
      · exact maxHEigenvalue_mem_hEigenvalueSet hk_even hk hSymZ
      · rw [maxHEigenvalue_eq_spectralRadius_of_isNonneg hk (isNonneg_zeroOutside hNonneg I),
          Hypermatrix.mem_hEigenvalueSet_iff, Hypermatrix.isHEigenvalue_iff_isEigenvalue]
        exact Hypermatrix.isEigenvalue_spectralRadius_of_isNonneg hk
          (isNonneg_zeroOutside hNonneg I)
    obtain ⟨y, hy_ne, hy_eq⟩ := hmemZ
    have hy_out : ∀ v : V, v ∉ I → y v = 0 := fun v hv ↦ by
      have hc := congrFun hy_eq v
      rw [contract_zeroOutside_notMem (by omega) A I y hv, Pi.smul_apply, smul_eq_mul,
        Hypermatrix.powVec_apply] at hc
      rcases mul_eq_zero.mp hc.symm with hlam | hpow
      · linarith
      · exact eq_zero_of_pow_eq_zero hpow
    have hrest_ne : restrictVec I y ≠ 0 := fun h0 ↦ hy_ne <| funext fun v ↦ by
      by_cases hv : v ∈ I
      · simpa [restrictVec_apply] using congrFun h0 ⟨v, hv⟩
      · exact hy_out v hv
    have hrest_eig : (principalSubtensor A I).IsEigenvector (maxHEigenvalue (zeroOutside A I))
        (restrictVec I y) := by
      refine ⟨hrest_ne, funext fun i ↦ ?_⟩
      rw [← contract_zeroOutside_mem_of_vanish (by omega) A I y i, congrFun hy_eq i.1]
      simp [Hypermatrix.powVec_apply]
    exact le_antisymm hle (le_maxHEigenvalue_of_isHEigenvalue (by omega) ⟨_, hrest_eig⟩)

/-- For a zero-diagonal symmetric tensor `A` of even order `k ≥ 2` and any nonempty index subset
`I : Finset V`, `λ_min(A[I]) = λ_min(A_I)`. -/
theorem minHEigenvalue_principalSubtensor_eq_zeroOutside (hk_even : Even k) (hk : 2 ≤ k)
    {A : Hypermatrix k V ℝ} (hZero : IsZeroDiagonal A) (hSym : A.IsSymmetric)
    {I : Finset V} (hI : I.Nonempty) :
    (principalSubtensor A I).minHEigenvalue = (zeroOutside A I).minHEigenvalue := by
  have hnegP : principalSubtensor (-A) I = -principalSubtensor A I := by
    funext m; simp [principalSubtensor_apply]
  have hnegZ : zeroOutside (-A) I = -zeroOutside A I := by
    classical funext m; simp [zeroOutside_apply]; split_ifs <;> simp
  have hZeroNeg : IsZeroDiagonal (-A) :=
    (isZeroDiagonal_iff (-A)).mpr fun i ↦ neg_eq_zero.mpr ((isZeroDiagonal_iff A).mp hZero i)
  have h := maxHEigenvalue_principalSubtensor_eq_zeroOutside hk hZeroNeg (isSymmetric_neg hSym)
    (Or.inl hk_even) hI
  rw [hnegP, hnegZ, maxHEigenvalue_eq_neg_minHEigenvalue_neg,
    maxHEigenvalue_eq_neg_minHEigenvalue_neg, neg_neg, neg_neg] at h
  linarith

/-- Hockey-stick binomial identity: for `k ≤ n`,
`∑_{i = k}^n i.choose k = (n + 1).choose (k + 1)`. -/
theorem sum_Icc_choose {n k : ℕ} (hkn : k ≤ n) :
    (∑ i ∈ Finset.Icc k n, i.choose k) = (n + 1).choose (k + 1) := by
  have hbij : (∑ i ∈ Finset.Icc k n, i.choose k) =
      ∑ j ∈ Finset.range (n - k + 1), (j + k).choose k := by
    refine Finset.sum_bij (fun i _ ↦ i - k)
      (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
      (fun i₁ hi₁ i₂ hi₂ hEq ↦ by
        have := Finset.mem_Icc.mp hi₁; have := Finset.mem_Icc.mp hi₂; omega)
      (fun j hj ↦ ⟨j + k, Finset.mem_Icc.mpr ⟨by omega,
        by have := Finset.mem_range.mp hj; omega⟩, Nat.add_sub_cancel _ _⟩)
      (fun i hi ↦ by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hi).1])
  rw [hbij, Nat.sum_range_add_choose, Nat.sub_add_cancel hkn]

end SubtensorInterlacing

end Papers.arxiv_2306_14244
