module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Cheng, Tudor C. Ionescu,
   "Time-Domain Moment Matching for Second-Order Systems [Extended Version]", arXiv:2305.01254
   (v3), https://arxiv.org/abs/2305.01254. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2305_01254.Stability

import Mathlib.Tactic.Linarith

/-!
# Section VI Mass-Spring-Damper Chain Benchmark

Formalizes Section VI (`Example`, Fig. 3, `main_V05arXiv_ExtendedVersion.tex`, lines 1515–1629)
of `arXiv:2305.01254v3`:

1. **Symmetric tridiagonal chain matrices**: `tridiagChainMatrix`, symmetry
   (`tridiagChainMatrix_isHermitian`), quadratic-form sum-of-squares identities
   (`dotProduct_tridiagChainMatrix_mulVec`, `dotProduct_tridiagChainMatrix_mulVec_split`), and
   positive definiteness (`tridiagChainMatrix_posDef`).
2. **N-mass benchmark system**: `massSpringDamperSystem`, stability preservation
   (`isAsymptoticallyStable_massSpringDamperSystem`), and the `N = 200` benchmark model
   (`benchmarkMSD200`, `isAsymptoticallyStable_benchmarkMSD200`) with `m_i = 1`, `c_i = 2`,
   `k_i = 1`.

## Main declarations

- `Papers.«arxiv-2305.01254».tridiagChainMatrix`,
  `Papers.«arxiv-2305.01254».tridiagChainMatrix_isHermitian`,
  `Papers.«arxiv-2305.01254».dotProduct_tridiagChainMatrix_mulVec`,
  `Papers.«arxiv-2305.01254».dotProduct_tridiagChainMatrix_mulVec_split`,
  `Papers.«arxiv-2305.01254».tridiagChainMatrix_posDef`.
- `Papers.«arxiv-2305.01254».massSpringDamperSystem`,
  `Papers.«arxiv-2305.01254».isAsymptoticallyStable_massSpringDamperSystem`,
  `Papers.«arxiv-2305.01254».benchmarkMSD200`,
  `Papers.«arxiv-2305.01254».isAsymptoticallyStable_benchmarkMSD200`.

## Source correspondence

Corresponds to `main_V05arXiv_ExtendedVersion.tex`
(`arXiv:2305.01254v3`), Section VI (lines 1515–1629, Fig. 3).
-/

public section

namespace Papers.arxiv_2305_01254

open scoped Matrix

/-! ### 1. Symmetric Tridiagonal Mass-Spring-Damper Chain (Section VI, Fig. 3) -/

section MassSpringDamperBenchmark

/-- Symmetric tridiagonal chain stiffness/damping matrix (Section VI, Fig. 3). -/
def tridiagChainMatrix {N : ℕ} (coeff : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then if i.1 = 0 then coeff i else coeff ⟨i.1 - 1, by omega⟩ + coeff i
    else if i.1 + 1 = j.1 then -coeff i else if j.1 + 1 = i.1 then -coeff j else 0

theorem tridiagChainMatrix_def {N : ℕ} (coeff : Fin N → ℝ) :
    tridiagChainMatrix coeff = Matrix.of fun i j ↦
      if i = j then if i.1 = 0 then coeff i else coeff ⟨i.1 - 1, by omega⟩ + coeff i
      else if i.1 + 1 = j.1 then -coeff i else if j.1 + 1 = i.1 then -coeff j else 0 := by rfl

@[simp, grind =]
theorem tridiagChainMatrix_apply {N : ℕ} (coeff : Fin N → ℝ) (i j : Fin N) :
    tridiagChainMatrix coeff i j =
      if i = j then if i.1 = 0 then coeff i else coeff ⟨i.1 - 1, by omega⟩ + coeff i
      else if i.1 + 1 = j.1 then -coeff i else if j.1 + 1 = i.1 then -coeff j else 0 := by rfl

/-- `tridiagChainMatrix coeff` is Hermitian (real symmetric). -/
theorem tridiagChainMatrix_isHermitian {N : ℕ} (coeff : Fin N → ℝ) :
    (tridiagChainMatrix coeff).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, tridiagChainMatrix_apply]
  by_cases hij : j = i
  · subst hij; simp
  · have hji : i ≠ j := Ne.symm hij
    by_cases h1 : j.1 + 1 = i.1
    · have h2 : ¬(i.1 + 1 = j.1) := by omega
      simp [hij, hji, h1, h2]
    · by_cases h2 : i.1 + 1 = j.1 <;> simp [hij, hji, h1, h2]

private def edgeVec {N : ℕ} (k i : Fin N) : ℝ :=
  if i.1 = k.1 then 1 else if k.1 + 1 = i.1 then -1 else 0

private lemma edgeVec_mul_eq {N : ℕ} (coeff : Fin N → ℝ) (i j : Fin N) :
    tridiagChainMatrix coeff i j = ∑ k : Fin N, coeff k * (edgeVec k i * edgeVec k j) := by
  have hzero : ∀ k l : Fin N, l.1 ≠ k.1 → k.1 + 1 ≠ l.1 → edgeVec k l = 0 := fun k l h1 h2 ↦ by
    simp [edgeVec, h1, h2]
  have hsplit : ∑ k : Fin N, coeff k * (edgeVec k i * edgeVec k j) =
      coeff i * (edgeVec i i * edgeVec i j) +
      if i.1 = 0 then 0 else coeff ⟨i.1 - 1, by omega⟩ *
        (edgeVec ⟨i.1 - 1, by omega⟩ i * edgeVec ⟨i.1 - 1, by omega⟩ j) := by
    by_cases hi0 : i.1 = 0
    · simp only [hi0, ↓reduceIte, add_zero]
      refine Finset.sum_eq_single i (fun k _ hki ↦ ?_) (by simp)
      rw [hzero k i (fun h ↦ hki (Fin.ext h.symm)) (by omega), zero_mul, mul_zero]
    · simp only [hi0, ↓reduceIte]
      let p : Fin N := ⟨i.1 - 1, by omega⟩
      have hip : i ≠ p := fun h ↦ by have := congrArg Fin.val h; dsimp [p] at this; omega
      refine (Finset.sum_subset (s₁ := {i, p}) (Finset.subset_univ _) fun k _ hk ↦ ?_).symm.trans
        (Finset.sum_pair hip)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [hzero k i (fun h ↦ hk.1 (Fin.ext h.symm))
        (fun h ↦ hk.2 (Fin.ext (by dsimp [p]; omega))), zero_mul, mul_zero]
  rw [hsplit, tridiagChainMatrix_apply]
  have hii : edgeVec i i = 1 := by simp [edgeVec]
  by_cases hij : i = j
  · subst hij; by_cases hi0 : i.1 = 0
    · simp only [↓reduceIte, hi0, hii]; ring
    · have hp1 : i.1 ≠ (⟨i.1 - 1, by omega⟩ : Fin N).1 := by dsimp; omega
      have hp2 : (⟨i.1 - 1, by omega⟩ : Fin N).1 + 1 = i.1 := by dsimp; omega
      have hpi : edgeVec ⟨i.1 - 1, by omega⟩ i = -1 := by simp [edgeVec, hp1, hp2]
      simp only [↓reduceIte, hi0, hii, hpi]; ring
  · have hij' : j.1 ≠ i.1 := fun h ↦ hij (Fin.ext h.symm)
    by_cases h1 : i.1 + 1 = j.1
    · have heij : edgeVec i j = -1 := by simp [edgeVec, hij', h1]
      simp only [hij, h1, ↓reduceIte]; by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceIte, hii, heij]; ring
      · rw [hzero ⟨i.1 - 1, by omega⟩ j (by dsimp; omega) (by dsimp; omega)]
        simp only [hi0, ↓reduceIte, hii, heij]; ring
    · have heij : edgeVec i j = 0 := hzero i j hij' h1
      by_cases h2 : j.1 + 1 = i.1
      · have hi0 : i.1 ≠ 0 := by omega
        have hp_eq : (⟨i.1 - 1, by omega⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
        have hpi : edgeVec j i = -1 := by simp [edgeVec, hij'.symm, h2]
        have hpj : edgeVec j j = 1 := by simp [edgeVec]
        simp only [hij, h1, h2, hi0, ↓reduceIte, hp_eq, heij, hpi, hpj]; ring
      · simp only [hij, h1, h2, ↓reduceIte]; by_cases hi0 : i.1 = 0
        · simp only [hi0, ↓reduceIte, heij]; ring
        · rw [hzero ⟨i.1 - 1, by omega⟩ j (by dsimp; omega) (by dsimp; omega)]
          simp only [hi0, ↓reduceIte, heij]; ring

/-- Quadratic-form energy identity for `tridiagChainMatrix`. -/
theorem dotProduct_tridiagChainMatrix_mulVec {N : ℕ} (coeff : Fin N → ℝ)
    (x : Fin N → ℝ) :
    x ⬝ᵥ tridiagChainMatrix coeff *ᵥ x =
      ∑ k : Fin N, coeff k *
        (if hk : k.1 + 1 < N then x k - x ⟨k.1 + 1, hk⟩ else x k) ^ 2 := by
  have h1 : x ⬝ᵥ tridiagChainMatrix coeff *ᵥ x =
      ∑ k : Fin N, coeff k * (∑ i : Fin N, x i * edgeVec k i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, edgeVec_mul_eq, Finset.sum_mul, Finset.mul_sum]
    have hs1 : ∀ i : Fin N,
        (∑ j : Fin N, ∑ k : Fin N, x i * (coeff k * (edgeVec k i * edgeVec k j) * x j)) =
          ∑ k : Fin N, ∑ j : Fin N, coeff k * ((x i * edgeVec k i) * (x j * edgeVec k j)) :=
      fun _ ↦ Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring)
    simp_rw [hs1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
  rw [h1]; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 2
  by_cases hk : k.1 + 1 < N
  · simp only [hk, ↓reduceDIte]; let s : Fin N := ⟨k.1 + 1, hk⟩
    have hks : k ≠ s := fun h ↦ by have := congrArg Fin.val h; dsimp [s] at this; omega
    have hpair : ∑ i : Fin N, x i * edgeVec k i = x k * edgeVec k k + x s * edgeVec k s := by
      refine (Finset.sum_subset (s₁ := {k, s}) (Finset.subset_univ _) fun i _ hi ↦ ?_).symm.trans
        (Finset.sum_pair hks)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have h1 : i.1 ≠ k.1 := fun h ↦ hi.1 (Fin.ext h)
      have h2 : k.1 + 1 ≠ i.1 := fun h ↦ hi.2 (Fin.ext h.symm)
      simp [edgeVec, h1, h2]
    have hkk : edgeVec k k = 1 := by simp [edgeVec]
    have hks_val : edgeVec k s = -1 := by dsimp [edgeVec, s]; simp
    rw [hpair, hkk, hks_val]; ring
  · simp only [hk, ↓reduceDIte]
    refine (Finset.sum_eq_single k (fun i _ hik ↦ ?_) (by simp)).trans (by simp [edgeVec])
    have h1 : i.1 ≠ k.1 := fun h ↦ hik (Fin.ext h)
    have h2 : k.1 + 1 ≠ i.1 := by omega
    simp [edgeVec, h1, h2]

/-- Split-sum quadratic-form identity matching Fig. 3. -/
theorem dotProduct_tridiagChainMatrix_mulVec_split {N : ℕ} [NeZero N] (coeff : Fin N → ℝ)
    (x : Fin N → ℝ) :
    x ⬝ᵥ tridiagChainMatrix coeff *ᵥ x =
      (∑ i : Fin (N - 1),
        coeff ⟨i.1, by omega⟩ * (x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩) ^ 2) +
      coeff ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ *
        x ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ ^ 2 := by
  let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
  rw [dotProduct_tridiagChainMatrix_mulVec, ← Finset.sum_erase_add _ _ (Finset.mem_univ last)]
  congr 1
  · symm
    refine Finset.sum_bij (fun (i : Fin (N - 1)) _ ↦ (⟨i.1, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
    · intro i _; simp only [Finset.mem_erase, Finset.mem_univ, and_true, last, ne_eq, Fin.ext_iff]
      omega
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro k hk
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, last, ne_eq, Fin.ext_iff] at hk
      exact ⟨⟨k.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro i _; have hk : i.1 + 1 < N := by omega
      simp only [hk, ↓reduceDIte]
  · have hlast : ¬(last.1 + 1 < N) := by dsimp [last]; omega
    simp only [hlast, ↓reduceDIte]; rfl

/-- Whenever `∀ i, 0 < coeff i`, `tridiagChainMatrix coeff` is positive definite. -/
theorem tridiagChainMatrix_posDef {N : ℕ} {coeff : Fin N → ℝ}
    (hpos : ∀ i : Fin N, 0 < coeff i) : (tridiagChainMatrix coeff).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (tridiagChainMatrix_isHermitian coeff) fun x hx ↦ ?_
  simp only [star_trivial, dotProduct_tridiagChainMatrix_mulVec]
  have hnonneg : ∀ k : Fin N,
      0 ≤ coeff k * (if hk : k.1 + 1 < N then x k - x ⟨k.1 + 1, hk⟩ else x k) ^ 2 := fun k ↦
    mul_nonneg (hpos k).le (sq_nonneg _)
  by_contra hle; push Not at hle
  have hsum0 := le_antisymm hle (Finset.sum_nonneg fun k _ ↦ hnonneg k)
  have hterm0 : ∀ k : Fin N, (if hk : k.1 + 1 < N then x k - x ⟨k.1 + 1, hk⟩ else x k) = 0 :=
    fun k ↦ sq_eq_zero_iff.mp ((mul_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnonneg i).mp hsum0 k
        (Finset.mem_univ k))).resolve_left (hpos k).ne')
  have hzero : ∀ d : ℕ, ∀ i : Fin N, N - 1 - i.1 = d → x i = 0 := by
    intro d; induction d with
    | zero => intro i hi; have hlast : ¬(i.1 + 1 < N) := by omega
              simpa [hlast] using hterm0 i
    | succ d ih =>
      intro i hi; have hlt : i.1 + 1 < N := by omega
      have hdiff : x i - x ⟨i.1 + 1, hlt⟩ = 0 := by simpa [hlt] using hterm0 i
      have hnext : x ⟨i.1 + 1, hlt⟩ = 0 := ih ⟨i.1 + 1, hlt⟩ (by dsimp; omega)
      linarith
  exact hx (funext fun i ↦ hzero (N - 1 - i.1) i rfl)

section MSDSystem

variable (N : ℕ) (m c k : Fin N → ℝ)

/-- The `N`-mass mass-spring-damper chain second-order system (Section VI, Fig. 3). -/
def massSpringDamperSystem : SecondOrderSystem (Fin N) (Fin 1) (Fin 1) ℝ where
  M := Matrix.diagonal m
  D := tridiagChainMatrix c
  K := tridiagChainMatrix k
  B := Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0
  Cp := (Matrix.of fun i (_ : Fin 1) ↦ if i.1 = 0 then (1 : ℝ) else 0)ᵀ
  Cv := 0

@[simp, grind =] theorem massSpringDamperSystem_M :
    (massSpringDamperSystem N m c k).M = Matrix.diagonal m := by rfl

@[simp, grind =] theorem massSpringDamperSystem_D :
    (massSpringDamperSystem N m c k).D = tridiagChainMatrix c := by rfl

@[simp, grind =] theorem massSpringDamperSystem_K :
    (massSpringDamperSystem N m c k).K = tridiagChainMatrix k := by rfl

@[simp, grind =] theorem massSpringDamperSystem_B :
    (massSpringDamperSystem N m c k).B = Matrix.of fun i _ ↦ if i.1 = 0 then 1 else 0 := by rfl

@[simp, grind =] theorem massSpringDamperSystem_Cp :
    (massSpringDamperSystem N m c k).Cp =
      (Matrix.of fun i (_ : Fin 1) ↦ if i.1 = 0 then (1 : ℝ) else 0)ᵀ := by rfl

@[simp, grind =] theorem massSpringDamperSystem_Cv :
    (massSpringDamperSystem N m c k).Cv = 0 := by rfl

end MSDSystem

/-- Positive-definiteness and asymptotic stability of `massSpringDamperSystem N m c k`. -/
theorem isAsymptoticallyStable_massSpringDamperSystem (N : ℕ)
    {m c k : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 < c i) (hk : ∀ i, 0 < k i) :
    (massSpringDamperSystem N m c k).M.PosDef ∧
      (massSpringDamperSystem N m c k).D.PosDef ∧
      (massSpringDamperSystem N m c k).K.PosDef ∧
      (massSpringDamperSystem N m c k).toComplex.IsAsymptoticallyStable :=
  have hM : (massSpringDamperSystem N m c k).M.PosDef := Matrix.posDef_diagonal_iff.mpr hm
  have hD : (massSpringDamperSystem N m c k).D.PosDef := tridiagChainMatrix_posDef hc
  have hK : (massSpringDamperSystem N m c k).K.PosDef := tridiagChainMatrix_posDef hk
  ⟨hM, hD, hK, (massSpringDamperSystem N m c k).isAsymptoticallyStable_toComplex_of_posDef hM hD hK⟩

/-- Section VI numerical benchmark (`n = 200`, `m_i = 1`, `c_i = 2`, `k_i = 1`,
`main_V05arXiv_ExtendedVersion.tex:1518,1539`). -/
noncomputable def benchmarkMSD200 : SecondOrderSystem (Fin 200) (Fin 1) (Fin 1) ℝ :=
  massSpringDamperSystem 200 (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 1)

/-- Definitional unfolding of `benchmarkMSD200`. -/
theorem benchmarkMSD200_def : benchmarkMSD200 =
    massSpringDamperSystem 200 (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 1) := by rfl

/-- The Section VI `N = 200` mass-spring-damper benchmark is asymptotically stable. -/
theorem isAsymptoticallyStable_benchmarkMSD200 :
    benchmarkMSD200.toComplex.IsAsymptoticallyStable :=
  (isAsymptoticallyStable_massSpringDamperSystem 200
    (fun _ ↦ zero_lt_one) (fun _ ↦ two_pos) (fun _ ↦ zero_lt_one)).2.2.2

end MassSpringDamperBenchmark

end Papers.arxiv_2305_01254
