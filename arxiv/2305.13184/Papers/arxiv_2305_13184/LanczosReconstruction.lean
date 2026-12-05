module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Francesco Mezzadri and Henry Taylor, "A matrix model of a non-Hermitian beta-ensemble",
arXiv:2305.13184 (v2, published in Random Matrices: Th. Appl. 14(1), 2450027, 2025;
DOI: 10.1142/S2010326324500278), https://arxiv.org/abs/2305.13184. Original paper copyright (c)
2023-2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Papers.arxiv_2305_13184.SpectralBijection

import Mathlib.Topology.Instances.Matrix

/-!
# Complex Lanczos Reconstruction and Spectral Bijection

Formalization of the constructive Lanczos biorthogonalization recurrence (Eqs. (2.21a)–(2.21d)
and (2.23a)–(2.23d)), the open Hankel-nonvanishing spectral domain, exactness and
bijectivity (Theorem 2.2: surjectivity from canonical eigenbases and $S_{m+1}$
fiber characterization), phase-rotation equivariance, and $\mathbb{C}$-differentiability of the
reconstruction map from Francesco Mezzadri and Henry Taylor,
*A matrix model of a non-Hermitian $\beta$-ensemble* (`arXiv:2305.13184v2`,
`betaEnsembles_revised.tex`).

## Main declarations

- **Complex Lanczos recurrence** (`Section 2`, `\label{eq:sol_rec_r1}`, `\label{eq:sol_rec_rn}`):
  - `Papers.«arxiv-2305.13184».lanczosIter`, `Papers.«arxiv-2305.13184».lanczosRow`,
    `Papers.«arxiv-2305.13184».lanczosCol`, `Papers.«arxiv-2305.13184».lanczosA`,
    `Papers.«arxiv-2305.13184».lanczosB`, `Papers.«arxiv-2305.13184».reconstructTridiag`.
- **Open spectral domain**:
  - `Papers.«arxiv-2305.13184».hankelNonzeroDomain`,
    `Papers.«arxiv-2305.13184».isOpen_hankelNonzeroDomain`.
- **Exactness, canonical recovery, fiber classification, and equivariance**
  (`Section 2`, `\label{theorem:bijection}`):
  - `Papers.«arxiv-2305.13184».reconstructTridiag_spec`,
    `Papers.«arxiv-2305.13184».mem_hankelNonzeroDomain_of_canonical`,
    `Papers.«arxiv-2305.13184».reconstructTridiag_of_canonical`,
    `Papers.«arxiv-2305.13184».reconstructTridiag_eq_iff_perm`,
    `Papers.«arxiv-2305.13184».reconstructTridiag_smul`.
- **Analytic regularity of the reconstruction map**:
  - `Papers.«arxiv-2305.13184».contDiffOn_reconstructTridiag`,
    `Papers.«arxiv-2305.13184».differentiableAt_reconstructTridiag`,
    `Papers.«arxiv-2305.13184».differentiableOn_reconstructTridiag`,
    `Papers.«arxiv-2305.13184».contDiffOn_reconstructTridiag_real`,
    `Papers.«arxiv-2305.13184».differentiableOn_reconstructTridiag_real`.

## Source correspondence

- `betaEnsembles_revised.tex`:
  - Eqs. (2.21a)–(2.21d) and (2.23a)–(2.23d) ->
    `Papers.«arxiv-2305.13184».lanczosIter`, `Papers.«arxiv-2305.13184».lanczosRow`,
    `Papers.«arxiv-2305.13184».lanczosCol`, `Papers.«arxiv-2305.13184».lanczosA`,
    `Papers.«arxiv-2305.13184».lanczosB`, `Papers.«arxiv-2305.13184».reconstructTridiag`.
  - Theorem 2.2 ->
    `Papers.«arxiv-2305.13184».reconstructTridiag_spec`,
    `Papers.«arxiv-2305.13184».mem_hankelNonzeroDomain_of_canonical`,
    `Papers.«arxiv-2305.13184».reconstructTridiag_of_canonical`,
    `Papers.«arxiv-2305.13184».reconstructTridiag_eq_iff_perm`.
-/

@[expose] public section

namespace Papers.arxiv_2305_13184

open Matrix

open scoped Matrix Polynomial

/-! ### Complex Lanczos recurrence (`eq:sol_rec_r1` and `eq:sol_rec_rn`) -/

/-- State `(rPrev, rCurr, lPrev, lCurr, bPrev)` at step `n` of the complex Lanczos
biorthogonalization recurrence starting from right row `r` and diagonal eigenvalues `lam`. -/
noncomputable def lanczosIter {m : ℕ} (r lam : Fin (m + 1) → ℂ) :
    ℕ → (Fin (m + 1) → ℂ) × (Fin (m + 1) → ℂ) × (Fin (m + 1) → ℂ) × (Fin (m + 1) → ℂ) × ℂ
  | 0 => (0, r, 0, fun _ ↦ 1, 0)
  | n + 1 =>
    let st := lanczosIter r lam n
    let rPrev := st.1
    let rCurr := st.2.1
    let lPrev := st.2.2.1
    let lCurr := st.2.2.2.1
    let bPrev := st.2.2.2.2
    let aCurr := ∑ k : Fin (m + 1), rCurr k * lam k * lCurr k
    let rNext := fun k : Fin (m + 1) ↦ rCurr k * lam k - aCurr * rCurr k - bPrev * rPrev k
    let bCurr := ∑ k : Fin (m + 1), rNext k * lam k * lCurr k
    let lNext := fun k : Fin (m + 1) ↦ bCurr⁻¹ * (lam k * lCurr k - aCurr * lCurr k - lPrev k)
    (rCurr, rNext, lCurr, lNext, bCurr)

/-- The `n`-th right row vector $\mathbf{r}_{n+1}^t$ produced by the Lanczos recurrence. -/
noncomputable def lanczosRow {m : ℕ} (r lam : Fin (m + 1) → ℂ) (n : ℕ) : Fin (m + 1) → ℂ :=
  (lanczosIter r lam n).2.1

/-- The `n`-th left column vector $\mathbf{l}_{n+1}$ produced by the Lanczos recurrence. -/
noncomputable def lanczosCol {m : ℕ} (r lam : Fin (m + 1) → ℂ) (n : ℕ) : Fin (m + 1) → ℂ :=
  (lanczosIter r lam n).2.2.2.1

/-- The `n`-th diagonal entry $a_{m + 1 - n}$ produced by the Lanczos recurrence. -/
noncomputable def lanczosA {m : ℕ} (r lam : Fin (m + 1) → ℂ) (n : ℕ) : ℂ :=
  ∑ k : Fin (m + 1), lanczosRow r lam n k * lam k * lanczosCol r lam n k

/-- The `n`-th subdiagonal entry $b_{m - n}$ produced by the Lanczos recurrence. -/
noncomputable def lanczosB {m : ℕ} (r lam : Fin (m + 1) → ℂ) (n : ℕ) : ℂ :=
  ∑ k : Fin (m + 1), lanczosRow r lam (n + 1) k * lam k * lanczosCol r lam n k

/-- Definitional expression for `lanczosRow`. -/
theorem lanczosRow_def {m : ℕ} (r lam : Fin (m + 1) → ℂ) (n : ℕ) :
    lanczosRow r lam n = (lanczosIter r lam n).2.1 := rfl

/-- Definitional expression for `lanczosCol`. -/
theorem lanczosCol_def {m : ℕ} (r lam : Fin (m + 1) → ℂ) (n : ℕ) :
    lanczosCol r lam n = (lanczosIter r lam n).2.2.2.1 := rfl

/-- Definitional expression for `lanczosA`. -/
theorem lanczosA_def {m : ℕ} (r lam : Fin (m + 1) → ℂ) (n : ℕ) :
    lanczosA r lam n = ∑ k : Fin (m + 1), lanczosRow r lam n k * lam k * lanczosCol r lam n k :=
  rfl

/-- Definitional expression for `lanczosB`. -/
theorem lanczosB_def {m : ℕ} (r lam : Fin (m + 1) → ℂ) (n : ℕ) :
    lanczosB r lam n =
      ∑ k : Fin (m + 1), lanczosRow r lam (n + 1) k * lam k * lanczosCol r lam n k := rfl

@[simp]
theorem lanczosRow_zero {m : ℕ} (r lam : Fin (m + 1) → ℂ) :
    lanczosRow r lam 0 = r := rfl

@[simp]
theorem lanczosCol_zero {m : ℕ} (r lam : Fin (m + 1) → ℂ) :
    lanczosCol r lam 0 = fun _ ↦ 1 := rfl

@[simp]
theorem lanczosRow_one {m : ℕ} (r lam : Fin (m + 1) → ℂ) (k : Fin (m + 1)) :
    lanczosRow r lam 1 k = r k * lam k - lanczosA r lam 0 * r k := by
  simp [lanczosRow, lanczosIter, lanczosA, lanczosCol]

@[simp]
theorem lanczosCol_one {m : ℕ} (r lam : Fin (m + 1) → ℂ) (k : Fin (m + 1)) :
    lanczosCol r lam 1 k = (lanczosB r lam 0)⁻¹ * (lam k - lanczosA r lam 0) := by
  simp [lanczosCol, lanczosIter, lanczosA, lanczosB, lanczosRow]

@[simp]
theorem lanczosRow_succ_succ {m : ℕ} (r lam : Fin (m + 1) → ℂ) (n : ℕ) (k : Fin (m + 1)) :
    lanczosRow r lam (n + 2) k =
      lanczosRow r lam (n + 1) k * lam k -
        lanczosA r lam (n + 1) * lanczosRow r lam (n + 1) k -
        lanczosB r lam n * lanczosRow r lam n k := by
  rfl

@[simp]
theorem lanczosCol_succ_succ {m : ℕ} (r lam : Fin (m + 1) → ℂ) (n : ℕ) (k : Fin (m + 1)) :
    lanczosCol r lam (n + 2) k =
      (lanczosB r lam (n + 1))⁻¹ *
        (lam k * lanczosCol r lam (n + 1) k -
          lanczosA r lam (n + 1) * lanczosCol r lam (n + 1) k -
          lanczosCol r lam n k) := by
  rfl

private lemma lanczosRow_succ_eq {m : ℕ} (r lam : Fin (m + 1) → ℂ) (n : ℕ) (k : Fin (m + 1)) :
    lanczosRow r lam (n + 1) k =
      lanczosRow r lam n k * lam k -
        lanczosA r lam n * lanczosRow r lam n k -
        (if 0 < n then lanczosB r lam (n - 1) * lanczosRow r lam (n - 1) k else 0) := by
  cases n <;> simp

private lemma lanczosCol_succ_eq {m : ℕ} (r lam : Fin (m + 1) → ℂ) (n : ℕ) (k : Fin (m + 1)) :
    lanczosCol r lam (n + 1) k =
      (lanczosB r lam n)⁻¹ *
        (lam k * lanczosCol r lam n k -
          lanczosA r lam n * lanczosCol r lam n k -
          (if 0 < n then lanczosCol r lam (n - 1) k else 0)) := by
  cases n <;> simp

/-- Reconstruct the diagonal and subdiagonal vectors `(a, b)` of a normalized complex tridiagonal
matrix from `m` spectral weights `r' : Fin m → ℂ` and `m + 1` eigenvalues `lam : Fin (m + 1) → ℂ`
via the Lanczos recurrence. -/
noncomputable def reconstructTridiag {m : ℕ} (r' : Fin m → ℂ) (lam : Fin (m + 1) → ℂ) :
    (Fin (m + 1) → ℂ) × (Fin m → ℂ) :=
  (fun i ↦ lanczosA (fullWeightsC r') lam (m - i.1),
    fun j ↦ lanczosB (fullWeightsC r') lam (m - 1 - j.1))

/-- Definitional expression for `reconstructTridiag`. -/
theorem reconstructTridiag_def {m : ℕ} (r' : Fin m → ℂ) (lam : Fin (m + 1) → ℂ) :
    reconstructTridiag r' lam =
      (fun i ↦ lanczosA (fullWeightsC r') lam (m - i.1),
        fun j ↦ lanczosB (fullWeightsC r') lam (m - 1 - j.1)) := rfl

@[simp]
theorem reconstructTridiag_fst_apply {m : ℕ} (r' : Fin m → ℂ) (lam : Fin (m + 1) → ℂ)
    (i : Fin (m + 1)) :
    (reconstructTridiag r' lam).1 i = lanczosA (fullWeightsC r') lam (m - i.1) := rfl

@[simp]
theorem reconstructTridiag_snd_apply {m : ℕ} (r' : Fin m → ℂ) (lam : Fin (m + 1) → ℂ)
    (j : Fin m) :
    (reconstructTridiag r' lam).2 j = lanczosB (fullWeightsC r') lam (m - 1 - j.1) := rfl

/-! ### Open Hankel-nonvanishing spectral domain -/

/-- The open spectral domain of pairs `(r', lam)` with pairwise distinct eigenvalues, nonzero
canonical weights `fullWeightsC r'`, and nonvanishing principal Hankel determinants of orders
`1, ..., m + 1`. -/
def hankelNonzeroDomain (m : ℕ) : Set ((Fin m → ℂ) × (Fin (m + 1) → ℂ)) :=
  {p | Function.Injective p.2 ∧ (∀ k : Fin (m + 1), fullWeightsC p.1 k ≠ 0) ∧
    ∀ k : Fin (m + 1), hankelDet p.2 (fullWeightsC p.1) (k.1 + 1) ≠ 0}

/-- Definitional membership characterization for `hankelNonzeroDomain`. -/
theorem mem_hankelNonzeroDomain_iff {m : ℕ} (p : (Fin m → ℂ) × (Fin (m + 1) → ℂ)) :
    p ∈ hankelNonzeroDomain m ↔
      Function.Injective p.2 ∧ (∀ k : Fin (m + 1), fullWeightsC p.1 k ≠ 0) ∧
        ∀ k : Fin (m + 1), hankelDet p.2 (fullWeightsC p.1) (k.1 + 1) ≠ 0 := Iff.rfl

private lemma continuous_fullWeightsC_apply {m : ℕ} (k : Fin (m + 1)) :
    Continuous (fun p : (Fin m → ℂ) × (Fin (m + 1) → ℂ) ↦ fullWeightsC p.1 k) := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · simp_rw [fullWeightsC_last]
    exact continuous_const.sub
      (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).comp continuous_fst)
  · simp_rw [fullWeightsC_castSucc]
    exact (continuous_apply j).comp continuous_fst

private lemma continuous_hankelDet {m : ℕ} (d : ℕ) :
    Continuous (fun p : (Fin m → ℂ) × (Fin (m + 1) → ℂ) ↦
      hankelDet p.2 (fullWeightsC p.1) d) := by
  simp_rw [hankelDet_def]
  refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
  simp_rw [hankelMat_apply, complexMoment_def]
  refine continuous_finsetSum _ fun l _ ↦ ?_
  exact (continuous_fullWeightsC_apply l).mul
    (((continuous_apply l).comp continuous_snd).pow (i.1 + j.1))

/-- The spectral domain `hankelNonzeroDomain m` is open in `(Fin m → ℂ) × (Fin (m + 1) → ℂ)`. -/
theorem isOpen_hankelNonzeroDomain (m : ℕ) : IsOpen (hankelNonzeroDomain m) := by
  have h1 : IsOpen {p : (Fin m → ℂ) × (Fin (m + 1) → ℂ) | Function.Injective p.2} := by
    have heq : {p : (Fin m → ℂ) × (Fin (m + 1) → ℂ) | Function.Injective p.2} =
        ⋂ (i : Fin (m + 1)) (j : Fin (m + 1)) (_ : i ≠ j),
          (fun p : (Fin m → ℂ) × (Fin (m + 1) → ℂ) ↦ p.2 i - p.2 j) ⁻¹' {(0 : ℂ)}ᶜ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff,
        Set.mem_singleton_iff, sub_eq_zero]
      exact ⟨fun hinj i j hij heq ↦ hij (hinj heq),
        fun h i j heq ↦ by_contra fun hij ↦ h i j hij heq⟩
    rw [heq]
    refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_compl_singleton.preimage ?_
    exact ((continuous_apply i).comp continuous_snd).sub
      ((continuous_apply j).comp continuous_snd)
  have h2 : IsOpen {p : (Fin m → ℂ) × (Fin (m + 1) → ℂ) |
      ∀ k : Fin (m + 1), fullWeightsC p.1 k ≠ 0} := by
    have heq : {p : (Fin m → ℂ) × (Fin (m + 1) → ℂ) |
        ∀ k : Fin (m + 1), fullWeightsC p.1 k ≠ 0} =
        ⋂ k : Fin (m + 1),
          (fun p : (Fin m → ℂ) × (Fin (m + 1) → ℂ) ↦ fullWeightsC p.1 k) ⁻¹' {(0 : ℂ)}ᶜ := by
      ext p; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun k ↦
      isOpen_compl_singleton.preimage (continuous_fullWeightsC_apply k)
  have h3 : IsOpen {p : (Fin m → ℂ) × (Fin (m + 1) → ℂ) |
      ∀ k : Fin (m + 1), hankelDet p.2 (fullWeightsC p.1) (k.1 + 1) ≠ 0} := by
    have heq : {p : (Fin m → ℂ) × (Fin (m + 1) → ℂ) |
        ∀ k : Fin (m + 1), hankelDet p.2 (fullWeightsC p.1) (k.1 + 1) ≠ 0} =
        ⋂ k : Fin (m + 1),
          (fun p : (Fin m → ℂ) × (Fin (m + 1) → ℂ) ↦
            hankelDet p.2 (fullWeightsC p.1) (k.1 + 1)) ⁻¹' {(0 : ℂ)}ᶜ := by
      ext p; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun k ↦
      isOpen_compl_singleton.preimage (continuous_hankelDet (k.1 + 1))
  exact h1.inter (h2.inter h3)

/-! ### Exactness and bijectivity of Lanczos reconstruction (`\label{theorem:bijection}`) -/

private noncomputable def lanczosPoly {m : ℕ} (r lam : Fin (m + 1) → ℂ) : ℕ → Polynomial ℂ
  | 0 => 1
  | 1 => Polynomial.X - Polynomial.C (lanczosA r lam 0)
  | n + 2 =>
    (Polynomial.X - Polynomial.C (lanczosA r lam (n + 1))) * lanczosPoly r lam (n + 1) -
      Polynomial.C (lanczosB r lam n) * lanczosPoly r lam n

private lemma lanczosPoly_monic_natDegree {m : ℕ} (r lam : Fin (m + 1) → ℂ) (n : ℕ) :
    (lanczosPoly r lam n).Monic ∧ (lanczosPoly r lam n).natDegree = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩
    · exact ⟨Polynomial.monic_X_sub_C _, Polynomial.natDegree_X_sub_C _⟩
    · obtain ⟨hm1, hd1⟩ := ih (n + 1) (by omega)
      obtain ⟨_, hd0⟩ := ih n (by omega)
      have hmX : (Polynomial.X - Polynomial.C (lanczosA r lam (n + 1))).Monic :=
        Polynomial.monic_X_sub_C _
      have hmL : ((Polynomial.X - Polynomial.C (lanczosA r lam (n + 1))) *
          lanczosPoly r lam (n + 1)).Monic := hmX.mul hm1
      have hdL : ((Polynomial.X - Polynomial.C (lanczosA r lam (n + 1))) *
          lanczosPoly r lam (n + 1)).natDegree = n + 2 := by
        rw [Polynomial.natDegree_mul hmX.ne_zero hm1.ne_zero, Polynomial.natDegree_X_sub_C, hd1]
        ring
      have hdegL : ((Polynomial.X - Polynomial.C (lanczosA r lam (n + 1))) *
          lanczosPoly r lam (n + 1)).degree = ((n + 2 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree hmL.ne_zero, hdL]
      have hdegR : (Polynomial.C (lanczosB r lam n) * lanczosPoly r lam n).degree <
          ((Polynomial.X - Polynomial.C (lanczosA r lam (n + 1))) *
            lanczosPoly r lam (n + 1)).degree := by
        rw [hdegL]
        refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
        have hle := Polynomial.natDegree_C_mul_le (lanczosB r lam n) (lanczosPoly r lam n)
        exact_mod_cast (by omega :
          (Polynomial.C (lanczosB r lam n) * lanczosPoly r lam n).natDegree < n + 2)
      have hlt : (Polynomial.C (lanczosB r lam n) * lanczosPoly r lam n).natDegree <
          ((Polynomial.X - Polynomial.C (lanczosA r lam (n + 1))) *
            lanczosPoly r lam (n + 1)).natDegree := by
        have hle := Polynomial.natDegree_C_mul_le (lanczosB r lam n) (lanczosPoly r lam n)
        omega
      rw [lanczosPoly.eq_3]
      exact ⟨hmL.sub_of_left hdegR,
        (Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt).trans hdL⟩

private lemma lanczosRow_eq_mul_eval_lanczosPoly {m : ℕ} (r lam : Fin (m + 1) → ℂ)
    (n : ℕ) (k : Fin (m + 1)) :
    lanczosRow r lam n k = r k * (lanczosPoly r lam n).eval (lam k) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp [lanczosPoly]
    · simp [lanczosPoly]; ring
    · rw [lanczosRow_succ_succ, ih (n + 1) (by omega), ih n (by omega), lanczosPoly.eq_3]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      ring

private lemma lanczosCol_eq_inv_prod_mul_eval_lanczosPoly {m : ℕ} (r lam : Fin (m + 1) → ℂ)
    (n : ℕ) (hb : ∀ t < n, lanczosB r lam t ≠ 0) (k : Fin (m + 1)) :
    lanczosCol r lam n k =
      (∏ t : Fin n, lanczosB r lam t)⁻¹ * (lanczosPoly r lam n).eval (lam k) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp [lanczosPoly]
    · simp [lanczosPoly]
    · have hb1 : ∀ t < n + 1, lanczosB r lam t ≠ 0 := fun t ht ↦ hb t (by omega)
      have hb0 : ∀ t < n, lanczosB r lam t ≠ 0 := fun t ht ↦ hb t (by omega)
      have hbn : lanczosB r lam n ≠ 0 := hb n (by omega)
      have hprod_split : (∏ t : Fin (n + 1), lanczosB r lam t) =
          (∏ t : Fin n, lanczosB r lam t) * lanczosB r lam n := by
        simpa using Fin.prod_univ_castSucc (fun t : Fin (n + 1) ↦ lanczosB r lam t)
      have hprod_succ : (∏ t : Fin (n + 2), lanczosB r lam t) =
          (∏ t : Fin (n + 1), lanczosB r lam t) * lanczosB r lam (n + 1) := by
        simpa using Fin.prod_univ_castSucc (fun t : Fin (n + 2) ↦ lanczosB r lam t)
      rw [lanczosCol_succ_succ, ih (n + 1) (by omega) hb1, ih n (by omega) hb0, lanczosPoly.eq_3]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      rw [hprod_succ, mul_inv, hprod_split, mul_inv]
      have hinv : (lanczosB r lam n)⁻¹ * lanczosB r lam n = 1 := inv_mul_cancel₀ hbn
      have ht1 : (∏ t : Fin n, lanczosB r lam t)⁻¹ * (lanczosPoly r lam n).eval (lam k) =
          ((∏ t : Fin n, lanczosB r lam t)⁻¹ * (lanczosB r lam n)⁻¹) *
            (lanczosB r lam n * (lanczosPoly r lam n).eval (lam k)) := by
        rw [mul_assoc _ (lanczosB r lam n)⁻¹ _, ← mul_assoc (lanczosB r lam n)⁻¹ _, hinv, one_mul]
      rw [ht1]
      ring

private lemma lanczos_biorthog_invariant {m : ℕ} (r lam : Fin (m + 1) → ℂ)
    (hsum : ∑ k : Fin (m + 1), r k = 1)
    (hhankel : ∀ k : Fin (m + 1), hankelDet lam r (k.1 + 1) ≠ 0) :
    ∀ n ≤ m,
      (∀ t < n, lanczosB r lam t ≠ 0) ∧
      (∀ i ≤ n, ∀ j ≤ n,
        ∑ k : Fin (m + 1), lanczosRow r lam i k * lanczosCol r lam j k =
          if i = j then 1 else 0) ∧
      (∀ j ≤ n,
        ∑ k : Fin (m + 1), lanczosRow r lam (n + 1) k * lanczosCol r lam j k = 0) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨fun _ ht ↦ by omega, fun i hi j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0; subst hj0; simpa using hsum
    · have hj0 : j = 0 := by omega
      subst hj0
      have hstep : ∀ k : Fin (m + 1), lanczosRow r lam 1 k * lanczosCol r lam 0 k =
          r k * lam k - lanczosA r lam 0 * r k := fun k ↦ by
        rw [lanczosRow_one, lanczosCol_zero, mul_one]
      simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one]
      have ha0 : lanczosA r lam 0 = ∑ k : Fin (m + 1), r k * lam k := by
        simp [lanczosA_def]
      rw [← ha0, sub_self]
  | succ n ih =>
    intro hn1
    rcases ih (by omega) with ⟨hb_prev, horth_prev, hrow_next⟩
    have hpoly_zero : ∀ i ≤ n + 1, ∀ j < i,
        ∑ k : Fin (m + 1),
          r k * (lanczosPoly r lam i).eval (lam k) * (lanczosPoly r lam j).eval (lam k) = 0 := by
      intro i hi j hji
      have hrc : ∑ k : Fin (m + 1), lanczosRow r lam i k * lanczosCol r lam j k = 0 := by
        by_cases hin : i ≤ n
        · have hne : i ≠ j := by omega
          simpa [hne] using horth_prev i hin j (by omega)
        · have heq : i = n + 1 := by omega
          subst heq; exact hrow_next j (by omega)
      have hbj : ∀ t < j, lanczosB r lam t ≠ 0 := fun t ht ↦ hb_prev t (by omega)
      have hprod_ne : (∏ t : Fin j, lanczosB r lam t) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun t _ ↦ hbj t.1 t.2
      have hsum_eq :
          (∏ t : Fin j, lanczosB r lam t)⁻¹ *
            ∑ k : Fin (m + 1),
              r k * (lanczosPoly r lam i).eval (lam k) *
                (lanczosPoly r lam j).eval (lam k) = 0 := by
        rw [Finset.mul_sum, ← hrc]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [lanczosRow_eq_mul_eval_lanczosPoly,
          lanczosCol_eq_inv_prod_mul_eval_lanczosPoly r lam j hbj]
        ring
      exact (mul_eq_zero.mp hsum_eq).resolve_left (inv_ne_zero hprod_ne)
    have hpoly_diag : ∀ i ≤ n + 1,
        ∑ k : Fin (m + 1),
          r k * (lanczosPoly r lam i).eval (lam k) * (lanczosPoly r lam i).eval (lam k) =
            ∏ t : Fin i, lanczosB r lam t := by
      intro i hi
      by_cases hin : i ≤ n
      · have hbi : ∀ t < i, lanczosB r lam t ≠ 0 := fun t ht ↦ hb_prev t (by omega)
        have hprod_ne : (∏ t : Fin i, lanczosB r lam t) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun t _ ↦ hbi t.1 t.2
        have hrc : ∑ k : Fin (m + 1), lanczosRow r lam i k * lanczosCol r lam i k = 1 := by
          simpa using horth_prev i hin i hin
        have hsum_eq :
            (∏ t : Fin i, lanczosB r lam t)⁻¹ *
              ∑ k : Fin (m + 1),
                r k * (lanczosPoly r lam i).eval (lam k) * (lanczosPoly r lam i).eval (lam k) =
                  1 := by
          rw [Finset.mul_sum, ← hrc]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [lanczosRow_eq_mul_eval_lanczosPoly,
            lanczosCol_eq_inv_prod_mul_eval_lanczosPoly r lam i hbi]
          ring
        exact ((inv_mul_eq_one₀ hprod_ne).mp hsum_eq).symm
      · have heq : i = n + 1 := by omega
        subst heq
        have hprod_split : (∏ t : Fin (n + 1), lanczosB r lam t) =
            (∏ t : Fin n, lanczosB r lam t) * lanczosB r lam n := by
          simpa using Fin.prod_univ_castSucc (fun t : Fin (n + 1) ↦ lanczosB r lam t)
        have hbn_lead :
            ∑ k : Fin (m + 1),
              r k * (lanczosPoly r lam (n + 1)).eval (lam k) *
                (lam k * (lanczosPoly r lam n).eval (lam k)) =
              ∏ t : Fin (n + 1), lanczosB r lam t := by
          rw [hprod_split, lanczosB_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [lanczosRow_eq_mul_eval_lanczosPoly,
            lanczosCol_eq_inv_prod_mul_eval_lanczosPoly r lam n hb_prev]
          have hprod_ne : (∏ t : Fin n, lanczosB r lam t) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun t _ ↦ hb_prev t.1 t.2
          have hinv := mul_inv_cancel₀ hprod_ne
          calc
            r k * (lanczosPoly r lam (n + 1)).eval (lam k) *
                (lam k * (lanczosPoly r lam n).eval (lam k))
                = (∏ t : Fin n, lanczosB r lam t) * (∏ t : Fin n, lanczosB r lam t)⁻¹ *
                    (r k * (lanczosPoly r lam (n + 1)).eval (lam k) *
                      (lam k * (lanczosPoly r lam n).eval (lam k))) := by rw [hinv, one_mul]
            _ = (∏ t : Fin n, lanczosB r lam t) *
                  (r k * (lanczosPoly r lam (n + 1)).eval (lam k) * lam k *
                    ((∏ t : Fin n, lanczosB r lam t)⁻¹ *
                      (lanczosPoly r lam n).eval (lam k))) := by ring
        rcases n with _ | n
        · have h0 := hpoly_zero 1 le_rfl 0 (by omega)
          simp only [lanczosPoly, Polynomial.eval_one, mul_one] at h0
          rw [← hbn_lead]
          have hterm : ∀ k : Fin (m + 1),
              r k * (lanczosPoly r lam 1).eval (lam k) * (lanczosPoly r lam 1).eval (lam k) =
                r k * (lanczosPoly r lam 1).eval (lam k) *
                  (lam k * (lanczosPoly r lam 0).eval (lam k)) -
                  lanczosA r lam 0 * (r k * (lanczosPoly r lam 1).eval (lam k)) := fun k ↦ by
            simp only [lanczosPoly, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
              Polynomial.eval_one, mul_one]
            ring
          simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have h0' : ∑ k : Fin (m + 1), r k * (lanczosPoly r lam 1).eval (lam k) = 0 := by
            simpa [lanczosPoly] using h0
          rw [h0', mul_zero, sub_zero]
        · have h1 := hpoly_zero (n + 2) le_rfl (n + 1) (by omega)
          have h2 := hpoly_zero (n + 2) le_rfl n (by omega)
          rw [← hbn_lead]
          have hterm : ∀ k : Fin (m + 1),
              r k * (lanczosPoly r lam (n + 2)).eval (lam k) *
                  (lanczosPoly r lam (n + 2)).eval (lam k) =
                r k * (lanczosPoly r lam (n + 2)).eval (lam k) *
                    (lam k * (lanczosPoly r lam (n + 1)).eval (lam k)) -
                  lanczosA r lam (n + 1) * (r k * (lanczosPoly r lam (n + 2)).eval (lam k) *
                    (lanczosPoly r lam (n + 1)).eval (lam k)) -
                  lanczosB r lam n * (r k * (lanczosPoly r lam (n + 2)).eval (lam k) *
                    (lanczosPoly r lam n).eval (lam k)) := fun k ↦ by
            rw [lanczosPoly.eq_3]
            simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
              Polynomial.eval_C]
            ring
          simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [h1, h2, mul_zero, mul_zero, sub_zero, sub_zero]
    have hh_eq : hankelDet lam r (n + 2) =
        ∏ j : Fin (n + 2), ∏ t : Fin j.1, lanczosB r lam t := by
      refine hankelDet_eq_prod_diag_of_orthog lam r
        (fun j : Fin (n + 2) ↦ lanczosPoly r lam j.1)
        (fun j : Fin (n + 2) ↦ ∏ t : Fin j.1, lanczosB r lam t)
        (fun j ↦ (lanczosPoly_monic_natDegree r lam j.1).2)
        (fun j ↦ (lanczosPoly_monic_natDegree r lam j.1).1) fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij; simpa using hpoly_diag i.1 (by omega)
      · simp only [hij, ↓reduceIte]
        rcases Nat.lt_trichotomy i.1 j.1 with hlt | heq | hgt
        · simp_rw [mul_assoc, mul_comm ((lanczosPoly r lam i.1).eval _), ← mul_assoc]
          exact hpoly_zero j.1 (by omega) i.1 hlt
        · exact False.elim (hij (Fin.ext heq))
        · exact hpoly_zero i.1 (by omega) j.1 hgt
    have hbn_ne : lanczosB r lam n ≠ 0 := by
      have hne := hhankel ⟨n + 1, by omega⟩
      change hankelDet lam r (n + 2) ≠ 0 at hne
      rw [hh_eq, Finset.prod_ne_zero_iff] at hne
      have hlast := hne (Fin.last (n + 1)) (Finset.mem_univ _)
      rw [Finset.prod_ne_zero_iff] at hlast
      exact hlast (Fin.last n) (Finset.mem_univ _)
    have hb_new : ∀ t < n + 1, lanczosB r lam t ≠ 0 := fun t ht ↦ by
      by_cases htn : t < n
      · exact hb_prev t htn
      · have heq : t = n := by omega
        subst heq; exact hbn_ne
    have horth_new : ∀ i ≤ n + 1, ∀ j ≤ n + 1,
        ∑ k : Fin (m + 1), lanczosRow r lam i k * lanczosCol r lam j k =
          if i = j then 1 else 0 := by
      intro i hi j hj
      by_cases hjn : j ≤ n
      · by_cases hin : i ≤ n
        · exact horth_prev i hin j hjn
        · have heq : i = n + 1 := by omega
          subst heq
          have hne : n + 1 ≠ j := by omega
          simp only [hne, ↓reduceIte]
          exact hrow_next j hjn
      · have hj_eq : j = n + 1 := by omega
        subst hj_eq
        have hmul : (∑ k : Fin (m + 1), lanczosRow r lam i k * lanczosCol r lam (n + 1) k) =
            (lanczosB r lam n)⁻¹ *
              ((∑ k : Fin (m + 1), lanczosRow r lam i k * (lam k * lanczosCol r lam n k)) -
                (∑ k : Fin (m + 1),
                  lanczosRow r lam i k * (lanczosA r lam n * lanczosCol r lam n k)) -
                (∑ k : Fin (m + 1),
                  lanczosRow r lam i k *
                    (if 0 < n then lanczosCol r lam (n - 1) k else 0))) := by
          have hterm : ∀ k : Fin (m + 1),
              lanczosRow r lam i k * lanczosCol r lam (n + 1) k =
                (lanczosB r lam n)⁻¹ *
                  (lanczosRow r lam i k * (lam k * lanczosCol r lam n k) -
                    lanczosRow r lam i k * (lanczosA r lam n * lanczosCol r lam n k) -
                    lanczosRow r lam i k *
                      (if 0 < n then lanczosCol r lam (n - 1) k else 0)) := fun k ↦ by
            rw [lanczosCol_succ_eq]; ring
          simp_rw [hterm]
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        rw [hmul]
        by_cases hi_eq : i = n + 1
        · subst hi_eq
          simp only [↓reduceIte]
          have h1 : (∑ k : Fin (m + 1),
              lanczosRow r lam (n + 1) k * (lam k * lanczosCol r lam n k)) =
              lanczosB r lam n := by
            rw [lanczosB_def]; refine Finset.sum_congr rfl fun k _ ↦ by ring
          have h2 : (∑ k : Fin (m + 1),
              lanczosRow r lam (n + 1) k * (lanczosA r lam n * lanczosCol r lam n k)) = 0 := by
            simp_rw [show ∀ k, lanczosRow r lam (n + 1) k *
                (lanczosA r lam n * lanczosCol r lam n k) =
                lanczosA r lam n * (lanczosRow r lam (n + 1) k * lanczosCol r lam n k)
              by intro; ring]
            rw [← Finset.mul_sum, hrow_next n le_rfl, mul_zero]
          have h3 : (∑ k : Fin (m + 1),
              lanczosRow r lam (n + 1) k *
                (if 0 < n then lanczosCol r lam (n - 1) k else 0)) = 0 := by
            split_ifs with h0
            · exact hrow_next (n - 1) (by omega)
            · simp
          rw [h1, h2, h3, sub_zero, sub_zero, inv_mul_cancel₀ hbn_ne]
        · simp only [hi_eq, ↓reduceIte]
          have hin : i ≤ n := by omega
          by_cases hin_eq : i = n
          · rw [hin_eq]
            have h1 : (∑ k : Fin (m + 1),
                lanczosRow r lam n k * (lam k * lanczosCol r lam n k)) = lanczosA r lam n := by
              rw [lanczosA_def]; refine Finset.sum_congr rfl fun k _ ↦ by ring
            have h2 : (∑ k : Fin (m + 1),
                lanczosRow r lam n k * (lanczosA r lam n * lanczosCol r lam n k)) =
                lanczosA r lam n := by
              simp_rw [show ∀ k, lanczosRow r lam n k *
                  (lanczosA r lam n * lanczosCol r lam n k) =
                  lanczosA r lam n * (lanczosRow r lam n k * lanczosCol r lam n k)
                by intro; ring]
              rw [← Finset.mul_sum, horth_prev n le_rfl n le_rfl]
              simp
            have h3 : (∑ k : Fin (m + 1),
                lanczosRow r lam n k * (if 0 < n then lanczosCol r lam (n - 1) k else 0)) = 0 := by
              split_ifs with h0
              · have hne : n ≠ n - 1 := by omega
                simpa [hne] using horth_prev n le_rfl (n - 1) (by omega)
              · simp
            rw [h1, h2, h3, sub_self, zero_sub, neg_zero, mul_zero]
          · have hilt : i < n := by omega
            have h0n : 0 < n := by omega
            have h1 : (∑ k : Fin (m + 1),
                lanczosRow r lam i k * (lam k * lanczosCol r lam n k)) =
                (if i + 1 = n then 1 else 0) := by
              have hstep : ∀ k, lanczosRow r lam i k * (lam k * lanczosCol r lam n k) =
                  lanczosRow r lam (i + 1) k * lanczosCol r lam n k +
                    lanczosA r lam i * (lanczosRow r lam i k * lanczosCol r lam n k) +
                    (if 0 < i then lanczosB r lam (i - 1) *
                      (lanczosRow r lam (i - 1) k * lanczosCol r lam n k) else 0) := fun k ↦ by
                rw [lanczosRow_succ_eq]
                split_ifs <;> ring
              simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
              have hne_i : i ≠ n := by omega
              rw [horth_prev (i + 1) (by omega) n le_rfl,
                horth_prev i hin n le_rfl]
              simp only [hne_i, ↓reduceIte, mul_zero, add_zero]
              have hprev : (∑ k : Fin (m + 1),
                  if 0 < i then lanczosB r lam (i - 1) *
                    (lanczosRow r lam (i - 1) k * lanczosCol r lam n k) else 0) = 0 := by
                split_ifs with h0i
                · have hne_im : i - 1 ≠ n := by omega
                  rw [← Finset.mul_sum, horth_prev (i - 1) (by omega) n le_rfl]
                  simp [hne_im]
                · simp
              rw [hprev, add_zero]
            have h2 : (∑ k : Fin (m + 1),
                lanczosRow r lam i k * (lanczosA r lam n * lanczosCol r lam n k)) = 0 := by
              simp_rw [show ∀ k, lanczosRow r lam i k *
                  (lanczosA r lam n * lanczosCol r lam n k) =
                  lanczosA r lam n * (lanczosRow r lam i k * lanczosCol r lam n k)
                by intro; ring]
              have hne_i : i ≠ n := by omega
              rw [← Finset.mul_sum, horth_prev i hin n le_rfl]
              simp [hne_i]
            have h3 : (∑ k : Fin (m + 1),
                lanczosRow r lam i k * (if 0 < n then lanczosCol r lam (n - 1) k else 0)) =
                (if i = n - 1 then 1 else 0) := by
              simp only [h0n, ↓reduceIte]
              exact horth_prev i hin (n - 1) (by omega)
            have hif : (if i + 1 = n then (1 : ℂ) else 0) = if i = n - 1 then 1 else 0 := by
              have hiff : i + 1 = n ↔ i = n - 1 := by omega
              simp [hiff]
            rw [h1, h2, h3, sub_zero, hif, sub_self, mul_zero]
    refine ⟨hb_new, horth_new, fun j hj ↦ ?_⟩
    have hsplit_row : (∑ k : Fin (m + 1), lanczosRow r lam (n + 1 + 1) k * lanczosCol r lam j k) =
        (∑ k : Fin (m + 1), lanczosRow r lam (n + 1) k * lam k * lanczosCol r lam j k) -
        (∑ k : Fin (m + 1),
          lanczosA r lam (n + 1) * lanczosRow r lam (n + 1) k * lanczosCol r lam j k) -
        (∑ k : Fin (m + 1),
          lanczosB r lam n * lanczosRow r lam n k * lanczosCol r lam j k) := by
      have hterm : ∀ k : Fin (m + 1),
          lanczosRow r lam (n + 1 + 1) k * lanczosCol r lam j k =
            lanczosRow r lam (n + 1) k * lam k * lanczosCol r lam j k -
              lanczosA r lam (n + 1) * lanczosRow r lam (n + 1) k * lanczosCol r lam j k -
              lanczosB r lam n * lanczosRow r lam n k * lanczosCol r lam j k := fun k ↦ by
        rw [lanczosRow_succ_succ]; ring
      simp_rw [hterm, Finset.sum_sub_distrib]
    rw [hsplit_row]
    by_cases hj1 : j = n + 1
    · subst hj1
      have h1 : (∑ k : Fin (m + 1),
          lanczosRow r lam (n + 1) k * lam k * lanczosCol r lam (n + 1) k) =
          lanczosA r lam (n + 1) := (lanczosA_def r lam (n + 1)).symm
      have h2 : (∑ k : Fin (m + 1),
          lanczosA r lam (n + 1) * lanczosRow r lam (n + 1) k *
            lanczosCol r lam (n + 1) k) = lanczosA r lam (n + 1) := by
        simp_rw [mul_assoc, ← Finset.mul_sum, horth_new (n + 1) le_rfl (n + 1) le_rfl]
        simp
      have h3 : (∑ k : Fin (m + 1),
          lanczosB r lam n * lanczosRow r lam n k * lanczosCol r lam (n + 1) k) = 0 := by
        simp_rw [mul_assoc, ← Finset.mul_sum, horth_new n (by omega) (n + 1) le_rfl]
        simp
      rw [h1, h2, h3, sub_self, sub_zero]
    · by_cases hj0 : j = n
      · rw [hj0]
        have h1 : (∑ k : Fin (m + 1),
            lanczosRow r lam (n + 1) k * lam k * lanczosCol r lam n k) =
            lanczosB r lam n := (lanczosB_def r lam n).symm
        have h2 : (∑ k : Fin (m + 1),
            lanczosA r lam (n + 1) * lanczosRow r lam (n + 1) k *
              lanczosCol r lam n k) = 0 := by
          simp_rw [mul_assoc, ← Finset.mul_sum, horth_new (n + 1) le_rfl n (by omega)]
          simp
        have h3 : (∑ k : Fin (m + 1),
            lanczosB r lam n * lanczosRow r lam n k * lanczosCol r lam n k) =
            lanczosB r lam n := by
          simp_rw [mul_assoc, ← Finset.mul_sum, horth_new n (by omega) n (by omega)]
          simp
        rw [h1, h2, h3, sub_zero, sub_self]
      · have hjlt : j < n := by omega
        have hbj_ne : lanczosB r lam j ≠ 0 := hb_prev j hjlt
        have h1 : (∑ k : Fin (m + 1),
            lanczosRow r lam (n + 1) k * lam k * lanczosCol r lam j k) = 0 := by
          have hstep : ∀ k, lanczosRow r lam (n + 1) k * lam k * lanczosCol r lam j k =
              lanczosB r lam j * (lanczosRow r lam (n + 1) k * lanczosCol r lam (j + 1) k) +
                lanczosA r lam j * (lanczosRow r lam (n + 1) k * lanczosCol r lam j k) +
                (if 0 < j then lanczosRow r lam (n + 1) k * lanczosCol r lam (j - 1) k
                  else 0) := fun k ↦ by
            have hcol := lanczosCol_succ_eq r lam j k
            have hmul_b : lanczosB r lam j * lanczosCol r lam (j + 1) k =
                lam k * lanczosCol r lam j k - lanczosA r lam j * lanczosCol r lam j k -
                  (if 0 < j then lanczosCol r lam (j - 1) k else 0) := by
              rw [hcol, ← mul_assoc, mul_inv_cancel₀ hbj_ne, one_mul]
            calc
              lanczosRow r lam (n + 1) k * lam k * lanczosCol r lam j k
                  = lanczosRow r lam (n + 1) k * (lam k * lanczosCol r lam j k) := by ring
              _ = lanczosRow r lam (n + 1) k *
                    (lanczosB r lam j * lanczosCol r lam (j + 1) k +
                      lanczosA r lam j * lanczosCol r lam j k +
                      (if 0 < j then lanczosCol r lam (j - 1) k else 0)) := by
                  rw [hmul_b]; ring
              _ = lanczosB r lam j * (lanczosRow r lam (n + 1) k * lanczosCol r lam (j + 1) k) +
                    lanczosA r lam j * (lanczosRow r lam (n + 1) k * lanczosCol r lam j k) +
                    (if 0 < j then lanczosRow r lam (n + 1) k * lanczosCol r lam (j - 1) k
                      else 0) := by split_ifs <;> ring
          simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hrow_next (j + 1) (by omega), hrow_next j (by omega)]
          have hprev : (∑ k : Fin (m + 1),
              if 0 < j then lanczosRow r lam (n + 1) k * lanczosCol r lam (j - 1) k else 0) =
              0 := by
            split_ifs with h0j
            · exact hrow_next (j - 1) (by omega)
            · simp
          rw [hprev, mul_zero, mul_zero, add_zero, add_zero]
        have h2 : (∑ k : Fin (m + 1),
            lanczosA r lam (n + 1) * lanczosRow r lam (n + 1) k *
              lanczosCol r lam j k) = 0 := by
          simp_rw [mul_assoc, ← Finset.mul_sum, hrow_next j (by omega), mul_zero]
        have h3 : (∑ k : Fin (m + 1),
            lanczosB r lam n * lanczosRow r lam n k * lanczosCol r lam j k) = 0 := by
          have hne : n ≠ j := by omega
          simp_rw [mul_assoc, ← Finset.mul_sum, horth_prev n le_rfl j (by omega)]
          simp [hne]
        rw [h1, h2, h3, sub_zero, sub_zero]

/-- Exactness of Lanczos reconstruction (`\label{theorem:bijection}`): on `hankelNonzeroDomain m`,
`ab := reconstructTridiag r' lam` has nonzero subdiagonal entries, belongs to `IsSimpleTridiag`,
and admits a canonical eigenbasis decomposition `tridiagMat ab.1 ab.2 = R * diagonal lam * R⁻¹`
with first row `R 0 = fullWeightsC r'`. -/
theorem reconstructTridiag_spec {m : ℕ} {r' : Fin m → ℂ} {lam : Fin (m + 1) → ℂ}
    (hp : (r', lam) ∈ hankelNonzeroDomain m) :
    let ab := reconstructTridiag r' lam
    (∀ j : Fin m, ab.2 j ≠ 0) ∧
    IsSimpleTridiag ab.1 ab.2 ∧
    ∃ R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
      IsCanonicalEigenbasis R ∧ R 0 = fullWeightsC r' ∧
        tridiagMat ab.1 ab.2 = R * Matrix.diagonal lam * R⁻¹ := by
  let r := fullWeightsC r'
  obtain ⟨hinj, _, hhankel⟩ := (mem_hankelNonzeroDomain_iff _).mp hp
  obtain ⟨hb_ne, horth, hterm⟩ :=
    lanczos_biorthog_invariant r lam (sum_fullWeightsC r') hhankel m le_rfl
  let R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun i k ↦ lanczosRow r lam i.1 k
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun k j ↦ lanczosCol r lam j.1 k
  have hRL : R * L = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    change ∑ k : Fin (m + 1), lanczosRow r lam i.1 k * lanczosCol r lam j.1 k =
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) i j
    rw [horth i.1 (by omega) j.1 (by omega)]
    by_cases hij : i = j
    · subst hij; simp
    · have hv : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      simp [hij, hv]
  have hLR : L * R = 1 := mul_eq_one_comm.mp hRL
  have hR_unit : IsUnit R.det := by
    have hdet : R.det * L.det = 1 := by rw [← Matrix.det_mul, hRL, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)
  have hR_inv : R⁻¹ = L := Matrix.inv_eq_right_inv hRL
  have hR_can : IsCanonicalEigenbasis R := by
    refine ⟨hR_unit, fun k ↦ ?_⟩
    rw [hR_inv]
    change lanczosCol r lam 0 k = 1
    simp
  have hR0 : R 0 = r := by
    ext k
    change lanczosRow r lam 0 k = r k
    simp
  have hrow_last : lanczosRow r lam (m + 1) = 0 := by
    have hmulL : lanczosRow r lam (m + 1) ᵥ* L = 0 := by
      ext j
      rw [Matrix.vecMul_apply_eq_sum, Pi.zero_apply]
      exact hterm j.1 (by omega)
    calc
      lanczosRow r lam (m + 1) = lanczosRow r lam (m + 1) ᵥ* (1 : Matrix _ _ ℂ) := by simp
      _ = lanczosRow r lam (m + 1) ᵥ* (L * R) := by rw [hLR]
      _ = (lanczosRow r lam (m + 1) ᵥ* L) ᵥ* R := by rw [Matrix.vecMul_vecMul]
      _ = 0 := by rw [hmulL, Matrix.zero_vecMul]
  let a := (reconstructTridiag r' lam).1
  let b := (reconstructTridiag r' lam).2
  have hTR : tridiagMat a b * R = R * Matrix.diagonal lam := by
    ext j k
    rw [tridiagMat_mul_row_eq, Matrix.mul_diagonal]
    have hj_rec := congrFun hrow_last k
    have hsucc := lanczosRow_succ_eq r lam j.1 k
    have ha_eq : a ⟨m - j.1, by omega⟩ = lanczosA r lam j.1 := by
      simp [a, r, show m - (m - j.1) = j.1 by omega]
    have hb_eq : (if hj : 0 < j.1 then b ⟨m - j.1, by omega⟩ * R ⟨j.1 - 1, by omega⟩ k else 0) =
        if 0 < j.1 then lanczosB r lam (j.1 - 1) * lanczosRow r lam (j.1 - 1) k else 0 := by
      split_ifs with hj
      · congr 1
        simp [b, r, show m - 1 - (m - j.1) = j.1 - 1 by omega]
      · rfl
    rw [ha_eq, hb_eq]
    have hRjk : R j k = lanczosRow r lam j.1 k := rfl
    rw [hRjk]
    by_cases hjm : j.1 < m
    · rw [dite_eq_left hjm]
      have hRn1 : R ⟨j.1 + 1, by omega⟩ k = lanczosRow r lam (j.1 + 1) k := rfl
      rw [hRn1, hsucc]
      ring
    · rw [dite_eq_right hjm]
      have hj_val : j.1 = m := by omega
      have hj_lt : lanczosRow r lam (m + 1) k =
          lanczosRow r lam j.1 k * lam k - lanczosA r lam j.1 * lanczosRow r lam j.1 k -
            (if 0 < j.1 then lanczosB r lam (j.1 - 1) * lanczosRow r lam (j.1 - 1) k else 0) := by
        simpa [hj_val] using hsucc
      rw [hj_rec, Pi.zero_apply] at hj_lt
      calc
        (if 0 < j.1 then lanczosB r lam (j.1 - 1) * lanczosRow r lam (j.1 - 1) k else 0) +
            lanczosA r lam j.1 * lanczosRow r lam j.1 k + 0
            = lanczosRow r lam j.1 k * lam k -
                (lanczosRow r lam j.1 k * lam k - lanczosA r lam j.1 * lanczosRow r lam j.1 k -
                  (if 0 < j.1 then lanczosB r lam (j.1 - 1) * lanczosRow r lam (j.1 - 1) k
                    else 0)) := by ring
        _ = lanczosRow r lam j.1 k * lam k := by rw [← hj_lt, sub_zero]
  have hT : tridiagMat a b = R * Matrix.diagonal lam * R⁻¹ := by
    rw [← hTR, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hR_unit, Matrix.mul_one]
  have hb_all : ∀ j : Fin m, b j ≠ 0 := fun j ↦ by
    change (reconstructTridiag r' lam).2 j ≠ 0
    rw [reconstructTridiag_snd_apply]
    exact hb_ne (m - 1 - j.1) (by omega)
  exact ⟨hb_all, ⟨hb_all, R, lam, hR_unit, hinj, hT⟩, R, hR_can, hR0, hT⟩

/-- Every canonical eigenbasis decomposition of a tridiagonal matrix with nonzero subdiagonals
and simple spectrum yields a parameter pair `(fun j ↦ R 0 j.castSucc, lam)` in
`hankelNonzeroDomain m`. -/
theorem mem_hankelNonzeroDomain_of_canonical {m : ℕ} {a : Fin (m + 1) → ℂ} {b : Fin m → ℂ}
    (hb : ∀ j : Fin m, b j ≠ 0) {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    {lam : Fin (m + 1) → ℂ} (hinj : Function.Injective lam)
    (hR : IsCanonicalEigenbasis R) (hT : tridiagMat a b = R * Matrix.diagonal lam * R⁻¹) :
    (fun j : Fin m ↦ R 0 j.castSucc, lam) ∈ hankelNonzeroDomain m := by
  have hfw : fullWeightsC (fun j : Fin m ↦ R 0 j.castSucc) = R 0 :=
    fullWeightsC_first_row_of_isCanonicalEigenbasis hR
  refine (mem_hankelNonzeroDomain_iff _).mpr ⟨hinj, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [hfw]
    exact first_row_ne_zero_of_tridiagMat hR.1 hT k
  · rw [hfw, hankelDet_first_row_eq_prod_subdiag hR hT (by omega), Finset.prod_ne_zero_iff]
    intro j _
    rw [Finset.prod_ne_zero_iff]
    intro t _
    exact hb _

/-- Left-inverse / surjectivity property of `reconstructTridiag`: reconstructing from the spectral
data of any canonical eigenbasis decomposition of `tridiagMat a b` recovers `(a, b)`. -/
theorem reconstructTridiag_of_canonical {m : ℕ} {a : Fin (m + 1) → ℂ} {b : Fin m → ℂ}
    (hb : ∀ j : Fin m, b j ≠ 0) {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    {lam : Fin (m + 1) → ℂ} (hinj : Function.Injective lam)
    (hR : IsCanonicalEigenbasis R) (hT : tridiagMat a b = R * Matrix.diagonal lam * R⁻¹) :
    reconstructTridiag (fun j : Fin m ↦ R 0 j.castSucc) lam = (a, b) := by
  have hmem := mem_hankelNonzeroDomain_of_canonical hb hinj hR hT
  obtain ⟨_, _, R', hR', hR'0, hT'⟩ := reconstructTridiag_spec hmem
  have hfw : fullWeightsC (fun j : Fin m ↦ R 0 j.castSucc) = R 0 :=
    fullWeightsC_first_row_of_isCanonicalEigenbasis hR
  have hfirst : R 0 = R' 0 := by rw [hR'0, hfw]
  obtain ⟨ha, hb_eq, _, _⟩ := tridiagMat_eq_of_canonical_first_row_eq hb hR hR' hT hT' hfirst
  exact Prod.ext ha.symm hb_eq.symm

/-- Exact $S_{m+1}$-fiber characterization of `reconstructTridiag` on `hankelNonzeroDomain m`:
two spectral pairs produce the same tridiagonal matrix if and only if they differ by a
permutation of `Fin (m + 1)` acting simultaneously on `lam` and `fullWeightsC r'`. -/
theorem reconstructTridiag_eq_iff_perm {m : ℕ} {r₁' r₂' : Fin m → ℂ}
    {lam₁ lam₂ : Fin (m + 1) → ℂ}
    (hp₁ : (r₁', lam₁) ∈ hankelNonzeroDomain m)
    (hp₂ : (r₂', lam₂) ∈ hankelNonzeroDomain m) :
    reconstructTridiag r₁' lam₁ = reconstructTridiag r₂' lam₂ ↔
      ∃ σ : Equiv.Perm (Fin (m + 1)),
        lam₂ = lam₁ ∘ σ ∧ fullWeightsC r₂' = fullWeightsC r₁' ∘ σ := by
  obtain ⟨hb₁, _, R₁, hR₁, hR₁0, hT₁⟩ := reconstructTridiag_spec hp₁
  obtain ⟨hb₂, _, R₂, hR₂, hR₂0, hT₂⟩ := reconstructTridiag_spec hp₂
  have hinj₁ := ((mem_hankelNonzeroDomain_iff _).mp hp₁).1
  have hinj₂ := ((mem_hankelNonzeroDomain_iff _).mp hp₂).1
  let permConj (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (σ : Equiv.Perm (Fin (m + 1))) :=
    Matrix.of fun i k ↦ R i (σ k)
  have hperm_props : ∀ (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
      (lam : Fin (m + 1) → ℂ) (hR : IsCanonicalEigenbasis R) (σ : Equiv.Perm (Fin (m + 1))),
      IsCanonicalEigenbasis (permConj R σ) ∧
      (permConj R σ) 0 = R 0 ∘ σ ∧
      (permConj R σ) * Matrix.diagonal (lam ∘ σ) * (permConj R σ)⁻¹ =
        R * Matrix.diagonal lam * R⁻¹ := fun R lam hR σ ↦ by
    let Lσ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun k j ↦ R⁻¹ (σ k) j
    have hRL : permConj R σ * Lσ = 1 := by
      ext i j
      rw [Matrix.mul_apply]
      change ∑ k : Fin (m + 1), R i (σ k) * R⁻¹ (σ k) j = (1 : Matrix _ _ ℂ) i j
      rw [Equiv.sum_comp σ (fun s ↦ R i s * R⁻¹ s j), ← Matrix.mul_apply,
        Matrix.mul_nonsing_inv _ hR.1]
    have hunit : IsUnit (permConj R σ).det := by
      have hdet : (permConj R σ).det * Lσ.det = 1 := by
        rw [← Matrix.det_mul, hRL, Matrix.det_one]
      exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)
    have hinv : (permConj R σ)⁻¹ = Lσ := Matrix.inv_eq_right_inv hRL
    refine ⟨⟨hunit, fun k ↦ ?_⟩, rfl, ?_⟩
    · rw [hinv]
      exact hR.2 (σ k)
    · rw [hinv]
      ext i j
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp_rw [Matrix.mul_diagonal]
      change ∑ k : Fin (m + 1), R i (σ k) * lam (σ k) * R⁻¹ (σ k) j =
        ∑ s : Fin (m + 1), R i s * lam s * R⁻¹ s j
      exact Equiv.sum_comp σ (fun s ↦ R i s * lam s * R⁻¹ s j)
  constructor
  · intro heq
    have hcp :
        (tridiagMat (reconstructTridiag r₁' lam₁).1 (reconstructTridiag r₁' lam₁).2).charpoly =
          (tridiagMat (reconstructTridiag r₂' lam₂).1
            (reconstructTridiag r₂' lam₂).2).charpoly := by
      rw [heq]
    rw [charpoly_eq_prod_of_conj_diagonal hR₁.1 hT₁,
      charpoly_eq_prod_of_conj_diagonal hR₂.1 hT₂] at hcp
    have hex : ∀ j : Fin (m + 1), ∃ i : Fin (m + 1), lam₁ i = lam₂ j := fun j ↦ by
      have hev := congrArg (Polynomial.eval (lam₂ j)) hcp
      simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at hev
      have h0 : ∏ i : Fin (m + 1), (lam₂ j - lam₁ i) = 0 := by
        rw [hev]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
      obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h0
      exact ⟨i, (sub_eq_zero.mp hi).symm⟩
    choose f hf using hex
    have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ by
      have : lam₂ j₁ = lam₂ j₂ := by rw [← hf j₁, ← hf j₂, h]
      exact hinj₂ this
    let σ : Equiv.Perm (Fin (m + 1)) :=
      Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj)
    have hlam : lam₂ = lam₁ ∘ σ := funext fun j ↦ (hf j).symm
    obtain ⟨hR₁'_can, hR₁'_0, hT₁'⟩ := hperm_props R₁ lam₁ hR₁ σ
    have hT_eq : permConj R₁ σ * Matrix.diagonal lam₂ * (permConj R₁ σ)⁻¹ =
        R₂ * Matrix.diagonal lam₂ * R₂⁻¹ := by
      rw [hlam, hT₁', ← hT₁, heq, hT₂, hlam]
    have hR_eq := canonical_eigenbasis_unique hinj₂ hR₁'_can hR₂ hT_eq
    refine ⟨σ, hlam, ?_⟩
    rw [← hR₂0, ← hR_eq, hR₁'_0, hR₁0]
  · rintro ⟨σ, hlam, hfw⟩
    obtain ⟨hR₁'_can, hR₁'_0, hT₁'⟩ := hperm_props R₁ lam₁ hR₁ σ
    have hT_eq : tridiagMat (reconstructTridiag r₁' lam₁).1 (reconstructTridiag r₁' lam₁).2 =
        permConj R₁ σ * Matrix.diagonal lam₂ * (permConj R₁ σ)⁻¹ := by
      rw [hlam, hT₁', hT₁]
    have hinit : (fun j : Fin m ↦ (permConj R₁ σ) 0 j.castSucc) = r₂' := by
      ext j
      rw [hR₁'_0, Function.comp_apply, hR₁0, ← Function.comp_apply (f := fullWeightsC r₁'), ← hfw,
        fullWeightsC_castSucc]
    rw [← hinit, reconstructTridiag_of_canonical hb₁ hinj₂ hR₁'_can hT_eq]

/-- Phase-rotation / scaling equivariance of `reconstructTridiag`: multiplying all eigenvalues by
`c ≠ 0` preserves `hankelNonzeroDomain m`, scales the diagonal entries by `c`, and scales the
subdiagonal entries by `c ^ 2`. -/
theorem reconstructTridiag_smul {m : ℕ} {r' : Fin m → ℂ} {lam : Fin (m + 1) → ℂ}
    (hp : (r', lam) ∈ hankelNonzeroDomain m) {c : ℂ} (hc : c ≠ 0) :
    (r', fun i ↦ c * lam i) ∈ hankelNonzeroDomain m ∧
    (reconstructTridiag r' (fun i ↦ c * lam i)).1 =
      (fun i ↦ c * (reconstructTridiag r' lam).1 i) ∧
    (reconstructTridiag r' (fun i ↦ c * lam i)).2 =
      (fun j ↦ c ^ 2 * (reconstructTridiag r' lam).2 j) := by
  obtain ⟨hb, _, R, hR, hR0, hT⟩ := reconstructTridiag_spec hp
  have hinj := ((mem_hankelNonzeroDomain_iff _).mp hp).1
  let a := (reconstructTridiag r' lam).1
  let b := (reconstructTridiag r' lam).2
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.diagonal fun i ↦ (c⁻¹) ^ i.1
  let Dinv : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.diagonal fun i ↦ c ^ i.1
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← mul_pow, inv_mul_cancel₀ hc, one_pow]
    · simp [hij]
  have hDinv_unit : IsUnit Dinv.det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun i _ ↦ pow_ne_zero _ hc
  have hDinv_inv : Dinv⁻¹ = D := Matrix.inv_eq_left_inv hDDinv
  let R' := Dinv * R
  have hR'_unit : IsUnit R'.det := by
    rw [Matrix.det_mul]
    exact hDinv_unit.mul hR.1
  have hR'_inv : R'⁻¹ = R⁻¹ * D := by rw [Matrix.mul_inv_rev, hDinv_inv]
  have hR'_can : IsCanonicalEigenbasis R' := by
    refine ⟨hR'_unit, fun k ↦ ?_⟩
    rw [hR'_inv, Matrix.mul_diagonal]
    simp [hR.2 k]
  have hR'0 : R' 0 = fullWeightsC r' := by
    ext k
    change (Dinv * R) 0 k = fullWeightsC r' k
    rw [Matrix.diagonal_mul]
    simp [hR0]
  have hinit : (fun j : Fin m ↦ R' 0 j.castSucc) = r' := by
    ext j; rw [hR'0, fullWeightsC_castSucc]
  have hT' : tridiagMat (fun i ↦ c * a i) (fun j ↦ c ^ 2 * b j) =
      R' * Matrix.diagonal (fun i ↦ c * lam i) * R'⁻¹ := by
    have hdiag_smul : Matrix.diagonal (fun i ↦ c * lam i) = c • Matrix.diagonal lam := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hconj : R' * Matrix.diagonal (fun i ↦ c * lam i) * R'⁻¹ =
        Dinv * (c • tridiagMat a b) * D := by
      rw [hdiag_smul, hR'_inv]
      calc
        (Dinv * R) * (c • Matrix.diagonal lam) * (R⁻¹ * D)
            = Dinv * (c • (R * Matrix.diagonal lam * R⁻¹)) * D := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = Dinv * (c • tridiagMat a b) * D := by rw [← hT]
    rw [hconj]
    ext i j
    dsimp only [Dinv, D]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    by_cases h1 : i = j
    · subst h1
      simp only [tridiagMat_diag]
      calc
        c * a i.rev = c * a i.rev * (c * c⁻¹) ^ i.1 := by rw [mul_inv_cancel₀ hc, one_pow, mul_one]
        _ = c ^ i.1 * (c * a i.rev) * (c⁻¹) ^ i.1 := by rw [mul_pow]; ring
    · by_cases h2 : i.1 + 1 = j.1
      · rw [tridiagMat_superdiag _ _ h2, tridiagMat_superdiag _ _ h2, mul_one, ← h2]
        calc
          (1 : ℂ) = (c * c⁻¹) ^ (i.1 + 1) := by rw [mul_inv_cancel₀ hc, one_pow]
          _ = c ^ i.1 * c * (c⁻¹) ^ (i.1 + 1) := by rw [mul_pow, pow_succ]
      · by_cases h3 : j.1 + 1 = i.1
        · rw [tridiagMat_subdiag _ _ h3, tridiagMat_subdiag _ _ h3, ← h3]
          calc
            c ^ 2 * b ⟨m - 1 - j.1, by omega⟩
                = c ^ 2 * b ⟨m - 1 - j.1, by omega⟩ * (c * c⁻¹) ^ j.1 := by
                  rw [mul_inv_cancel₀ hc, one_pow, mul_one]
            _ = c ^ (j.1 + 1) * (c * b ⟨m - 1 - j.1, by omega⟩) * (c⁻¹) ^ j.1 := by
                  rw [mul_pow, pow_succ]; ring
        · simp [tridiagMat_apply_eq_zero _ _ h1 h2 h3]
  have hinj' : Function.Injective (fun i ↦ c * lam i) := fun i j hij ↦
    hinj (mul_left_cancel₀ hc hij)
  have hb' : ∀ j : Fin m, c ^ 2 * b j ≠ 0 := fun j ↦ mul_ne_zero (pow_ne_zero 2 hc) (hb j)
  have hmem := mem_hankelNonzeroDomain_of_canonical hb' hinj' hR'_can hT'
  have hrec := reconstructTridiag_of_canonical hb' hinj' hR'_can hT'
  rw [hinit] at hmem hrec
  exact ⟨hmem, congrArg Prod.fst hrec, congrArg Prod.snd hrec⟩

/-! ### Complex and real differentiability of `reconstructTridiag` -/

private lemma contDiffAt_fullWeightsC {m : ℕ} (p : (Fin m → ℂ) × (Fin (m + 1) → ℂ)) :
    ContDiffAt ℂ ⊤ (fun q : (Fin m → ℂ) × (Fin (m + 1) → ℂ) ↦ fullWeightsC q.1) p := by
  refine contDiffAt_pi.mpr fun k ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · simp_rw [fullWeightsC_last]
    exact contDiffAt_const.sub
      (ContDiffAt.sum fun j _ ↦ (contDiffAt_apply ℂ _ j p.1).comp p contDiffAt_fst)
  · simp_rw [fullWeightsC_castSucc]
    exact (contDiffAt_apply ℂ _ j p.1).comp p contDiffAt_fst

private lemma contDiffAt_lanczosIter {m : ℕ} (n : ℕ)
    {p : (Fin m → ℂ) × (Fin (m + 1) → ℂ)}
    (hb : ∀ t < n, lanczosB (fullWeightsC p.1) p.2 t ≠ 0) :
    ContDiffAt ℂ ⊤
      (fun q : (Fin m → ℂ) × (Fin (m + 1) → ℂ) ↦ lanczosIter (fullWeightsC q.1) q.2 n) p := by
  induction n with
  | zero =>
    change ContDiffAt ℂ ⊤
      (fun q : (Fin m → ℂ) × (Fin (m + 1) → ℂ) ↦
        ((0 : Fin (m + 1) → ℂ), fullWeightsC q.1, (0 : Fin (m + 1) → ℂ),
          (fun _ : Fin (m + 1) ↦ (1 : ℂ)), (0 : ℂ))) p
    exact contDiffAt_const.prodMk
      ((contDiffAt_fullWeightsC p).prodMk
        (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_const)))
  | succ n ih =>
    have hst : ContDiffAt ℂ ⊤
        (fun q : (Fin m → ℂ) × (Fin (m + 1) → ℂ) ↦ lanczosIter (fullWeightsC q.1) q.2 n) p :=
      ih (fun t ht ↦ hb t (by omega))
    have hrPrev : ContDiffAt ℂ ⊤ (fun q ↦ (lanczosIter (fullWeightsC q.1) q.2 n).1) p :=
      hst.fst
    have hrCurr : ContDiffAt ℂ ⊤ (fun q ↦ (lanczosIter (fullWeightsC q.1) q.2 n).2.1) p :=
      hst.snd.fst
    have hlPrev : ContDiffAt ℂ ⊤ (fun q ↦ (lanczosIter (fullWeightsC q.1) q.2 n).2.2.1) p :=
      hst.snd.snd.fst
    have hlCurr : ContDiffAt ℂ ⊤ (fun q ↦ (lanczosIter (fullWeightsC q.1) q.2 n).2.2.2.1) p :=
      hst.snd.snd.snd.fst
    have hbPrev : ContDiffAt ℂ ⊤ (fun q ↦ (lanczosIter (fullWeightsC q.1) q.2 n).2.2.2.2) p :=
      hst.snd.snd.snd.snd
    have hlam : ∀ k : Fin (m + 1),
        ContDiffAt ℂ ⊤ (fun q : (Fin m → ℂ) × (Fin (m + 1) → ℂ) ↦ q.2 k) p := fun k ↦
      (contDiffAt_apply ℂ _ k p.2).comp p contDiffAt_snd
    have hrCurr_k : ∀ k : Fin (m + 1),
        ContDiffAt ℂ ⊤ (fun q ↦ (lanczosIter (fullWeightsC q.1) q.2 n).2.1 k) p := fun k ↦
      (contDiffAt_apply ℂ _ k _).comp p hrCurr
    have hrPrev_k : ∀ k : Fin (m + 1),
        ContDiffAt ℂ ⊤ (fun q ↦ (lanczosIter (fullWeightsC q.1) q.2 n).1 k) p := fun k ↦
      (contDiffAt_apply ℂ _ k _).comp p hrPrev
    have hlCurr_k : ∀ k : Fin (m + 1),
        ContDiffAt ℂ ⊤ (fun q ↦ (lanczosIter (fullWeightsC q.1) q.2 n).2.2.2.1 k) p := fun k ↦
      (contDiffAt_apply ℂ _ k _).comp p hlCurr
    have hlPrev_k : ∀ k : Fin (m + 1),
        ContDiffAt ℂ ⊤ (fun q ↦ (lanczosIter (fullWeightsC q.1) q.2 n).2.2.1 k) p := fun k ↦
      (contDiffAt_apply ℂ _ k _).comp p hlPrev
    have haCurr : ContDiffAt ℂ ⊤ (fun q : (Fin m → ℂ) × (Fin (m + 1) → ℂ) ↦
        ∑ k : Fin (m + 1),
          (lanczosIter (fullWeightsC q.1) q.2 n).2.1 k * q.2 k *
            (lanczosIter (fullWeightsC q.1) q.2 n).2.2.2.1 k) p :=
      ContDiffAt.sum fun k _ ↦ ((hrCurr_k k).mul (hlam k)).mul (hlCurr_k k)
    have hrNext : ContDiffAt ℂ ⊤ (fun q : (Fin m → ℂ) × (Fin (m + 1) → ℂ) ↦
        fun k : Fin (m + 1) ↦
          (lanczosIter (fullWeightsC q.1) q.2 n).2.1 k * q.2 k -
            (∑ s : Fin (m + 1),
              (lanczosIter (fullWeightsC q.1) q.2 n).2.1 s * q.2 s *
                (lanczosIter (fullWeightsC q.1) q.2 n).2.2.2.1 s) *
              (lanczosIter (fullWeightsC q.1) q.2 n).2.1 k -
            (lanczosIter (fullWeightsC q.1) q.2 n).2.2.2.2 *
              (lanczosIter (fullWeightsC q.1) q.2 n).1 k) p :=
      contDiffAt_pi.mpr fun k ↦
        (((hrCurr_k k).mul (hlam k)).sub (haCurr.mul (hrCurr_k k))).sub
          (hbPrev.mul (hrPrev_k k))
    have hrNext_k : ∀ k : Fin (m + 1), ContDiffAt ℂ ⊤ (fun q ↦
        (lanczosIter (fullWeightsC q.1) q.2 (n + 1)).2.1 k) p := fun k ↦
      (contDiffAt_apply ℂ _ k _).comp p hrNext
    have hbCurr : ContDiffAt ℂ ⊤ (fun q : (Fin m → ℂ) × (Fin (m + 1) → ℂ) ↦
        lanczosB (fullWeightsC q.1) q.2 n) p := by
      simp_rw [lanczosB_def, lanczosRow_def, lanczosCol_def]
      exact ContDiffAt.sum fun k _ ↦ ((hrNext_k k).mul (hlam k)).mul (hlCurr_k k)
    have hlNext : ContDiffAt ℂ ⊤ (fun q : (Fin m → ℂ) × (Fin (m + 1) → ℂ) ↦
        fun k : Fin (m + 1) ↦
          (lanczosB (fullWeightsC q.1) q.2 n)⁻¹ *
            (q.2 k * (lanczosIter (fullWeightsC q.1) q.2 n).2.2.2.1 k -
              (∑ s : Fin (m + 1),
                (lanczosIter (fullWeightsC q.1) q.2 n).2.1 s * q.2 s *
                  (lanczosIter (fullWeightsC q.1) q.2 n).2.2.2.1 s) *
                (lanczosIter (fullWeightsC q.1) q.2 n).2.2.2.1 k -
              (lanczosIter (fullWeightsC q.1) q.2 n).2.2.1 k)) p :=
      contDiffAt_pi.mpr fun k ↦
        (hbCurr.inv (hb n (Nat.lt_succ_self n))).mul
          ((((hlam k).mul (hlCurr_k k)).sub (haCurr.mul (hlCurr_k k))).sub (hlPrev_k k))
    exact hrCurr.prodMk (hrNext.prodMk (hlCurr.prodMk (hlNext.prodMk hbCurr)))

/-- The reconstruction map `(r', lam) ↦ reconstructTridiag r' lam` is $\mathbb{C}$-analytic
(`ContDiffOn ℂ ⊤`) on `hankelNonzeroDomain m`. -/
theorem contDiffOn_reconstructTridiag (m : ℕ) :
    ContDiffOn ℂ ⊤
      (fun p : (Fin m → ℂ) × (Fin (m + 1) → ℂ) ↦ reconstructTridiag p.1 p.2)
      (hankelNonzeroDomain m) := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  obtain ⟨hb, _, _⟩ := reconstructTridiag_spec hp
  have hb_all : ∀ t < m, lanczosB (fullWeightsC p.1) p.2 t ≠ 0 := fun t ht ↦ by
    have hj := hb ⟨m - 1 - t, by omega⟩
    rw [reconstructTridiag_snd_apply, show m - 1 - (m - 1 - t) = t by omega] at hj
    exact hj
  have hA : ∀ i : Fin (m + 1), ContDiffAt ℂ ⊤
      (fun q : (Fin m → ℂ) × (Fin (m + 1) → ℂ) ↦ (reconstructTridiag q.1 q.2).1 i) p := by
    intro i
    simp_rw [reconstructTridiag_fst_apply, lanczosA_def, lanczosRow_def, lanczosCol_def]
    have hst := contDiffAt_lanczosIter (m - i.1) (fun t ht ↦ hb_all t (by omega))
    refine ContDiffAt.sum fun k _ ↦ ?_
    have hr := (contDiffAt_apply ℂ _ k _).comp p hst.snd.fst
    have hl := (contDiffAt_apply ℂ _ k _).comp p hst.snd.snd.snd.fst
    have hlam : ContDiffAt ℂ ⊤ (fun q : (Fin m → ℂ) × (Fin (m + 1) → ℂ) ↦ q.2 k) p :=
      (contDiffAt_apply ℂ _ k p.2).comp p contDiffAt_snd
    exact (hr.mul hlam).mul hl
  have hB : ∀ j : Fin m, ContDiffAt ℂ ⊤
      (fun q : (Fin m → ℂ) × (Fin (m + 1) → ℂ) ↦ (reconstructTridiag q.1 q.2).2 j) p := by
    intro j
    simp_rw [reconstructTridiag_snd_apply, lanczosB_def, lanczosRow_def, lanczosCol_def]
    have hst1 := contDiffAt_lanczosIter (m - 1 - j.1 + 1) (fun t ht ↦ hb_all t (by omega))
    have hst0 := contDiffAt_lanczosIter (m - 1 - j.1) (fun t ht ↦ hb_all t (by omega))
    refine ContDiffAt.sum fun k _ ↦ ?_
    have hr := (contDiffAt_apply ℂ _ k _).comp p hst1.snd.fst
    have hl := (contDiffAt_apply ℂ _ k _).comp p hst0.snd.snd.snd.fst
    have hlam : ContDiffAt ℂ ⊤ (fun q : (Fin m → ℂ) × (Fin (m + 1) → ℂ) ↦ q.2 k) p :=
      (contDiffAt_apply ℂ _ k p.2).comp p contDiffAt_snd
    exact (hr.mul hlam).mul hl
  exact (contDiffAt_pi.mpr hA).prodMk (contDiffAt_pi.mpr hB)

/-- At every point of `hankelNonzeroDomain m`, `reconstructTridiag` is
$\mathbb{C}$-differentiable. -/
theorem differentiableAt_reconstructTridiag {m : ℕ}
    {p : (Fin m → ℂ) × (Fin (m + 1) → ℂ)} (hp : p ∈ hankelNonzeroDomain m) :
    DifferentiableAt ℂ
      (fun q : (Fin m → ℂ) × (Fin (m + 1) → ℂ) ↦ reconstructTridiag q.1 q.2) p :=
  ((contDiffOn_reconstructTridiag m).contDiffAt
    ((isOpen_hankelNonzeroDomain m).mem_nhds hp)).differentiableAt (by simp)

/-- On `hankelNonzeroDomain m`, `reconstructTridiag` is $\mathbb{C}$-differentiable. -/
theorem differentiableOn_reconstructTridiag (m : ℕ) :
    DifferentiableOn ℂ
      (fun p : (Fin m → ℂ) × (Fin (m + 1) → ℂ) ↦ reconstructTridiag p.1 p.2)
      (hankelNonzeroDomain m) :=
  (contDiffOn_reconstructTridiag m).differentiableOn (by simp)

/-- On `hankelNonzeroDomain m`, `reconstructTridiag` is $C^\infty$ as a real map. -/
theorem contDiffOn_reconstructTridiag_real (m : ℕ) :
    ContDiffOn ℝ ⊤
      (fun p : (Fin m → ℂ) × (Fin (m + 1) → ℂ) ↦ reconstructTridiag p.1 p.2)
      (hankelNonzeroDomain m) :=
  (contDiffOn_reconstructTridiag m).restrict_scalars ℝ

/-- On `hankelNonzeroDomain m`, `reconstructTridiag` is $\mathbb{R}$-differentiable. -/
theorem differentiableOn_reconstructTridiag_real (m : ℕ) :
    DifferentiableOn ℝ
      (fun p : (Fin m → ℂ) × (Fin (m + 1) → ℂ) ↦ reconstructTridiag p.1 p.2)
      (hankelNonzeroDomain m) :=
  (contDiffOn_reconstructTridiag_real m).differentiableOn (by simp)

end Papers.arxiv_2305_13184
