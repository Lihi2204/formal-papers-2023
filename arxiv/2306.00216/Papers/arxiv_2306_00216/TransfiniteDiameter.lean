module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Jordan Kenne, "A new estimate of
   the transfinite diameter of Bernstein sets", arXiv:2306.00216,
   https://arxiv.org/abs/2306.00216v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2306_00216.MarkovBernstein

import Mathlib.Tactic

/-!
# Generalized Vandermonde Determinants, Leja Sequences, and Theorem 1

This module formalizes the generalized Vandermonde determinant, the $d$-th order and asymptotic
transfinite diameters, generalized Leja sequences, and the main theorem (Theorem 1) from
Sections 1, 2, and 3 of Dimitri Jordan Kenne, *A new estimate of the transfinite diameter of
Bernstein sets* (`arXiv:2306.00216`):

- The generalized Vandermonde matrix `vdmMatrix` and determinant `vdmDet`
  $\V(\xi_0, \dots, \xi_{k-1}) = \det [e_i(\xi_j)]_{i, j = 0}^{k-1}$, with $\V(\xi_0) = 1$.
- The Vandermonde supremum `vandermondeSup` ($V_k$), the $d$-th order transfinite diameter
  `nthTransfiniteDiameter` ($\delta_d(K) = V_{h_d}^{1/l_d}$), and the transfinite diameter
  `transfiniteDiameter` ($\delta(K) = \limsup_{d \to +\infty} \delta_d(K)$).
- Generalized Leja sequences `IsLejaSequence`, existence on every compact nonempty set
  (`exists_lejaSequence`), last-column Laplace expansion (`vdmColPoly`), and unisolvency on
  Bernstein sets (`IsBernsteinSet.lejaSequence_vdmDet_ne_zero`).
- **Theorem 1 (`\label{thm1}`, `IsBernsteinSet.transfiniteDiameter_ge`)**: for every Bernstein set
  $K \subset \mathbb{C}^n$ ($n \ge 1$) of parameter $M > 0$,
  $$\delta(K) \ge \frac{1}{n M}.$$

## Main declarations

- `Papers.arxiv_2306_00216.vdmMatrix`, `Papers.arxiv_2306_00216.vdmDet`,
  `Papers.arxiv_2306_00216.vandermondeSup`,
  `Papers.arxiv_2306_00216.nthTransfiniteDiameter`,
  `Papers.arxiv_2306_00216.transfiniteDiameter`.
- `Papers.arxiv_2306_00216.IsLejaSequence`, `Papers.arxiv_2306_00216.exists_lejaSequence`,
  `Papers.arxiv_2306_00216.vdmColPoly`,
  `Papers.arxiv_2306_00216.IsBernsteinSet.lejaSequence_vdmDet_ne_zero`.
- `Papers.arxiv_2306_00216.IsBernsteinSet.nthTransfiniteDiameter_ge`,
  `Papers.arxiv_2306_00216.IsBernsteinSet.transfiniteDiameter_ge`.

## Source correspondence

- `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_00216

open PaperLib MvPolynomial Matrix Filter

section VandermondeAndDiameter

/-- The $k \times k$ generalized Vandermonde matrix $[e_i(\xi_j)]_{i, j \in \mathrm{Fin}\,k}$
with respect to the graded-lexicographic monomial basis (Section 2 of `arXiv:2306.00216`). -/
noncomputable def vdmMatrix {n k : ℕ} (hn : 1 ≤ n) (ξ : Fin k → Fin n → ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j ↦ eval (ξ j) (basisMonomial hn i)

lemma vdmMatrix_def {n k : ℕ} (hn : 1 ≤ n) (ξ : Fin k → Fin n → ℂ) :
    vdmMatrix hn ξ = Matrix.of fun (i : Fin k) (j : Fin k) ↦ eval (ξ j) (basisMonomial hn i) :=
  rfl

@[simp]
lemma vdmMatrix_apply {n k : ℕ} (hn : 1 ≤ n) (ξ : Fin k → Fin n → ℂ) (i j : Fin k) :
    vdmMatrix hn ξ i j = eval (ξ j) (basisMonomial hn i) :=
  rfl

/-- The generalized Vandermonde determinant $\V(\xi_0, \dots, \xi_{k-1}) := \det [e_i(\xi_j)]$,
satisfying $\V(\xi_0) = 1$ (Section 2 of `arXiv:2306.00216`). -/
noncomputable def vdmDet {n k : ℕ} (hn : 1 ≤ n) (ξ : Fin k → Fin n → ℂ) : ℂ :=
  (vdmMatrix hn ξ).det

lemma vdmDet_def {n k : ℕ} (hn : 1 ≤ n) (ξ : Fin k → Fin n → ℂ) :
    vdmDet hn ξ = (vdmMatrix hn ξ).det :=
  rfl

@[simp]
lemma vdmDet_zero {n : ℕ} (hn : 1 ≤ n) (ξ : Fin 0 → Fin n → ℂ) :
    vdmDet hn ξ = 1 :=
  Matrix.det_fin_zero

@[simp]
lemma vdmDet_one {n : ℕ} (hn : 1 ≤ n) (ξ : Fin 1 → Fin n → ℂ) :
    vdmDet hn ξ = 1 := by
  rw [vdmDet, Matrix.det_fin_one]
  simp [vdmMatrix]

private lemma continuous_finset_prod_fn {α : Type*} [TopologicalSpace α] {ι : Type*}
    (S : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun x : α ↦ ∏ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a S ha ih =>
    have hstep :
        (fun x : α ↦ ∏ i ∈ insert a S, f i x) = fun x ↦ f a x * ∏ i ∈ S, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [hstep]
    exact (hf a (Finset.mem_insert_self a S)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sum_fn {α : Type*} [TopologicalSpace α] {ι : Type*}
    (S : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ S, Continuous (f i)) :
    Continuous (fun x : α ↦ ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a S ha ih =>
    have hstep :
        (fun x : α ↦ ∑ i ∈ insert a S, f i x) = fun x ↦ f a x + ∑ i ∈ S, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hstep]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `ξ ↦ vdmDet hn ξ` on `(Fin k → Fin n → ℂ)`. -/
lemma continuous_vdmDet {n k : ℕ} (hn : 1 ≤ n) :
    Continuous (fun ξ : Fin k → Fin n → ℂ ↦ vdmDet hn ξ) := by
  have heq :
      (fun ξ : Fin k → Fin n → ℂ ↦ vdmDet hn ξ) =
        fun ξ ↦ ∑ σ : Equiv.Perm (Fin k),
          (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin k, vdmMatrix hn ξ (σ i) i := by
    ext ξ
    rw [vdmDet, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine continuous_finset_sum_fn Finset.univ _ fun σ _ ↦ ?_
  refine continuous_const.mul (continuous_finset_prod_fn Finset.univ _ fun i _ ↦ ?_)
  exact (continuous_eval_mvPolynomial (basisMonomial hn (σ i))).comp (continuous_apply i)

/-- Continuity of `ξ ↦ ‖vdmDet hn ξ‖` on `(Fin k → Fin n → ℂ)`. -/
lemma continuous_norm_vdmDet {n k : ℕ} (hn : 1 ≤ n) :
    Continuous (fun ξ : Fin k → Fin n → ℂ ↦ ‖vdmDet hn ξ‖) :=
  (continuous_vdmDet hn).norm

/-- Continuity of `z ↦ ‖vdmDet hn (Fin.snoc ξ z)‖` on `Fin n → ℂ`. -/
lemma continuous_norm_vdmDet_snoc {n k : ℕ} (hn : 1 ≤ n) (ξ : Fin k → Fin n → ℂ) :
    Continuous (fun z : Fin n → ℂ ↦ ‖vdmDet hn (Fin.snoc ξ z)‖) := by
  refine (continuous_norm_vdmDet hn).comp (continuous_pi fun j ↦ ?_)
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · simp only [Fin.snoc_last]
    exact continuous_id
  · simp only [Fin.snoc_castSucc]
    exact continuous_const

/-- The $k$-point Vandermonde supremum
$V_k(K) := \sup_{\xi_0, \dots, \xi_{k-1} \in K} |\V(\xi_0, \dots, \xi_{k-1})|$
(Section 2, eq. (6) of `arXiv:2306.00216`). -/
noncomputable def vandermondeSup {n : ℕ} (hn : 1 ≤ n) (K : Set (Fin n → ℂ)) (k : ℕ) : ℝ :=
  sSup ((fun ξ : Fin k → Fin n → ℂ ↦ ‖vdmDet hn ξ‖) '' Set.univ.pi fun _ : Fin k ↦ K)

lemma vandermondeSup_def {n : ℕ} (hn : 1 ≤ n) (K : Set (Fin n → ℂ)) (k : ℕ) :
    vandermondeSup hn K k =
      sSup ((fun ξ : Fin k → Fin n → ℂ ↦ ‖vdmDet hn ξ‖) '' Set.univ.pi fun _ : Fin k ↦ K) :=
  rfl

lemma bddAbove_vandermonde_image {n : ℕ} (hn : 1 ≤ n) {K : Set (Fin n → ℂ)}
    (hK : IsCompact K) (k : ℕ) :
    BddAbove ((fun ξ : Fin k → Fin n → ℂ ↦ ‖vdmDet hn ξ‖) '' Set.univ.pi fun _ : Fin k ↦ K) :=
  ((isCompact_univ_pi fun _ ↦ hK).image (continuous_norm_vdmDet hn)).bddAbove

lemma norm_vdmDet_le_vandermondeSup {n : ℕ} (hn : 1 ≤ n) {K : Set (Fin n → ℂ)}
    (hK : IsCompact K) {k : ℕ} {ξ : Fin k → Fin n → ℂ} (hξ : ∀ j : Fin k, ξ j ∈ K) :
    ‖vdmDet hn ξ‖ ≤ vandermondeSup hn K k :=
  le_csSup (bddAbove_vandermonde_image hn hK k) ⟨ξ, fun j _ ↦ hξ j, rfl⟩

lemma vandermondeSup_le_iff {n : ℕ} (hn : 1 ≤ n) {K : Set (Fin n → ℂ)}
    (hK : IsCompact K) (hne : K.Nonempty) (k : ℕ) {C : ℝ} :
    vandermondeSup hn K k ≤ C ↔
      ∀ ξ : Fin k → Fin n → ℂ, (∀ j : Fin k, ξ j ∈ K) → ‖vdmDet hn ξ‖ ≤ C := by
  have hpi_ne : (Set.univ.pi fun _ : Fin k ↦ K).Nonempty :=
    ⟨fun _ ↦ hne.some, fun _ _ ↦ hne.some_mem⟩
  constructor
  · intro h ξ hξ
    exact le_trans (norm_vdmDet_le_vandermondeSup hn hK hξ) h
  · intro h
    refine csSup_le (hpi_ne.image _) ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    exact h ξ fun j ↦ hξ j trivial

/-- The $d$-th order transfinite diameter $\delta_d(K) := V_{h_d}^{1 / l_d}$
(Section 2, eq. (7) of `arXiv:2306.00216`). -/
noncomputable def nthTransfiniteDiameter {n : ℕ} (hn : 1 ≤ n) (K : Set (Fin n → ℂ)) (d : ℕ) : ℝ :=
  (vandermondeSup hn K (polySpaceDim n d)) ^ ((1 : ℝ) / (vandermondeTotalDeg n d : ℝ))

lemma nthTransfiniteDiameter_def {n : ℕ} (hn : 1 ≤ n) (K : Set (Fin n → ℂ)) (d : ℕ) :
    nthTransfiniteDiameter hn K d =
      (vandermondeSup hn K (polySpaceDim n d)) ^ ((1 : ℝ) / (vandermondeTotalDeg n d : ℝ)) :=
  rfl

/-- The transfinite diameter $\delta(K) := \limsup_{d \to +\infty} \delta_d(K)$ of a compact
set $K \subset \mathbb{C}^n$ (Section 2, eq. (7) of `arXiv:2306.00216`). -/
noncomputable def transfiniteDiameter {n : ℕ} (hn : 1 ≤ n) (K : Set (Fin n → ℂ)) : ℝ :=
  Filter.limsup (nthTransfiniteDiameter hn K) Filter.atTop

lemma transfiniteDiameter_def {n : ℕ} (hn : 1 ≤ n) (K : Set (Fin n → ℂ)) :
    transfiniteDiameter hn K = Filter.limsup (nthTransfiniteDiameter hn K) Filter.atTop :=
  rfl

end VandermondeAndDiameter

section LejaSequencesAndColumnPoly

/-- A sequence $(\xi_j)_{j \in \mathbb{N}}$ in $K \subset \mathbb{C}^n$ is a **Leja sequence**
for $K$ if $\xi_j \in K$ for all $j$ and for every $N \ge 1$,
$|\V(\xi_0, \dots, \xi_{N-1}, \xi_N)| = \sup_{z \in K} |\V(\xi_0, \dots, \xi_{N-1}, z)|$
(Section 2, eq. (8) of `arXiv:2306.00216`). -/
def IsLejaSequence {n : ℕ} (hn : 1 ≤ n) (K : Set (Fin n → ℂ)) (ξ : ℕ → Fin n → ℂ) : Prop :=
  (∀ j : ℕ, ξ j ∈ K) ∧
    ∀ N : ℕ, 1 ≤ N →
      ‖vdmDet hn (fun j : Fin (N + 1) ↦ ξ j)‖ =
        sSup ((fun z : Fin n → ℂ ↦ ‖vdmDet hn (Fin.snoc (fun j : Fin N ↦ ξ j) z)‖) '' K)

private noncomputable def lejaNext {n : ℕ} (hn : 1 ≤ n) {K : Set (Fin n → ℂ)}
    (hK : IsCompact K) (hne : K.Nonempty) {N : ℕ} (η : Fin N → Fin n → ℂ) : Fin n → ℂ :=
  ((hK.image (continuous_norm_vdmDet_snoc hn η)).sSup_mem (hne.image _)).choose

private lemma lejaNext_mem {n : ℕ} (hn : 1 ≤ n) {K : Set (Fin n → ℂ)}
    (hK : IsCompact K) (hne : K.Nonempty) {N : ℕ} (η : Fin N → Fin n → ℂ) :
    lejaNext hn hK hne η ∈ K :=
  ((hK.image (continuous_norm_vdmDet_snoc hn η)).sSup_mem (hne.image _)).choose_spec.1

private lemma norm_vdmDet_snoc_lejaNext {n : ℕ} (hn : 1 ≤ n) {K : Set (Fin n → ℂ)}
    (hK : IsCompact K) (hne : K.Nonempty) {N : ℕ} (η : Fin N → Fin n → ℂ) :
    ‖vdmDet hn (Fin.snoc η (lejaNext hn hK hne η))‖ =
      sSup ((fun z : Fin n → ℂ ↦ ‖vdmDet hn (Fin.snoc η z)‖) '' K) :=
  ((hK.image (continuous_norm_vdmDet_snoc hn η)).sSup_mem (hne.image _)).choose_spec.2

private noncomputable def lejaSeqAux {n : ℕ} (hn : 1 ≤ n) {K : Set (Fin n → ℂ)}
    (hK : IsCompact K) (hne : K.Nonempty) (z₀ : Fin n → ℂ) :
    (N : ℕ) → Fin (N + 1) → Fin n → ℂ
  | 0 => fun _ ↦ z₀
  | N + 1 =>
    let η := lejaSeqAux hn hK hne z₀ N
    Fin.snoc η (lejaNext hn hK hne η)

private lemma lejaSeqAux_mem {n : ℕ} (hn : 1 ≤ n) {K : Set (Fin n → ℂ)}
    (hK : IsCompact K) (hne : K.Nonempty) {z₀ : Fin n → ℂ} (hz₀ : z₀ ∈ K) (N : ℕ)
    (j : Fin (N + 1)) :
    lejaSeqAux hn hK hne z₀ N j ∈ K := by
  induction N with
  | zero => exact hz₀
  | succ N ih =>
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [lejaSeqAux, Fin.snoc_last]
      exact lejaNext_mem hn hK hne _
    · simp only [lejaSeqAux, Fin.snoc_castSucc]
      exact ih i

private lemma lejaSeqAux_castSucc {n : ℕ} (hn : 1 ≤ n) {K : Set (Fin n → ℂ)}
    (hK : IsCompact K) (hne : K.Nonempty) (z₀ : Fin n → ℂ) (N : ℕ) (j : Fin (N + 1)) :
    lejaSeqAux hn hK hne z₀ (N + 1) (Fin.castSucc j) = lejaSeqAux hn hK hne z₀ N j := by
  simp [lejaSeqAux]

private lemma lejaSeqAux_congr_le {n : ℕ} (hn : 1 ≤ n) {K : Set (Fin n → ℂ)}
    (hK : IsCompact K) (hne : K.Nonempty) (z₀ : Fin n → ℂ) {N M : ℕ} (hNM : N ≤ M)
    (j : Fin (N + 1)) :
    lejaSeqAux hn hK hne z₀ M (Fin.castLE (Nat.succ_le_succ hNM) j) =
      lejaSeqAux hn hK hne z₀ N j := by
  induction hNM with
  | refl => rfl
  | @step M h ih =>
    change lejaSeqAux hn hK hne z₀ (M + 1)
      (Fin.castSucc (Fin.castLE (Nat.succ_le_succ h) j)) = _
    rw [lejaSeqAux_castSucc, ih]

/-- Existence of a generalized Leja sequence starting at any point $z_0 \in K$ for every
compact nonempty set $K \subset \mathbb{C}^n$ (Section 2 of `arXiv:2306.00216`). -/
theorem exists_lejaSequence {n : ℕ} (hn : 1 ≤ n) {K : Set (Fin n → ℂ)}
    (hK : IsCompact K) (hne : K.Nonempty) {z₀ : Fin n → ℂ} (hz₀ : z₀ ∈ K) :
    ∃ ξ : ℕ → Fin n → ℂ, ξ 0 = z₀ ∧ IsLejaSequence hn K ξ := by
  let ξ : ℕ → Fin n → ℂ := fun N ↦ lejaSeqAux hn hK hne z₀ N (Fin.last N)
  refine ⟨ξ, rfl, fun j ↦ lejaSeqAux_mem hn hK hne hz₀ j (Fin.last j), ?_⟩
  intro N hN
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0) with ⟨M, rfl⟩
  have hprefix : (fun j : Fin (M + 1) ↦ ξ j) = lejaSeqAux hn hK hne z₀ M := by
    funext j
    have hle : (j : ℕ) ≤ M := Nat.lt_succ_iff.1 j.2
    have hcast :
        Fin.castLE (Nat.succ_le_succ hle) (Fin.last (j : ℕ)) = j := by
      ext; simp
    have hstep := lejaSeqAux_congr_le hn hK hne z₀ hle (Fin.last (j : ℕ))
    rw [hcast] at hstep
    exact hstep.symm
  have hfull :
      (fun j : Fin (M + 2) ↦ ξ j) =
        Fin.snoc (lejaSeqAux hn hK hne z₀ M)
          (lejaNext hn hK hne (lejaSeqAux hn hK hne z₀ M)) := by
    funext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [ξ, lejaSeqAux]
    · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
      exact congr_fun hprefix i
  rw [hfull, hprefix, norm_vdmDet_snoc_lejaNext]

/-- Unnormalized column-determinant polynomial
$Q_i(z) := \det [e_r(\xi_0), \dots, e_r(\xi_{i-1}), e_r(z)]_{r=0}^i$
in $\mathcal{P}_d(\mathbb{C}^n)$. -/
noncomputable def vdmColDetPoly {n i : ℕ} (hn : 1 ≤ n) (ξ : Fin i → Fin n → ℂ) :
    MvPolynomial (Fin n) ℂ :=
  (Matrix.of fun (r : Fin (i + 1)) (c : Fin (i + 1)) ↦
    Fin.lastCases (basisMonomial hn r)
      (fun j ↦ C (eval (ξ j) (basisMonomial hn r))) c).det

lemma eval_vdmColDetPoly {n i : ℕ} (hn : 1 ≤ n) (ξ : Fin i → Fin n → ℂ) (z : Fin n → ℂ) :
    eval z (vdmColDetPoly hn ξ) = vdmDet hn (Fin.snoc ξ z) := by
  unfold vdmColDetPoly vdmDet
  rw [RingHom.map_det]
  congr 1
  ext r c
  refine Fin.lastCases ?_ (fun j ↦ ?_) c
  · simp [vdmMatrix]
  · simp [vdmMatrix]

lemma vdmColDetPoly_eq_vdmDet_mul_add {n i : ℕ} (hn : 1 ≤ n) (ξ : Fin i → Fin n → ℂ) :
    ∃ c : ℕ → ℂ,
      vdmColDetPoly hn ξ =
        C (vdmDet hn ξ) * basisMonomial hn i +
          ∑ j ∈ Finset.range i, C (c j) * basisMonomial hn j := by
  let A : Matrix (Fin (i + 1)) (Fin (i + 1)) (MvPolynomial (Fin n) ℂ) :=
    Matrix.of fun (r : Fin (i + 1)) (col : Fin (i + 1)) ↦
      Fin.lastCases (basisMonomial hn r)
        (fun j ↦ C (eval (ξ j) (basisMonomial hn r))) col
  let minorDet : Fin (i + 1) → ℂ := fun r ↦
    (Matrix.of fun (u : Fin i) (v : Fin i) ↦
      eval (ξ v) (basisMonomial hn (r.succAbove u))).det
  have hminor : ∀ r : Fin (i + 1),
      (A.submatrix r.succAbove (Fin.last i).succAbove).det = C (minorDet r) := by
    intro r
    have hmat :
        A.submatrix r.succAbove (Fin.last i).succAbove =
          RingHom.mapMatrix C (Matrix.of fun (u : Fin i) (v : Fin i) ↦
            eval (ξ v) (basisMonomial hn (r.succAbove u))) := by
      ext u v
      simp [A, Fin.succAbove_last]
    rw [hmat, ← RingHom.map_det]
  have hlast_minor : minorDet (Fin.last i) = vdmDet hn ξ := by
    unfold minorDet vdmDet vdmMatrix
    congr 1
    ext u v
    simp [Fin.succAbove_last]
  refine ⟨fun j ↦ if hj : j < i then (-1 : ℂ) ^ (j + i) * minorDet (Fin.castSucc ⟨j, hj⟩) else 0,
    ?_⟩
  change A.det = _
  rw [Matrix.det_succ_column A (Fin.last i), Fin.sum_univ_castSucc]
  have hlast_term :
      (-1 : MvPolynomial (Fin n) ℂ) ^ ((Fin.last i : ℕ) + (Fin.last i : ℕ)) *
          A (Fin.last i) (Fin.last i) *
          (A.submatrix (Fin.last i).succAbove (Fin.last i).succAbove).det =
        C (vdmDet hn ξ) * basisMonomial hn i := by
    rw [hminor (Fin.last i), hlast_minor]
    have hpow : (-1 : MvPolynomial (Fin n) ℂ) ^ (i + i) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    simp only [Fin.val_last, hpow, one_mul, A, Matrix.of_apply, Fin.lastCases_last]
    rw [mul_comm]
  rw [hlast_term, add_comm]
  congr 1
  rw [Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  simp only [hj, ↓reduceDIte, Fin.val_castSucc, Fin.val_last, A, Matrix.of_apply,
    Fin.lastCases_last, hminor (Fin.castSucc ⟨j, hj⟩)]
  have hsign :
      (-1 : MvPolynomial (Fin n) ℂ) ^ (j + i) = C ((-1 : ℂ) ^ (j + i)) := by
    simp
  rw [hsign, mul_right_comm, ← map_mul]

/-- Normalized Lagrange/Leja column polynomial
$P_i(\xi) := \V(\xi_0, \dots, \xi_{i-1}, \xi) / \V(\xi_0, \dots, \xi_{i-1}) \in \mathcal{P}^i$
(Proof of Theorem 1 in `arXiv:2306.00216`). -/
noncomputable def vdmColPoly {n i : ℕ} (hn : 1 ≤ n) (ξ : Fin i → Fin n → ℂ) :
    MvPolynomial (Fin n) ℂ :=
  C ((vdmDet hn ξ)⁻¹) * vdmColDetPoly hn ξ

lemma isLeadingMonomialPoly_vdmColPoly {n i : ℕ} (hn : 1 ≤ n) {ξ : Fin i → Fin n → ℂ}
    (hdet : vdmDet hn ξ ≠ 0) :
    IsLeadingMonomialPoly hn i (vdmColPoly hn ξ) := by
  obtain ⟨c, hc⟩ := vdmColDetPoly_eq_vdmDet_mul_add hn ξ
  refine ⟨fun j ↦ (vdmDet hn ξ)⁻¹ * c j, ?_⟩
  simp only [vdmColPoly, hc, mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hdet,
    map_one, one_mul, Finset.mul_sum]

lemma eval_vdmColPoly {n i : ℕ} (hn : 1 ≤ n) (ξ : Fin i → Fin n → ℂ) (z : Fin n → ℂ) :
    eval z (vdmColPoly hn ξ) = vdmDet hn (Fin.snoc ξ z) / vdmDet hn ξ := by
  simp only [vdmColPoly, map_mul, eval_C, eval_vdmColDetPoly, div_eq_inv_mul]

private lemma sSup_image_div_const {α : Type*} (S : Set α) (f : α → ℝ) {c : ℝ}
    (hc : 0 < c) (hne : S.Nonempty) (hbdd : BddAbove (f '' S)) :
    sSup ((fun x ↦ f x / c) '' S) = sSup (f '' S) / c := by
  apply le_antisymm
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact div_le_div_of_nonneg_right (le_csSup hbdd ⟨x, hx, rfl⟩) (le_of_lt hc)
  · rw [div_le_iff₀ hc]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hbdd_div : BddAbove ((fun x ↦ f x / c) '' S) := by
      rcases hbdd with ⟨B, hB⟩
      refine ⟨B / c, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact div_le_div_of_nonneg_right (hB ⟨y, hy, rfl⟩) (le_of_lt hc)
    have hle := le_csSup hbdd_div ⟨x, hx, rfl⟩
    exact (div_le_iff₀ hc).1 hle

private lemma multiFactorial_pos {n : ℕ} (β : Fin n → ℕ) : 1 ≤ Fin.multiFactorial β := by
  rw [Fin.multiFactorial_def]
  exact Finset.one_le_prod fun i _ ↦ Nat.factorial_pos _

/-- Unisolvency of every generalized Leja sequence for a Bernstein set $K \subset \mathbb{C}^n$:
$\V(\xi_0, \dots, \xi_{i-1}) \ne 0$ for all $i \ge 1$ (Proof of Theorem 1 in `arXiv:2306.00216`). -/
theorem IsBernsteinSet.lejaSequence_vdmDet_ne_zero {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Fin n → ℂ)} {M : ℝ} (hK : IsBernsteinSet K M)
    {ξ : ℕ → Fin n → ℂ} (hξ : IsLejaSequence hn K ξ) (i : ℕ) :
    vdmDet hn (fun j : Fin i ↦ ξ j) ≠ 0 := by
  rcases hK with ⟨hK_comp, hK_ne, hM, _, hmarkov⟩
  have hK_markov : IsMarkovSet K M 1 := ⟨hK_comp, hK_ne, hM, zero_lt_one, hmarkov⟩
  induction i with
  | zero => simp
  | succ i ih =>
    by_cases hi0 : i = 0
    · subst hi0; simp
    · let η : Fin i → Fin n → ℂ := fun j ↦ ξ j
      have hP : IsLeadingMonomialPoly hn i (vdmColPoly hn η) :=
        isLeadingMonomialPoly_vdmColPoly hn ih
      have hlem1 := hK_markov.supNormOn_multiPDeriv_le hn i hP
      rw [multiPDeriv_eq_multiFactorial_of_isLeadingMonomialPoly hP,
        supNormOn_C hK_comp hK_ne, Complex.norm_natCast, Real.rpow_one] at hlem1
      have hmfac_ge : (1 : ℝ) ≤ (Fin.multiFactorial (gradedLexIndex hn i) : ℝ) := by
        exact_mod_cast multiFactorial_pos (gradedLexIndex hn i)
      have hfac_pos : (0 : ℝ) < (Fin.multiDegree (gradedLexIndex hn i)).factorial := by
        exact_mod_cast Nat.factorial_pos _
      have hMpow_pos : 0 < M ^ Fin.multiDegree (gradedLexIndex hn i) := pow_pos hM _
      have hsup_pos : 0 < supNormOn K (vdmColPoly hn η) := by
        by_contra hle
        push Not at hle
        have hmul_le :
            M ^ Fin.multiDegree (gradedLexIndex hn i) *
              ((Fin.multiDegree (gradedLexIndex hn i)).factorial : ℝ) *
              supNormOn K (vdmColPoly hn η) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt hMpow_pos) (le_of_lt hfac_pos)) hle
        linarith
      have hleja_i := hξ.2 i (Nat.pos_of_ne_zero hi0)
      have hnorm_pos : 0 < ‖vdmDet hn η‖ := norm_pos_iff.2 ih
      have hsup_eq :
          supNormOn K (vdmColPoly hn η) =
            ‖vdmDet hn (fun j : Fin (i + 1) ↦ ξ j)‖ / ‖vdmDet hn η‖ := by
        rw [supNormOn_def]
        have hfn :
            ((fun z : Fin n → ℂ ↦ ‖eval z (vdmColPoly hn η)‖) '' K) =
              ((fun z : Fin n → ℂ ↦ ‖vdmDet hn (Fin.snoc η z)‖ / ‖vdmDet hn η‖) '' K) := by
          ext y
          simp only [Set.mem_image, eval_vdmColPoly, norm_div]
        rw [hfn, sSup_image_div_const K _ hnorm_pos hK_ne
          (hK_comp.image (continuous_norm_vdmDet_snoc hn η)).bddAbove, ← hleja_i]
      rw [hsup_eq, div_pos_iff_of_pos_right hnorm_pos] at hsup_pos
      exact norm_pos_iff.1 hsup_pos

end LejaSequencesAndColumnPoly

section Theorem1

private lemma succ_mul_vandermondeTotalDeg_eq (n d : ℕ) :
    (n + 1) * vandermondeTotalDeg n d = n * d * polySpaceDim n d := by
  simp only [vandermondeTotalDeg_def, polySpaceDim_def]
  have h1 := Nat.choose_succ_right_eq (n + d) n
  have hsub : n + d - n = d := by omega
  rw [hsub] at h1
  calc
    (n + 1) * (n * (n + d).choose (n + 1)) = n * ((n + d).choose (n + 1) * (n + 1)) := by ring
    _ = n * ((n + d).choose n * d) := by rw [h1]
    _ = n * d * (n + d).choose n := by ring

private lemma polySpaceDim_factorial_le_pow_vandermondeTotalDeg
    {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (polySpaceDim n d).factorial ≤ (2 ^ ((n + 1) ^ 2)) ^ vandermondeTotalDeg n d := by
  have hrel := succ_mul_vandermondeTotalDeg_eq n d
  have hdh_le : d * polySpaceDim n d ≤ (n + 1) * vandermondeTotalDeg n d := by
    have h1 : d * polySpaceDim n d ≤ n * (d * polySpaceDim n d) :=
      Nat.le_mul_of_pos_left _ hn
    linarith
  have hh_le_dh : polySpaceDim n d ≤ d * polySpaceDim n d :=
    Nat.le_mul_of_pos_left _ hd
  have hh_le_pow : polySpaceDim n d ≤ (2 ^ (n + 1)) ^ d := by
    calc
      polySpaceDim n d = Nat.choose (n + d) n := rfl
      _ ≤ 2 ^ (n + d) := @Nat.choose_le_two_pow (n + d) n
      _ ≤ 2 ^ ((n + 1) * d) := by
          refine Nat.pow_le_pow_right (by decide) ?_
          have hn1 : n ≤ n * d := Nat.le_mul_of_pos_right n hd
          linarith
      _ = (2 ^ (n + 1)) ^ d := pow_mul 2 (n + 1) d
  calc
    (polySpaceDim n d).factorial ≤ (polySpaceDim n d) ^ (polySpaceDim n d) :=
      Nat.factorial_le_pow _
    _ ≤ ((2 ^ (n + 1)) ^ d) ^ (polySpaceDim n d) :=
      Nat.pow_le_pow_left hh_le_pow _
    _ = (2 ^ (n + 1)) ^ (d * polySpaceDim n d) :=
      (pow_mul _ _ _).symm
    _ ≤ (2 ^ (n + 1)) ^ ((n + 1) * vandermondeTotalDeg n d) :=
      Nat.pow_le_pow_right Nat.one_le_two_pow hdh_le
    _ = 2 ^ ((n + 1) * ((n + 1) * vandermondeTotalDeg n d)) :=
      (pow_mul _ _ _).symm
    _ = 2 ^ (((n + 1) * (n + 1)) * vandermondeTotalDeg n d) := by
      rw [mul_assoc]
    _ = (2 ^ ((n + 1) ^ 2)) ^ vandermondeTotalDeg n d := by
      rw [sq (n + 1), pow_mul]

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

lemma isBoundedUnder_nthTransfiniteDiameter {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K) (hne : K.Nonempty) :
    IsBoundedUnder (· ≤ ·) Filter.atTop (nthTransfiniteDiameter hn K) := by
  have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hB_ex : ∃ B : ℝ, 1 ≤ B ∧ ∀ z ∈ K, ∀ m : Fin n, ‖z m‖ ≤ B := by
    let f : Fin n → ℝ := fun m ↦ sSup ((fun z : Fin n → ℂ ↦ ‖z m‖) '' K)
    refine ⟨max 1 (Finset.univ.sup' hne_fin f), le_max_left _ _, fun z hz m ↦ ?_⟩
    have hcomp_m : IsCompact ((fun z : Fin n → ℂ ↦ ‖z m‖) '' K) :=
      hK.image (continuous_apply m).norm
    have hle1 : ‖z m‖ ≤ f m :=
      le_csSup hcomp_m.bddAbove ⟨z, hz, rfl⟩
    have hle2 : f m ≤ Finset.univ.sup' hne_fin f :=
      Finset.le_sup' f (Finset.mem_univ m)
    exact le_trans hle1 (le_trans hle2 (le_max_right _ _))
  rcases hB_ex with ⟨B, hB1, hB⟩
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  refine ⟨((2 : ℝ) ^ ((n + 1) ^ 2)) * B, ?_⟩
  rw [Filter.eventually_map, Filter.eventually_atTop]
  refine ⟨1, fun d hd ↦ ?_⟩
  have hld_pos : 0 < vandermondeTotalDeg n d := vandermondeTotalDeg_pos hn hd
  have hld_rpos : (0 : ℝ) < (vandermondeTotalDeg n d : ℝ) := Nat.cast_pos.2 hld_pos
  have hV_le :
      vandermondeSup hn K (polySpaceDim n d) ≤
        (((2 : ℝ) ^ ((n + 1) ^ 2)) * B) ^ vandermondeTotalDeg n d := by
    rw [vandermondeSup_le_iff hn hK hne]
    intro ξ hξ
    rw [vdmDet, Matrix.det_apply]
    calc
      ‖∑ σ : Equiv.Perm (Fin (polySpaceDim n d)),
          Equiv.Perm.sign σ • ∏ i : Fin (polySpaceDim n d), vdmMatrix hn ξ (σ i) i‖
          ≤ ∑ σ : Equiv.Perm (Fin (polySpaceDim n d)),
              ‖Equiv.Perm.sign σ • ∏ i : Fin (polySpaceDim n d), vdmMatrix hn ξ (σ i) i‖ :=
            norm_sum_le _ _
      _ = ∑ σ : Equiv.Perm (Fin (polySpaceDim n d)),
            ∏ i : Fin (polySpaceDim n d), ‖vdmMatrix hn ξ (σ i) i‖ := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign <;>
            simp [hsign, norm_prod]
      _ ≤ ∑ _σ : Equiv.Perm (Fin (polySpaceDim n d)),
            B ^ vandermondeTotalDeg n d := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          have hprod_le :
              ∏ i : Fin (polySpaceDim n d), ‖vdmMatrix hn ξ (σ i) i‖ ≤
                ∏ i : Fin (polySpaceDim n d), B ^ Fin.multiDegree (gradedLexIndex hn (σ i)) := by
            refine finset_prod_le_prod_nonneg _ _ _ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ ?_)
            simp only [vdmMatrix, Matrix.of_apply, eval_basisMonomial, Fin.tupleMonomial_def,
              norm_prod, norm_pow, Fin.multiDegree_def]
            rw [← Finset.prod_pow_eq_pow_sum]
            exact finset_prod_le_prod_nonneg _ _ _ (fun _ _ ↦ by positivity) (fun m _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (hB (ξ i) (hξ i) m) _)
          refine le_trans hprod_le ?_
          rw [Finset.prod_pow_eq_pow_sum]
          have hsum_deg :
              ∑ i : Fin (polySpaceDim n d), Fin.multiDegree (gradedLexIndex hn (σ i)) =
                vandermondeTotalDeg n d := by
            rw [Equiv.sum_comp σ (fun i ↦ Fin.multiDegree (gradedLexIndex hn i)),
              Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ Fin.multiDegree (gradedLexIndex hn i))]
            exact sum_multiDegree_gradedLexIndex_eq hn d
          rw [hsum_deg]
      _ = ((polySpaceDim n d).factorial : ℝ) * B ^ vandermondeTotalDeg n d := by
          simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin]
      _ ≤ (((2 : ℝ) ^ ((n + 1) ^ 2)) ^ vandermondeTotalDeg n d) * B ^ vandermondeTotalDeg n d := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (le_of_lt hBpos) _)
          exact_mod_cast polySpaceDim_factorial_le_pow_vandermondeTotalDeg hn hd
      _ = (((2 : ℝ) ^ ((n + 1) ^ 2)) * B) ^ vandermondeTotalDeg n d := by
          rw [mul_pow]
  rw [nthTransfiniteDiameter_def]
  calc
    (vandermondeSup hn K (polySpaceDim n d)) ^ ((1 : ℝ) / (vandermondeTotalDeg n d : ℝ))
        ≤ ((((2 : ℝ) ^ ((n + 1) ^ 2)) * B) ^ vandermondeTotalDeg n d) ^
            ((1 : ℝ) / (vandermondeTotalDeg n d : ℝ)) :=
          Real.rpow_le_rpow
            (le_trans (norm_nonneg _)
              (norm_vdmDet_le_vandermondeSup hn hK fun _ ↦ hne.some_mem))
            hV_le (one_div_nonneg.2 (le_of_lt hld_rpos))
    _ = ((2 : ℝ) ^ ((n + 1) ^ 2)) * B := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (by positivity) (le_of_lt hBpos)),
            mul_one_div_cancel (ne_of_gt hld_rpos), Real.rpow_one]

/-- Lower bound on the $d$-th order transfinite diameter of a Bernstein set $K \subset \mathbb{C}^n$
of parameter $M$: $\delta_d(K) \ge \frac{1}{n M}$ for every $d \ge 1$
(Proof of Theorem 1 in `arXiv:2306.00216`). -/
theorem IsBernsteinSet.nthTransfiniteDiameter_ge {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Fin n → ℂ)} {M : ℝ} (hK : IsBernsteinSet K M) {d : ℕ} (hd : 1 ≤ d) :
    1 / ((n : ℝ) * M) ≤ nthTransfiniteDiameter hn K d := by
  have hK_orig := hK
  rcases hK with ⟨hK_comp, hK_ne, hM, _, hmarkov⟩
  have hK_markov : IsMarkovSet K M 1 := ⟨hK_comp, hK_ne, hM, zero_lt_one, hmarkov⟩
  obtain ⟨ξ, _, hξ⟩ := exists_lejaSequence hn hK_comp hK_ne hK_ne.some_mem
  have hvdm_prefix :
      ∀ N : ℕ, 1 ≤ N →
        ∏ i ∈ Finset.Ico 1 N, (1 / (((n : ℝ) * M) ^ Fin.multiDegree (gradedLexIndex hn i))) ≤
          ‖vdmDet hn (fun j : Fin N ↦ ξ j)‖ := by
    intro N hN
    induction N with
    | zero => omega
    | succ N ih =>
      by_cases hN0 : N = 0
      · subst hN0; simp
      · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
        let η : Fin N → Fin n → ℂ := fun j ↦ ξ j
        have hdet_ne := hK_orig.lejaSequence_vdmDet_ne_zero hn hξ N
        have hP : IsLeadingMonomialPoly hn N (vdmColPoly hn η) :=
          isLeadingMonomialPoly_vdmColPoly hn hdet_ne
        have hlem1 := hK_markov.supNormOn_multiPDeriv_le hn N hP
        rw [multiPDeriv_eq_multiFactorial_of_isLeadingMonomialPoly hP,
          supNormOn_C hK_comp hK_ne, Complex.norm_natCast, Real.rpow_one] at hlem1
        have hleja_N := hξ.2 N hN1
        have hnorm_pos : 0 < ‖vdmDet hn η‖ := norm_pos_iff.2 hdet_ne
        have hsup_eq :
            supNormOn K (vdmColPoly hn η) =
              ‖vdmDet hn (fun j : Fin (N + 1) ↦ ξ j)‖ / ‖vdmDet hn η‖ := by
          rw [supNormOn_def]
          have hfn :
              ((fun z : Fin n → ℂ ↦ ‖eval z (vdmColPoly hn η)‖) '' K) =
                ((fun z : Fin n → ℂ ↦ ‖vdmDet hn (Fin.snoc η z)‖ / ‖vdmDet hn η‖) '' K) := by
            ext y
            simp only [Set.mem_image, eval_vdmColPoly, norm_div]
          rw [hfn, sSup_image_div_const K _ hnorm_pos hK_ne
            (hK_comp.image (continuous_norm_vdmDet_snoc hn η)).bddAbove, ← hleja_N]
        have hfac_bound :
            ((Fin.multiDegree (gradedLexIndex hn N)).factorial : ℝ) ≤
              (n : ℝ) ^ Fin.multiDegree (gradedLexIndex hn N) *
                (Fin.multiFactorial (gradedLexIndex hn N) : ℝ) := by
          exact_mod_cast factorial_multiDegree_le_pow_mul_multiFactorial (gradedLexIndex hn N)
        have hstep_pos :
            0 < M ^ Fin.multiDegree (gradedLexIndex hn N) *
              ((Fin.multiDegree (gradedLexIndex hn N)).factorial : ℝ) :=
          mul_pos (pow_pos hM _) (Nat.cast_pos.2 (Nat.factorial_pos _))
        have hstep_bound :
            1 / (((n : ℝ) * M) ^ Fin.multiDegree (gradedLexIndex hn N)) ≤
              supNormOn K (vdmColPoly hn η) := by
          have h1 :
              (Fin.multiFactorial (gradedLexIndex hn N) : ℝ) /
                  (M ^ Fin.multiDegree (gradedLexIndex hn N) *
                    ((Fin.multiDegree (gradedLexIndex hn N)).factorial : ℝ)) ≤
                supNormOn K (vdmColPoly hn η) :=
            (div_le_iff₀' hstep_pos).2 hlem1
          have h2 :
              1 / (((n : ℝ) * M) ^ Fin.multiDegree (gradedLexIndex hn N)) ≤
                (Fin.multiFactorial (gradedLexIndex hn N) : ℝ) /
                  (M ^ Fin.multiDegree (gradedLexIndex hn N) *
                    ((Fin.multiDegree (gradedLexIndex hn N)).factorial : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) hstep_pos, one_mul, mul_pow]
            calc
              M ^ Fin.multiDegree (gradedLexIndex hn N) *
                  ((Fin.multiDegree (gradedLexIndex hn N)).factorial : ℝ)
                  ≤ M ^ Fin.multiDegree (gradedLexIndex hn N) *
                      ((n : ℝ) ^ Fin.multiDegree (gradedLexIndex hn N) *
                        (Fin.multiFactorial (gradedLexIndex hn N) : ℝ)) :=
                    mul_le_mul_of_nonneg_left hfac_bound (pow_nonneg (le_of_lt hM) _)
              _ = (Fin.multiFactorial (gradedLexIndex hn N) : ℝ) *
                    ((n : ℝ) ^ Fin.multiDegree (gradedLexIndex hn N) *
                      M ^ Fin.multiDegree (gradedLexIndex hn N)) := by ring
          exact le_trans h2 h1
        rw [Finset.prod_Ico_succ_top hN1, mul_comm]
        have hdet_eq :
            ‖vdmDet hn (fun j : Fin (N + 1) ↦ ξ j)‖ =
              supNormOn K (vdmColPoly hn η) * ‖vdmDet hn η‖ := by
          rw [hsup_eq, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hdet_ne)]
        rw [hdet_eq]
        exact mul_le_mul hstep_bound (ih hN1)
          (Finset.prod_nonneg fun _ _ ↦ by positivity)
          (supNormOn_nonneg hK_comp hK_ne _)
  have hhd_pos : 1 ≤ polySpaceDim n d :=
    Nat.succ_le_of_lt (Nat.choose_pos (Nat.le_add_right n d))
  have hld_pos : 0 < vandermondeTotalDeg n d := vandermondeTotalDeg_pos hn hd
  have hld_rpos : (0 : ℝ) < (vandermondeTotalDeg n d : ℝ) := Nat.cast_pos.2 hld_pos
  have hprod_eq :
      ∏ i ∈ Finset.Ico 1 (polySpaceDim n d),
          (1 / (((n : ℝ) * M) ^ Fin.multiDegree (gradedLexIndex hn i))) =
        (1 / ((n : ℝ) * M)) ^ vandermondeTotalDeg n d := by
    simp only [one_div, ← inv_pow, Finset.prod_pow_eq_pow_sum]
    congr 1
    have hsum0 :
        ∑ i ∈ Finset.range (polySpaceDim n d), Fin.multiDegree (gradedLexIndex hn i) =
          Fin.multiDegree (gradedLexIndex hn 0) +
            ∑ i ∈ Finset.Ico 1 (polySpaceDim n d), Fin.multiDegree (gradedLexIndex hn i) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hhd_pos]
    rw [sum_multiDegree_gradedLexIndex_eq hn d, gradedLexIndex_zero,
      Fin.multiDegree_zero, zero_add] at hsum0
    exact hsum0.symm
  have hV_ge :
      (1 / ((n : ℝ) * M)) ^ vandermondeTotalDeg n d ≤
        vandermondeSup hn K (polySpaceDim n d) := by
    rw [← hprod_eq]
    exact le_trans (hvdm_prefix (polySpaceDim n d) hhd_pos)
      (norm_vdmDet_le_vandermondeSup hn hK_comp fun j ↦ hξ.1 j)
  rw [nthTransfiniteDiameter_def]
  calc
    1 / ((n : ℝ) * M) =
        ((1 / ((n : ℝ) * M)) ^ vandermondeTotalDeg n d) ^
          ((1 : ℝ) / (vandermondeTotalDeg n d : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel (ne_of_gt hld_rpos), Real.rpow_one]
    _ ≤ (vandermondeSup hn K (polySpaceDim n d)) ^
          ((1 : ℝ) / (vandermondeTotalDeg n d : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hV_ge (one_div_nonneg.2 (le_of_lt hld_rpos))

/-- **Theorem 1 (`\label{thm1}`, `\eqref{equ3}`)** of `arXiv:2306.00216`: if
$K \subset \mathbb{C}^n$ ($n \ge 1$) is a Bernstein set of parameter $M > 0$, then its transfinite
diameter satisfies
$$\delta(K) \ge \frac{1}{n M}.$$ -/
theorem IsBernsteinSet.transfiniteDiameter_ge {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Fin n → ℂ)} {M : ℝ} (hK : IsBernsteinSet K M) :
    1 / ((n : ℝ) * M) ≤ transfiniteDiameter hn K := by
  rw [transfiniteDiameter_def]
  refine Filter.le_limsup_of_frequently_le ?_
    (isBoundedUnder_nthTransfiniteDiameter hn hK.1 hK.2.1)
  exact (Filter.eventually_atTop.2 ⟨1, fun _ hd ↦ hK.nthTransfiniteDiameter_ge hn hd⟩).frequently

private lemma gradedLexRank_oneDim (i : ℕ) :
    gradedLexRank (fun _ : Fin 1 ↦ i) = i := by
  rw [gradedLexRank_def]
  have heq :
      gradedLexBelow (fun _ : Fin 1 ↦ i) =
        (Finset.range i).image (fun r : ℕ ↦ fun _ : Fin 1 ↦ r) := by
    ext β
    simp only [mem_gradedLexBelow_iff, Finset.mem_image, Finset.mem_range,
      Fin.gradedLexLt_def, Fin.multiDegree_def, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton]
    constructor
    · rintro (hlt | ⟨heq0, hlex⟩)
      · exact ⟨β 0, hlt, funext fun a ↦ by rw [Subsingleton.elim a (0 : Fin 1)]⟩
      · exfalso
        have hβ : β = fun _ : Fin 1 ↦ i := funext fun a ↦ by
          rw [Subsingleton.elim a (0 : Fin 1)]; exact heq0
        subst hβ
        exact lt_irrefl _ hlex
    · rintro ⟨r, hr, rfl⟩
      exact Or.inl hr
  rw [heq, Finset.card_image_of_injective _ (fun r₁ r₂ h ↦ congr_fun h 0), Finset.card_range]

private lemma gradedLexIndex_oneDim (i : ℕ) :
    gradedLexIndex (le_refl 1) i = fun _ : Fin 1 ↦ i := by
  conv_lhs => rw [← gradedLexRank_oneDim i]
  exact gradedLexIndex_gradedLexRank (le_refl 1) _

private lemma sum_Ico_one_id (m : ℕ) :
    ∑ i ∈ Finset.Ico 1 (m + 1), i = m * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih]
    have hmul : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by omega)]

/-- One-dimensional Leja-point Vandermonde lower bound used in Theorem 2: if $K \subset \mathbb{C}$
is a Bernstein set of parameter $M > 0$, then there exists a sequence $(\zeta_a)_{a \in \mathbb{N}}$
in $K$ with $|\V^{(1)}(\zeta_0, \dots, \zeta_m)| \ge (1 / M)^{m (m + 1) / 2}$ for all $m$. -/
theorem IsBernsteinSet.exists_oneDim_vdmDet_ge {K : Set ℂ} {M : ℝ}
    (hK : IsBernsteinSet (Set.univ.pi fun _ : Fin 1 ↦ K) M) :
    ∃ ζ : ℕ → ℂ, (∀ a : ℕ, ζ a ∈ K) ∧
      ∀ m : ℕ, (1 / M) ^ (m * (m + 1) / 2) ≤
        ‖vdmDet (le_refl 1) (fun r : Fin (m + 1) ↦ fun _ : Fin 1 ↦ ζ r)‖ := by
  have hK_orig := hK
  rcases hK with ⟨hK_comp, hK_ne, hM, _, hmarkov⟩
  have hK_markov : IsMarkovSet (Set.univ.pi fun _ : Fin 1 ↦ K) M 1 :=
    ⟨hK_comp, hK_ne, hM, zero_lt_one, hmarkov⟩
  obtain ⟨ξ, _, hξ⟩ := exists_lejaSequence (le_refl 1) hK_comp hK_ne hK_ne.some_mem
  refine ⟨fun a ↦ ξ a 0, fun a ↦ hξ.1 a 0 trivial, fun m ↦ ?_⟩
  have hprefix :
      ∀ N : ℕ, 1 ≤ N →
        ∏ i ∈ Finset.Ico 1 N, (1 / M) ^ i ≤
          ‖vdmDet (le_refl 1) (fun j : Fin N ↦ fun _ : Fin 1 ↦ ξ j 0)‖ := by
    intro N hN
    induction N with
    | zero => omega
    | succ N ih =>
      by_cases hN0 : N = 0
      · subst hN0; simp
      · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
        let η : Fin N → Fin 1 → ℂ := fun j ↦ ξ j
        have hdet_ne := hK_orig.lejaSequence_vdmDet_ne_zero (le_refl 1) hξ N
        have hP : IsLeadingMonomialPoly (le_refl 1) N (vdmColPoly (le_refl 1) η) :=
          isLeadingMonomialPoly_vdmColPoly (le_refl 1) hdet_ne
        have hlem1 := hK_markov.supNormOn_multiPDeriv_le (le_refl 1) N hP
        rw [multiPDeriv_eq_multiFactorial_of_isLeadingMonomialPoly hP,
          supNormOn_C hK_comp hK_ne, Complex.norm_natCast, Real.rpow_one,
          gradedLexIndex_oneDim, Fin.multiDegree_def, Fin.multiFactorial_def] at hlem1
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          Finset.prod_singleton] at hlem1
        have hleja_N := hξ.2 N hN1
        have hnorm_pos : 0 < ‖vdmDet (le_refl 1) η‖ := norm_pos_iff.2 hdet_ne
        have hsup_eq :
            supNormOn (Set.univ.pi fun _ : Fin 1 ↦ K) (vdmColPoly (le_refl 1) η) =
              ‖vdmDet (le_refl 1) (fun j : Fin (N + 1) ↦ ξ j)‖ / ‖vdmDet (le_refl 1) η‖ := by
          rw [supNormOn_def]
          have hfn :
              ((fun z : Fin 1 → ℂ ↦ ‖eval z (vdmColPoly (le_refl 1) η)‖) ''
                Set.univ.pi fun _ : Fin 1 ↦ K) =
                ((fun z : Fin 1 → ℂ ↦
                  ‖vdmDet (le_refl 1) (Fin.snoc η z)‖ / ‖vdmDet (le_refl 1) η‖) ''
                  Set.univ.pi fun _ : Fin 1 ↦ K) := by
            ext y
            simp only [Set.mem_image, eval_vdmColPoly, norm_div]
          rw [hfn, sSup_image_div_const _ _ hnorm_pos hK_ne
            (hK_comp.image (continuous_norm_vdmDet_snoc (le_refl 1) η)).bddAbove, ← hleja_N]
        have hstep_pos : 0 < M ^ N * (N.factorial : ℝ) :=
          mul_pos (pow_pos hM N) (Nat.cast_pos.2 (Nat.factorial_pos N))
        have hstep_bound :
            (1 / M) ^ N ≤
              supNormOn (Set.univ.pi fun _ : Fin 1 ↦ K) (vdmColPoly (le_refl 1) η) := by
          have h1 :
              (N.factorial : ℝ) / (M ^ N * (N.factorial : ℝ)) ≤
                supNormOn (Set.univ.pi fun _ : Fin 1 ↦ K) (vdmColPoly (le_refl 1) η) :=
            (div_le_iff₀' hstep_pos).2 hlem1
          have h2 : (1 / M) ^ N = (N.factorial : ℝ) / (M ^ N * (N.factorial : ℝ)) := by
            have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero N)
            have hM_ne : M ^ N ≠ 0 := pow_ne_zero N (ne_of_gt hM)
            field_simp [hfac_ne, hM_ne]
            rw [← mul_pow, one_div_mul_cancel (ne_of_gt hM), one_pow]
          rwa [h2]
        have hfn_eq :
            (fun j : Fin (N + 1) ↦ fun _ : Fin 1 ↦ ξ j 0) = (fun j : Fin (N + 1) ↦ ξ j) := by
          ext j a
          rw [Subsingleton.elim a (0 : Fin 1)]
        have hη_eq :
            (fun j : Fin N ↦ fun _ : Fin 1 ↦ ξ j 0) = η := by
          ext j a
          rw [Subsingleton.elim a (0 : Fin 1)]
        have ih' := ih hN1
        rw [hη_eq] at ih'
        rw [Finset.prod_Ico_succ_top hN1, mul_comm, hfn_eq]
        have hdet_eq :
            ‖vdmDet (le_refl 1) (fun j : Fin (N + 1) ↦ ξ j)‖ =
              supNormOn (Set.univ.pi fun _ : Fin 1 ↦ K) (vdmColPoly (le_refl 1) η) *
                ‖vdmDet (le_refl 1) η‖ := by
          rw [hsup_eq, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hdet_ne)]
        rw [hdet_eq]
        exact mul_le_mul hstep_bound ih'
          (Finset.prod_nonneg fun _ _ ↦ by positivity)
          (supNormOn_nonneg hK_comp hK_ne _)
  have hprod : ∏ i ∈ Finset.Ico 1 (m + 1), (1 / M) ^ i = (1 / M) ^ (m * (m + 1) / 2) := by
    rw [Finset.prod_pow_eq_pow_sum, sum_Ico_one_id]
  rw [← hprod]
  exact hprefix (m + 1) (Nat.succ_pos m)

end Theorem1

end Papers.arxiv_2306_00216
