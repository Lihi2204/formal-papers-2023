module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayaz Ahmed, P. Ramadevi, Shoaib Akhtar,
   "Quantum $3j$-symbols for $U_q(\mathfrak{sl}_3)$", arXiv:2304.01738,
   https://arxiv.org/abs/2304.01738. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2304_01738.UqSl3ClebschGordan

/-!
# Inner-Shell Gram--Schmidt Orthonormalization and Conjugation Symmetry for $U_q(\mathfrak{sl}_3)$

This module formalizes the Gram--Schmidt orthonormalization of degenerate inner-shell states
(`\label{gmproc}`, Eq. (34)) and conjugation symmetry (Eq. (35)) of $U_q(\mathfrak{sl}_3)$ quantum
Clebsch--Gordan (q-CG) coefficients in Subsection 3.1 of Ayaz Ahmed,
P. Ramadevi, and Shoaib Akhtar, *Quantum $3j$-symbols for $U_q(\mathfrak{sl}_3)$*
(`arXiv:2304.01738`), connecting explicitly to `EuclideanSpace ℂ ι` and
`InnerProductSpace.gramSchmidtNormed`.

## Main declarations

- `Papers.arxiv_2304_01738.stateInnerProd`,
  `Papers.arxiv_2304_01738.stateInnerProd_eq_euclideanSpace_inner`,
  `Papers.arxiv_2304_01738.gramSchmidtOrthoVec`,
  `Papers.arxiv_2304_01738.gramSchmidtOrthonormalVec`,
  `Papers.arxiv_2304_01738.gramSchmidtOrthoVec_eq_gramSchmidt`,
  `Papers.arxiv_2304_01738.gramSchmidtOrthonormalVec_eq_gramSchmidtNormed`,
  `Papers.arxiv_2304_01738.gramSchmidtOrthonormalSeq`,
  `Papers.arxiv_2304_01738.gramSchmidtOrthonormalSeq_orthonormal`,
  `Papers.arxiv_2304_01738.gramSchmidt_orthogonal_and_normalized`: inner-shell Gram--Schmidt
  orthonormalization (`\label{gmproc}`, Eq. (34)).
- `Papers.arxiv_2304_01738.InnerShellBasisIdx`,
  `Papers.arxiv_2304_01738.uqSl3Alpha3InnerVec`,
  `Papers.arxiv_2304_01738.uqSl3BlackInnerVec`,
  `Papers.arxiv_2304_01738.uqSl3InnerShellOrthoQCG`,
  `Papers.arxiv_2304_01738.uqSl3InnerShellOrthoQCG_ortho_and_norm`: orthonormalized inner-shell
  q-CG vectors ($l_1 = l_2 = l_3 = l \neq 0$).
- `Papers.arxiv_2304_01738.uqSl3ConjugateQCG_eq`,
  `Papers.arxiv_2304_01738.uqSl3DualBlackQCG`,
  `Papers.arxiv_2304_01738.uqSl3BlackQCG_conjugate_symm`,
  `Papers.arxiv_2304_01738.uqSl3DualAlpha3QCG`,
  `Papers.arxiv_2304_01738.uqSl3Alpha3QCG_conjugate_symm`: conjugation symmetry
  $(n, m) \leftrightarrow (m, n)$, $\boldsymbol{\mu}_1 \leftrightarrow \boldsymbol{\mu}_2$,
  $\boldsymbol{\alpha}_1 \leftrightarrow \boldsymbol{\alpha}_2$ for both outer-shell
  (black-dotted, Eqs. (31)--(32)) and $\boldsymbol{\alpha}_3$-lowered (Eq. (33)) q-CG
  coefficients (Eq. (35)).

## Source correspondence

- `main.tex`:
  - Eq. (34) (`\label{gmproc}`, line 514): `gramSchmidtOrthoVec`, `gramSchmidtOrthonormalVec`,
    `gramSchmidt_orthogonal_and_normalized`, `uqSl3InnerShellOrthoQCG`,
    `uqSl3InnerShellOrthoQCG_ortho_and_norm`
  - Eq. (35) (lines 524--535): `uqSl3ConjugateQCG_eq`, `uqSl3DualBlackQCG`,
    `uqSl3BlackQCG_conjugate_symm`, `uqSl3DualAlpha3QCG`, `uqSl3Alpha3QCG_conjugate_symm`

## Formalization notes

- Eq. (34) (`\label{gmproc}`, line 514): `gramSchmidtOrthoVec` normalizes the projection term by
  `stateInnerProd u u` (matching `InnerProductSpace.gramSchmidt`), and
  `gramSchmidtOrthonormalVec` normalizes `vPerp` by the complex Hermitian norm
  `(Real.sqrt (stateInnerProd vPerp vPerp).re : ℂ)⁻¹`. The inner-shell input vectors
  `uqSl3BlackInnerVec` and `uqSl3Alpha3InnerVec` use the repaired definitions of
  `uqSl3BlackQCG` and `uqSl3HighestWeightQCG`; see `Papers/arxiv_2304_01738/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2304_01738

open Finset

/-! ### Gram--Schmidt orthonormalization (`\label{gmproc}`, Eq. (34)) -/

/-- Complex Hermitian inner product $\langle u, v \rangle = \sum_{i \in \iota} \overline{u_i}\, v_i$
on finite basis-indexed state coefficient vectors $u, v : \iota \to \mathbb{C}$. -/
def stateInnerProd {ι : Type*} [Fintype ι] (u v : ι → ℂ) : ℂ :=
  ∑ i : ι, starRingEnd ℂ (u i) * v i

/-- Definitional unfolding of `stateInnerProd`. -/
theorem stateInnerProd_def {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    stateInnerProd u v = ∑ i : ι, starRingEnd ℂ (u i) * v i := by rfl

/-- Gram--Schmidt orthogonalized second state vector (`Eq. (34)`):
$$v_{\perp} = v - \frac{\langle u, v \rangle}{\langle u, u \rangle} u$$
orthogonal to the first state $u$. -/
noncomputable def gramSchmidtOrthoVec {ι : Type*} [Fintype ι] (u v : ι → ℂ) (i : ι) : ℂ :=
  v i - (stateInnerProd u v / stateInnerProd u u) * u i

/-- Definitional unfolding of `gramSchmidtOrthoVec`. -/
theorem gramSchmidtOrthoVec_def {ι : Type*} [Fintype ι] (u v : ι → ℂ) (i : ι) :
    gramSchmidtOrthoVec u v i = v i - (stateInnerProd u v / stateInnerProd u u) * u i := by rfl

/-- Normalization constant $\mathcal{N} = (\langle v_\perp, v_\perp \rangle)^{-1/2}$ (`Eq.
(34)`) and orthonormalized coefficient vector $e_2 = \mathcal{N} v_\perp$. -/
noncomputable def gramSchmidtOrthonormalVec {ι : Type*} [Fintype ι] (u v : ι → ℂ)
    (i : ι) : ℂ :=
  let vPerp := gramSchmidtOrthoVec u v
  ((Real.sqrt (stateInnerProd vPerp vPerp).re : ℝ) : ℂ)⁻¹ * vPerp i

/-- Definitional unfolding of `gramSchmidtOrthonormalVec`. -/
theorem gramSchmidtOrthonormalVec_def {ι : Type*} [Fintype ι] (u v : ι → ℂ) (i : ι) :
    gramSchmidtOrthonormalVec u v i =
      let vPerp := gramSchmidtOrthoVec u v
      ((Real.sqrt (stateInnerProd vPerp vPerp).re : ℝ) : ℂ)⁻¹ * vPerp i := by rfl

private lemma stateInnerProd_self_eq_ofReal_re {ι : Type*} [Fintype ι] (w : ι → ℂ) :
    stateInnerProd w w = ((stateInnerProd w w).re : ℂ) := by
  have hreal : stateInnerProd w w = ((∑ i : ι, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [stateInnerProd, Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]
  rw [hreal, Complex.ofReal_re]

/-- **Gram--Schmidt orthogonality and normalization** (`Eq. (34)`):
whenever $u \neq 0$ and $v$ is not a complex scalar multiple of $u$
($\mathrm{Re}\langle v_\perp, v_\perp \rangle > 0$), the resulting state
$e_2 = \mathcal{N}(v - \frac{\langle u, v \rangle}{\langle u, u \rangle} u)$
satisfies $\langle u, e_2 \rangle = 0$ and $\langle e_2, e_2 \rangle = 1$. -/
theorem gramSchmidt_orthogonal_and_normalized {ι : Type*} [Fintype ι] (u v : ι → ℂ)
    (hu : stateInnerProd u u ≠ 0)
    (hvPerp : 0 < (stateInnerProd (gramSchmidtOrthoVec u v) (gramSchmidtOrthoVec u v)).re) :
    stateInnerProd u (gramSchmidtOrthonormalVec u v) = 0 ∧
    stateInnerProd (gramSchmidtOrthonormalVec u v) (gramSchmidtOrthonormalVec u v) = 1 := by
  have horth_raw : stateInnerProd u (gramSchmidtOrthoVec u v) = 0 := by
    have hexpand : ∑ i : ι, starRingEnd ℂ (u i) *
          (v i - (stateInnerProd u v / stateInnerProd u u) * u i) =
        (∑ i : ι, starRingEnd ℂ (u i) * v i) -
          (stateInnerProd u v / stateInnerProd u u) * ∑ i : ι, starRingEnd ℂ (u i) * u i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    calc stateInnerProd u (gramSchmidtOrthoVec u v)
        = ∑ i : ι, starRingEnd ℂ (u i) *
            (v i - (stateInnerProd u v / stateInnerProd u u) * u i) := rfl
      _ = (∑ i : ι, starRingEnd ℂ (u i) * v i) -
            (stateInnerProd u v / stateInnerProd u u) * ∑ i : ι, starRingEnd ℂ (u i) * u i :=
          hexpand
      _ = stateInnerProd u v - (stateInnerProd u v / stateInnerProd u u) * stateInnerProd u u := rfl
      _ = 0 := by rw [div_mul_cancel₀ _ hu, sub_self]
  refine ⟨?_, ?_⟩
  · set c : ℂ := ((Real.sqrt (stateInnerProd (gramSchmidtOrthoVec u v)
        (gramSchmidtOrthoVec u v)).re : ℝ) : ℂ)⁻¹
    have hfactor : ∑ i : ι, starRingEnd ℂ (u i) * (c * gramSchmidtOrthoVec u v i) =
        c * stateInnerProd u (gramSchmidtOrthoVec u v) := by
      rw [stateInnerProd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    calc stateInnerProd u (gramSchmidtOrthonormalVec u v)
        = ∑ i : ι, starRingEnd ℂ (u i) * (c * gramSchmidtOrthoVec u v i) := rfl
      _ = c * stateInnerProd u (gramSchmidtOrthoVec u v) := hfactor
      _ = 0 := by rw [horth_raw, mul_zero]
  · set nv : ℝ := Real.sqrt (stateInnerProd (gramSchmidtOrthoVec u v)
        (gramSchmidtOrthoVec u v)).re
    have hconj : starRingEnd ℂ ((nv : ℂ)⁻¹) = (nv : ℂ)⁻¹ := by
      rw [map_inv₀, Complex.conj_ofReal]
    have hfactor : ∑ i : ι, starRingEnd ℂ ((nv : ℂ)⁻¹ * gramSchmidtOrthoVec u v i) *
          ((nv : ℂ)⁻¹ * gramSchmidtOrthoVec u v i) =
        (((nv * nv)⁻¹ : ℝ) : ℂ) *
          stateInnerProd (gramSchmidtOrthoVec u v) (gramSchmidtOrthoVec u v) := by
      rw [stateInnerProd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, hconj]
      push_cast
      ring
    calc stateInnerProd (gramSchmidtOrthonormalVec u v) (gramSchmidtOrthonormalVec u v)
        = ∑ i : ι, starRingEnd ℂ ((nv : ℂ)⁻¹ * gramSchmidtOrthoVec u v i) *
            ((nv : ℂ)⁻¹ * gramSchmidtOrthoVec u v i) := rfl
      _ = (((nv * nv)⁻¹ : ℝ) : ℂ) *
            stateInnerProd (gramSchmidtOrthoVec u v) (gramSchmidtOrthoVec u v) := hfactor
      _ = (((nv * nv)⁻¹ : ℝ) : ℂ) *
            (((stateInnerProd (gramSchmidtOrthoVec u v)
              (gramSchmidtOrthoVec u v)).re : ℝ) : ℂ) := by
          congr 1
          exact stateInnerProd_self_eq_ofReal_re (gramSchmidtOrthoVec u v)
      _ = (((nv * nv)⁻¹ * (stateInnerProd (gramSchmidtOrthoVec u v)
            (gramSchmidtOrthoVec u v)).re : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]
      _ = 1 := by
          rw [Real.mul_self_sqrt hvPerp.le, inv_mul_cancel₀ hvPerp.ne', Complex.ofReal_one]

/-- `stateInnerProd u v` agrees with the canonical Mathlib Hermitian inner product on
`EuclideanSpace ℂ ι`. -/
theorem stateInnerProd_eq_euclideanSpace_inner {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    stateInnerProd u v =
      @inner ℂ (EuclideanSpace ℂ ι) _ (WithLp.toLp 2 u) (WithLp.toLp 2 v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  dsimp only [dotProduct, stateInnerProd]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [starRingEnd_apply, mul_comm]
  rfl

/-- `gramSchmidtOrthoVec u v` matches Mathlib's `InnerProductSpace.gramSchmidt ℂ` applied to
`![WithLp.toLp 2 u, WithLp.toLp 2 v]` at index `1 : Fin 2`. -/
theorem gramSchmidtOrthoVec_eq_gramSchmidt {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    WithLp.toLp 2 (gramSchmidtOrthoVec u v) =
      InnerProductSpace.gramSchmidt ℂ ![WithLp.toLp 2 u, WithLp.toLp 2 v] 1 := by
  have hdef := InnerProductSpace.gramSchmidt_def'' ℂ ![WithLp.toLp 2 u, WithLp.toLp 2 v] 1
  have hbot : InnerProductSpace.gramSchmidt ℂ ![WithLp.toLp 2 u, WithLp.toLp 2 v] 0 =
      WithLp.toLp 2 u := by
    rw [show (0 : Fin 2) = ⊥ from rfl, InnerProductSpace.gramSchmidt_bot]
    rfl
  have hIio : Finset.Iio (1 : Fin 2) = {0} := by decide
  rw [hIio, Finset.sum_singleton, hbot] at hdef
  have hgram :
      InnerProductSpace.gramSchmidt ℂ ![WithLp.toLp 2 u, WithLp.toLp 2 v] 1 =
        WithLp.toLp 2 v -
          (@inner ℂ (EuclideanSpace ℂ ι) _ (WithLp.toLp 2 u) (WithLp.toLp 2 v) /
            (‖WithLp.toLp 2 u‖ : ℂ) ^ 2) • WithLp.toLp 2 u := by
    exact eq_sub_of_add_eq hdef.symm
  have hnorm_sq : (‖WithLp.toLp 2 u‖ : ℂ) ^ 2 = stateInnerProd u u := by
    have hsq := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 u)).symm
    rw [← stateInnerProd_eq_euclideanSpace_inner] at hsq
    exact hsq
  rw [hgram, ← stateInnerProd_eq_euclideanSpace_inner, hnorm_sq]
  apply WithLp.ofLp_injective
  ext i
  rfl

/-- `gramSchmidtOrthonormalVec u v` matches Mathlib's `InnerProductSpace.gramSchmidtNormed ℂ`
applied to `![WithLp.toLp 2 u, WithLp.toLp 2 v]` at index `1 : Fin 2`. -/
theorem gramSchmidtOrthonormalVec_eq_gramSchmidtNormed {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    WithLp.toLp 2 (gramSchmidtOrthonormalVec u v) =
      InnerProductSpace.gramSchmidtNormed ℂ ![WithLp.toLp 2 u, WithLp.toLp 2 v] 1 := by
  dsimp only [InnerProductSpace.gramSchmidtNormed]
  rw [← gramSchmidtOrthoVec_eq_gramSchmidt u v]
  set w := gramSchmidtOrthoVec u v
  have hre : ‖WithLp.toLp 2 w‖ ^ 2 = (stateInnerProd w w).re := by
    have hsq := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 w)).symm
    have hre_sq : (‖WithLp.toLp 2 w‖ ^ 2 : ℝ) =
        (@inner ℂ (EuclideanSpace ℂ ι) _ (WithLp.toLp 2 w) (WithLp.toLp 2 w)).re := by
      exact_mod_cast congrArg Complex.re hsq
    rw [← stateInnerProd_eq_euclideanSpace_inner] at hre_sq
    exact hre_sq
  have hnorm : ‖WithLp.toLp 2 w‖ = Real.sqrt (stateInnerProd w w).re := by
    rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 w)), hre]
  rw [hnorm]
  apply WithLp.ofLp_injective
  ext i
  rfl

/-- Canonical Gram--Schmidt orthonormalization of an arbitrary $k$-tuple of inner-shell weight
states `v : Fin k → (ι → ℂ)` (`\label{gmproc}`, `main.tex`, lines 509--541), delegating directly
to `InnerProductSpace.gramSchmidtNormed ℂ` on `EuclideanSpace ℂ ι`. -/
noncomputable def gramSchmidtOrthonormalSeq {ι : Type*} [Fintype ι] {k : ℕ}
    (v : Fin k → (ι → ℂ)) (j : Fin k) (i : ι) : ℂ :=
  (InnerProductSpace.gramSchmidtNormed ℂ (fun m ↦ WithLp.toLp 2 (v m)) j).ofLp i

/-- For any linearly independent $k$-tuple of inner-shell state vectors `v : Fin k → (ι → ℂ)`,
`gramSchmidtOrthonormalSeq v` is orthonormal under `stateInnerProd`:
$\langle e_a, e_b \rangle = \delta_{a, b}$. -/
theorem gramSchmidtOrthonormalSeq_orthonormal {ι : Type*} [Fintype ι] {k : ℕ}
    {v : Fin k → (ι → ℂ)}
    (hli : LinearIndependent ℂ (fun m ↦ WithLp.toLp 2 (v m) : Fin k → EuclideanSpace ℂ ι))
    (a b : Fin k) :
    stateInnerProd (gramSchmidtOrthonormalSeq v a) (gramSchmidtOrthonormalSeq v b) =
      if a = b then 1 else 0 := by
  have hortho := InnerProductSpace.gramSchmidtNormed_orthonormal (𝕜 := ℂ) hli
  have hvec : ∀ j : Fin k, WithLp.toLp 2 (gramSchmidtOrthonormalSeq v j) =
      InnerProductSpace.gramSchmidtNormed ℂ (fun m ↦ WithLp.toLp 2 (v m)) j := fun _ ↦ rfl
  rw [stateInnerProd_eq_euclideanSpace_inner, hvec a, hvec b]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have h1 := hortho.1 a
    have hsq := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
      (InnerProductSpace.gramSchmidtNormed ℂ (fun m ↦ WithLp.toLp 2 (v m)) a)).symm
    rw [h1, RCLike.ofReal_one, one_pow] at hsq
    exact hsq.symm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    exact hortho.inner_eq_zero hab

/-- Index type `Fin (n1 + 1) × Fin (n1 + 1) × Fin (n2 + 1) × Fin (n2 + 1)` parameterizing the
lowered weight shifts $(A_1, B_1, A_2, B_2)$ in $(n_1, 0) \otimes (n_2, 0)$. -/
abbrev InnerShellBasisIdx (n1 n2 : ℕ) :=
  Fin (n1 + 1) × Fin (n1 + 1) × Fin (n2 + 1) × Fin (n2 + 1)

/-- First (un-orthogonalized $\boldsymbol{\alpha}_3$-lowered) complex inner-shell coefficient vector
at weight $\boldsymbol{\Lambda}^{(s)} - l\boldsymbol{\alpha}_3$ (`Eq. (33)`). -/
noncomputable def uqSl3Alpha3InnerVec (q s : ℂ) (n1 n2 sIdx l : ℕ)
    (idx : InnerShellBasisIdx n1 n2) : ℂ :=
  uqSl3Alpha3QCG q s n1 n2 sIdx l idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val

/-- Definitional unfolding of `uqSl3Alpha3InnerVec`. -/
theorem uqSl3Alpha3InnerVec_def (q s : ℂ) (n1 n2 sIdx l : ℕ)
    (idx : InnerShellBasisIdx n1 n2) :
    uqSl3Alpha3InnerVec q s n1 n2 sIdx l idx =
      uqSl3Alpha3QCG q s n1 n2 sIdx l idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val := by rfl

/-- Second (black-dotted $l_1 = l_2 = l$) complex inner-shell coefficient vector at weight
$\boldsymbol{\Lambda}^{(s)} - l\boldsymbol{\alpha}_3$ (`Eqs. (31)--(32)`). -/
noncomputable def uqSl3BlackInnerVec (q s : ℂ) (n1 n2 sIdx l : ℕ)
    (idx : InnerShellBasisIdx n1 n2) : ℂ :=
  uqSl3BlackQCG q s n1 n2 sIdx l l idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val

/-- Definitional unfolding of `uqSl3BlackInnerVec`. -/
theorem uqSl3BlackInnerVec_def (q s : ℂ) (n1 n2 sIdx l : ℕ)
    (idx : InnerShellBasisIdx n1 n2) :
    uqSl3BlackInnerVec q s n1 n2 sIdx l idx =
      uqSl3BlackQCG q s n1 n2 sIdx l l idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val := by rfl

/-- **Gram--Schmidt orthonormalized second inner-shell $U_q(\mathfrak{sl}_3)$ q-CG coefficient**
(`Eq. (34)`) for inner-shell multiplicity states ($l_1 = l_2 = l_3 = l \neq 0$)
at weight $\boldsymbol{\Lambda}^{(s)} - l\boldsymbol{\alpha}_3$. -/
noncomputable def uqSl3InnerShellOrthoQCG (q s : ℂ) (n1 n2 sIdx l A1 B1 A2 B2 : ℕ) : ℂ :=
  if h : A1 ≤ n1 ∧ B1 ≤ n1 ∧ A2 ≤ n2 ∧ B2 ≤ n2 then
    gramSchmidtOrthonormalVec (uqSl3Alpha3InnerVec q s n1 n2 sIdx l)
      (uqSl3BlackInnerVec q s n1 n2 sIdx l)
      (⟨A1, Nat.lt_succ_of_le h.1⟩, ⟨B1, Nat.lt_succ_of_le h.2.1⟩,
        ⟨A2, Nat.lt_succ_of_le h.2.2.1⟩, ⟨B2, Nat.lt_succ_of_le h.2.2.2⟩)
  else 0

/-- Definitional unfolding of `uqSl3InnerShellOrthoQCG`. -/
theorem uqSl3InnerShellOrthoQCG_def (q s : ℂ) (n1 n2 sIdx l A1 B1 A2 B2 : ℕ) :
    uqSl3InnerShellOrthoQCG q s n1 n2 sIdx l A1 B1 A2 B2 =
      if h : A1 ≤ n1 ∧ B1 ≤ n1 ∧ A2 ≤ n2 ∧ B2 ≤ n2 then
        gramSchmidtOrthonormalVec (uqSl3Alpha3InnerVec q s n1 n2 sIdx l)
          (uqSl3BlackInnerVec q s n1 n2 sIdx l)
          (⟨A1, Nat.lt_succ_of_le h.1⟩, ⟨B1, Nat.lt_succ_of_le h.2.1⟩,
            ⟨A2, Nat.lt_succ_of_le h.2.2.1⟩, ⟨B2, Nat.lt_succ_of_le h.2.2.2⟩)
      else 0 := by rfl

/-- Orthogonality and unit normalization of `uqSl3InnerShellOrthoQCG` (`Eq. (34)`)
with respect to the first inner-shell state `uqSl3Alpha3InnerVec` whenever the two inner-shell
states are linearly independent. -/
theorem uqSl3InnerShellOrthoQCG_ortho_and_norm (q s : ℂ) (n1 n2 sIdx l : ℕ)
    (hu : stateInnerProd (uqSl3Alpha3InnerVec q s n1 n2 sIdx l)
      (uqSl3Alpha3InnerVec q s n1 n2 sIdx l) ≠ 0)
    (hvPerp : 0 < (stateInnerProd
      (gramSchmidtOrthoVec (uqSl3Alpha3InnerVec q s n1 n2 sIdx l)
        (uqSl3BlackInnerVec q s n1 n2 sIdx l))
      (gramSchmidtOrthoVec (uqSl3Alpha3InnerVec q s n1 n2 sIdx l)
        (uqSl3BlackInnerVec q s n1 n2 sIdx l))).re) :
    let e2 : InnerShellBasisIdx n1 n2 → ℂ := fun idx ↦
      uqSl3InnerShellOrthoQCG q s n1 n2 sIdx l idx.1.val idx.2.1.val idx.2.2.1.val idx.2.2.2.val
    stateInnerProd (uqSl3Alpha3InnerVec q s n1 n2 sIdx l) e2 = 0 ∧
    stateInnerProd e2 e2 = 1 := by
  intro e2
  have he2_eq : e2 = gramSchmidtOrthonormalVec (uqSl3Alpha3InnerVec q s n1 n2 sIdx l)
      (uqSl3BlackInnerVec q s n1 n2 sIdx l) := by
    ext ⟨⟨A1, hA1⟩, ⟨B1, hB1⟩, ⟨A2, hA2⟩, ⟨B2, hB2⟩⟩
    simp only [e2, uqSl3InnerShellOrthoQCG, Nat.lt_succ_iff.mp hA1, Nat.lt_succ_iff.mp hB1,
      Nat.lt_succ_iff.mp hA2, Nat.lt_succ_iff.mp hB2, and_self, ↓reduceDIte]
  rw [he2_eq]
  exact gramSchmidt_orthogonal_and_normalized _ _ hu hvPerp

/-! ### Conjugation symmetry (`Eq. (35)`) -/

/-- **Conjugation symmetry of lowering factors** (`Eq. (35)`):
under $(n, m) \leftrightarrow (m, n)$, $\boldsymbol{\mu}_1 \leftrightarrow \boldsymbol{\mu}_2$,
and $\boldsymbol{\alpha}_1 \leftrightarrow \boldsymbol{\alpha}_2$, the effective
$U_q(\mathfrak{sl}_2)$ subalgebra quantum numbers $(2j^{(1)}, 2m^{(1)})$ and $(2j^{(2)}, 2m^{(2)})$
swap, leaving the coupled and coproduct lowering factors invariant. -/
theorem uqSl3ConjugateQCG_eq (q s : ℂ) (n1 n2 sIdx l1 l2 x1 y1 x2 y2 : ℕ) (A1 A2 : ℤ) :
    let Λ := (n1 + n2 - 2 * sIdx, sIdx)
    let Λbar := (sIdx, n1 + n2 - 2 * sIdx)
    sl3CoupledLoweringFactor s Λbar.1 Λbar.2 0 0 1 l1 =
      sl3CoupledLoweringFactor s Λ.1 Λ.2 0 0 0 l1 ∧
    sl3CoupledLoweringFactor s Λbar.1 Λbar.2 0 (l1 : ℤ) 0 l2 =
      sl3CoupledLoweringFactor s Λ.1 Λ.2 (l1 : ℤ) 0 1 l2 ∧
    sl3CoproductLoweringFactor q s 0 n1 0 A1 0 n2 0 A2 1 x1 y1 =
      sl3CoproductLoweringFactor q s n1 0 A1 0 n2 0 A2 0 0 x1 y1 ∧
    sl3CoproductLoweringFactor q s 0 n1 0 A1 0 n2 0 A2 0 x2 y2 =
      sl3CoproductLoweringFactor q s n1 0 A1 0 n2 0 A2 0 1 x2 y2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [sl3CoupledLoweringFactor_def, sl3CoproductLoweringFactor_def,
      sl3SubalgebraTwoJM_def]; ring_nf)

/-- Conjugate-representation $U_q(\mathfrak{sl}_3)$ q-CG coefficient for
$(0, n_1) \otimes (0, n_2) \to (s, n_1 + n_2 - 2s)$ lowered by
$l_1 \boldsymbol{\alpha}_2 + l_2 \boldsymbol{\alpha}_1$ (`Eq. (35)`). -/
noncomputable def uqSl3DualBlackQCG (q s : ℂ) (n1 n2 sIdx l1 l2 A1 B1 A2 B2 : ℕ) : ℂ :=
  if sIdx ≤ min n1 n2 ∧ B1 + B2 = l2 ∧ A1 + A2 = sIdx + l1 then
    (-1 : ℂ) ^ sIdx *
      ∑ k1 ∈ Finset.Icc 0 (min n1 sIdx),
        let k2 := sIdx - k1
        if k1 ≤ A1 ∧ k2 ≤ A2 then
          let x1 := A1 - k1
          let y1 := A2 - k2
          uqSl3HighestWeightQCG q s n1 n2 sIdx k1 k2 *
            (sl3CoproductLoweringFactor q s 0 n1 0 (k1 : ℤ) 0 n2 0 (k2 : ℤ) 1 x1 y1 /
              sl3CoupledLoweringFactor s sIdx (n1 + n2 - 2 * sIdx) 0 0 1 l1) *
            (sl3CoproductLoweringFactor q s 0 n1 0 (A1 : ℤ) 0 n2 0 (A2 : ℤ) 0 B1 B2 /
              sl3CoupledLoweringFactor s sIdx (n1 + n2 - 2 * sIdx) 0 (l1 : ℤ) 0 l2)
        else 0
  else 0

/-- Definitional unfolding of `uqSl3DualBlackQCG`. -/
theorem uqSl3DualBlackQCG_def (q s : ℂ) (n1 n2 sIdx l1 l2 A1 B1 A2 B2 : ℕ) :
    uqSl3DualBlackQCG q s n1 n2 sIdx l1 l2 A1 B1 A2 B2 =
      if sIdx ≤ min n1 n2 ∧ B1 + B2 = l2 ∧ A1 + A2 = sIdx + l1 then
        (-1 : ℂ) ^ sIdx *
          ∑ k1 ∈ Finset.Icc 0 (min n1 sIdx),
            let k2 := sIdx - k1
            if k1 ≤ A1 ∧ k2 ≤ A2 then
              let x1 := A1 - k1
              let y1 := A2 - k2
              uqSl3HighestWeightQCG q s n1 n2 sIdx k1 k2 *
                (sl3CoproductLoweringFactor q s 0 n1 0 (k1 : ℤ) 0 n2 0 (k2 : ℤ) 1 x1 y1 /
                  sl3CoupledLoweringFactor s sIdx (n1 + n2 - 2 * sIdx) 0 0 1 l1) *
                (sl3CoproductLoweringFactor q s 0 n1 0 (A1 : ℤ) 0 n2 0 (A2 : ℤ) 0 B1 B2 /
                  sl3CoupledLoweringFactor s sIdx (n1 + n2 - 2 * sIdx) 0 (l1 : ℤ) 0 l2)
            else 0
      else 0 := by rfl

/-- **Full conjugation symmetry of black-dotted $U_q(\mathfrak{sl}_3)$ q-CG coefficients**
(`Eqs. (31)--(32), (35)`): the conjugate-representation q-CG coefficient for
$(0, n_1) \otimes (0, n_2) \to (s, n_1 + n_2 - 2s)$ equals `uqSl3BlackQCG` for
$(n_1, 0) \otimes (n_2, 0) \to (n_1 + n_2 - 2s, s)$. -/
theorem uqSl3BlackQCG_conjugate_symm (q s : ℂ) (n1 n2 sIdx l1 l2 A1 B1 A2 B2 : ℕ) :
    uqSl3DualBlackQCG q s n1 n2 sIdx l1 l2 A1 B1 A2 B2 =
      uqSl3BlackQCG q s n1 n2 sIdx l1 l2 A1 B1 A2 B2 := by
  rw [uqSl3DualBlackQCG_def, uqSl3BlackQCG_def]
  split_ifs with hcond
  · congr 1
    refine Finset.sum_congr rfl fun k1 _ ↦ ?_
    dsimp only
    split_ifs with hk
    · have hc_k := uqSl3ConjugateQCG_eq q s n1 n2 sIdx l1 l2 (A1 - k1) (A2 - (sIdx - k1)) B1 B2
        (k1 : ℤ) ((sIdx - k1 : ℕ) : ℤ)
      have hc_A := uqSl3ConjugateQCG_eq q s n1 n2 sIdx l1 l2 (A1 - k1) (A2 - (sIdx - k1)) B1 B2
        (A1 : ℤ) (A2 : ℤ)
      dsimp only at hc_k hc_A
      rw [hc_k.1, hc_k.2.1, hc_k.2.2.1, hc_A.2.2.2]
    · rfl
  · rfl

/-- Conjugate-representation $\boldsymbol{\alpha}_3$-lowered $U_q(\mathfrak{sl}_3)$ q-CG
coefficient for $(0, n_1) \otimes (0, n_2) \to (s, n_1 + n_2 - 2s)$ lowered by
$(E^-_{\boldsymbol{\alpha}_3})^{l_3}$ (`Eqs. (33), (35)`). -/
noncomputable def uqSl3DualAlpha3QCG (q s : ℂ) (n1 n2 sIdx l3 A1 B1 A2 B2 : ℕ) : ℂ :=
  if sIdx ≤ min n1 n2 ∧ B1 + B2 = l3 ∧ B1 ≤ A1 ∧ B2 ≤ A2 ∧ A1 + A2 = sIdx + l3 then
    (-1 : ℂ) ^ sIdx *
      ∑ k1 ∈ Finset.Icc 0 (min n1 sIdx),
        let k2 := sIdx - k1
        if k1 = A1 - B1 ∧ k2 = A2 - B2 then
          uqSl3HighestWeightQCG q s n1 n2 sIdx k1 k2 *
            (sl3CoproductLoweringFactor q s 0 n1 0 (k1 : ℤ) 0 n2 0 (k2 : ℤ) 2 B1 B2 /
              sl3CoupledLoweringFactor s sIdx (n1 + n2 - 2 * sIdx) 0 0 2 l3)
        else 0
  else 0

/-- Definitional unfolding of `uqSl3DualAlpha3QCG`. -/
theorem uqSl3DualAlpha3QCG_def (q s : ℂ) (n1 n2 sIdx l3 A1 B1 A2 B2 : ℕ) :
    uqSl3DualAlpha3QCG q s n1 n2 sIdx l3 A1 B1 A2 B2 =
      if sIdx ≤ min n1 n2 ∧ B1 + B2 = l3 ∧ B1 ≤ A1 ∧ B2 ≤ A2 ∧ A1 + A2 = sIdx + l3 then
        (-1 : ℂ) ^ sIdx *
          ∑ k1 ∈ Finset.Icc 0 (min n1 sIdx),
            let k2 := sIdx - k1
            if k1 = A1 - B1 ∧ k2 = A2 - B2 then
              uqSl3HighestWeightQCG q s n1 n2 sIdx k1 k2 *
                (sl3CoproductLoweringFactor q s 0 n1 0 (k1 : ℤ) 0 n2 0 (k2 : ℤ) 2 B1 B2 /
                  sl3CoupledLoweringFactor s sIdx (n1 + n2 - 2 * sIdx) 0 0 2 l3)
            else 0
      else 0 := by rfl

/-- **Full conjugation symmetry of $\boldsymbol{\alpha}_3$-lowered $U_q(\mathfrak{sl}_3)$ q-CG
coefficients** (`Eqs. (33), (35)`): the conjugate-representation $\boldsymbol{\alpha}_3$-lowered
q-CG coefficient for $(0, n_1) \otimes (0, n_2) \to (s, n_1 + n_2 - 2s)$ equals `uqSl3Alpha3QCG`
for $(n_1, 0) \otimes (n_2, 0) \to (n_1 + n_2 - 2s, s)$. -/
theorem uqSl3Alpha3QCG_conjugate_symm (q s : ℂ) (n1 n2 sIdx l3 A1 B1 A2 B2 : ℕ) :
    uqSl3DualAlpha3QCG q s n1 n2 sIdx l3 A1 B1 A2 B2 =
      uqSl3Alpha3QCG q s n1 n2 sIdx l3 A1 B1 A2 B2 := by
  rw [uqSl3DualAlpha3QCG_def, uqSl3Alpha3QCG_def]
  split_ifs with hcond
  · congr 1
    refine Finset.sum_congr rfl fun k1 _ ↦ ?_
    dsimp only
    split_ifs with hk
    · have hcoup :
          sl3CoupledLoweringFactor s sIdx (n1 + n2 - 2 * sIdx) 0 0 2 l3 =
            sl3CoupledLoweringFactor s (n1 + n2 - 2 * sIdx) sIdx 0 0 2 l3 := by
        simp only [sl3CoupledLoweringFactor_def, sl3SubalgebraTwoJM_def]
        ring_nf
      have hcop :
          sl3CoproductLoweringFactor q s 0 n1 0 (k1 : ℤ) 0 n2 0 ((sIdx - k1 : ℕ) : ℤ) 2 B1 B2 =
            sl3CoproductLoweringFactor q s n1 0 (k1 : ℤ) 0 n2 0
              ((sIdx - k1 : ℕ) : ℤ) 0 2 B1 B2 := by
        simp only [sl3CoproductLoweringFactor_def, sl3SubalgebraTwoJM_def, abs_sub_comm]
        ring_nf
      rw [hcoup, hcop]
    · rfl
  · rfl

end Papers.arxiv_2304_01738
