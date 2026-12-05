module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Woocheol Choi, Doheon Kim, Seok-Bae Yun,
   "On the convergence result of the gradient-push algorithm on directed graphs with constant
   stepsize", arXiv:2302.08779, https://arxiv.org/abs/2302.08779. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2302_08779.GraphMixing

import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Kronecker Weighted Norms, Operator Norm Identity, and Consensus Intuition

This module formalizes the Kronecker product weighted norm structure on $\mathbb{R}^{nd}$
(`EuclideanSpace ℝ (V × Fin d)`), Lemma `\label{lem-2-2}` (Section 2), the Section 3 consensus
intuition lemma (`\eqref{eq-2-37}`, `\eqref{eq-2-33}`–`\eqref{eq-2-36}`), and the Section 4
decomposition lemma (`\eqref{eq-2-15}`) of Choi–Kim–Yun (`arXiv:2302.08779`).

## Main declarations

- `Papers.arxiv_2302_08779.stackVec`, `Papers.arxiv_2302_08779.unstackVec`,
  `Papers.arxiv_2302_08779.kronTensor`, `Papers.arxiv_2302_08779.kronAct`,
  `Papers.arxiv_2302_08779.avgVec`, `Papers.arxiv_2302_08779.stackedGrad`.
- `Papers.arxiv_2302_08779.piKronWeight`, `Papers.arxiv_2302_08779.piKronInner`,
  `Papers.arxiv_2302_08779.piKronNorm`, `Papers.arxiv_2302_08779.piKronOpNorm`.
- `Papers.arxiv_2302_08779.piKronOpNorm_kronecker_one`:
  $\vertiii{A \otimes I_d}_{\pi \otimes 1_d} = \vertiii{A}_\pi$.
- `Papers.arxiv_2302_08779.exists_section3_consensus_bound` (Section 3 unnumbered lemma,
  repaired `+` sign): weighted consensus up to $O(\alpha)$ under bounded gradients.
- `Papers.arxiv_2302_08779.piKronNorm_sub_kronTensor_le` (Section 4 unnumbered lemma,
  `\eqref{eq-2-15}`):
  $\|w - n\pi \otimes w_*\|_{\pi \otimes 1_d} \le \|w - n\pi \otimes \bar w\|_{\pi \otimes 1_d}
  + n \|\bar w - w_*\|$.

## Source correspondence

- `Near_DGD-Direct_gp-version11.tex`:
  - Section 2, `\label{lem-2-2}` (line 332): `piKronOpNorm_kronecker_one`.
  - Section 3, `\eqref{eq-2-37}`, `\eqref{eq-2-33}`–`\eqref{eq-2-36}`, and unnumbered lemma
    (line 361): `wPerturbedSeq_eq_pow_sub_sum`, `wPerturbedSeq_sub_kronTensor_eq`,
    `exists_section3_consensus_bound`.
  - Section 4, `\eqref{eq-2-15-a}` (line 463) and unnumbered lemma (line 468):
    `kronAct_limitMatrix`, `piKronNorm_sub_kronTensor_le`.

## Formalization Notes

- Section 3 unnumbered lemma (lines 361–367 and 390–395): the displayed upper bound writes `-`
  before the forcing term $\frac{(\alpha D)\zeta}{1 - \zeta} \sup_{s \ge 0} \|\nabla F(z(s))\|$;
  applying the triangle inequality to `\eqref{eq-2-36}` requires `+` (see
  `README.md#formalization-notes` and `Papers.arxiv_2302_08779.ErrataAndWitnesses`).
-/

@[expose] public section

namespace Papers.arxiv_2302_08779

open Finset Matrix
open scoped BigOperators InnerProductSpace Kronecker Matrix

section KroneckerPointwise

variable {V : Type*} {d : ℕ}

/-- Stacked Euclidean vector $\mathrm{col}(x_i)_{i \in V} \in \mathbb{R}^{V \times \mathrm{Fin}\,d}$
associated with an agent tuple $x : V \to \mathbb{R}^d$. -/
noncomputable def stackVec (x : V → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (V × Fin d) :=
  WithLp.toLp 2 fun p ↦ (x p.1).ofLp p.2

/-- Agent tuple $V \to \mathbb{R}^d$ extracted from a stacked vector in
$\mathbb{R}^{V \times \mathrm{Fin}\,d}$. -/
noncomputable def unstackVec (X : EuclideanSpace ℝ (V × Fin d)) :
    V → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ WithLp.toLp 2 fun k ↦ X.ofLp (i, k)

@[simp]
theorem stackVec_apply (x : V → EuclideanSpace ℝ (Fin d)) (i : V) (k : Fin d) :
    (stackVec x).ofLp (i, k) = (x i).ofLp k := rfl

@[simp]
theorem unstackVec_apply (X : EuclideanSpace ℝ (V × Fin d)) (i : V) (k : Fin d) :
    (unstackVec X i).ofLp k = X.ofLp (i, k) := rfl

@[simp]
theorem unstackVec_stackVec (x : V → EuclideanSpace ℝ (Fin d)) :
    unstackVec (stackVec x) = x := by
  ext i k
  rfl

@[simp]
theorem stackVec_unstackVec (X : EuclideanSpace ℝ (V × Fin d)) :
    stackVec (unstackVec X) = X := by
  ext ⟨i, k⟩
  rfl

@[simp]
theorem stackVec_zero : stackVec (0 : V → EuclideanSpace ℝ (Fin d)) = 0 := by
  ext ⟨i, k⟩
  rfl

theorem stackVec_add (x y : V → EuclideanSpace ℝ (Fin d)) :
    stackVec (x + y) = stackVec x + stackVec y := by
  ext ⟨i, k⟩
  rfl

theorem stackVec_sub (x y : V → EuclideanSpace ℝ (Fin d)) :
    stackVec (x - y) = stackVec x - stackVec y := by
  ext ⟨i, k⟩
  rfl

theorem stackVec_smul (c : ℝ) (x : V → EuclideanSpace ℝ (Fin d)) :
    stackVec (c • x) = c • stackVec x := by
  ext ⟨i, k⟩
  rfl

/-- Tensor product state $(u \otimes v)_i = u_i \cdot v$ for $u : V \to \mathbb{R}$ and
$v \in \mathbb{R}^d$. -/
def kronTensor (u : V → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    V → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ u i • v

@[simp]
theorem kronTensor_apply (u : V → ℝ) (v : EuclideanSpace ℝ (Fin d)) (i : V) :
    kronTensor u v i = u i • v := rfl

theorem kronTensor_sub_right (u : V → ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    kronTensor u (v₁ - v₂) = kronTensor u v₁ - kronTensor u v₂ := by
  ext i k
  simp [kronTensor, smul_sub]

theorem kronTensor_sub_left (u₁ u₂ : V → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    kronTensor (u₁ - u₂) v = kronTensor u₁ v - kronTensor u₂ v := by
  ext i k
  simp [kronTensor, sub_smul]

theorem kronTensor_smul_left (c : ℝ) (u : V → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    kronTensor (c • u) v = c • kronTensor u v := by
  ext i k
  simp [kronTensor, mul_smul]

/-- Extended weight $(\pi \otimes 1_d)_{(i, k)} = \pi_i$ on $V \times \mathrm{Fin}\,d$. -/
def piKronWeight (π : V → ℝ) : V × Fin d → ℝ :=
  fun p ↦ π p.1

@[simp]
theorem piKronWeight_apply (π : V → ℝ) (p : V × Fin d) : piKronWeight π p = π p.1 := rfl

theorem piKronWeight_pos {π : V → ℝ} (hπ : ∀ i, 0 < π i) (p : V × Fin d) :
    0 < piKronWeight π p :=
  hπ p.1

theorem piSimMatrix_kronecker_one (π : V → ℝ) (A : Matrix V V ℝ) :
    piSimMatrix (piKronWeight π) (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) =
      piSimMatrix π A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  by_cases hkl : k = l
  · subst hkl
    simp [piSimMatrix_apply, piKronWeight]
  · simp [piSimMatrix_apply, piKronWeight, Matrix.one_apply_ne hkl]

/-- Stacked gradient field $\nabla F(z)_i = \nabla f_i(z_i)$ for local gradient maps
$g : V \to \mathbb{R}^d \to \mathbb{R}^d$. -/
def stackedGrad (g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : V → EuclideanSpace ℝ (Fin d)) : V → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ g i (z i)

@[simp]
theorem stackedGrad_apply (g : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (z : V → EuclideanSpace ℝ (Fin d)) (i : V) :
    stackedGrad g z i = g i (z i) := rfl

end KroneckerPointwise

section KroneckerFinite

variable {V : Type*} [Fintype V] {d : ℕ}

private lemma sum_prod_univ {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    ∑ p : α × β, f p = ∑ a : α, ∑ b : β, f (a, b) :=
  Fintype.sum_prod_type f

theorem norm_stackVec_sq (x : V → EuclideanSpace ℝ (Fin d)) :
    ‖stackVec x‖ ^ 2 = ∑ i : V, ‖x i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, sum_prod_univ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  rfl

/-- Action of $(A \otimes I_d)$ on agent tuples $x : V \to \mathbb{R}^d$, given by
$((A \otimes I_d) x)_i = \sum_{j \in V} A_{ij} x_j$. -/
noncomputable def kronAct (A : Matrix V V ℝ) (x : V → EuclideanSpace ℝ (Fin d)) :
    V → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ ∑ j : V, A i j • x j

@[simp]
theorem kronAct_apply (A : Matrix V V ℝ) (x : V → EuclideanSpace ℝ (Fin d)) (i : V) :
    kronAct A x i = ∑ j : V, A i j • x j := rfl

theorem stackVec_kronAct [DecidableEq V] (A : Matrix V V ℝ)
    (x : V → EuclideanSpace ℝ (Fin d)) :
    stackVec (kronAct A x) =
      Matrix.toLpLin 2 2 (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) (stackVec x) := by
  ext ⟨i, k⟩
  simp only [stackVec_apply, kronAct_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.kroneckerMap_apply]
  rw [sum_prod_univ]
  have hsum : (∑ j : V, A i j • x j).ofLp k = ∑ j : V, A i j * (x j).ofLp k := by
    simp [WithLp.ofLp_sum]
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hlk
    simp [Matrix.one_apply_ne (Ne.symm hlk)]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

theorem kronAct_one [DecidableEq V] (x : V → EuclideanSpace ℝ (Fin d)) :
    kronAct (1 : Matrix V V ℝ) x = x := by
  ext i k
  simp [kronAct, Matrix.one_apply]

theorem kronAct_add (A B : Matrix V V ℝ) (x : V → EuclideanSpace ℝ (Fin d)) :
    kronAct (A + B) x = kronAct A x + kronAct B x := by
  ext i k
  simp [kronAct, add_smul, Finset.sum_add_distrib]

theorem kronAct_sub (A B : Matrix V V ℝ) (x : V → EuclideanSpace ℝ (Fin d)) :
    kronAct (A - B) x = kronAct A x - kronAct B x := by
  ext i k
  simp [kronAct, sub_smul, Finset.sum_sub_distrib]

theorem kronAct_map_add (A : Matrix V V ℝ) (x y : V → EuclideanSpace ℝ (Fin d)) :
    kronAct A (x + y) = kronAct A x + kronAct A y := by
  ext i k
  simp [kronAct, smul_add, Finset.sum_add_distrib]

theorem kronAct_map_sub (A : Matrix V V ℝ) (x y : V → EuclideanSpace ℝ (Fin d)) :
    kronAct A (x - y) = kronAct A x - kronAct A y := by
  ext i k
  simp [kronAct, smul_sub, Finset.sum_sub_distrib]

theorem kronAct_map_smul (A : Matrix V V ℝ) (c : ℝ) (x : V → EuclideanSpace ℝ (Fin d)) :
    kronAct A (c • x) = c • kronAct A x := by
  ext i k
  simp only [kronAct_apply, Pi.smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem kronAct_mul (A B : Matrix V V ℝ) (x : V → EuclideanSpace ℝ (Fin d)) :
    kronAct (A * B) x = kronAct A (kronAct B x) := by
  ext i k
  simp only [kronAct_apply, Matrix.mul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem kronAct_kronTensor (A : Matrix V V ℝ) (u : V → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    kronAct A (kronTensor u v) = kronTensor (A *ᵥ u) v := by
  ext i k
  simp only [kronAct_apply, kronTensor_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Average state $\bar w = \frac{1}{|V|} \sum_{i \in V} w_i \in \mathbb{R}^d$. -/
noncomputable def avgVec (w : V → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((Fintype.card V : ℝ))⁻¹ • ∑ i : V, w i

theorem avgVec_def (w : V → EuclideanSpace ℝ (Fin d)) :
    avgVec w = ((Fintype.card V : ℝ))⁻¹ • ∑ i : V, w i := rfl

theorem avgVec_kronAct_of_colStochastic {W : Matrix V V ℝ} (hW : ∀ j, ∑ i, W i j = 1)
    (x : V → EuclideanSpace ℝ (Fin d)) :
    avgVec (kronAct W x) = avgVec x := by
  simp only [avgVec_def, kronAct_apply]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul, hW j, one_smul]

/-- Equation `\eqref{eq-2-15-a}`: $(W^\infty \otimes I_d) w = n\pi \otimes \bar w$. -/
theorem kronAct_limitMatrix [Nonempty V] (π : V → ℝ) (w : V → EuclideanSpace ℝ (Fin d)) :
    kronAct (limitMatrix π) w = kronTensor ((Fintype.card V : ℝ) • π) (avgVec w) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  ext i k
  simp only [kronAct_apply, limitMatrix_apply, kronTensor_apply, Pi.smul_apply, avgVec_def,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, smul_eq_mul]
  rw [← Finset.mul_sum]
  calc π i * ∑ x : V, (w x).ofLp k
      = (π i * ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)⁻¹)) * ∑ x : V, (w x).ofLp k := by
        rw [mul_inv_cancel₀ hn, mul_one]
    _ = (Fintype.card V : ℝ) * π i * ((Fintype.card V : ℝ)⁻¹ * ∑ x : V, (w x).ofLp k) := by ring

/-! ### Weighted $\pi \otimes 1_d$-inner product, norm, and induced matrix norm -/

/-- Weighted $\pi \otimes 1_d$-inner product on $V \to \mathbb{R}^d$ (line 329):
$\langle x, y \rangle_{\pi \otimes 1_d} = \sum_{i \in V} \pi_i^{-1} \langle x_i, y_i \rangle$. -/
noncomputable def piKronInner (π : V → ℝ) (x y : V → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : V, (π i)⁻¹ * ⟪x i, y i⟫_ℝ

/-- Weighted $\pi \otimes 1_d$-norm
$\|x\|_{\pi \otimes 1_d} = \sqrt{\sum_i \pi_i^{-1} \|x_i\|^2}$. -/
noncomputable def piKronNorm (π : V → ℝ) (x : V → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (∑ i : V, (π i)⁻¹ * ‖x i‖ ^ 2)

theorem piKronNorm_eq_piNorm_stackVec (π : V → ℝ) (x : V → EuclideanSpace ℝ (Fin d)) :
    piKronNorm π x = piNorm (piKronWeight π) (fun p ↦ (stackVec x).ofLp p) := by
  rw [piKronNorm, piNorm_def, piInner_def, sum_prod_univ]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [piKronWeight, Real.norm_eq_abs, sq]

theorem piKronNorm_nonneg (π : V → ℝ) (x : V → EuclideanSpace ℝ (Fin d)) :
    0 ≤ piKronNorm π x :=
  Real.sqrt_nonneg _

theorem piKronNorm_sq {π : V → ℝ} (hπ : ∀ i, 0 < π i) (x : V → EuclideanSpace ℝ (Fin d)) :
    piKronNorm π x ^ 2 = ∑ i : V, (π i)⁻¹ * ‖x i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ mul_nonneg (inv_nonneg.mpr (hπ i).le) (sq_nonneg _))

@[simp]
theorem piKronNorm_zero (π : V → ℝ) :
    piKronNorm π (0 : V → EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [piKronNorm]

theorem piKronNorm_neg (π : V → ℝ) (x : V → EuclideanSpace ℝ (Fin d)) :
    piKronNorm π (-x) = piKronNorm π x := by
  simp [piKronNorm]

theorem piKronNorm_comm_sub (π : V → ℝ) (x y : V → EuclideanSpace ℝ (Fin d)) :
    piKronNorm π (x - y) = piKronNorm π (y - x) := by
  rw [← piKronNorm_neg, neg_sub]

theorem piKronNorm_smul {π : V → ℝ} (hπ : ∀ i, 0 < π i) (c : ℝ)
    (x : V → EuclideanSpace ℝ (Fin d)) :
    piKronNorm π (c • x) = |c| * piKronNorm π x := by
  rw [piKronNorm_eq_piNorm_stackVec, piKronNorm_eq_piNorm_stackVec]
  have hfun : (fun p ↦ (stackVec (c • x)).ofLp p) = c • (fun p ↦ (stackVec x).ofLp p) := rfl
  rw [hfun]
  exact piNorm_smul (piKronWeight_pos hπ) c (fun p ↦ (stackVec x).ofLp p)

theorem piKronNorm_add_le {π : V → ℝ} (hπ : ∀ i, 0 < π i)
    (x y : V → EuclideanSpace ℝ (Fin d)) :
    piKronNorm π (x + y) ≤ piKronNorm π x + piKronNorm π y := by
  rw [piKronNorm_eq_piNorm_stackVec, piKronNorm_eq_piNorm_stackVec, piKronNorm_eq_piNorm_stackVec]
  have hfun : (fun p ↦ (stackVec (x + y)).ofLp p) =
      (fun p ↦ (stackVec x).ofLp p) + (fun p ↦ (stackVec y).ofLp p) := rfl
  rw [hfun]
  exact piNorm_add_le (piKronWeight_pos hπ)
    (fun p ↦ (stackVec x).ofLp p) (fun p ↦ (stackVec y).ofLp p)

theorem piKronNorm_sub_le {π : V → ℝ} (hπ : ∀ i, 0 < π i)
    (x y : V → EuclideanSpace ℝ (Fin d)) :
    piKronNorm π (x - y) ≤ piKronNorm π x + piKronNorm π y := by
  simpa only [sub_eq_add_neg, piKronNorm_neg] using piKronNorm_add_le hπ x (-y)

theorem piKronNorm_kronTensor {π : V → ℝ} (hπ : ∀ i, 0 < π i) (u : V → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    piKronNorm π (kronTensor u v) = piNorm π u * ‖v‖ := by
  refine (sq_eq_sq₀ (piKronNorm_nonneg π _)
    (mul_nonneg (piNorm_nonneg π u) (norm_nonneg v))).mp ?_
  rw [piKronNorm_sq hπ, mul_pow, piNorm_sq hπ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [kronTensor_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Induced weighted matrix norm $\vertiii{M}_{\pi \otimes 1_d}$ on
$\mathrm{Matrix}\,(V \times \mathrm{Fin}\,d)\,(V \times \mathrm{Fin}\,d)\,\mathbb{R}$. -/
noncomputable def piKronOpNorm [DecidableEq V] (π : V → ℝ)
    (M : Matrix (V × Fin d) (V × Fin d) ℝ) : ℝ :=
  piOpNorm (piKronWeight π) M

/-- Lemma `\label{lem-2-2}`: for any $V \times V$ matrix $A$ and positive dimension $d > 0$,
$\vertiii{A \otimes I_d}_{\pi \otimes 1_d} = \vertiii{A}_\pi$. -/
theorem piKronOpNorm_kronecker_one [DecidableEq V] (π : V → ℝ) (hd : 0 < d)
    (A : Matrix V V ℝ) :
    piKronOpNorm π (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) = piOpNorm π A := by
  let B : Matrix V V ℝ := piSimMatrix π A
  let Id_mat : Matrix (Fin d) (Fin d) ℝ := 1
  rw [piKronOpNorm, piOpNorm_def, piOpNorm_def, piSimMatrix_kronecker_one π A]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun X ↦ ?_
    rw [LinearMap.coe_toContinuousLinearMap']
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, sum_prod_univ, Finset.sum_comm]
    have hprod_rhs : ∑ k : Fin d, ∑ i : V, ‖X.ofLp (i, k)‖ ^ 2 = ‖X‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, sum_prod_univ, Finset.sum_comm]
    have hslice : ∀ k : Fin d, ∑ i : V, ‖(Matrix.toLpLin 2 2 (B ⊗ₖ Id_mat) X).ofLp (i, k)‖ ^ 2 ≤
        ‖LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 B)‖ ^ 2 *
          ∑ i : V, ‖X.ofLp (i, k)‖ ^ 2 := by
      intro k
      let xk : EuclideanSpace ℝ V := WithLp.toLp 2 fun i ↦ X.ofLp (i, k)
      have hact : ∀ i : V, (Matrix.toLpLin 2 2 (B ⊗ₖ Id_mat) X).ofLp (i, k) =
          (Matrix.toLpLin 2 2 B xk).ofLp i := by
        intro i
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, xk,
          WithLp.ofLp_toLp]
        rw [sum_prod_univ]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single k]
        · simp [Id_mat]
        · intro l _ hlk
          simp [Id_mat, Matrix.one_apply_ne (Ne.symm hlk)]
        · intro hk_mem
          exact absurd (Finset.mem_univ k) hk_mem
      simp_rw [hact]
      have hop := ContinuousLinearMap.le_opNorm
        (LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 B)) xk
      have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hop
      rw [LinearMap.coe_toContinuousLinearMap', mul_pow, EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq] at hsq
      simpa only [xk, WithLp.ofLp_toLp] using hsq
    calc ∑ k : Fin d, ∑ i : V, ‖(Matrix.toLpLin 2 2 (B ⊗ₖ Id_mat) X).ofLp (i, k)‖ ^ 2
        ≤ ∑ k : Fin d, ‖LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 B)‖ ^ 2 *
            ∑ i : V, ‖X.ofLp (i, k)‖ ^ 2 := Finset.sum_le_sum fun k _ ↦ hslice k
      _ = ‖LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 B)‖ ^ 2 *
            ∑ k : Fin d, ∑ i : V, ‖X.ofLp (i, k)‖ ^ 2 := by rw [← Finset.mul_sum]
      _ = ‖LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 B)‖ ^ 2 * ‖X‖ ^ 2 := by
          rw [hprod_rhs]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    let k₀ : Fin d := ⟨0, hd⟩
    let X : EuclideanSpace ℝ (V × Fin d) :=
      WithLp.toLp 2 fun p ↦ if p.2 = k₀ then x.ofLp p.1 else 0
    have hX_norm : ‖X‖ = ‖x‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      rw [sum_prod_univ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single k₀]
      · simp [X]
      · intro l _ hlk
        simp [X, hlk]
      · intro hk₀
        exact absurd (Finset.mem_univ k₀) hk₀
    have hBX_norm : ‖Matrix.toLpLin 2 2 (B ⊗ₖ Id_mat) X‖ = ‖Matrix.toLpLin 2 2 B x‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      rw [sum_prod_univ]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hentry : ∀ l : Fin d, (Matrix.toLpLin 2 2 (B ⊗ₖ Id_mat) X).ofLp (i, l) =
          if l = k₀ then (Matrix.toLpLin 2 2 B x).ofLp i else 0 := by
        intro l
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, X,
          WithLp.ofLp_toLp]
        rw [sum_prod_univ]
        by_cases hlk₀ : l = k₀
        · subst hlk₀
          simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single k₀]
          · simp [Id_mat]
          · intro m _ hmk₀
            simp [hmk₀]
          · intro hk₀
            exact absurd (Finset.mem_univ k₀) hk₀
        · simp only [hlk₀, ↓reduceIte]
          refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
          by_cases hmk₀ : m = k₀
          · subst hmk₀
            simp [Id_mat, Matrix.one_apply_ne hlk₀]
          · simp [hmk₀]
      simp_rw [hentry]
      rw [Finset.sum_eq_single k₀]
      · simp
      · intro l _ hlk
        simp [hlk]
      · intro hk₀
        exact absurd (Finset.mem_univ k₀) hk₀
    rw [LinearMap.coe_toContinuousLinearMap', ← hBX_norm, ← hX_norm]
    exact ContinuousLinearMap.le_opNorm
      (LinearMap.toContinuousLinearMap (Matrix.toLpLin 2 2 (B ⊗ₖ Id_mat))) X

/-- Weighted operator-norm submultiplicativity for `kronAct`:
$\|(A \otimes I_d) x\|_{\pi \otimes 1_d} \le \vertiii{A}_\pi \|x\|_{\pi \otimes 1_d}$
for every dimension $d \in \mathbb{N}$ (including $d = 0$). -/
theorem piKronNorm_kronAct_le [DecidableEq V] {π : V → ℝ} (hπ : ∀ i, 0 < π i)
    (A : Matrix V V ℝ) (x : V → EuclideanSpace ℝ (Fin d)) :
    piKronNorm π (kronAct A x) ≤ piOpNorm π A * piKronNorm π x := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hx0 : kronAct A x = 0 := by
      ext i k
      exact Fin.elim0 k
    have hx1 : x = 0 := by
      ext i k
      exact Fin.elim0 k
    rw [hx0, hx1]
    simp
  · rw [piKronNorm_eq_piNorm_stackVec, piKronNorm_eq_piNorm_stackVec, stackVec_kronAct,
      ← piKronOpNorm_kronecker_one π hd A]
    simpa [piKronOpNorm, Matrix.toLpLin_apply] using
      piNorm_mulVec_le (piKronWeight_pos hπ) (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))
        (fun p ↦ (stackVec x).ofLp p)

/-! ### Section 4 Lemma (`\eqref{eq-2-15}`) -/

/-- Section 4 unnumbered lemma (`\eqref{eq-2-15}`, line 468): for any probability distribution
$\pi$ ($\pi_i > 0$, $\sum_i \pi_i = 1$), agent state $w : V \to \mathbb{R}^d$, and reference vector
$w_* \in \mathbb{R}^d$,
$\|w - n\pi \otimes w_*\|_{\pi \otimes 1_d} \le \|w - n\pi \otimes \bar w\|_{\pi \otimes 1_d}
+ n \|\bar w - w_*\|$. -/
theorem piKronNorm_sub_kronTensor_le {π : V → ℝ} (hπ : ∀ i, 0 < π i)
    (hπ_sum : ∑ i : V, π i = 1) (w : V → EuclideanSpace ℝ (Fin d))
    (wStar : EuclideanSpace ℝ (Fin d)) :
    piKronNorm π (w - kronTensor ((Fintype.card V : ℝ) • π) wStar) ≤
      piKronNorm π (w - kronTensor ((Fintype.card V : ℝ) • π) (avgVec w)) +
        (Fintype.card V : ℝ) * ‖avgVec w - wStar‖ := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hdecomp : w - kronTensor (n • π) wStar =
      (w - kronTensor (n • π) (avgVec w)) + kronTensor (n • π) (avgVec w - wStar) := by
    rw [kronTensor_sub_right]
    abel
  have hπ_norm : piNorm π π = 1 := piNorm_eq_one_of_sum_eq_one hπ hπ_sum
  have hnorm_second : piKronNorm π (kronTensor (n • π) (avgVec w - wStar)) =
      n * ‖avgVec w - wStar‖ := by
    rw [piKronNorm_kronTensor hπ, piNorm_smul hπ, hπ_norm, mul_one,
      abs_of_nonneg (Nat.cast_nonneg _)]
  rw [hdecomp]
  exact (piKronNorm_add_le hπ _ _).trans_eq (by rw [hnorm_second])

/-! ### Section 3 intuition lemma (`\eqref{eq-2-37}`, `\eqref{eq-2-33}`–`\eqref{eq-2-36}`) -/

/-- Section 3 perturbed consensus recurrence `\eqref{eq-2-37}`:
$w(t + 1) = (W \otimes I_d)(w(t) - \alpha u(t))$ for an arbitrary forcing sequence
$u(t) = \nabla F(z(t))$. -/
noncomputable def wPerturbedSeq (W : Matrix V V ℝ) (α : ℝ)
    (w₀ : V → EuclideanSpace ℝ (Fin d)) (u : ℕ → V → EuclideanSpace ℝ (Fin d)) :
    ℕ → V → EuclideanSpace ℝ (Fin d)
  | 0 => w₀
  | t + 1 => kronAct W (wPerturbedSeq W α w₀ u t - α • u t)

@[simp]
theorem wPerturbedSeq_zero (W : Matrix V V ℝ) (α : ℝ) (w₀ : V → EuclideanSpace ℝ (Fin d))
    (u : ℕ → V → EuclideanSpace ℝ (Fin d)) :
    wPerturbedSeq W α w₀ u 0 = w₀ := rfl

@[simp]
theorem wPerturbedSeq_succ (W : Matrix V V ℝ) (α : ℝ) (w₀ : V → EuclideanSpace ℝ (Fin d))
    (u : ℕ → V → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    wPerturbedSeq W α w₀ u (t + 1) = kronAct W (wPerturbedSeq W α w₀ u t - α • u t) := rfl

/-- Exact Duhamel unrolling (`\eqref{eq-2-33}`) of `wPerturbedSeq`:
$w(t) = (W^t \otimes I_d) w(0) - \alpha \sum_{k = 0}^{t - 1} (W^{t - k} \otimes I_d) u(k)$. -/
theorem wPerturbedSeq_eq_pow_sub_sum [DecidableEq V] (W : Matrix V V ℝ) (α : ℝ)
    (w₀ : V → EuclideanSpace ℝ (Fin d)) (u : ℕ → V → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    wPerturbedSeq W α w₀ u t =
      kronAct (W ^ t) w₀ - α • ∑ k ∈ Finset.range t, kronAct (W ^ (t - k)) (u k) := by
  induction t with
  | zero => simp [kronAct_one]
  | succ t ih =>
    rw [wPerturbedSeq_succ, ih, kronAct_map_sub, kronAct_map_sub, ← kronAct_mul, ← pow_succ',
      kronAct_map_smul, kronAct_map_smul, Finset.sum_range_succ]
    have hsum_act : kronAct W (∑ k ∈ Finset.range t, kronAct (W ^ (t - k)) (u k)) =
        ∑ k ∈ Finset.range t, kronAct (W ^ (t + 1 - k)) (u k) := by
      ext i m
      simp only [kronAct_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkt : k < t := Finset.mem_range.mp hk
      have hexp : t + 1 - k = 1 + (t - k) := by omega
      have hmul := congrArg (fun v ↦ (v i).ofLp m) (kronAct_mul W (W ^ (t - k)) (u k))
      simp only [kronAct_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at hmul
      rw [hexp, pow_add, pow_one, hmul]
    have hexp_last : t + 1 - t = 1 := by omega
    rw [hsum_act, hexp_last, pow_one, smul_add, sub_sub]

/-- Weighted consensus decomposition (`\eqref{eq-2-36}`): under `(G1)` and `(G2)`,
$w(t) - n\pi \otimes \bar w(t) = ((W^t - W^\infty) \otimes I_d) w(0)
- \alpha \sum_{k = 0}^{t - 1} ((W^{t - k} - W^\infty) \otimes I_d) u(k)$. -/
theorem wPerturbedSeq_sub_kronTensor_eq [DecidableEq V] {G : Digraph V} [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G) (α : ℝ)
    (w₀ : V → EuclideanSpace ℝ (Fin d)) (u : ℕ → V → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let W := pushWeightMatrix G
    let π := stationaryDist G hG1 hG2
    let w := wPerturbedSeq W α w₀ u
    w t - kronTensor ((Fintype.card V : ℝ) • π) (avgVec (w t)) =
      kronAct (W ^ t - limitMatrix π) w₀ -
        α • ∑ k ∈ Finset.range t, kronAct (W ^ (t - k) - limitMatrix π) (u k) := by
  intro W π w
  have hcol : ∀ j, ∑ i, W i j = 1 := sum_col_pushWeightMatrix hG1
  have hWInf_pow : ∀ m : ℕ, limitMatrix π * W ^ m = limitMatrix π := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← Matrix.mul_assoc, ih, limitMatrix_mul_of_colStochastic hcol]
  rw [← kronAct_limitMatrix π (w t)]
  dsimp only [w]
  rw [wPerturbedSeq_eq_pow_sub_sum]
  have hlim_sub : kronAct (limitMatrix π)
      (kronAct (W ^ t) w₀ - α • ∑ k ∈ Finset.range t, kronAct (W ^ (t - k)) (u k)) =
      kronAct (limitMatrix π) w₀ -
        α • ∑ k ∈ Finset.range t, kronAct (limitMatrix π) (u k) := by
    rw [kronAct_map_sub, ← kronAct_mul, hWInf_pow t, kronAct_map_smul]
    congr 2
    ext i m
    simp only [kronAct_apply, limitMatrix_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmk := congrArg (fun v ↦ (v i).ofLp m) (kronAct_mul (limitMatrix π) (W ^ (t - k)) (u k))
    rw [hWInf_pow (t - k)] at hmk
    simpa [kronAct_apply, limitMatrix_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] using hmk.symm
  rw [hlim_sub, kronAct_sub]
  ext i m
  simp only [Pi.sub_apply, Pi.smul_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_sum,
    Finset.sum_apply, kronAct_sub, smul_eq_mul, Finset.sum_sub_distrib]
  ring

/-- Equivalence between the Euclidean stacked norm `‖stackVec x‖` and `piKronNorm π x`
(Section 2, line 291). -/
theorem norm_stackVec_le_sqrt_max_mul_piKronNorm [Nonempty V] {π : V → ℝ} (hπ : ∀ i, 0 < π i)
    (x : V → EuclideanSpace ℝ (Fin d)) :
    let π_max := Finset.univ.sup' Finset.univ_nonempty π
    ‖stackVec x‖ ≤ Real.sqrt π_max * piKronNorm π x := by
  intro π_max
  have hmax_pos : 0 ≤ π_max :=
    (hπ (Classical.arbitrary V)).le.trans (Finset.le_sup' π (Finset.mem_univ _))
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (piKronNorm_nonneg π x))).mp ?_
  rw [norm_stackVec_sq, mul_pow, Real.sq_sqrt hmax_pos, piKronNorm_sq hπ, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : π i ≤ π_max := Finset.le_sup' π (Finset.mem_univ i)
  calc ‖x i‖ ^ 2 = π i * ((π i)⁻¹ * ‖x i‖ ^ 2) := by
        rw [← mul_assoc, mul_inv_cancel₀ (hπ i).ne', one_mul]
    _ ≤ π_max * ((π i)⁻¹ * ‖x i‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hle (mul_nonneg (inv_nonneg.mpr (hπ i).le) (sq_nonneg _))

theorem piKronNorm_le_inv_sqrt_min_mul_norm_stackVec [Nonempty V] {π : V → ℝ}
    (hπ : ∀ i, 0 < π i) (x : V → EuclideanSpace ℝ (Fin d)) :
    let π_min := Finset.univ.inf' Finset.univ_nonempty π
    piKronNorm π x ≤ (Real.sqrt π_min)⁻¹ * ‖stackVec x‖ := by
  intro π_min
  have hmin_pos : 0 < π_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hπ i
  refine (sq_le_sq₀ (piKronNorm_nonneg π x)
    (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _))).mp ?_
  rw [piKronNorm_sq hπ, mul_pow, inv_pow, Real.sq_sqrt hmin_pos.le, norm_stackVec_sq,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : π_min ≤ π i := Finset.inf'_le π (Finset.mem_univ i)
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hmin_pos hle) (sq_nonneg _)

/-- Section 3 unnumbered consensus intuition lemma (repaired `+` sign, lines 361–398):
under `(G1)` and `(G2)`, there exist graph-determined constants $D > 0$ and $\zeta \in (0, 1)$
such that for any $\alpha \ge 0$, initial state $w_0$, and bounded gradient sequence
$u(s) = \nabla F(z(s))$ (`BddAbove`),
$\|w(t) - n\pi \otimes \bar w(t)\| \le D \zeta^t \|w(0)\| + \frac{(\alpha D)\zeta}{1 - \zeta}
\sup_{s \ge 0} \|\nabla F(z(s))\|$ for all $t \ge 0$. -/
theorem exists_section3_consensus_bound {G : Digraph V} [Nonempty V]
    (hG1 : HasSelfLoops G) (hG2 : IsStronglyConnected G) :
    ∃ D ζ : ℝ, 0 < D ∧ 0 < ζ ∧ ζ < 1 ∧
      ∀ {d : ℕ} {α : ℝ}, 0 ≤ α →
        ∀ (w₀ : V → EuclideanSpace ℝ (Fin d)) (u : ℕ → V → EuclideanSpace ℝ (Fin d)),
          BddAbove (Set.range fun s : ℕ ↦ ‖stackVec (u s)‖) →
          ∀ t : ℕ,
            ‖stackVec (wPerturbedSeq (pushWeightMatrix G) α w₀ u t -
              kronTensor ((Fintype.card V : ℝ) • stationaryDist G hG1 hG2)
                (avgVec (wPerturbedSeq (pushWeightMatrix G) α w₀ u t)))‖ ≤
              D * ζ ^ t * ‖stackVec w₀‖ +
                ((α * D) * ζ / (1 - ζ)) * (⨆ s : ℕ, ‖stackVec (u s)‖) := by
  classical
  let W := pushWeightMatrix G
  let π := stationaryDist G hG1 hG2
  let WInf := limitMatrix π
  obtain ⟨hπ0, hπ_sum0, hWπ0⟩ := stationaryDist_spec hG1 hG2
  have hπ : ∀ i, 0 < π i := hπ0
  have hπ_sum : ∑ i : V, π i = 1 := hπ_sum0
  have hWπ : W *ᵥ π = π := hWπ0
  have hcol : ∀ j, ∑ i, W i j = 1 := sum_col_pushWeightMatrix hG1
  let π_min : ℝ := Finset.univ.inf' Finset.univ_nonempty π
  let π_max : ℝ := Finset.univ.sup' Finset.univ_nonempty π
  have hmin_pos : 0 < π_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hπ i
  have hmax_pos : 0 < π_max := lt_of_lt_of_le hmin_pos
    ((Finset.inf'_le π (Finset.mem_univ (Classical.arbitrary V))).trans
      (Finset.le_sup' π (Finset.mem_univ (Classical.arbitrary V))))
  let D : ℝ := max 2 (Real.sqrt π_max * (Real.sqrt π_min)⁻¹ * 2)
  let ζ : ℝ := max (sigmaW G hG1 hG2) (1 / 2)
  have hD_pos : 0 < D := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hζ_pos : 0 < ζ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hζ_lt : ζ < 1 := max_lt (sigmaW_lt_one hG1 hG2) (by norm_num)
  have hpow_diff : ∀ m : ℕ, m ≥ 1 → W ^ m - WInf = (W - WInf) ^ m := by
    intro m hm
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction l with
    | zero => simp
    | succ l ih =>
      have hexp : 1 + (l + 1) = (1 + l) + 1 := by omega
      rw [hexp, pow_succ, pow_succ, ← ih]
      have h1 : WInf * W = WInf := limitMatrix_mul_of_colStochastic hcol π
      have h2 : W ^ (1 + l) * WInf = WInf := by
        have hw : ∀ k : ℕ, W ^ k * WInf = WInf := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk => rw [pow_succ', Matrix.mul_assoc, ihk, mul_limitMatrix_of_mulVec_eq hWπ]
        exact hw (1 + l)
      have h3 : WInf * WInf = WInf := limitMatrix_mul_limitMatrix hπ_sum
      calc W ^ (1 + l) * W - WInf
          = W ^ (1 + l) * W - WInf * W - W ^ (1 + l) * WInf + WInf * WInf := by
              rw [h1, h2, h3]
              abel
        _ = (W ^ (1 + l) - WInf) * (W - WInf) := by
              simp only [sub_mul, mul_sub]
              abel
  have hop_pi : ∀ m : ℕ, piOpNorm π (W ^ m - WInf) ≤ 2 * ζ ^ m := by
    intro m
    rcases m with _ | m
    · rw [pow_zero, pow_zero, mul_one]
      have htri := piOpNorm_sub_le π (1 : Matrix V V ℝ) WInf
      have h1_le := piOpNorm_one hπ
      have hWInf_eq := piOpNorm_limitMatrix hG1 hG2
      linarith
    · have hm1 : m + 1 ≥ 1 := Nat.succ_pos m
      rw [hpow_diff (m + 1) hm1]
      calc piOpNorm π ((W - WInf) ^ (m + 1))
          ≤ (sigmaW G hG1 hG2) ^ (m + 1) := piOpNorm_pow_le hπ (W - WInf) (m + 1)
        _ ≤ ζ ^ (m + 1) := pow_le_pow_left₀ (sigmaW_nonneg hG1 hG2) (le_max_left _ _) (m + 1)
        _ ≤ 2 * ζ ^ (m + 1) := by linarith [pow_nonneg hζ_pos.le (m + 1)]
  refine ⟨D, ζ, hD_pos, hζ_pos, hζ_lt, ?_⟩
  intro d α hα w₀ u hbdd t
  have hM_nonneg : 0 ≤ ⨆ s : ℕ, ‖stackVec (u s)‖ :=
    (norm_nonneg (stackVec (u 0))).trans (le_ciSup hbdd 0)
  have hact_euclid : ∀ (m : ℕ) (v : V → EuclideanSpace ℝ (Fin d)),
      ‖stackVec (kronAct (W ^ m - WInf) v)‖ ≤ D * ζ ^ m * ‖stackVec v‖ := by
    intro m v
    calc ‖stackVec (kronAct (W ^ m - WInf) v)‖
        ≤ Real.sqrt π_max * piKronNorm π (kronAct (W ^ m - WInf) v) :=
          norm_stackVec_le_sqrt_max_mul_piKronNorm hπ _
      _ ≤ Real.sqrt π_max * (piOpNorm π (W ^ m - WInf) * piKronNorm π v) :=
          mul_le_mul_of_nonneg_left (piKronNorm_kronAct_le hπ _ v) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt π_max * ((2 * ζ ^ m) * ((Real.sqrt π_min)⁻¹ * ‖stackVec v‖)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (hop_pi m)
            (piKronNorm_le_inv_sqrt_min_mul_norm_stackVec hπ v) (piKronNorm_nonneg π v)
            (by positivity)) (Real.sqrt_nonneg _)
      _ = (Real.sqrt π_max * (Real.sqrt π_min)⁻¹ * 2) * ζ ^ m * ‖stackVec v‖ := by ring
      _ ≤ D * ζ ^ m * ‖stackVec v‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hζ_pos.le m))
            (norm_nonneg _)
  rw [wPerturbedSeq_sub_kronTensor_eq hG1 hG2 α w₀ u t, stackVec_sub, stackVec_smul]
  have hsum_stack : ∀ (S : Finset ℕ) (f : ℕ → V → EuclideanSpace ℝ (Fin d)),
      stackVec (∑ k ∈ S, f k) = ∑ k ∈ S, stackVec (f k) := by
    intro S f
    ext ⟨i, l⟩
    simp [stackVec, WithLp.ofLp_sum]
  rw [hsum_stack]
  have htri1 : ‖stackVec (kronAct (W ^ t - WInf) w₀) -
        α • ∑ k ∈ Finset.range t, stackVec (kronAct (W ^ (t - k) - WInf) (u k))‖ ≤
      ‖stackVec (kronAct (W ^ t - WInf) w₀)‖ +
        α * ∑ k ∈ Finset.range t, ‖stackVec (kronAct (W ^ (t - k) - WInf) (u k))‖ := by
    calc ‖stackVec (kronAct (W ^ t - WInf) w₀) -
          α • ∑ k ∈ Finset.range t, stackVec (kronAct (W ^ (t - k) - WInf) (u k))‖
        ≤ ‖stackVec (kronAct (W ^ t - WInf) w₀)‖ +
            ‖α • ∑ k ∈ Finset.range t, stackVec (kronAct (W ^ (t - k) - WInf) (u k))‖ :=
          norm_sub_le _ _
      _ = ‖stackVec (kronAct (W ^ t - WInf) w₀)‖ +
            α * ‖∑ k ∈ Finset.range t, stackVec (kronAct (W ^ (t - k) - WInf) (u k))‖ := by
          rw [norm_smul, Real.norm_of_nonneg hα]
      _ ≤ ‖stackVec (kronAct (W ^ t - WInf) w₀)‖ +
            α * ∑ k ∈ Finset.range t, ‖stackVec (kronAct (W ^ (t - k) - WInf) (u k))‖ :=
          add_le_add_right (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hα) _
  have hgeom : ∑ k ∈ Finset.range t, ζ ^ (t - k) ≤ ζ / (1 - ζ) := by
    have hshift : ∑ k ∈ Finset.range t, ζ ^ (t - k) = ζ * ∑ j ∈ Finset.range t, ζ ^ j := by
      have hrefl := Finset.sum_range_reflect (fun j ↦ ζ ^ (j + 1)) t
      have hlhs : ∑ j ∈ Finset.range t, ζ ^ (t - 1 - j + 1) =
          ∑ k ∈ Finset.range t, ζ ^ (t - k) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjt : j < t := Finset.mem_range.mp hj
        rw [show t - 1 - j + 1 = t - j by omega]
      rw [← hlhs, hrefl, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ pow_succ' ζ j
    have hsub_pos : 0 < 1 - ζ := sub_pos.mpr hζ_lt
    have hgeom_sum : ∑ j ∈ Finset.range t, ζ ^ j ≤ 1 / (1 - ζ) := by
      rw [geom_sum_eq hζ_lt.ne]
      have hrw : (ζ ^ t - 1) / (ζ - 1) = (1 - ζ ^ t) / (1 - ζ) := by
        have hs : ζ - 1 = -(1 - ζ) := by ring
        rw [hs, div_neg, neg_div', neg_sub]
      rw [hrw]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hζ_pos.le t]) hsub_pos.le
    calc ∑ k ∈ Finset.range t, ζ ^ (t - k)
        = ζ * ∑ j ∈ Finset.range t, ζ ^ j := hshift
      _ ≤ ζ * (1 / (1 - ζ)) := mul_le_mul_of_nonneg_left hgeom_sum hζ_pos.le
      _ = ζ / (1 - ζ) := mul_one_div ζ (1 - ζ)
  have hsum_bound : ∑ k ∈ Finset.range t, ‖stackVec (kronAct (W ^ (t - k) - WInf) (u k))‖ ≤
      D * (⨆ s : ℕ, ‖stackVec (u s)‖) * (ζ / (1 - ζ)) := by
    calc ∑ k ∈ Finset.range t, ‖stackVec (kronAct (W ^ (t - k) - WInf) (u k))‖
        ≤ ∑ k ∈ Finset.range t, D * ζ ^ (t - k) * ‖stackVec (u k)‖ :=
          Finset.sum_le_sum fun k _ ↦ hact_euclid (t - k) (u k)
      _ ≤ ∑ k ∈ Finset.range t, D * (⨆ s : ℕ, ‖stackVec (u s)‖) * ζ ^ (t - k) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have huk : ‖stackVec (u k)‖ ≤ ⨆ s : ℕ, ‖stackVec (u s)‖ := le_ciSup hbdd k
          have hm := mul_le_mul_of_nonneg_left huk
            (mul_nonneg hD_pos.le (pow_nonneg hζ_pos.le (t - k)))
          linarith
      _ = D * (⨆ s : ℕ, ‖stackVec (u s)‖) * ∑ k ∈ Finset.range t, ζ ^ (t - k) := by
          rw [Finset.mul_sum]
      _ ≤ D * (⨆ s : ℕ, ‖stackVec (u s)‖) * (ζ / (1 - ζ)) :=
          mul_le_mul_of_nonneg_left hgeom (mul_nonneg hD_pos.le hM_nonneg)
  calc ‖stackVec (kronAct (W ^ t - WInf) w₀) -
        α • ∑ k ∈ Finset.range t, stackVec (kronAct (W ^ (t - k) - WInf) (u k))‖
      ≤ ‖stackVec (kronAct (W ^ t - WInf) w₀)‖ +
          α * ∑ k ∈ Finset.range t, ‖stackVec (kronAct (W ^ (t - k) - WInf) (u k))‖ := htri1
    _ ≤ D * ζ ^ t * ‖stackVec w₀‖ +
          α * (D * (⨆ s : ℕ, ‖stackVec (u s)‖) * (ζ / (1 - ζ))) :=
        add_le_add (hact_euclid t w₀) (mul_le_mul_of_nonneg_left hsum_bound hα)
    _ = D * ζ ^ t * ‖stackVec w₀‖ +
          ((α * D) * ζ / (1 - ζ)) * (⨆ s : ℕ, ‖stackVec (u s)‖) := by ring

end KroneckerFinite

end Papers.arxiv_2302_08779
