module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Baranov, Andrei Lishanskii, Dimitris
   Papathanasiou, "Hypercyclic shifts on lattice graphs", arXiv:2312.13934v1,
   https://arxiv.org/abs/2312.13934v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13934.OneCoordinateShift

import TauCeti.Analysis.Normed.Lp.Basic

/-!
# General-Weight Diagonal Fibers and Bilateral Lattice Remark

This module formalizes the Section 5 Remark of `arXiv:2312.13934v1` (`main.tex`, lines 947–957)
under standard Lean axioms:

1. **General-weight diagonal fiber transitions on $\tilde{G}_\infty$**: for arbitrary weights $\mu$
   on $\mathbb{N} \times \mathbb{Z}$, decomposing $\ell^p(\mathbb{N} \times \mathbb{Z}, \mu)$ and
   $c_0(\mathbb{N} \times \mathbb{Z}, \mu)$ along diagonals $D_k = \{(i, k - i) \mid i \in
   \mathbb{N}\}$ exhibits the $k$-th fiber of $\tilde{B} f$ as $(I + B_0)(f_{k+1})$ acting from
   $\ell^p(\mathbb{N}, \mu|_{D_{k+1}})$ to $\ell^p(\mathbb{N}, \mu|_{D_k})$ (respectively $c_0$).
2. **Bilateral $\mathbb{Z} \times \mathbb{Z}$ lattice shift**: when $\mu$ on $\mathbb{Z} \times
   \mathbb{Z}$ depends only on the first coordinate ($\mu(i, j) = \mu_0(i)$), the bounded backward
   shift $B$ is isometrically conjugate to the bilateral generalized shift $B_{I + B_0}$ acting on
   $\ell^p(\mathbb{Z}, \ell^p(\mathbb{Z}, \mu_0))$ and $c_0(\mathbb{Z}, c_0(\mathbb{Z}, \mu_0))$,
   where $B_0$ is the bounded bilateral backward shift on $\mathbb{Z}$.

## Main declarations

- **General-weight diagonal fibers (`main.tex`, lines 949–952)**:
  `diagFiberWeight`, `unrootedHalfFiberEquivLp`, `unrootedHalfFiberEquivC0`,
  `diagFiberIdLp`, `diagFiberShiftLp`, `unrootedHalfFiberEquivLp_shift_eq`,
  `diagFiberIdC0`, `diagFiberShiftC0`, `unrootedHalfFiberEquivC0_shift_eq`.
- **Bilateral $\mathbb{Z} \times \mathbb{Z}$ lattice shift (`main.tex`, lines 954–957)**:
  `bilateralIntDigraph`, `bilateralShiftLp`, `bilateralShiftC0`, `bilateralLatticeDigraph`,
  `bilateralLatticeDiagEquivLp`, `bilateralLatticeDiagEquivC0`,
  `bilateralLatticeDiagEquivLp_conj`, `bilateralLatticeDiagEquivC0_conj`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.13934v1`, Section 5 Remark,
lines 947–957).

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_13934

/-! ### 1. Section 5 Remark, Part 1: general-weight diagonal fibers $D_{k+1} \to D_k$ -/

section GeneralWeightFibers

/-- Weight restricted to the $k$-th diagonal $D_k = \{(i, k - i) \mid i \in \mathbb{N}\}$ inside
$\tilde{G}_\infty$ (`main.tex`, lines 949–952). -/
def diagFiberWeight (μ : ℕ × ℤ → ℂ) (k : ℤ) (i : ℕ) : ℂ := μ (i, k - (i : ℤ))

@[simp, grind =] lemma diagFiberWeight_apply (μ : ℕ × ℤ → ℂ) (k : ℤ) (i : ℕ) :
    diagFiberWeight μ k i = μ (i, k - (i : ℤ)) := by rfl

/-- Nowhere-vanishing of `diagFiberWeight μ k` when `μ` is nowhere zero. -/
theorem diagFiberWeight_ne_zero {μ : ℕ × ℤ → ℂ} (hμ : ∀ v, μ v ≠ 0) (k : ℤ) (i : ℕ) :
    diagFiberWeight μ k i ≠ 0 := hμ (i, k - (i : ℤ))

private lemma halfDiag_diagFiberWeight_eq (μ : ℕ × ℤ → ℂ) (k : ℤ) (i : ℕ) :
    μ (halfDiagEquiv (k, i)) = diagFiberWeight μ k i := by
  rw [halfDiagEquiv_apply]; rfl

/-- General-weight diagonal fiber isometric linear equivalence
$\ell^p(\mathbb{N} \times \mathbb{Z}, \mu) \simeq_{\ell_i}
\ell^p(\mathbb{Z}, k \mapsto \ell^p(\mathbb{N}, \mu|_{D_k}))$ (`1 ≤ p < ∞`, `main.tex`,
lines 949–952). -/
noncomputable def unrootedHalfFiberEquivLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (μ : ℕ × ℤ → ℂ) (hμ : ∀ v, μ v ≠ 0) :
    WeightedLp μ hμ p ≃ₗᵢ[ℂ]
      lp (fun k : ℤ ↦ WeightedLp (diagFiberWeight μ k) (diagFiberWeight_ne_zero hμ k) p) p :=
  weightedLpFiberDecompEquiv p hp halfDiagEquiv μ hμ (diagFiberWeight μ)
    (diagFiberWeight_ne_zero hμ) (halfDiag_diagFiberWeight_eq μ)

@[simp, grind =] lemma unrootedHalfFiberEquivLp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (μ : ℕ × ℤ → ℂ) (hμ : ∀ v, μ v ≠ 0) (f : WeightedLp μ hμ p) (k : ℤ) (i : ℕ) :
    unrootedHalfFiberEquivLp p hp μ hμ f k i = f (i, k - (i : ℤ)) := by
  rw [unrootedHalfFiberEquivLp, weightedLpFiberDecompEquiv_apply, halfDiagEquiv_apply]

@[simp, grind =] lemma unrootedHalfFiberEquivLp_symm_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (μ : ℕ × ℤ → ℂ) (hμ : ∀ v, μ v ≠ 0)
    (F : lp (fun k : ℤ ↦ WeightedLp (diagFiberWeight μ k) (diagFiberWeight_ne_zero hμ k) p) p)
    (v : ℕ × ℤ) : (unrootedHalfFiberEquivLp p hp μ hμ).symm F v = F ((v.1 : ℤ) + v.2) v.1 := by
  rw [unrootedHalfFiberEquivLp, weightedLpFiberDecompEquiv_symm_apply, halfDiagEquiv_symm_apply]

/-- General-weight diagonal fiber isometric linear equivalence
$c_0(\mathbb{N} \times \mathbb{Z}, \mu) \simeq_{\ell_i}
c_0(\mathbb{Z}, k \mapsto c_0(\mathbb{N}, \mu|_{D_k}))$ (`main.tex`, lines 949–952). -/
noncomputable def unrootedHalfFiberEquivC0 (μ : ℕ × ℤ → ℂ) (hμ : ∀ v, μ v ≠ 0) :
    WeightedC0 μ hμ ≃ₗᵢ[ℂ]
      C0DirectSum ℂ (fun k : ℤ ↦ WeightedC0 (diagFiberWeight μ k) (diagFiberWeight_ne_zero hμ k)) :=
  weightedC0FiberDecompEquiv halfDiagEquiv μ hμ (diagFiberWeight μ)
    (diagFiberWeight_ne_zero hμ) (halfDiag_diagFiberWeight_eq μ)

@[simp, grind =] lemma unrootedHalfFiberEquivC0_apply (μ : ℕ × ℤ → ℂ) (hμ : ∀ v, μ v ≠ 0)
    (f : WeightedC0 μ hμ) (k : ℤ) (i : ℕ) :
    unrootedHalfFiberEquivC0 μ hμ f k i = f (i, k - (i : ℤ)) := by
  rw [unrootedHalfFiberEquivC0, weightedC0FiberDecompEquiv_apply, halfDiagEquiv_apply]

@[simp, grind =] lemma unrootedHalfFiberEquivC0_symm_apply (μ : ℕ × ℤ → ℂ) (hμ : ∀ v, μ v ≠ 0)
    (F : C0DirectSum ℂ
      (fun k : ℤ ↦ WeightedC0 (diagFiberWeight μ k) (diagFiberWeight_ne_zero hμ k)))
    (v : ℕ × ℤ) : (unrootedHalfFiberEquivC0 μ hμ).symm F v = F ((v.1 : ℤ) + v.2) v.1 := by
  rw [unrootedHalfFiberEquivC0, weightedC0FiberDecompEquiv_symm_apply, halfDiagEquiv_symm_apply]

/-- The bounded identity transition $I : \ell^p(\mathbb{N}, \mu|_{D_{k+1}}) \to
\ell^p(\mathbb{N}, \mu|_{D_k})$ induced by horizontal edges $(i, k - i) \to (i, k + 1 - i)$ when
$\tilde{B}$ is bounded (`main.tex`, lines 950–952). -/
noncomputable def diagFiberIdLp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {hfin : ∀ v, (chi unrootedHalfDigraph v).Finite} {μ : ℕ × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    (Btilde : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p)
    (hBtilde : ∀ f v, Btilde f v = backwardShiftFun unrootedHalfDigraph hfin f v) (k : ℤ) :
    WeightedLp (diagFiberWeight μ (k + 1)) (diagFiberWeight_ne_zero hμ (k + 1)) p →L[ℂ]
      WeightedLp (diagFiberWeight μ k) (diagFiberWeight_ne_zero hμ k) p :=
  SequenceSpace.WeightedLp.changeWeight ℂ
    (fun i ↦ norm_pos_iff.mpr (diagFiberWeight_ne_zero hμ k i))
    (fun i ↦ norm_pos_iff.mpr (diagFiberWeight_ne_zero hμ (k + 1) i))
    (norm_nonneg Btilde) fun i ↦ by
      dsimp only [diagFiberWeight]
      rw [show k + 1 - (i : ℤ) = k - (i : ℤ) + 1 by ring]
      exact norm_mul_le_opNorm_mul_adj_unrootedHalf_lp hBtilde
        ((unrootedHalfDigraph_adj _ _).mpr (Or.inl ⟨rfl, rfl⟩))

@[simp, grind =] lemma diagFiberIdLp_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {hfin : ∀ v, (chi unrootedHalfDigraph v).Finite} {μ : ℕ × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    (Btilde : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p)
    (hBtilde : ∀ f v, Btilde f v = backwardShiftFun unrootedHalfDigraph hfin f v) (k : ℤ)
    (g : WeightedLp (diagFiberWeight μ (k + 1)) (diagFiberWeight_ne_zero hμ (k + 1)) p) (i : ℕ) :
    diagFiberIdLp Btilde hBtilde k g i = g i := by
  rw [diagFiberIdLp]; exact SequenceSpace.WeightedLp.changeWeight_apply ℂ _ _ _ _ g i

/-- The bounded unilateral shift transition $B_0 : \ell^p(\mathbb{N}, \mu|_{D_{k+1}}) \to
\ell^p(\mathbb{N}, \mu|_{D_k})$ induced by vertical edges $(i, k - i) \to (i + 1, k - i)$ when
$\tilde{B}$ is bounded (`1 ≤ p < ∞`, `main.tex`, lines 950–952). -/
noncomputable def diagFiberShiftLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {hfin : ∀ v, (chi unrootedHalfDigraph v).Finite} {μ : ℕ × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    (Btilde : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p)
    (hBtilde : ∀ f v, Btilde f v = backwardShiftFun unrootedHalfDigraph hfin f v) (k : ℤ) :
    WeightedLp (diagFiberWeight μ (k + 1)) (diagFiberWeight_ne_zero hμ (k + 1)) p →L[ℂ]
      WeightedLp (diagFiberWeight μ k) (diagFiberWeight_ne_zero hμ k) p :=
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hsum : ∀ (g : WeightedLp (diagFiberWeight μ (k + 1))
        (diagFiberWeight_ne_zero hμ (k + 1)) p) (s : Finset ℕ),
      ∑ i ∈ s, ‖diagFiberWeight μ k i * g (i + 1)‖ ^ p.toReal ≤
        (‖Btilde‖ * ‖g‖) ^ p.toReal := fun g s ↦ by
    have hpt : ∀ i, ‖diagFiberWeight μ k i * g (i + 1)‖ ≤
        ‖Btilde‖ * ‖diagFiberWeight μ (k + 1) (i + 1) * g (i + 1)‖ := fun i ↦ by
      dsimp only [diagFiberWeight]
      rw [show k + 1 - ((i + 1 : ℕ) : ℤ) = k - (i : ℤ) by push_cast; ring,
        norm_mul, norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (norm_mul_le_opNorm_mul_adj_unrootedHalf_lp hBtilde
          ((unrootedHalfDigraph_adj _ _).mpr (Or.inr ⟨rfl, rfl⟩))) (norm_nonneg _)
    calc ∑ i ∈ s, ‖diagFiberWeight μ k i * g (i + 1)‖ ^ p.toReal
        ≤ ∑ i ∈ s, (‖Btilde‖ * ‖diagFiberWeight μ (k + 1) (i + 1) * g (i + 1)‖) ^ p.toReal :=
          Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hpt i) hp_pos.le
      _ = ‖Btilde‖ ^ p.toReal * ∑ m ∈ s.map (addLeftEmbedding 1),
            ‖diagFiberWeight μ (k + 1) m * g m‖ ^ p.toReal := by
          rw [Finset.mul_sum, Finset.sum_map]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _), add_comm i 1]; rfl
      _ ≤ ‖Btilde‖ ^ p.toReal * ‖g‖ ^ p.toReal := by
          rw [← norm_toUnweightedLp g]
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (norm_nonneg _) _)
          simpa only [toUnweightedLp_apply] using
            lp.sum_rpow_le_norm_rpow hp_pos (toUnweightedLp g) _
      _ = (‖Btilde‖ * ‖g‖) ^ p.toReal := (Real.mul_rpow (norm_nonneg _) (norm_nonneg g)).symm
  LinearMap.mkContinuous
    { toFun := fun g ↦ mkWeightedLp (hμ := diagFiberWeight_ne_zero hμ k) (fun i ↦ g (i + 1))
        (mem_of_forall_sum_le_weightedLp (hsum g))
      map_add' := fun _ _ ↦ SequenceSpace.WeightedLp.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ SequenceSpace.WeightedLp.ext fun _ ↦ by simp }
    ‖Btilde‖ fun g ↦ norm_le_of_forall_sum_le_weightedLp hp_pos
      (mul_nonneg (norm_nonneg _) (norm_nonneg g)) fun s ↦ by
        simpa only [LinearMap.coe_mk, AddHom.coe_mk, mkWeightedLp_apply] using hsum g s

@[simp, grind =] lemma diagFiberShiftLp_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {hfin : ∀ v, (chi unrootedHalfDigraph v).Finite} {μ : ℕ × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    (Btilde : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p)
    (hBtilde : ∀ f v, Btilde f v = backwardShiftFun unrootedHalfDigraph hfin f v) (k : ℤ)
    (g : WeightedLp (diagFiberWeight μ (k + 1)) (diagFiberWeight_ne_zero hμ (k + 1)) p) (i : ℕ) :
    diagFiberShiftLp hp Btilde hBtilde k g i = g (i + 1) := by
  simpa only [diagFiberShiftLp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    using mkWeightedLp_apply (hμ := diagFiberWeight_ne_zero hμ k) (fun j ↦ g (j + 1)) _ i

/-- **Section 5 Remark (`main.tex`, lines 949–952) on $\ell^p$**: for general weights $\mu$ on
$\tilde{G}_\infty$, under `unrootedHalfFiberEquivLp`, the $k$-th fiber of $\tilde{B} f$ equals
$(I + B_0)(f_{k+1})$ acting from $\ell^p(\mathbb{N}, \mu|_{D_{k+1}})$ to
$\ell^p(\mathbb{N}, \mu|_{D_k})$. -/
theorem unrootedHalfFiberEquivLp_shift_eq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {hfin : ∀ v, (chi unrootedHalfDigraph v).Finite} {μ : ℕ × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {Btilde : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hBtilde : ∀ f v, Btilde f v = backwardShiftFun unrootedHalfDigraph hfin f v)
    (f : WeightedLp μ hμ p) (k : ℤ) :
    unrootedHalfFiberEquivLp p hp μ hμ (Btilde f) k =
      (diagFiberIdLp Btilde hBtilde k + diagFiberShiftLp hp Btilde hBtilde k)
        (unrootedHalfFiberEquivLp p hp μ hμ f (k + 1)) := by
  refine SequenceSpace.WeightedLp.ext fun i ↦ ?_
  simp only [unrootedHalfFiberEquivLp_apply, add_apply, SequenceSpace.WeightedLp.coe_add,
    Pi.add_apply, diagFiberIdLp_apply, diagFiberShiftLp_apply, hBtilde,
    backwardShiftFun_unrootedHalf]
  rw [show k - (i : ℤ) + 1 = k + 1 - (i : ℤ) by omega,
    show k + 1 - ((i + 1 : ℕ) : ℤ) = k - (i : ℤ) by push_cast; omega]

/-- The bounded identity transition $I : c_0(\mathbb{N}, \mu|_{D_{k+1}}) \to
c_0(\mathbb{N}, \mu|_{D_k})$ induced by horizontal edges when $\tilde{B}$ is bounded on $c_0$. -/
noncomputable def diagFiberIdC0
    {hfin : ∀ v, (chi unrootedHalfDigraph v).Finite} {μ : ℕ × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    (Btilde : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ)
    (hBtilde : ∀ f v, Btilde f v = backwardShiftFun unrootedHalfDigraph hfin f v) (k : ℤ) :
    WeightedC0 (diagFiberWeight μ (k + 1)) (diagFiberWeight_ne_zero hμ (k + 1)) →L[ℂ]
      WeightedC0 (diagFiberWeight μ k) (diagFiberWeight_ne_zero hμ k) :=
  have hpt : ∀ (g : ℕ → ℂ) (i : ℕ), ‖diagFiberWeight μ k i * g i‖ ≤
      ‖Btilde‖ * ‖diagFiberWeight μ (k + 1) i * g i‖ := fun g i ↦ by
    dsimp only [diagFiberWeight]
    rw [show k + 1 - (i : ℤ) = k - (i : ℤ) + 1 by ring, norm_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (norm_mul_le_opNorm_mul_adj_unrootedHalf_c0 hBtilde
        ((unrootedHalfDigraph_adj _ _).mpr (Or.inl ⟨rfl, rfl⟩))) (norm_nonneg _)
  LinearMap.mkContinuous
    { toFun := fun g ↦ ⟨g, by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (hpt g) ?_
        simpa only [mul_zero] using
          (tendsto_zero_iff_norm_tendsto_zero.mp g.tendsto_mul).const_mul ‖Btilde‖⟩
      map_add' := fun _ _ ↦ WeightedC0.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ WeightedC0.ext fun _ ↦ rfl }
    ‖Btilde‖ fun g ↦ WeightedC0.norm_le_of_forall_le
      (mul_nonneg (norm_nonneg Btilde) (norm_nonneg g)) fun i ↦
        (hpt g i).trans (mul_le_mul_of_nonneg_left
          (WeightedC0.norm_mul_apply_le_norm g i) (norm_nonneg Btilde))

@[simp, grind =] lemma diagFiberIdC0_apply
    {hfin : ∀ v, (chi unrootedHalfDigraph v).Finite} {μ : ℕ × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    (Btilde : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ)
    (hBtilde : ∀ f v, Btilde f v = backwardShiftFun unrootedHalfDigraph hfin f v) (k : ℤ)
    (g : WeightedC0 (diagFiberWeight μ (k + 1)) (diagFiberWeight_ne_zero hμ (k + 1))) (i : ℕ) :
    diagFiberIdC0 Btilde hBtilde k g i = g i := by rfl

/-- The bounded unilateral shift transition $B_0 : c_0(\mathbb{N}, \mu|_{D_{k+1}}) \to
c_0(\mathbb{N}, \mu|_{D_k})$ induced by vertical edges when $\tilde{B}$ is bounded on $c_0$. -/
noncomputable def diagFiberShiftC0
    {hfin : ∀ v, (chi unrootedHalfDigraph v).Finite} {μ : ℕ × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    (Btilde : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ)
    (hBtilde : ∀ f v, Btilde f v = backwardShiftFun unrootedHalfDigraph hfin f v) (k : ℤ) :
    WeightedC0 (diagFiberWeight μ (k + 1)) (diagFiberWeight_ne_zero hμ (k + 1)) →L[ℂ]
      WeightedC0 (diagFiberWeight μ k) (diagFiberWeight_ne_zero hμ k) :=
  have hpt : ∀ (g : ℕ → ℂ) (i : ℕ), ‖diagFiberWeight μ k i * g (i + 1)‖ ≤
      ‖Btilde‖ * ‖diagFiberWeight μ (k + 1) (i + 1) * g (i + 1)‖ := fun g i ↦ by
    dsimp only [diagFiberWeight]
    rw [show k + 1 - ((i + 1 : ℕ) : ℤ) = k - (i : ℤ) by push_cast; ring,
      norm_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (norm_mul_le_opNorm_mul_adj_unrootedHalf_c0 hBtilde
        ((unrootedHalfDigraph_adj _ _).mpr (Or.inr ⟨rfl, rfl⟩))) (norm_nonneg _)
  LinearMap.mkContinuous
    { toFun := fun g ↦ ⟨fun i ↦ g (i + 1), by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hg : Filter.Tendsto
            (fun i : ℕ ↦ ‖diagFiberWeight μ (k + 1) (i + 1) * g (i + 1)‖)
            Filter.cofinite (nhds 0) :=
          (tendsto_zero_iff_norm_tendsto_zero.mp g.tendsto_mul).comp
            Nat.succ_injective.tendsto_cofinite
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (hpt g) ?_
        simpa only [mul_zero] using hg.const_mul ‖Btilde‖⟩
      map_add' := fun _ _ ↦ WeightedC0.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ WeightedC0.ext fun _ ↦ rfl }
    ‖Btilde‖ fun g ↦ WeightedC0.norm_le_of_forall_le
      (mul_nonneg (norm_nonneg Btilde) (norm_nonneg g)) fun i ↦
        (hpt g i).trans (mul_le_mul_of_nonneg_left
          (WeightedC0.norm_mul_apply_le_norm g (i + 1)) (norm_nonneg Btilde))

@[simp, grind =] lemma diagFiberShiftC0_apply
    {hfin : ∀ v, (chi unrootedHalfDigraph v).Finite} {μ : ℕ × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    (Btilde : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ)
    (hBtilde : ∀ f v, Btilde f v = backwardShiftFun unrootedHalfDigraph hfin f v) (k : ℤ)
    (g : WeightedC0 (diagFiberWeight μ (k + 1)) (diagFiberWeight_ne_zero hμ (k + 1))) (i : ℕ) :
    diagFiberShiftC0 Btilde hBtilde k g i = g (i + 1) := by rfl

/-- **Section 5 Remark (`main.tex`, lines 949–952) on $c_0$**: for general weights $\mu$ on
$\tilde{G}_\infty$, under `unrootedHalfFiberEquivC0`, the $k$-th fiber of $\tilde{B} f$ equals
$(I + B_0)(f_{k+1})$ acting from $c_0(\mathbb{N}, \mu|_{D_{k+1}})$ to
$c_0(\mathbb{N}, \mu|_{D_k})$. -/
theorem unrootedHalfFiberEquivC0_shift_eq
    {hfin : ∀ v, (chi unrootedHalfDigraph v).Finite} {μ : ℕ × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {Btilde : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hBtilde : ∀ f v, Btilde f v = backwardShiftFun unrootedHalfDigraph hfin f v)
    (f : WeightedC0 μ hμ) (k : ℤ) :
    unrootedHalfFiberEquivC0 μ hμ (Btilde f) k =
      (diagFiberIdC0 Btilde hBtilde k + diagFiberShiftC0 Btilde hBtilde k)
        (unrootedHalfFiberEquivC0 μ hμ f (k + 1)) := by
  refine WeightedC0.ext fun i ↦ ?_
  simp only [unrootedHalfFiberEquivC0_apply, add_apply, WeightedC0.coe_add,
    Pi.add_apply, diagFiberIdC0_apply, diagFiberShiftC0_apply, hBtilde,
    backwardShiftFun_unrootedHalf]
  rw [show k - (i : ℤ) + 1 = k + 1 - (i : ℤ) by omega,
    show k + 1 - ((i + 1 : ℕ) : ℤ) = k - (i : ℤ) by push_cast; omega]

end GeneralWeightFibers

/-! ### 2. Section 5 Remark, Part 2: bilateral $\mathbb{Z} \times \mathbb{Z}$ lattice shift -/

section BilateralLatticeRemark

/-- The bilateral directed line graph on $\mathbb{Z}$ with edges $n \to n + 1$. -/
def bilateralIntDigraph : Digraph ℤ where
  Adj n m := m = n + 1

@[simp, grind =] lemma bilateralIntDigraph_adj (n m : ℤ) :
    bilateralIntDigraph.Adj n m ↔ m = n + 1 := Iff.rfl

/-- Every vertex in `bilateralIntDigraph` has a finite set of children `{n + 1}`. -/
theorem chi_finite_bilateralInt (n : ℤ) : (chi bilateralIntDigraph n).Finite :=
  (Set.finite_singleton (n + 1)).subset fun _ hm ↦ mem_chi_iff.mp hm

/-- Pointwise formula for `backwardShiftFun` on `bilateralIntDigraph`. -/
@[simp] theorem backwardShiftFun_bilateralInt
    (hfin : ∀ n, (chi bilateralIntDigraph n).Finite) (f : ℤ → ℂ) (n : ℤ) :
    backwardShiftFun bilateralIntDigraph hfin f n = f (n + 1) := by
  rw [backwardShiftFun_eq_sum_finset _ hfin f (s := {n + 1}) (fun m ↦ by simp)]; simp

/-- Continuous linear bilateral backward shift `(B_0 f)(n) = f(n + 1)` on `WeightedLp μ₀ hμ₀ p`
(`1 ≤ p < ∞`, `μ₀ : ℤ → ℂ`). -/
noncomputable def bilateralShiftLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (μ₀ : ℤ → ℂ) (hμ₀ : ∀ n, μ₀ n ≠ 0) (C : ℝ) (hbdd : ∀ n : ℤ, ‖μ₀ n‖ ≤ C * ‖μ₀ (n + 1)‖) :
    WeightedLp μ₀ hμ₀ p →L[ℂ] WeightedLp μ₀ hμ₀ p :=
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  let C' : ℝ := max C 0
  have hC' : 0 ≤ C' := le_max_right C 0
  have hsum : ∀ (f : WeightedLp μ₀ hμ₀ p) (s : Finset ℤ),
      ∑ n ∈ s, ‖μ₀ n * f (n + 1)‖ ^ p.toReal ≤ (C' * ‖f‖) ^ p.toReal := fun f s ↦ by
    have hpt : ∀ n, ‖μ₀ n * f (n + 1)‖ ≤ C' * ‖μ₀ (n + 1) * f (n + 1)‖ := fun n ↦ by
      rw [norm_mul, norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((hbdd n).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)))
        (norm_nonneg _)
    calc ∑ n ∈ s, ‖μ₀ n * f (n + 1)‖ ^ p.toReal
        ≤ ∑ n ∈ s, (C' * ‖μ₀ (n + 1) * f (n + 1)‖) ^ p.toReal :=
          Finset.sum_le_sum fun n _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hpt n) hp_pos.le
      _ = C' ^ p.toReal * ∑ m ∈ s.map (Equiv.addRight (1 : ℤ)).toEmbedding,
            ‖μ₀ m * f m‖ ^ p.toReal := by
          rw [Finset.mul_sum, Finset.sum_map]
          exact Finset.sum_congr rfl fun _ _ ↦ Real.mul_rpow hC' (norm_nonneg _)
      _ ≤ C' ^ p.toReal * ‖f‖ ^ p.toReal := by
          rw [← norm_toUnweightedLp f]
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hC' _)
          simpa only [toUnweightedLp_apply] using
            lp.sum_rpow_le_norm_rpow hp_pos (toUnweightedLp f) _
      _ = (C' * ‖f‖) ^ p.toReal := (Real.mul_rpow hC' (norm_nonneg f)).symm
  LinearMap.mkContinuous
    { toFun := fun f ↦ mkWeightedLp (hμ := hμ₀) (fun n ↦ f (n + 1))
        (mem_of_forall_sum_le_weightedLp (hsum f))
      map_add' := fun _ _ ↦ SequenceSpace.WeightedLp.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ SequenceSpace.WeightedLp.ext fun _ ↦ by simp }
    C' fun f ↦ norm_le_of_forall_sum_le_weightedLp hp_pos (mul_nonneg hC' (norm_nonneg f))
      fun s ↦ by simpa only [LinearMap.coe_mk, AddHom.coe_mk, mkWeightedLp_apply] using hsum f s

@[simp, grind =] lemma bilateralShiftLp_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (μ₀ : ℤ → ℂ) (hμ₀ : ∀ n, μ₀ n ≠ 0) (C : ℝ) (hbdd : ∀ n : ℤ, ‖μ₀ n‖ ≤ C * ‖μ₀ (n + 1)‖)
    (f : WeightedLp μ₀ hμ₀ p) (n : ℤ) :
    bilateralShiftLp hp μ₀ hμ₀ C hbdd f n = f (n + 1) := by
  simpa only [bilateralShiftLp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
    using mkWeightedLp_apply (hμ := hμ₀) (fun m ↦ f (m + 1)) _ n

/-- Continuous linear bilateral backward shift `(B_0 f)(n) = f(n + 1)` on `WeightedC0 μ₀ hμ₀`
(`μ₀ : ℤ → ℂ`). -/
noncomputable def bilateralShiftC0 (μ₀ : ℤ → ℂ) (hμ₀ : ∀ n, μ₀ n ≠ 0)
    (C : ℝ) (hbdd : ∀ n : ℤ, ‖μ₀ n‖ ≤ C * ‖μ₀ (n + 1)‖) :
    WeightedC0 μ₀ hμ₀ →L[ℂ] WeightedC0 μ₀ hμ₀ :=
  let C' : ℝ := max C 0
  have hC' : 0 ≤ C' := le_max_right C 0
  have hpt : ∀ (f : ℤ → ℂ) (n : ℤ),
      ‖μ₀ n * f (n + 1)‖ ≤ C' * ‖μ₀ (n + 1) * f (n + 1)‖ := fun f n ↦ by
    rw [norm_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((hbdd n).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)))
      (norm_nonneg _)
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun n ↦ f (n + 1), by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hf : Filter.Tendsto (fun n : ℤ ↦ ‖μ₀ (n + 1) * f (n + 1)‖)
            Filter.cofinite (nhds 0) :=
          (tendsto_zero_iff_norm_tendsto_zero.mp f.tendsto_mul).comp
            (Equiv.addRight (1 : ℤ)).injective.tendsto_cofinite
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (hpt f) ?_
        simpa only [mul_zero] using hf.const_mul C'⟩
      map_add' := fun _ _ ↦ WeightedC0.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ WeightedC0.ext fun _ ↦ rfl }
    C' fun f ↦ WeightedC0.norm_le_of_forall_le (mul_nonneg hC' (norm_nonneg f)) fun n ↦
      (hpt f n).trans
        (mul_le_mul_of_nonneg_left (WeightedC0.norm_mul_apply_le_norm f (n + 1)) hC')

@[simp, grind =] lemma bilateralShiftC0_apply (μ₀ : ℤ → ℂ) (hμ₀ : ∀ n, μ₀ n ≠ 0)
    (C : ℝ) (hbdd : ∀ n : ℤ, ‖μ₀ n‖ ≤ C * ‖μ₀ (n + 1)‖) (f : WeightedC0 μ₀ hμ₀) (n : ℤ) :
    bilateralShiftC0 μ₀ hμ₀ C hbdd f n = f (n + 1) := by rfl

/-- The bilateral doubly-infinite directed lattice graph on $\mathbb{Z} \times \mathbb{Z}$ with
edges $(i, j) \to (i, j + 1)$ and $(i, j) \to (i + 1, j)$ (`main.tex`, line 954). -/
def bilateralLatticeDigraph : Digraph (ℤ × ℤ) where
  Adj u w := (w.1 = u.1 ∧ w.2 = u.2 + 1) ∨ (w.2 = u.2 ∧ w.1 = u.1 + 1)

lemma bilateralLatticeDigraph_def : bilateralLatticeDigraph =
    ⟨fun u w ↦ (w.1 = u.1 ∧ w.2 = u.2 + 1) ∨ (w.2 = u.2 ∧ w.1 = u.1 + 1)⟩ := by rfl

@[simp, grind =] lemma bilateralLatticeDigraph_adj (u w : ℤ × ℤ) :
    bilateralLatticeDigraph.Adj u w ↔
      (w.1 = u.1 ∧ w.2 = u.2 + 1) ∨ (w.2 = u.2 ∧ w.1 = u.1 + 1) := Iff.rfl

private noncomputable def bilateralChiFinset (i j : ℤ) : Finset (ℤ × ℤ) := by
  classical exact {(i, j + 1), (i + 1, j)}

private lemma mem_bilateralChiFinset_iff (i j : ℤ) (w : ℤ × ℤ) :
    w ∈ bilateralChiFinset i j ↔ (w.1 = i ∧ w.2 = j + 1) ∨ (w.2 = j ∧ w.1 = i + 1) := by
  classical simp only [bilateralChiFinset, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
  tauto

/-- Every vertex in `bilateralLatticeDigraph` has a finite set of children. -/
theorem chi_finite_bilateralLattice (v : ℤ × ℤ) : (chi bilateralLatticeDigraph v).Finite :=
  (bilateralChiFinset v.1 v.2).finite_toSet.subset fun w hw ↦
    Finset.mem_coe.mpr ((mem_bilateralChiFinset_iff v.1 v.2 w).mpr
      ((bilateralLatticeDigraph_adj v w).mp (mem_chi_iff.mp hw)))

/-- Explicit coordinate formula for `backwardShiftFun` on `bilateralLatticeDigraph`. -/
theorem backwardShiftFun_bilateralLattice
    (hfin : ∀ v, (chi bilateralLatticeDigraph v).Finite) (f : ℤ × ℤ → ℂ) (i j : ℤ) :
    backwardShiftFun bilateralLatticeDigraph hfin f (i, j) = f (i, j + 1) + f (i + 1, j) := by
  classical
  rw [backwardShiftFun_eq_sum_finset _ hfin f (fun u ↦ by
    rw [mem_bilateralChiFinset_iff, bilateralLatticeDigraph_adj])]
  exact Finset.sum_pair fun heq ↦ by have := congrArg Prod.fst heq; dsimp only at this; omega

private def intDiagEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun q := (q.2, q.1 - q.2)
  invFun v := (v.1 + v.2, v.1)
  left_inv q := Prod.ext (by dsimp only; ring) rfl
  right_inv v := Prod.ext rfl (by dsimp only; ring)

/-- Diagonal fiber isometric linear equivalence
$\ell^p(\mathbb{Z} \times \mathbb{Z}, \mu) \simeq_{\ell_i}
\ell^p(\mathbb{Z}, \ell^p(\mathbb{Z}, \mu_0))$ (`1 ≤ p < ∞`) when $\mu(i, j) = \mu_0(i)$
(`main.tex`, lines 954–955). -/
noncomputable def bilateralLatticeDiagEquivLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (μ : ℤ × ℤ → ℂ) (hμ : ∀ v, μ v ≠ 0) (μ₀ : ℤ → ℂ) (hμ₀ : ∀ i, μ₀ i ≠ 0)
    (hcoord : ∀ i j, μ (i, j) = μ₀ i) :
    WeightedLp μ hμ p ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ WeightedLp μ₀ hμ₀ p) p :=
  weightedLpFiberDecompEquiv p hp intDiagEquiv μ hμ (fun _ ↦ μ₀) (fun _ ↦ hμ₀)
    fun k i ↦ hcoord i (k - i)

@[simp, grind =] lemma bilateralLatticeDiagEquivLp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (μ : ℤ × ℤ → ℂ) (hμ : ∀ v, μ v ≠ 0) (μ₀ : ℤ → ℂ) (hμ₀ : ∀ i, μ₀ i ≠ 0)
    (hcoord : ∀ i j, μ (i, j) = μ₀ i) (f : WeightedLp μ hμ p) (k i : ℤ) :
    bilateralLatticeDiagEquivLp p hp μ hμ μ₀ hμ₀ hcoord f k i = f (i, k - i) :=
  weightedLpFiberDecompEquiv_apply p hp intDiagEquiv μ hμ (fun _ ↦ μ₀) (fun _ ↦ hμ₀)
    (fun k i ↦ hcoord i (k - i)) f k i

@[simp, grind =] lemma bilateralLatticeDiagEquivLp_symm_apply
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (μ : ℤ × ℤ → ℂ) (hμ : ∀ v, μ v ≠ 0) (μ₀ : ℤ → ℂ) (hμ₀ : ∀ i, μ₀ i ≠ 0)
    (hcoord : ∀ i j, μ (i, j) = μ₀ i) (F : lp (fun _ : ℤ ↦ WeightedLp μ₀ hμ₀ p) p)
    (v : ℤ × ℤ) :
    (bilateralLatticeDiagEquivLp p hp μ hμ μ₀ hμ₀ hcoord).symm F v = F (v.1 + v.2) v.1 :=
  weightedLpFiberDecompEquiv_symm_apply p hp intDiagEquiv μ hμ (fun _ ↦ μ₀) (fun _ ↦ hμ₀)
    (fun k i ↦ hcoord i (k - i)) F v

/-- Diagonal fiber isometric linear equivalence
$c_0(\mathbb{Z} \times \mathbb{Z}, \mu) \simeq_{\ell_i} c_0(\mathbb{Z}, c_0(\mathbb{Z}, \mu_0))$
when $\mu(i, j) = \mu_0(i)$ (`main.tex`, lines 954–955). -/
noncomputable def bilateralLatticeDiagEquivC0
    (μ : ℤ × ℤ → ℂ) (hμ : ∀ v, μ v ≠ 0) (μ₀ : ℤ → ℂ) (hμ₀ : ∀ i, μ₀ i ≠ 0)
    (hcoord : ∀ i j, μ (i, j) = μ₀ i) :
    WeightedC0 μ hμ ≃ₗᵢ[ℂ] C0DirectSum ℂ (fun _ : ℤ ↦ WeightedC0 μ₀ hμ₀) :=
  weightedC0FiberDecompEquiv intDiagEquiv μ hμ (fun _ ↦ μ₀) (fun _ ↦ hμ₀)
    fun k i ↦ hcoord i (k - i)

@[simp, grind =] lemma bilateralLatticeDiagEquivC0_apply
    (μ : ℤ × ℤ → ℂ) (hμ : ∀ v, μ v ≠ 0) (μ₀ : ℤ → ℂ) (hμ₀ : ∀ i, μ₀ i ≠ 0)
    (hcoord : ∀ i j, μ (i, j) = μ₀ i) (f : WeightedC0 μ hμ) (k i : ℤ) :
    bilateralLatticeDiagEquivC0 μ hμ μ₀ hμ₀ hcoord f k i = f (i, k - i) :=
  weightedC0FiberDecompEquiv_apply intDiagEquiv μ hμ (fun _ ↦ μ₀) (fun _ ↦ hμ₀)
    (fun k i ↦ hcoord i (k - i)) f k i

@[simp, grind =] lemma bilateralLatticeDiagEquivC0_symm_apply
    (μ : ℤ × ℤ → ℂ) (hμ : ∀ v, μ v ≠ 0) (μ₀ : ℤ → ℂ) (hμ₀ : ∀ i, μ₀ i ≠ 0)
    (hcoord : ∀ i j, μ (i, j) = μ₀ i) (F : C0DirectSum ℂ (fun _ : ℤ ↦ WeightedC0 μ₀ hμ₀))
    (v : ℤ × ℤ) :
    (bilateralLatticeDiagEquivC0 μ hμ μ₀ hμ₀ hcoord).symm F v = F (v.1 + v.2) v.1 :=
  weightedC0FiberDecompEquiv_symm_apply intDiagEquiv μ hμ (fun _ ↦ μ₀) (fun _ ↦ hμ₀)
    (fun k i ↦ hcoord i (k - i)) F v

/-- **Section 5 Remark (`main.tex`, lines 954–955) on $\ell^p$ (`1 ≤ p < ∞`)**: when $\mu$ on
$\mathbb{Z} \times \mathbb{Z}$ depends only on the first coordinate ($\mu(i, j) = \mu_0(i)$), any
bounded backward shift $B$ on `WeightedLp μ hμ p` is isometrically conjugate via
`bilateralLatticeDiagEquivLp` to `generalizedShiftLp p (1 + B₀)`, where $B_0$ is the bounded
bilateral backward shift on `WeightedLp μ₀ hμ₀ p`. -/
theorem bilateralLatticeDiagEquivLp_conj {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {hfin : ∀ v, (chi bilateralLatticeDigraph v).Finite}
    {μ : ℤ × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {μ₀ : ℤ → ℂ} {hμ₀ : ∀ i, μ₀ i ≠ 0} (hcoord : ∀ i j, μ (i, j) = μ₀ i)
    {B : WeightedLp μ hμ p →L[ℂ] WeightedLp μ hμ p}
    (hB : ∀ f v, B f v = backwardShiftFun bilateralLatticeDigraph hfin f v) :
    ∃ B₀ : WeightedLp μ₀ hμ₀ p →L[ℂ] WeightedLp μ₀ hμ₀ p,
      (∀ g i, B₀ g i = backwardShiftFun bilateralIntDigraph chi_finite_bilateralInt g i) ∧
      (bilateralLatticeDiagEquivLp p hp μ hμ μ₀ hμ₀
        hcoord).toContinuousLinearEquiv.toContinuousLinearMap ∘L B =
        (generalizedShiftLp p (1 + B₀)) ∘L
          (bilateralLatticeDiagEquivLp p hp μ hμ μ₀ hμ₀
            hcoord).toContinuousLinearEquiv.toContinuousLinearMap := by
  have hbdd₀ : ∀ i : ℤ, ‖μ₀ i‖ ≤ ‖B‖ * ‖μ₀ (i + 1)‖ := fun i ↦ by
    simpa only [hcoord] using norm_mul_le_opNorm_mul_adj_lp hB
      (v := (i, 0)) (u := (i + 1, 0))
      ((bilateralLatticeDigraph_adj _ _).mpr (Or.inr ⟨rfl, rfl⟩))
  let B₀ := bilateralShiftLp hp μ₀ hμ₀ ‖B‖ hbdd₀
  refine ⟨B₀, fun g i ↦ by rw [bilateralShiftLp_apply, backwardShiftFun_bilateralInt], ?_⟩
  ext f : 1
  refine lp.ext (funext fun k ↦ SequenceSpace.WeightedLp.ext fun i ↦ ?_)
  simp only [B₀, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, bilateralLatticeDiagEquivLp_apply,
    generalizedShiftLp_apply, add_apply, one_apply_eq_self, SequenceSpace.WeightedLp.coe_add,
    Pi.add_apply, bilateralShiftLp_apply, hB, backwardShiftFun_bilateralLattice]
  rw [show k - i + 1 = k + 1 - i by omega, show k + 1 - (i + 1) = k - i by omega]

/-- **Section 5 Remark (`main.tex`, lines 954–955) on $c_0$**: when $\mu$ on
$\mathbb{Z} \times \mathbb{Z}$ depends only on the first coordinate ($\mu(i, j) = \mu_0(i)$), any
bounded backward shift $B$ on `WeightedC0 μ hμ` is isometrically conjugate via
`bilateralLatticeDiagEquivC0` to `generalizedShiftC0 (1 + B₀)`, where $B_0$ is the bounded
bilateral backward shift on `WeightedC0 μ₀ hμ₀`. -/
theorem bilateralLatticeDiagEquivC0_conj
    {hfin : ∀ v, (chi bilateralLatticeDigraph v).Finite}
    {μ : ℤ × ℤ → ℂ} {hμ : ∀ v, μ v ≠ 0}
    {μ₀ : ℤ → ℂ} {hμ₀ : ∀ i, μ₀ i ≠ 0} (hcoord : ∀ i j, μ (i, j) = μ₀ i)
    {B : WeightedC0 μ hμ →L[ℂ] WeightedC0 μ hμ}
    (hB : ∀ f v, B f v = backwardShiftFun bilateralLatticeDigraph hfin f v) :
    ∃ B₀ : WeightedC0 μ₀ hμ₀ →L[ℂ] WeightedC0 μ₀ hμ₀,
      (∀ g i, B₀ g i = backwardShiftFun bilateralIntDigraph chi_finite_bilateralInt g i) ∧
      (bilateralLatticeDiagEquivC0 μ hμ μ₀ hμ₀
        hcoord).toContinuousLinearEquiv.toContinuousLinearMap ∘L B =
        (generalizedShiftC0 (1 + B₀)) ∘L
          (bilateralLatticeDiagEquivC0 μ hμ μ₀ hμ₀
            hcoord).toContinuousLinearEquiv.toContinuousLinearMap := by
  have hbdd₀ : ∀ i : ℤ, ‖μ₀ i‖ ≤ ‖B‖ * ‖μ₀ (i + 1)‖ := fun i ↦ by
    simpa only [hcoord] using norm_mul_le_opNorm_mul_adj_c0 hB
      (v := (i, 0)) (u := (i + 1, 0))
      ((bilateralLatticeDigraph_adj _ _).mpr (Or.inr ⟨rfl, rfl⟩))
  let B₀ := bilateralShiftC0 μ₀ hμ₀ ‖B‖ hbdd₀
  refine ⟨B₀, fun g i ↦ by rw [bilateralShiftC0_apply, backwardShiftFun_bilateralInt], ?_⟩
  refine ContinuousLinearMap.ext fun f ↦
    C0DirectSum.ext (funext fun k ↦ WeightedC0.ext fun i ↦ ?_)
  simp only [B₀, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, bilateralLatticeDiagEquivC0_apply,
    generalizedShiftC0_apply, add_apply, one_apply_eq_self, WeightedC0.coe_add, Pi.add_apply,
    bilateralShiftC0_apply, hB, backwardShiftFun_bilateralLattice]
  rw [show k - i + 1 = k + 1 - i by omega, show k + 1 - (i + 1) = k - i by omega]

end BilateralLatticeRemark

end Papers.arxiv_2312_13934
