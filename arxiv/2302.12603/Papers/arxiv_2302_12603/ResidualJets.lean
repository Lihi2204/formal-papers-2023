module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragičević, Xiao Tang,
   "Parameterized shadowing for nonautonomous dynamics", arXiv:2302.12603,
   https://arxiv.org/abs/2302.12603, DOI: https://doi.org/10.1016/j.jmaa.2023.127584. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Papers.arxiv_2302_12603.ContractionSmoothness

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Local Faà di Bruno Difference Estimates and Joint Residual Jet Bounds

This module proves the local Faà di Bruno difference estimates (the pointwise core of Lemma 5
`\label{estimate-high-deriva}` and Lemma 9 `\label{estimate-high-deriva disc}`) together with the
joint `(E × Y)` residual jet estimates shared by the continuous-time (`ℝ →ᵇ X`) and discrete-time
(`ℤ →ᵇ X`) parameterized shadowing operators in `arXiv:2302.12603`.

## Main declarations

- `Papers.arxiv_2302_12603.highDerivConst`, `Papers.arxiv_2302_12603.highDerivConst_pos`.
- `Papers.arxiv_2302_12603.norm_iteratedFDeriv_comp_add_sub_le`,
  `Papers.arxiv_2302_12603.norm_iteratedFDeriv_comp_add_sub_le_of_top`.
- `Papers.arxiv_2302_12603.pointwiseResidual`, `Papers.arxiv_2302_12603.residualJetBound`,
  `Papers.arxiv_2302_12603.norm_iteratedFDeriv_pointwiseResidual_le`.
- `Papers.arxiv_2302_12603.jointPointwiseResidual`,
  `Papers.arxiv_2302_12603.jointResidualFactor`,
  `Papers.arxiv_2302_12603.contDiffOn_and_norm_iteratedFDeriv_jointPointwiseResidual_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.12603`):
- Pointwise Faà di Bruno core of Lemma 5 (`\label{estimate-high-deriva}`) and Lemma 9
  (`\label{estimate-high-deriva disc}`).
- Pointwise residual jet estimates used in Lemma 3 (`\label{lem: diff T z}`), Lemma 4
  (`\label{lem-diff T lambda}`), Lemma 7 (`\label{lem: diff T z disc}`), and Lemma 8
  (`\label{lem-diff T lambda disc}`).

## Formalization notes

See `README.md#formalization-notes` regarding $1 \le i \le k$ (Lipschitz in $\|z\|_\infty$,
`norm_iteratedFDeriv_comp_add_sub_le`) versus $i = k + 1$ (bounded by $1 + \|z\|_\infty$,
`norm_iteratedFDeriv_comp_add_sub_le_of_top`) in Lemma `\label{estimate-high-deriva}` and Lemma
`\label{estimate-high-deriva disc}`.
-/

public section
noncomputable section

namespace Papers.arxiv_2302_12603

open Filter Function Set
open scoped ContDiff NNReal Topology

section PointwiseResidualJets

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Combinatorial Faà di Bruno constant $N(i) = |\mathrm{OrderedFinpartition}(i)| \cdot 2^{i+1}$
appearing in `\label{estimate-high-deriva}` and `\label{estimate-high-deriva disc}`. -/
def highDerivConst (i : ℕ) : ℝ :=
  ((Fintype.card (OrderedFinpartition i) * 2 ^ (i + 1) : ℕ) : ℝ)

lemma highDerivConst_def (i : ℕ) :
    highDerivConst i = ((Fintype.card (OrderedFinpartition i) * 2 ^ (i + 1) : ℕ) : ℝ) := by
  rfl

/-- Strict positivity of `highDerivConst i` for every $i \in \mathbb{N}$. -/
theorem highDerivConst_pos (i : ℕ) : 0 < highDerivConst i := by
  rw [highDerivConst_def]
  have hcard : 0 < Fintype.card (OrderedFinpartition i) := Fintype.card_pos
  positivity

private lemma iteratedFDeriv_add_const {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (g : G → H) (c : H) {j : ℕ} (hj : 1 ≤ j) (x : G) :
    iteratedFDeriv ℝ j (fun y ↦ g y + c) x = iteratedFDeriv ℝ j g x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  induction m generalizing x with
  | zero =>
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    have h0 : iteratedFDeriv ℝ 0 (fun y ↦ g y + c) =
        fun y ↦ iteratedFDeriv ℝ 0 g y + (continuousMultilinearCurryFin0 ℝ G H).symm c := by
      ext y u
      simp
    rw [h0, fderiv_add_const]
  | succ m ih =>
    have hfun : iteratedFDeriv ℝ (m + 1) (fun y ↦ g y + c) = iteratedFDeriv ℝ (m + 1) g :=
      funext fun y ↦ ih y (by omega)
    ext v
    rw [iteratedFDeriv_succ_apply_left, hfun, iteratedFDeriv_succ_apply_left]

private lemma norm_iteratedFDeriv_prodMk_le {y₀ : E → X} {i : ℕ} (hi : 1 ≤ i) {lam : E}
    (hy₀ : ContDiffAt ℝ (i : ℕ∞) y₀ lam) {M : ℝ} (hM1 : 1 ≤ M)
    (hy_bd : ‖iteratedFDeriv ℝ i y₀ lam‖ ≤ M) :
    ‖iteratedFDeriv ℝ i (fun μ ↦ (μ, y₀ μ)) lam‖ ≤ M := by
  refine ContinuousMultilinearMap.opNorm_le_bound (zero_le_one.trans hM1) fun u ↦ ?_
  have hcd : ContDiffAt ℝ (i : ℕ∞) (fun μ ↦ (μ, y₀ μ)) lam := contDiffAt_id.prodMk hy₀
  rw [Prod.norm_def, max_le_iff]
  constructor
  · have hcomp1 := (ContinuousLinearMap.fst ℝ E X).iteratedFDeriv_comp_left hcd
      (le_rfl : (i : ℕ∞ω) ≤ (i : ℕ∞))
    have hfst : (iteratedFDeriv ℝ i (fun μ ↦ (μ, y₀ μ)) lam u).1 =
        iteratedFDeriv ℝ i (ContinuousLinearMap.id ℝ E : E → E) lam u :=
      (DFunLike.congr_fun hcomp1 u).symm
    rw [hfst]
    exact ((iteratedFDeriv ℝ i (ContinuousLinearMap.id ℝ E : E → E) lam).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right
        (((ContinuousLinearMap.id ℝ E).norm_iteratedFDeriv_le_norm hi lam).trans
          (ContinuousLinearMap.norm_id_le.trans hM1))
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
  · have hcomp2 := (ContinuousLinearMap.snd ℝ E X).iteratedFDeriv_comp_left hcd
      (le_rfl : (i : ℕ∞ω) ≤ (i : ℕ∞))
    have hsnd : (iteratedFDeriv ℝ i (fun μ ↦ (μ, y₀ μ)) lam u).2 =
        iteratedFDeriv ℝ i y₀ lam u :=
      (DFunLike.congr_fun hcomp2 u).symm
    rw [hsnd]
    exact ((iteratedFDeriv ℝ i y₀ lam).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hy_bd (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))

/-- Local pointwise Faà di Bruno difference estimate (`\label{estimate-high-deriva}`,
`\label{estimate-high-deriva disc}`): for $1 \le i$ (in particular $2 \le i \le k$, since the
proof differentiates $F$ up to order $i + 1$), if $S \subseteq E$ is open, $\lambda \in S$, $F$ is
$C^{i+1}$ on $S \times X$ with mixed partial bounds
$\left\|\frac{\partial^m F}{\partial \lambda^{m-\ell} \partial x^\ell}(\lambda, x)\right\| \le K_0$
($2 \le m \le i + 1$, $0 \le \ell \le m$), and $y_0 : E \to X$ is $C^i$ at $\lambda$ with
$\|D_\lambda^j y_0(\lambda)\| \le M$ ($1 \le j \le i$, $M \ge 1$), then for all $v \in X$,
$\|D_\lambda^i [F(\cdot, y_0 + v) - F(\cdot, y_0)](\lambda)\| \le
K_0 \cdot \mathrm{highDerivConst}(i) \cdot M^i \cdot \|v\|$. -/
theorem norm_iteratedFDeriv_comp_add_sub_le {S : Set E} (hS : IsOpen S) {F : E × X → X}
    {y₀ : E → X} {i : ℕ} (hi : 1 ≤ i) {lam : E} (hlam : lam ∈ S)
    {K₀ M : ℝ} (hK₀ : 0 ≤ K₀) (hM1 : 1 ≤ M)
    (hF_cd : ContDiffOn ℝ ((i + 1 : ℕ) : ℕ∞) F (S ×ˢ univ))
    (hF_bd : ∀ (m l : ℕ), 2 ≤ m → m ≤ i + 1 → l ≤ m → ∀ x : X,
      ‖mixedPartialFDeriv (m - l) l F lam x‖ ≤ K₀)
    (hy₀_cd : ContDiffAt ℝ (i : ℕ∞) y₀ lam)
    (hy₀_bd : ∀ j : ℕ, 1 ≤ j → j ≤ i → ‖iteratedFDeriv ℝ j y₀ lam‖ ≤ M)
    (v : X) :
    ‖iteratedFDeriv ℝ i (fun μ ↦ F (μ, y₀ μ + v)) lam -
        iteratedFDeriv ℝ i (fun μ ↦ F (μ, y₀ μ)) lam‖ ≤
      K₀ * highDerivConst i * M ^ i * ‖v‖ := by
  let g₁ : E → E × X := fun μ ↦ (μ, y₀ μ + v)
  let g₀ : E → E × X := fun μ ↦ (μ, y₀ μ)
  have hg₁_cd : ContDiffAt ℝ (i : ℕ∞) g₁ lam :=
    contDiffAt_id.prodMk (hy₀_cd.add contDiffAt_const)
  have hg₀_cd : ContDiffAt ℝ (i : ℕ∞) g₀ lam :=
    contDiffAt_id.prodMk hy₀_cd
  have hF_at_slice : ∀ x : X, ContDiffAt ℝ ((i + 1 : ℕ) : ℕ∞) F (lam, x) := fun x ↦
    hF_cd.contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hlam, mem_univ x⟩)
  have hcomp₁ := iteratedFDeriv_comp (𝕜 := ℝ) (g := F) (f := g₁) (x := lam) (n := i)
    ((hF_at_slice (y₀ lam + v)).of_le (by norm_cast; omega)) hg₁_cd le_rfl
  have hcomp₀ := iteratedFDeriv_comp (𝕜 := ℝ) (g := F) (f := g₀) (x := lam) (n := i)
    ((hF_at_slice (y₀ lam)).of_le (by norm_cast; omega)) hg₀_cd le_rfl
  change iteratedFDeriv ℝ i (fun μ ↦ F (μ, y₀ μ + v)) lam = _ at hcomp₁
  change iteratedFDeriv ℝ i (fun μ ↦ F (μ, y₀ μ)) lam = _ at hcomp₀
  rw [hcomp₁, hcomp₀]
  let p₁ := ftaylorSeries ℝ g₁ lam
  let p₀ := ftaylorSeries ℝ g₀ lam
  have hg_deriv_eq : ∀ j : ℕ, 1 ≤ j → j ≤ i →
      iteratedFDeriv ℝ j g₁ lam = iteratedFDeriv ℝ j g₀ lam := fun j hj _ ↦ by
    have hfun : g₁ = fun μ ↦ g₀ μ + ((0 : E), v) := by ext μ <;> simp [g₁, g₀]
    rw [hfun]
    exact iteratedFDeriv_add_const g₀ (0, v) hj lam
  have hp_eq : ∀ c : OrderedFinpartition i, ∀ k : Fin c.length,
      p₁ (c.partSize k) = p₀ (c.partSize k) := fun c k ↦
    hg_deriv_eq (c.partSize k) (c.partSize_pos k) (c.partSize_le k)
  have h_sub_taylor : (ftaylorSeries ℝ F (g₁ lam)).taylorComp p₁ i -
      (ftaylorSeries ℝ F (g₀ lam)).taylorComp p₀ i =
      (ftaylorSeries ℝ F (g₁ lam) - ftaylorSeries ℝ F (g₀ lam)).taylorComp p₀ i := by
    simp only [FormalMultilinearSeries.taylorComp,
      FormalMultilinearSeries.compAlongOrderedFinpartition]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have harg : (fun k ↦ p₁ (c.partSize k)) = fun k ↦ p₀ (c.partSize k) := funext (hp_eq c)
    rw [harg]
    change c.compAlongOrderedFinpartitionL ℝ E (E × X) X (ftaylorSeries ℝ F (g₁ lam) c.length)
        (fun k ↦ p₀ (c.partSize k)) -
      c.compAlongOrderedFinpartitionL ℝ E (E × X) X (ftaylorSeries ℝ F (g₀ lam) c.length)
        (fun k ↦ p₀ (c.partSize k)) =
      c.compAlongOrderedFinpartitionL ℝ E (E × X) X
        (ftaylorSeries ℝ F (g₁ lam) c.length - ftaylorSeries ℝ F (g₀ lam) c.length)
        (fun k ↦ p₀ (c.partSize k))
    rw [map_sub, sub_apply]
  rw [h_sub_taylor]
  have hp₀_bd : ∀ j : ℕ, 1 ≤ j → j ≤ i → ‖p₀ j‖ ≤ M := fun j hj1 hji ↦
    norm_iteratedFDeriv_prodMk_le hj1 (hy₀_cd.of_le (by norm_cast)) hM1 (hy₀_bd j hj1 hji)
  have hslice_conv : Convex ℝ ({lam} ×ˢ (univ : Set X)) :=
    (convex_singleton lam).prod convex_univ
  have hq_diff_bd : ∀ c : OrderedFinpartition i,
      ‖(ftaylorSeries ℝ F (g₁ lam) - ftaylorSeries ℝ F (g₀ lam)) c.length‖ ≤
        (2 : ℝ) ^ (i + 1) * K₀ * ‖v‖ := fun c ↦ by
    have hlen1 : 1 ≤ c.length := c.length_pos (by omega)
    have hlen_le : c.length ≤ i := c.length_le
    change ‖iteratedFDeriv ℝ c.length F (g₁ lam) - iteratedFDeriv ℝ c.length F (g₀ lam)‖ ≤ _
    have hdiff_iter : ∀ q ∈ ({lam} ×ˢ (univ : Set X)),
        DifferentiableAt ℝ (iteratedFDeriv ℝ c.length F) q := by
      rintro ⟨μ, x⟩ ⟨rfl, -⟩
      exact (hF_at_slice x).differentiableAt_iteratedFDeriv (by norm_cast; omega)
    have hbd_deriv : ∀ q ∈ ({lam} ×ˢ (univ : Set X)),
        ‖fderiv ℝ (iteratedFDeriv ℝ c.length F) q‖ ≤ (2 : ℝ) ^ (c.length + 1) * K₀ := by
      rintro ⟨μ, x⟩ ⟨rfl, -⟩
      rw [norm_fderiv_iteratedFDeriv]
      exact norm_iteratedFDeriv_prod_le_of_mixedPartialFDeriv hK₀
        ((hF_at_slice x).of_le (by norm_cast; omega))
        (fun l hl ↦ hF_bd (c.length + 1) l (by omega) (by omega) hl x)
    have hmv := hslice_conv.norm_image_sub_le_of_norm_fderiv_le hdiff_iter hbd_deriv
      (x := g₀ lam) (y := g₁ lam) ⟨mem_singleton lam, mem_univ _⟩ ⟨mem_singleton lam, mem_univ _⟩
    have hg_diff : ‖g₁ lam - g₀ lam‖ = ‖v‖ := by
      have hsub : g₁ lam - g₀ lam = ((0 : E), v) := by ext <;> simp [g₁, g₀]
      rw [hsub, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg v)]
    rw [hg_diff] at hmv
    refine hmv.trans ?_
    have hpow : (2 : ℝ) ^ (c.length + 1) ≤ (2 : ℝ) ^ (i + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hlen_le 1)
    gcongr
  have h_norm := FormalMultilinearSeries.norm_taylorComp_le
    (ftaylorSeries ℝ F (g₁ lam) - ftaylorSeries ℝ F (g₀ lam)) p₀ (B := M) hp₀_bd
  rw [max_eq_right hM1] at h_norm
  refine h_norm.trans ?_
  have hsum_le : ∑ c : OrderedFinpartition i,
      ‖(ftaylorSeries ℝ F (g₁ lam) - ftaylorSeries ℝ F (g₀ lam)) c.length‖ ≤
      (Fintype.card (OrderedFinpartition i) : ℝ) * ((2 : ℝ) ^ (i + 1) * K₀ * ‖v‖) := by
    calc ∑ c : OrderedFinpartition i,
          ‖(ftaylorSeries ℝ F (g₁ lam) - ftaylorSeries ℝ F (g₀ lam)) c.length‖
        ≤ ∑ _c : OrderedFinpartition i, (2 : ℝ) ^ (i + 1) * K₀ * ‖v‖ :=
          Finset.sum_le_sum fun c _ ↦ hq_diff_bd c
      _ = (Fintype.card (OrderedFinpartition i) : ℝ) * ((2 : ℝ) ^ (i + 1) * K₀ * ‖v‖) := by
          simp
  calc M ^ i * ∑ c : OrderedFinpartition i,
        ‖(ftaylorSeries ℝ F (g₁ lam) - ftaylorSeries ℝ F (g₀ lam)) c.length‖
      ≤ M ^ i * ((Fintype.card (OrderedFinpartition i) : ℝ) *
          ((2 : ℝ) ^ (i + 1) * K₀ * ‖v‖)) := by gcongr
    _ = K₀ * highDerivConst i * M ^ i * ‖v‖ := by
        rw [highDerivConst_def]
        push_cast
        ring

/-- Top-order ($2 \le i$, e.g. $i = k + 1$) Faà di Bruno boundedness estimate when $F$ is only
$C^i$ on $S \times X$: under mixed partial bounds up to order $i$ (without assuming $C^{i+1}$),
$\|D_\lambda^i [F(\cdot, y_0 + v) - F(\cdot, y_0)](\lambda)\| \le
K_0 \cdot \mathrm{highDerivConst}(i) \cdot M^i \cdot (1 + \|v\|)$. -/
theorem norm_iteratedFDeriv_comp_add_sub_le_of_top {S : Set E} (hS : IsOpen S) {F : E × X → X}
    {y₀ : E → X} {i : ℕ} (hi : 2 ≤ i) {lam : E} (hlam : lam ∈ S)
    {K₀ M : ℝ} (hK₀ : 0 ≤ K₀) (hM1 : 1 ≤ M)
    (hF_cd : ContDiffOn ℝ (i : ℕ∞) F (S ×ˢ univ))
    (hF_bd : ∀ (m l : ℕ), 2 ≤ m → m ≤ i → l ≤ m → ∀ x : X,
      ‖mixedPartialFDeriv (m - l) l F lam x‖ ≤ K₀)
    (hy₀_cd : ContDiffAt ℝ (i : ℕ∞) y₀ lam)
    (hy₀_bd : ∀ j : ℕ, 1 ≤ j → j ≤ i → ‖iteratedFDeriv ℝ j y₀ lam‖ ≤ M)
    (v : X) :
    ‖iteratedFDeriv ℝ i (fun μ ↦ F (μ, y₀ μ + v)) lam -
        iteratedFDeriv ℝ i (fun μ ↦ F (μ, y₀ μ)) lam‖ ≤
      K₀ * highDerivConst i * M ^ i * (1 + ‖v‖) := by
  let g₁ : E → E × X := fun μ ↦ (μ, y₀ μ + v)
  let g₀ : E → E × X := fun μ ↦ (μ, y₀ μ)
  have hg₁_cd : ContDiffAt ℝ (i : ℕ∞) g₁ lam :=
    contDiffAt_id.prodMk (hy₀_cd.add contDiffAt_const)
  have hg₀_cd : ContDiffAt ℝ (i : ℕ∞) g₀ lam :=
    contDiffAt_id.prodMk hy₀_cd
  have hF_at_slice : ∀ x : X, ContDiffAt ℝ (i : ℕ∞) F (lam, x) := fun x ↦
    hF_cd.contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hlam, mem_univ x⟩)
  have hcomp₁ := iteratedFDeriv_comp (𝕜 := ℝ) (g := F) (f := g₁) (x := lam) (n := i)
    (hF_at_slice (y₀ lam + v)) hg₁_cd le_rfl
  have hcomp₀ := iteratedFDeriv_comp (𝕜 := ℝ) (g := F) (f := g₀) (x := lam) (n := i)
    (hF_at_slice (y₀ lam)) hg₀_cd le_rfl
  change iteratedFDeriv ℝ i (fun μ ↦ F (μ, y₀ μ + v)) lam = _ at hcomp₁
  change iteratedFDeriv ℝ i (fun μ ↦ F (μ, y₀ μ)) lam = _ at hcomp₀
  rw [hcomp₁, hcomp₀]
  let p₁ := ftaylorSeries ℝ g₁ lam
  let p₀ := ftaylorSeries ℝ g₀ lam
  have hg_deriv_eq : ∀ j : ℕ, 1 ≤ j → j ≤ i →
      iteratedFDeriv ℝ j g₁ lam = iteratedFDeriv ℝ j g₀ lam := fun j hj _ ↦ by
    have hfun : g₁ = fun μ ↦ g₀ μ + ((0 : E), v) := by ext μ <;> simp [g₁, g₀]
    rw [hfun]
    exact iteratedFDeriv_add_const g₀ (0, v) hj lam
  have hp_eq : ∀ c : OrderedFinpartition i, ∀ k : Fin c.length,
      p₁ (c.partSize k) = p₀ (c.partSize k) := fun c k ↦
    hg_deriv_eq (c.partSize k) (c.partSize_pos k) (c.partSize_le k)
  have h_sub_taylor : (ftaylorSeries ℝ F (g₁ lam)).taylorComp p₁ i -
      (ftaylorSeries ℝ F (g₀ lam)).taylorComp p₀ i =
      (ftaylorSeries ℝ F (g₁ lam) - ftaylorSeries ℝ F (g₀ lam)).taylorComp p₀ i := by
    simp only [FormalMultilinearSeries.taylorComp,
      FormalMultilinearSeries.compAlongOrderedFinpartition]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have harg : (fun k ↦ p₁ (c.partSize k)) = fun k ↦ p₀ (c.partSize k) := funext (hp_eq c)
    rw [harg]
    change c.compAlongOrderedFinpartitionL ℝ E (E × X) X (ftaylorSeries ℝ F (g₁ lam) c.length)
        (fun k ↦ p₀ (c.partSize k)) -
      c.compAlongOrderedFinpartitionL ℝ E (E × X) X (ftaylorSeries ℝ F (g₀ lam) c.length)
        (fun k ↦ p₀ (c.partSize k)) =
      c.compAlongOrderedFinpartitionL ℝ E (E × X) X
        (ftaylorSeries ℝ F (g₁ lam) c.length - ftaylorSeries ℝ F (g₀ lam) c.length)
        (fun k ↦ p₀ (c.partSize k))
    rw [map_sub, sub_apply]
  rw [h_sub_taylor]
  have hp₀_bd : ∀ j : ℕ, 1 ≤ j → j ≤ i → ‖p₀ j‖ ≤ M := fun j hj1 hji ↦
    norm_iteratedFDeriv_prodMk_le hj1 (hy₀_cd.of_le (by norm_cast)) hM1 (hy₀_bd j hj1 hji)
  have hslice_conv : Convex ℝ ({lam} ×ˢ (univ : Set X)) :=
    (convex_singleton lam).prod convex_univ
  have hq_diff_bd : ∀ c : OrderedFinpartition i,
      ‖(ftaylorSeries ℝ F (g₁ lam) - ftaylorSeries ℝ F (g₀ lam)) c.length‖ ≤
        (2 : ℝ) ^ (i + 1) * K₀ * (1 + ‖v‖) := fun c ↦ by
    have hlen1 : 1 ≤ c.length := c.length_pos (by omega)
    have hlen_le : c.length ≤ i := c.length_le
    change ‖iteratedFDeriv ℝ c.length F (g₁ lam) - iteratedFDeriv ℝ c.length F (g₀ lam)‖ ≤ _
    by_cases hlen_eq : c.length = 1
    · rw [hlen_eq]
      have hdiff_iter : ∀ q ∈ ({lam} ×ˢ (univ : Set X)),
          DifferentiableAt ℝ (iteratedFDeriv ℝ 1 F) q := by
        rintro ⟨μ, x⟩ ⟨rfl, -⟩
        exact (hF_at_slice x).differentiableAt_iteratedFDeriv (by norm_cast)
      have hbd_deriv : ∀ q ∈ ({lam} ×ˢ (univ : Set X)),
          ‖fderiv ℝ (iteratedFDeriv ℝ 1 F) q‖ ≤ (2 : ℝ) ^ 2 * K₀ := by
        rintro ⟨μ, x⟩ ⟨rfl, -⟩
        rw [norm_fderiv_iteratedFDeriv]
        exact norm_iteratedFDeriv_prod_le_of_mixedPartialFDeriv hK₀
          ((hF_at_slice x).of_le (by norm_cast))
          (fun l hl ↦ hF_bd 2 l le_rfl hi hl x)
      have hmv := hslice_conv.norm_image_sub_le_of_norm_fderiv_le hdiff_iter hbd_deriv
        (x := g₀ lam) (y := g₁ lam) ⟨mem_singleton lam, mem_univ _⟩ ⟨mem_singleton lam, mem_univ _⟩
      have hg_diff : ‖g₁ lam - g₀ lam‖ = ‖v‖ := by
        have hsub : g₁ lam - g₀ lam = ((0 : E), v) := by ext <;> simp [g₁, g₀]
        rw [hsub, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg v)]
      rw [hg_diff] at hmv
      have hpow : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (i + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      refine hmv.trans ?_
      calc (2 : ℝ) ^ 2 * K₀ * ‖v‖
          ≤ (2 : ℝ) ^ (i + 1) * K₀ * ‖v‖ := by gcongr
        _ ≤ (2 : ℝ) ^ (i + 1) * K₀ * (1 + ‖v‖) := by
            gcongr
            linarith
    · have hlen2 : 2 ≤ c.length := by omega
      have hb1 : ‖iteratedFDeriv ℝ c.length F (g₁ lam)‖ ≤ (2 : ℝ) ^ c.length * K₀ :=
        norm_iteratedFDeriv_prod_le_of_mixedPartialFDeriv hK₀
          ((hF_at_slice (y₀ lam + v)).of_le (by norm_cast))
          (fun l hl ↦ hF_bd c.length l hlen2 hlen_le hl (y₀ lam + v))
      have hb0 : ‖iteratedFDeriv ℝ c.length F (g₀ lam)‖ ≤ (2 : ℝ) ^ c.length * K₀ :=
        norm_iteratedFDeriv_prod_le_of_mixedPartialFDeriv hK₀
          ((hF_at_slice (y₀ lam)).of_le (by norm_cast))
          (fun l hl ↦ hF_bd c.length l hlen2 hlen_le hl (y₀ lam))
      have hpow : (2 : ℝ) ^ (c.length + 1) ≤ (2 : ℝ) ^ (i + 1) :=
        pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hlen_le 1)
      calc ‖iteratedFDeriv ℝ c.length F (g₁ lam) - iteratedFDeriv ℝ c.length F (g₀ lam)‖
          ≤ (2 : ℝ) ^ c.length * K₀ + (2 : ℝ) ^ c.length * K₀ :=
            (norm_sub_le _ _).trans (add_le_add hb1 hb0)
        _ = (2 : ℝ) ^ (c.length + 1) * K₀ * 1 := by rw [pow_succ]; ring
        _ ≤ (2 : ℝ) ^ (i + 1) * K₀ * (1 + ‖v‖) := by
            gcongr
            linarith [norm_nonneg v]
  have h_norm := FormalMultilinearSeries.norm_taylorComp_le
    (ftaylorSeries ℝ F (g₁ lam) - ftaylorSeries ℝ F (g₀ lam)) p₀ (B := M) hp₀_bd
  rw [max_eq_right hM1] at h_norm
  refine h_norm.trans ?_
  have hsum_le : ∑ c : OrderedFinpartition i,
      ‖(ftaylorSeries ℝ F (g₁ lam) - ftaylorSeries ℝ F (g₀ lam)) c.length‖ ≤
      (Fintype.card (OrderedFinpartition i) : ℝ) * ((2 : ℝ) ^ (i + 1) * K₀ * (1 + ‖v‖)) := by
    calc ∑ c : OrderedFinpartition i,
          ‖(ftaylorSeries ℝ F (g₁ lam) - ftaylorSeries ℝ F (g₀ lam)) c.length‖
        ≤ ∑ _c : OrderedFinpartition i, (2 : ℝ) ^ (i + 1) * K₀ * (1 + ‖v‖) :=
          Finset.sum_le_sum fun c _ ↦ hq_diff_bd c
      _ = (Fintype.card (OrderedFinpartition i) : ℝ) *
            ((2 : ℝ) ^ (i + 1) * K₀ * (1 + ‖v‖)) := by simp
  calc M ^ i * ∑ c : OrderedFinpartition i,
        ‖(ftaylorSeries ℝ F (g₁ lam) - ftaylorSeries ℝ F (g₀ lam)) c.length‖
      ≤ M ^ i * ((Fintype.card (OrderedFinpartition i) : ℝ) *
          ((2 : ℝ) ^ (i + 1) * K₀ * (1 + ‖v‖))) := by gcongr
    _ = K₀ * highDerivConst i * M ^ i * (1 + ‖v‖) := by
        rw [highDerivConst_def]
        push_cast
        ring

/-- Pointwise residual
$\mathcal{M}_p(\lambda, z) = A(y_\lambda) + f_\lambda(y_\lambda + z) - w_\lambda$
used in the inductive parameter-derivative estimates (`\label{lem-diff T lambda}`,
`\label{lem-diff T lambda disc}`). Here $w$ represents the derivative-or-next-step value
($y_\lambda'(\tau)$ or $y^\lambda_{n+1}$). -/
def pointwiseResidual (A : X →L[ℝ] X) (f : E × X → X) (y w : E → X) (v : X) (lam : E) : X :=
  A (y lam) + f (lam, y lam + v) - w lam

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma pointwiseResidual_def (A : X →L[ℝ] X) (f : E × X → X) (y w : E → X) (v : X) (lam : E) :
    pointwiseResidual A f y w v lam = A (y lam) + f (lam, y lam + v) - w lam := by
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp, grind =] lemma pointwiseResidual_apply (A : X →L[ℝ] X) (f : E × X → X) (y w : E → X)
    (v : X) (lam : E) :
    pointwiseResidual A f y w v lam = A (y lam) + f (lam, y lam + v) - w lam := by
  rfl

/-- Right-hand side bound $K_0 (1 + \mathrm{highDerivConst}(i) M^i \|v\|)$ for the $i$-th
parameter derivative of `pointwiseResidual`. -/
def residualJetBound (K₀ M : ℝ) (i : ℕ) (vNorm : ℝ) : ℝ :=
  K₀ * (1 + highDerivConst i * M ^ i * vNorm)

lemma residualJetBound_def (K₀ M : ℝ) (i : ℕ) (vNorm : ℝ) :
    residualJetBound K₀ M i vNorm = K₀ * (1 + highDerivConst i * M ^ i * vNorm) := by
  rfl

/-- Parameter derivative bound for `pointwiseResidual` on an open parameter set $S$: for $1 \le i$
(in particular $1 \le i \le k$),
$\|D_\lambda^i [A(y_\lambda) + f_\lambda(y_\lambda + v) - w_\lambda](\lambda)\| \le
K_0 (1 + N(i) M^i \|v\|)$. -/
theorem norm_iteratedFDeriv_pointwiseResidual_le {S : Set E} (hS : IsOpen S)
    {A : X →L[ℝ] X} {f : E × X → X} {y w : E → X} {i : ℕ} (hi : 1 ≤ i)
    {lam : E} (hlam : lam ∈ S) {K₀ M : ℝ} (hK₀ : 0 ≤ K₀) (hM1 : 1 ≤ M)
    (hf_cd : ContDiffOn ℝ ((i + 1 : ℕ) : ℕ∞) f (S ×ˢ univ))
    (hf_bd : ∀ (m l : ℕ), 2 ≤ m → m ≤ i + 1 → l ≤ m → ∀ x : X,
      ‖mixedPartialFDeriv (m - l) l f lam x‖ ≤ K₀)
    (hy_cd : ContDiffAt ℝ (i : ℕ∞) y lam)
    (hw_cd : ContDiffAt ℝ (i : ℕ∞) w lam)
    (hy_bd : ∀ j : ℕ, 1 ≤ j → j ≤ i → ‖iteratedFDeriv ℝ j y lam‖ ≤ M)
    (hH_bd : ‖iteratedFDeriv ℝ i (fun μ ↦ A (y μ) + f (μ, y μ) - w μ) lam‖ ≤ K₀)
    (v : X) :
    ‖iteratedFDeriv ℝ i (pointwiseResidual A f y w v) lam‖ ≤
      residualJetBound K₀ M i ‖v‖ := by
  let H : E → X := fun μ ↦ A (y μ) + f (μ, y μ) - w μ
  let D : E → X := (fun μ ↦ f (μ, y μ + v)) - fun μ ↦ f (μ, y μ)
  have hf_at1 : ContDiffAt ℝ (i : ℕ∞) f (lam, y lam + v) :=
    (hf_cd.contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hlam, mem_univ _⟩)).of_le
      (by norm_cast; omega)
  have hf_at0 : ContDiffAt ℝ (i : ℕ∞) f (lam, y lam) :=
    (hf_cd.contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hlam, mem_univ _⟩)).of_le
      (by norm_cast; omega)
  have hD1_cd : ContDiffAt ℝ (i : ℕ∞) (fun μ ↦ f (μ, y μ + v)) lam :=
    hf_at1.comp lam (contDiffAt_id.prodMk (hy_cd.add contDiffAt_const))
  have hD0_cd : ContDiffAt ℝ (i : ℕ∞) (fun μ ↦ f (μ, y μ)) lam :=
    hf_at0.comp lam (contDiffAt_id.prodMk hy_cd)
  have hH_cd : ContDiffAt ℝ (i : ℕ∞) H lam :=
    ((A.contDiff.contDiffAt.comp lam hy_cd).add hD0_cd).sub hw_cd
  have hD_cd : ContDiffAt ℝ (i : ℕ∞) D lam := hD1_cd.sub hD0_cd
  have hres_eq : pointwiseResidual A f y w v = H + D := by
    ext μ
    simp [pointwiseResidual, H, D]
    abel
  rw [hres_eq, iteratedFDeriv_add_apply (f := H) (g := D) hH_cd hD_cd,
    iteratedFDeriv_sub_apply (f := fun μ ↦ f (μ, y μ + v)) (g := fun μ ↦ f (μ, y μ)) hD1_cd hD0_cd]
  refine (norm_add_le _ _).trans ?_
  have hD_est := norm_iteratedFDeriv_comp_add_sub_le hS hi hlam hK₀ hM1 hf_cd hf_bd hy_cd hy_bd v
  rw [residualJetBound_def]
  calc ‖iteratedFDeriv ℝ i H lam‖ +
        ‖iteratedFDeriv ℝ i (fun μ ↦ f (μ, y μ + v)) lam -
          iteratedFDeriv ℝ i (fun μ ↦ f (μ, y μ)) lam‖
      ≤ K₀ + K₀ * highDerivConst i * M ^ i * ‖v‖ := add_le_add hH_bd hD_est
    _ = K₀ * (1 + highDerivConst i * M ^ i * ‖v‖) := by ring

/-- Joint pointwise residual
$(\lambda, z) \mapsto A_0(y_0(\lambda)) + F(\lambda, y_0(\lambda) + \mathrm{ev}(z)) - w_0(\lambda)$
on $E \times Y$ for a bounded linear evaluation operator $\mathrm{ev} : Y \to_L[\mathbb{R}] X$. -/
def jointPointwiseResidual {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A₀ : X →L[ℝ] X) (F : E × X → X) (y₀ w₀ : E → X) (ev : Y →L[ℝ] X) (p : E × Y) : X :=
  A₀ (y₀ p.1) + F (p.1, y₀ p.1 + ev p.2) - w₀ p.1

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma jointPointwiseResidual_def {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A₀ : X →L[ℝ] X) (F : E × X → X) (y₀ w₀ : E → X) (ev : Y →L[ℝ] X) (p : E × Y) :
    jointPointwiseResidual A₀ F y₀ w₀ ev p = A₀ (y₀ p.1) + F (p.1, y₀ p.1 + ev p.2) - w₀ p.1 := by
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp, grind =] lemma jointPointwiseResidual_apply {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (A₀ : X →L[ℝ] X) (F : E × X → X) (y₀ w₀ : E → X) (ev : Y →L[ℝ] X)
    (p : E × Y) :
    jointPointwiseResidual A₀ F y₀ w₀ ev p = A₀ (y₀ p.1) + F (p.1, y₀ p.1 + ev p.2) - w₀ p.1 := by
  rfl

/-- Uniform dimensionless jet factor bounding all joint derivatives of `jointPointwiseResidual`
up to order $k + 1$ on $B_E \times B(z_0, R)$ in terms of $\varepsilon_0 + c_0$. -/
def jointResidualFactor (C₀ M Z : ℝ) (k : ℕ) : ℝ :=
  1 + Z + C₀ * (1 + highDerivConst 1 * M * Z) +
    ∑ m ∈ Finset.Icc 2 (k + 1),
      2 * (Fintype.card (OrderedFinpartition m) : ℝ) *
        ((2 : ℝ) ^ m * C₀ + 1) * (M + 1) ^ m

lemma jointResidualFactor_nonneg {C₀ M Z : ℝ} (hC₀ : 0 ≤ C₀) (hM1 : 1 ≤ M) (hZ0 : 0 ≤ Z) (k : ℕ) :
    0 ≤ jointResidualFactor C₀ M Z k := by
  unfold jointResidualFactor
  have h1 : 0 < highDerivConst 1 := highDerivConst_pos 1
  have hsum : 0 ≤ ∑ m ∈ Finset.Icc 2 (k + 1),
      2 * (Fintype.card (OrderedFinpartition m) : ℝ) *
        ((2 : ℝ) ^ m * C₀ + 1) * (M + 1) ^ m :=
    Finset.sum_nonneg fun m _ ↦ by positivity
  positivity

private lemma norm_iteratedFDeriv_comp_jointGraph_le {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {S : Set E} (hS : IsOpen S) {F : E × X → X} {y₀ : E → X}
    (L : Y →L[ℝ] X) (hL : ‖L‖ ≤ 1) {m : ℕ} (hm2 : 2 ≤ m) {p : E × Y} (hpS : p.1 ∈ S)
    {C₀ ε₀ c₀ M : ℝ} (hC₀ : 0 ≤ C₀) (hε₀ : 0 ≤ ε₀) (hc₀ : 0 ≤ c₀) (hM1 : 1 ≤ M)
    (hF_cd : ContDiffOn ℝ (m : ℕ∞) F (S ×ˢ univ))
    (hF_lip : ∀ x₁ x₂ : X, ‖F (p.1, x₁) - F (p.1, x₂)‖ ≤ c₀ * ‖x₁ - x₂‖)
    (hF_bd : ∀ (r l : ℕ), 2 ≤ r → r ≤ m → l ≤ r → ∀ x : X,
      ‖mixedPartialFDeriv (r - l) l F p.1 x‖ ≤ C₀ * ε₀)
    (hy₀_cd : ContDiffAt ℝ (m : ℕ∞) y₀ p.1)
    (hy₀_bd : ∀ j : ℕ, 1 ≤ j → j ≤ m → ‖iteratedFDeriv ℝ j y₀ p.1‖ ≤ M) :
    ‖iteratedFDeriv ℝ m (fun q : E × Y ↦ F (q.1, y₀ q.1 + L q.2)) p‖ ≤
      (Fintype.card (OrderedFinpartition m) : ℝ) *
        ((2 : ℝ) ^ m * (C₀ * ε₀) + c₀) * (M + 1) ^ m := by
  let L₁ : (E × Y) →L[ℝ] (E × X) :=
    (ContinuousLinearMap.fst ℝ E Y).prod (L.comp (ContinuousLinearMap.snd ℝ E Y))
  let g_y : E × Y → E × X := fun q ↦ ((0 : E), y₀ q.1)
  let g : E × Y → E × X := fun q ↦ (q.1, y₀ q.1 + L q.2)
  have hg_eq : g = (L₁ : E × Y → E × X) + g_y := by
    ext q <;> simp [g, L₁, g_y, add_comm]
  have hL₁_norm : ‖L₁‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ ?_
    rw [one_mul, Prod.norm_def, max_le_iff]
    refine ⟨norm_fst_le q, ?_⟩
    exact ((L.le_opNorm q.2).trans (mul_le_of_le_one_left (norm_nonneg _) hL)).trans (norm_snd_le q)
  have hgy_cd : ContDiffAt ℝ (m : ℕ∞) g_y p :=
    (ContinuousLinearMap.inr ℝ E X).contDiff.contDiffAt.comp p
      (hy₀_cd.comp p (ContinuousLinearMap.fst ℝ E Y).contDiff.contDiffAt)
  have hg_cd : ContDiffAt ℝ (m : ℕ∞) g p := by
    rw [hg_eq]
    exact L₁.contDiff.contDiffAt.add hgy_cd
  have hF_at : ContDiffAt ℝ (m : ℕ∞) F (g p) :=
    hF_cd.contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hpS, mem_univ _⟩)
  have hcomp := iteratedFDeriv_comp (𝕜 := ℝ) (g := F) (f := g) (x := p) (n := m) hF_at hg_cd le_rfl
  change iteratedFDeriv ℝ m (fun q : E × Y ↦ F (q.1, y₀ q.1 + L q.2)) p = _ at hcomp
  rw [hcomp]
  have hg_jet_bd : ∀ j : ℕ, 1 ≤ j → j ≤ m → ‖iteratedFDeriv ℝ j g p‖ ≤ M + 1 := fun j hj1 hjm ↦ by
    have hgy_j : ContDiffAt ℝ (j : ℕ∞) g_y p := hgy_cd.of_le (by norm_cast)
    have h1 : iteratedFDeriv ℝ j g p =
        iteratedFDeriv ℝ j L₁ p + iteratedFDeriv ℝ j g_y p := by
      rw [hg_eq]
      exact iteratedFDeriv_add_apply (f := (L₁ : E × Y → E × X)) (g := g_y)
        L₁.contDiff.contDiffAt hgy_j
    rw [h1]
    have hb_L₁ : ‖iteratedFDeriv ℝ j L₁ p‖ ≤ 1 :=
      (L₁.norm_iteratedFDeriv_le_norm hj1 p).trans hL₁_norm
    have hb_gy : ‖iteratedFDeriv ℝ j g_y p‖ ≤ M := by
      have hgy_comp : g_y = (ContinuousLinearMap.inr ℝ E X) ∘ (y₀ ∘ Prod.fst) := rfl
      rw [hgy_comp, (ContinuousLinearMap.inr ℝ E X).iteratedFDeriv_comp_left
        ((hy₀_cd.of_le (by norm_cast)).comp p
          (ContinuousLinearMap.fst ℝ E Y).contDiff.contDiffAt) (le_rfl : (j : ℕ∞ω) ≤ (j : ℕ∞))]
      have hinr_norm : ‖ContinuousLinearMap.inr ℝ E X‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp [Prod.norm_def]
      refine (((ContinuousLinearMap.inr ℝ E X).norm_compContinuousMultilinearMap_le _).trans
        (mul_le_of_le_one_left (norm_nonneg _) hinr_norm)).trans ?_
      exact (TauCeti.norm_iteratedFDeriv_comp_fst_le p).trans (hy₀_bd j hj1 hjm)
    linarith [(norm_add_le (iteratedFDeriv ℝ j L₁ p) (iteratedFDeriv ℝ j g_y p))]
  have hg_top_eq : ∀ j : ℕ, 2 ≤ j → j ≤ m → iteratedFDeriv ℝ j g p =
      (ContinuousLinearMap.inr ℝ E X).compContinuousMultilinearMap
        (iteratedFDeriv ℝ j (y₀ ∘ Prod.fst) p) := fun j hj2 hjm ↦ by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hj2
    have hgy_j : ContDiffAt ℝ (j : ℕ∞) g_y p := hgy_cd.of_le (by norm_cast)
    have h1 : iteratedFDeriv ℝ j g p =
        iteratedFDeriv ℝ j L₁ p + iteratedFDeriv ℝ j g_y p := by
      rw [hg_eq]
      exact iteratedFDeriv_add_apply (f := (L₁ : E × Y → E × X)) (g := g_y)
        L₁.contDiff.contDiffAt hgy_j
    have hL₁_zero : iteratedFDeriv ℝ j L₁ p = 0 := by
      rw [hd]
      exact L₁.iteratedFDeriv_add_two d p
    rw [h1, hL₁_zero, zero_add]
    exact (ContinuousLinearMap.inr ℝ E X).iteratedFDeriv_comp_left
      ((hy₀_cd.of_le (by norm_cast)).comp p (ContinuousLinearMap.fst ℝ E Y).contDiff.contDiffAt)
      (le_rfl : (j : ℕ∞ω) ≤ (j : ℕ∞))
  simp only [FormalMultilinearSeries.taylorComp]
  refine (norm_sum_le _ _).trans ?_
  have hterm_le : ∀ c : OrderedFinpartition m,
      ‖c.compAlongOrderedFinpartition (ftaylorSeries ℝ F (g p) c.length)
          (fun r ↦ ftaylorSeries ℝ g p (c.partSize r))‖ ≤
        ((2 : ℝ) ^ m * (C₀ * ε₀) + c₀) * (M + 1) ^ m := fun c ↦ by
    have hlen1 : 1 ≤ c.length := c.length_pos (by omega)
    have hlen_le : c.length ≤ m := c.length_le
    by_cases hlen_eq : c.length = 1
    · refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w ↦ ?_
      rw [OrderedFinpartition.compAlongOrderFinpartition_apply,
        OrderedFinpartition.applyOrderedFinpartition_apply]
      change ‖iteratedFDeriv ℝ c.length F (g p)
          (fun r ↦ iteratedFDeriv ℝ (c.partSize r) g p (w ∘ c.emb r))‖ ≤ _
      have hpart0 : ∀ r : Fin c.length, c.partSize r = m := fun r ↦ by
        have hsum : ∑ i : Fin c.length, c.partSize i = m := by
          simpa using Fintype.card_congr c.equivSigma
        have hsingle : ∑ i : Fin c.length, c.partSize i = c.partSize r :=
          Finset.sum_eq_single r
            (fun i _ hir ↦ absurd (Fin.ext (by omega)) hir)
            (fun hr ↦ absurd (Finset.mem_univ r) hr)
        exact hsingle.symm.trans hsum
      have harg_inr : (fun r : Fin c.length ↦
          iteratedFDeriv ℝ (c.partSize r) g p (w ∘ c.emb r)) =
          fun r ↦ ContinuousLinearMap.inr ℝ E X
            (iteratedFDeriv ℝ (c.partSize r) (y₀ ∘ Prod.fst) p (w ∘ c.emb r)) := by
        funext r
        have hcr := hpart0 r
        rw [hg_top_eq (c.partSize r) (by omega) (c.partSize_le r)]
        rfl
      rw [harg_inr]
      have hslice_eq : ∀ q : Fin c.length → X,
          iteratedFDeriv ℝ c.length F (g p) (fun r ↦ ContinuousLinearMap.inr ℝ E X (q r)) =
            iteratedFDeriv ℝ c.length (fun x : X ↦ F ((g p).1, x)) (g p).2 q := fun q ↦ by
        rw [iteratedFDeriv_slice_snd (hF_at.of_le (by norm_cast))]
        rfl
      rw [hslice_eq]
      have hnorm_slice : ‖iteratedFDeriv ℝ c.length (fun x : X ↦ F ((g p).1, x)) (g p).2‖ ≤ c₀ := by
        rw [hlen_eq, norm_iteratedFDeriv_one]
        exact norm_fderiv_le_of_norm_sub_le hc₀ hF_lip (g p).2
      have hprod_le : (∏ r : Fin c.length,
          ‖iteratedFDeriv ℝ (c.partSize r) (y₀ ∘ Prod.fst) p (w ∘ c.emb r)‖) ≤
          (M + 1) ^ m * ∏ t : Fin m, ‖w t‖ := by
        rw [← c.prod_sigma_eq_prod fun t ↦ ‖w t‖]
        calc (∏ r : Fin c.length,
              ‖iteratedFDeriv ℝ (c.partSize r) (y₀ ∘ Prod.fst) p (w ∘ c.emb r)‖)
            ≤ ∏ r : Fin c.length, ((M + 1) * ∏ j : Fin (c.partSize r), ‖w (c.emb r j)‖) := by
              gcongr with r
              have hop := (iteratedFDeriv ℝ (c.partSize r) (y₀ ∘ Prod.fst) p).le_opNorm
                (w ∘ c.emb r)
              have hM_le : ‖iteratedFDeriv ℝ (c.partSize r) (y₀ ∘ Prod.fst) p‖ ≤ M + 1 := by
                have hb1 := (TauCeti.norm_iteratedFDeriv_comp_fst_le p).trans
                  (hy₀_bd _ (c.partSize_pos r) (c.partSize_le r))
                linarith
              exact hop.trans (mul_le_mul_of_nonneg_right hM_le
                (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
          _ = (M + 1) ^ c.length *
              ∏ r : Fin c.length, ∏ j : Fin (c.partSize r), ‖w (c.emb r j)‖ := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ (M + 1) ^ m *
              ∏ r : Fin c.length, ∏ j : Fin (c.partSize r), ‖w (c.emb r j)‖ :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hlen_le)
                (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      calc ‖iteratedFDeriv ℝ c.length (fun x : X ↦ F ((g p).1, x)) (g p).2
              (fun r ↦ iteratedFDeriv ℝ (c.partSize r) (y₀ ∘ Prod.fst) p (w ∘ c.emb r))‖
          ≤ ‖iteratedFDeriv ℝ c.length (fun x : X ↦ F ((g p).1, x)) (g p).2‖ *
              ∏ r : Fin c.length,
                ‖iteratedFDeriv ℝ (c.partSize r) (y₀ ∘ Prod.fst) p (w ∘ c.emb r)‖ :=
            (iteratedFDeriv ℝ c.length (fun x : X ↦ F ((g p).1, x)) (g p).2).le_opNorm _
        _ ≤ c₀ * ((M + 1) ^ m * ∏ t : Fin m, ‖w t‖) :=
            mul_le_mul hnorm_slice hprod_le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hc₀
        _ ≤ ((2 : ℝ) ^ m * (C₀ * ε₀) + c₀) * (M + 1) ^ m * ∏ t : Fin m, ‖w t‖ := by
            have hnonneg : 0 ≤ (2 : ℝ) ^ m * (C₀ * ε₀) := by positivity
            have hMpow : 0 ≤ (M + 1) ^ m * ∏ t : Fin m, ‖w t‖ :=
              mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
            calc c₀ * ((M + 1) ^ m * ∏ t : Fin m, ‖w t‖)
                ≤ ((2 : ℝ) ^ m * (C₀ * ε₀) + c₀) * ((M + 1) ^ m * ∏ t : Fin m, ‖w t‖) :=
                  mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hnonneg) hMpow
              _ = ((2 : ℝ) ^ m * (C₀ * ε₀) + c₀) * (M + 1) ^ m * ∏ t : Fin m, ‖w t‖ := by ring
    · have hlen2 : 2 ≤ c.length := by omega
      have hF_norm : ‖ftaylorSeries ℝ F (g p) c.length‖ ≤ (2 : ℝ) ^ m * (C₀ * ε₀) := by
        change ‖iteratedFDeriv ℝ c.length F (g p)‖ ≤ _
        refine (norm_iteratedFDeriv_prod_le_of_mixedPartialFDeriv (mul_nonneg hC₀ hε₀)
          (hF_at.of_le (by norm_cast))
          (fun l hl ↦ hF_bd c.length l hlen2 hlen_le hl (g p).2)).trans ?_
        have hpow : (2 : ℝ) ^ c.length ≤ (2 : ℝ) ^ m :=
          pow_le_pow_right₀ (by norm_num) hlen_le
        exact mul_le_mul_of_nonneg_right hpow (mul_nonneg hC₀ hε₀)
      have hcomp_norm := c.norm_compAlongOrderedFinpartition_le
        (ftaylorSeries ℝ F (g p) c.length) (fun r ↦ ftaylorSeries ℝ g p (c.partSize r))
      have hprod_g : (∏ r : Fin c.length, ‖ftaylorSeries ℝ g p (c.partSize r)‖) ≤
          (M + 1) ^ m := by
        calc (∏ r : Fin c.length, ‖ftaylorSeries ℝ g p (c.partSize r)‖)
            ≤ ∏ _r : Fin c.length, (M + 1) := by
              gcongr with r
              exact hg_jet_bd (c.partSize r) (c.partSize_pos r) (c.partSize_le r)
          _ = (M + 1) ^ c.length := by simp
          _ ≤ (M + 1) ^ m := pow_le_pow_right₀ (by linarith) hlen_le
      calc ‖c.compAlongOrderedFinpartition (ftaylorSeries ℝ F (g p) c.length)
              (fun r ↦ ftaylorSeries ℝ g p (c.partSize r))‖
          ≤ ‖ftaylorSeries ℝ F (g p) c.length‖ *
              ∏ r : Fin c.length, ‖ftaylorSeries ℝ g p (c.partSize r)‖ := hcomp_norm
        _ ≤ ((2 : ℝ) ^ m * (C₀ * ε₀)) * (M + 1) ^ m :=
            mul_le_mul hF_norm hprod_g (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
        _ ≤ ((2 : ℝ) ^ m * (C₀ * ε₀) + c₀) * (M + 1) ^ m := by
            gcongr
            linarith
  calc ∑ c : OrderedFinpartition m,
        ‖c.compAlongOrderedFinpartition (ftaylorSeries ℝ F (g p) c.length)
            (fun r ↦ ftaylorSeries ℝ g p (c.partSize r))‖
      ≤ ∑ _c : OrderedFinpartition m, ((2 : ℝ) ^ m * (C₀ * ε₀) + c₀) * (M + 1) ^ m :=
        Finset.sum_le_sum fun c _ ↦ hterm_le c
    _ = (Fintype.card (OrderedFinpartition m) : ℝ) *
          ((2 : ℝ) ^ m * (C₀ * ε₀) + c₀) * (M + 1) ^ m := by
        simp [mul_assoc]

/-- Joint smoothness and uniform jet bound for `jointPointwiseResidual` up to order $k + 1$
on $B_E \times B(z_0, R)$ when $1 \le k$. -/
theorem contDiffOn_and_norm_iteratedFDeriv_jointPointwiseResidual_le
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S B_E : Set E} (hS : IsOpen S) (hBE_sub : B_E ⊆ S)
    {A₀ : X →L[ℝ] X} {F : E × X → X} {y₀ w₀ : E → X} {ev : Y →L[ℝ] X} (hev : ‖ev‖ ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) {C₀ ε₀ c₀ M R : ℝ}
    (hC₀ : 0 ≤ C₀) (hε₀ : 0 ≤ ε₀) (hc₀ : 0 ≤ c₀) (hM1 : 1 ≤ M) (hR0 : 0 ≤ R) (z₀ : Y)
    (hF_cd : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) F (S ×ˢ univ))
    (hF_lip : ∀ lam ∈ B_E, ∀ x₁ x₂ : X, ‖F (lam, x₁) - F (lam, x₂)‖ ≤ c₀ * ‖x₁ - x₂‖)
    (hF_bd : ∀ (m l : ℕ), 2 ≤ m → m ≤ k + 1 → l ≤ m → ∀ lam ∈ B_E, ∀ x : X,
      ‖mixedPartialFDeriv (m - l) l F lam x‖ ≤ C₀ * ε₀)
    (hy₀_cd : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) y₀ S)
    (hw₀_cd : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) w₀ S)
    (hy₀_bd : ∀ lam ∈ B_E, ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → ‖iteratedFDeriv ℝ j y₀ lam‖ ≤ M)
    (hH₀_0 : ∀ lam ∈ B_E, ‖w₀ lam - A₀ (y₀ lam) - F (lam, y₀ lam)‖ ≤ ε₀)
    (hH₀_bd : ∀ lam ∈ B_E, ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 →
      ‖iteratedFDeriv ℝ j (fun μ ↦ w₀ μ - A₀ (y₀ μ) - F (μ, y₀ μ)) lam‖ ≤ C₀ * ε₀) :
    ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) (jointPointwiseResidual A₀ F y₀ w₀ ev) (S ×ˢ univ) ∧
      ∀ m : ℕ, m ≤ k + 1 → ∀ p ∈ B_E ×ˢ Metric.ball z₀ R,
        ‖iteratedFDeriv ℝ m (jointPointwiseResidual A₀ F y₀ w₀ ev) p‖ ≤
          jointResidualFactor C₀ M (‖z₀‖ + R) k * (ε₀ + c₀) := by
  have hy_fst : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) (fun p : E × Y ↦ y₀ p.1) (S ×ˢ univ) :=
    hy₀_cd.comp (ContinuousLinearMap.fst ℝ E Y).contDiff.contDiffOn (fun _ hp ↦ hp.1)
  have hw_fst : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞) (fun p : E × Y ↦ w₀ p.1) (S ×ˢ univ) :=
    hw₀_cd.comp (ContinuousLinearMap.fst ℝ E Y).contDiff.contDiffOn (fun _ hp ↦ hp.1)
  have harg1 : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞)
      (fun p : E × Y ↦ (p.1, y₀ p.1 + ev p.2)) (S ×ˢ univ) :=
    (ContinuousLinearMap.fst ℝ E Y).contDiff.contDiffOn.prodMk
      (hy_fst.add (ev.comp (ContinuousLinearMap.snd ℝ E Y)).contDiff.contDiffOn)
  have hM_cd : ContDiffOn ℝ ((k + 1 : ℕ) : ℕ∞)
      (jointPointwiseResidual A₀ F y₀ w₀ ev) (S ×ˢ univ) :=
    ((A₀.contDiff.comp_contDiffOn hy_fst).add
      (hF_cd.comp harg1 (fun _ hp ↦ ⟨hp.1, mem_univ _⟩))).sub hw_fst
  have hsum_nonneg : 0 ≤ ∑ r ∈ Finset.Icc 2 (k + 1),
      2 * (Fintype.card (OrderedFinpartition r) : ℝ) *
        ((2 : ℝ) ^ r * C₀ + 1) * (M + 1) ^ r :=
    Finset.sum_nonneg fun r _ ↦ by positivity
  have h1p := (highDerivConst_pos 1).le
  refine ⟨hM_cd, fun m hm p ⟨hp_lam, hp_z⟩ ↦ ?_⟩
  have hpS : p.1 ∈ S := hBE_sub hp_lam
  have hZ0 : 0 ≤ ‖z₀‖ + R := add_nonneg (norm_nonneg z₀) hR0
  have hp2_le : ‖p.2‖ ≤ ‖z₀‖ + R := by
    have hd : ‖p.2 - z₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hp_z
    linarith [norm_sub_norm_le p.2 z₀]
  have hev_p2 : ‖ev p.2‖ ≤ ‖z₀‖ + R :=
    ((ev.le_opNorm p.2).trans (mul_le_of_le_one_left (norm_nonneg _) hev)).trans hp2_le
  rcases m with _ | m
  · rw [norm_iteratedFDeriv_zero]
    have hsplit : jointPointwiseResidual A₀ F y₀ w₀ ev p =
        -(w₀ p.1 - A₀ (y₀ p.1) - F (p.1, y₀ p.1)) +
          (F (p.1, y₀ p.1 + ev p.2) - F (p.1, y₀ p.1)) := by
      simp only [jointPointwiseResidual_apply]
      abel
    have hb0 : ‖jointPointwiseResidual A₀ F y₀ w₀ ev p‖ ≤ ε₀ + c₀ * (‖z₀‖ + R) := by
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg]
      refine add_le_add (hH₀_0 p.1 hp_lam) ?_
      have hfl := hF_lip p.1 hp_lam (y₀ p.1 + ev p.2) (y₀ p.1)
      rw [add_sub_cancel_left] at hfl
      exact hfl.trans (mul_le_mul_of_nonneg_left hev_p2 hc₀)
    have hfactor0 : 1 + (‖z₀‖ + R) ≤ jointResidualFactor C₀ M (‖z₀‖ + R) k := by
      unfold jointResidualFactor
      have hCterm : 0 ≤ C₀ * (1 + highDerivConst 1 * M * (‖z₀‖ + R)) := by positivity
      linarith
    calc ‖jointPointwiseResidual A₀ F y₀ w₀ ev p‖
        ≤ ε₀ + c₀ * (‖z₀‖ + R) := hb0
      _ ≤ (1 + (‖z₀‖ + R)) * (ε₀ + c₀) := by nlinarith
      _ ≤ jointResidualFactor C₀ M (‖z₀‖ + R) k * (ε₀ + c₀) :=
          mul_le_mul_of_nonneg_right hfactor0 (by positivity)
  · rcases m with _ | m
    · rw [norm_iteratedFDeriv_one]
      have hM_at : DifferentiableAt ℝ (jointPointwiseResidual A₀ F y₀ w₀ ev) p :=
        ((hM_cd.contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hpS, mem_univ _⟩)).differentiableAt
          (by simp))
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (jointResidualFactor_nonneg hC₀ hM1 hZ0 k) (by positivity)) fun u ↦ ?_
      have hu_decomp : u = (u.1, (0 : Y)) + ((0 : E), u.2) := by ext <;> simp
      conv_lhs => rw [hu_decomp, map_add]
      have hinl : HasFDerivAt (fun μ : E ↦ (μ, p.2)) (ContinuousLinearMap.inl ℝ E Y) p.1 :=
        (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
      have hinr : HasFDerivAt (fun z : Y ↦ (p.1, z)) (ContinuousLinearMap.inr ℝ E Y) p.2 :=
        (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
      have hpart1 : fderiv ℝ (jointPointwiseResidual A₀ F y₀ w₀ ev) p (u.1, 0) =
          fderiv ℝ (pointwiseResidual A₀ F y₀ w₀ (ev p.2)) p.1 u.1 := by
        have hc1 := HasFDerivAt.comp (g := jointPointwiseResidual A₀ F y₀ w₀ ev) p.1
          hM_at.hasFDerivAt hinl
        exact (DFunLike.congr_fun hc1.fderiv u.1).symm
      have hpart2 : fderiv ℝ (jointPointwiseResidual A₀ F y₀ w₀ ev) p (0, u.2) =
          fderiv ℝ (fun x : X ↦ F (p.1, x)) (y₀ p.1 + ev p.2) (ev u.2) := by
        have hc2 := HasFDerivAt.comp (g := jointPointwiseResidual A₀ F y₀ w₀ ev) p.2
          hM_at.hasFDerivAt hinr
        have hF_x : DifferentiableAt ℝ (fun x : X ↦ F (p.1, x)) (y₀ p.1 + ev p.2) :=
          ((hF_cd.contDiffAt ((hS.prod isOpen_univ).mem_nhds
            ⟨hpS, mem_univ _⟩)).differentiableAt (by simp)).comp (y₀ p.1 + ev p.2)
            ((differentiableAt_const p.1).prodMk differentiableAt_id)
        have hslice_z : HasFDerivAt (fun z : Y ↦ jointPointwiseResidual A₀ F y₀ w₀ ev (p.1, z))
            ((fderiv ℝ (fun x : X ↦ F (p.1, x)) (y₀ p.1 + ev p.2)).comp ev) p.2 := by
          have hinner : HasFDerivAt (fun z : Y ↦ y₀ p.1 + ev z) ev p.2 :=
            ev.hasFDerivAt.const_add (y₀ p.1)
          have hcomp_F := HasFDerivAt.comp (g := fun x : X ↦ F (p.1, x)) p.2
            hF_x.hasFDerivAt hinner
          exact (hcomp_F.const_add (A₀ (y₀ p.1))).sub_const (w₀ p.1)
        exact DFunLike.congr_fun (hc2.unique hslice_z) u.2
      rw [hpart1, hpart2]
      have hH_neg : ‖iteratedFDeriv ℝ 1 (fun μ ↦ A₀ (y₀ μ) + F (μ, y₀ μ) - w₀ μ) p.1‖ ≤
          C₀ * ε₀ := by
        have hneg_eq : (fun μ ↦ A₀ (y₀ μ) + F (μ, y₀ μ) - w₀ μ) =
            -(fun μ ↦ w₀ μ - A₀ (y₀ μ) - F (μ, y₀ μ)) := by
          ext μ; simp; abel
        rw [hneg_eq, iteratedFDeriv_neg_apply, norm_neg]
        exact hH₀_bd p.1 hp_lam 1 le_rfl (by omega)
      have hb_part1 : ‖fderiv ℝ (pointwiseResidual A₀ F y₀ w₀ (ev p.2)) p.1‖ ≤
          residualJetBound (C₀ * ε₀) M 1 (‖z₀‖ + R) := by
        rw [← norm_iteratedFDeriv_one]
        refine (norm_iteratedFDeriv_pointwiseResidual_le hS le_rfl hpS (mul_nonneg hC₀ hε₀) hM1
          (hF_cd.of_le (by norm_cast; omega))
          (fun r l hr2 hr_le hl x ↦ hF_bd r l hr2 (by omega) hl p.1 hp_lam x)
          ((hy₀_cd.contDiffAt (hS.mem_nhds hpS)).of_le (by norm_cast))
          ((hw₀_cd.contDiffAt (hS.mem_nhds hpS)).of_le (by norm_cast))
          (fun j hj1 hj_le ↦ hy₀_bd p.1 hp_lam j hj1 (by omega))
          hH_neg (ev p.2)).trans ?_
        rw [residualJetBound_def, residualJetBound_def]
        gcongr
      have hb_part2 : ‖fderiv ℝ (fun x : X ↦ F (p.1, x)) (y₀ p.1 + ev p.2) (ev u.2)‖ ≤
          c₀ * ‖u‖ := by
        calc ‖fderiv ℝ (fun x : X ↦ F (p.1, x)) (y₀ p.1 + ev p.2) (ev u.2)‖
            ≤ ‖fderiv ℝ (fun x : X ↦ F (p.1, x)) (y₀ p.1 + ev p.2)‖ * ‖ev u.2‖ :=
              (fderiv ℝ (fun x : X ↦ F (p.1, x)) (y₀ p.1 + ev p.2)).le_opNorm _
          _ ≤ c₀ * ‖u‖ := by
              refine mul_le_mul (norm_fderiv_le_of_norm_sub_le hc₀ (hF_lip p.1 hp_lam) _) ?_
                (norm_nonneg _) hc₀
              exact ((ev.le_opNorm u.2).trans
                (mul_le_of_le_one_left (norm_nonneg _) hev)).trans (norm_snd_le u)
      have hb_part1_u : ‖fderiv ℝ (pointwiseResidual A₀ F y₀ w₀ (ev p.2)) p.1 u.1‖ ≤
          C₀ * ε₀ * (1 + highDerivConst 1 * M * (‖z₀‖ + R)) * ‖u‖ := by
        calc ‖fderiv ℝ (pointwiseResidual A₀ F y₀ w₀ (ev p.2)) p.1 u.1‖
            ≤ ‖fderiv ℝ (pointwiseResidual A₀ F y₀ w₀ (ev p.2)) p.1‖ * ‖u.1‖ :=
              (fderiv ℝ (pointwiseResidual A₀ F y₀ w₀ (ev p.2)) p.1).le_opNorm _
          _ ≤ residualJetBound (C₀ * ε₀) M 1 (‖z₀‖ + R) * ‖u‖ := by
              have hrb0 : 0 ≤ residualJetBound (C₀ * ε₀) M 1 (‖z₀‖ + R) := by
                rw [residualJetBound_def]
                positivity
              exact mul_le_mul hb_part1 (norm_fst_le u) (norm_nonneg _) hrb0
          _ = C₀ * ε₀ * (1 + highDerivConst 1 * M * (‖z₀‖ + R)) * ‖u‖ := by
              rw [residualJetBound_def, pow_one]
      refine (norm_add_le _ _).trans ((add_le_add hb_part1_u hb_part2).trans ?_)
      have hfactor1 : 1 + C₀ * (1 + highDerivConst 1 * M * (‖z₀‖ + R)) ≤
          jointResidualFactor C₀ M (‖z₀‖ + R) k := by
        unfold jointResidualFactor
        linarith
      have hstep1 : C₀ * ε₀ * (1 + highDerivConst 1 * M * (‖z₀‖ + R)) + c₀ ≤
          (1 + C₀ * (1 + highDerivConst 1 * M * (‖z₀‖ + R))) * (ε₀ + c₀) := by
        have hp1 : 0 ≤ C₀ * (1 + highDerivConst 1 * M * (‖z₀‖ + R)) * c₀ := by positivity
        nlinarith
      calc C₀ * ε₀ * (1 + highDerivConst 1 * M * (‖z₀‖ + R)) * ‖u‖ + c₀ * ‖u‖
          = (C₀ * ε₀ * (1 + highDerivConst 1 * M * (‖z₀‖ + R)) + c₀) * ‖u‖ := by ring
        _ ≤ (jointResidualFactor C₀ M (‖z₀‖ + R) k * (ε₀ + c₀)) * ‖u‖ :=
            mul_le_mul_of_nonneg_right
              (hstep1.trans (mul_le_mul_of_nonneg_right hfactor1 (by positivity)))
              (norm_nonneg u)
    · set m2 := m + 2
      have hm2 : 2 ≤ m2 := by omega
      have hm_le : m2 ≤ k + 1 := hm
      let H_base : E → X := fun μ ↦ w₀ μ - A₀ (y₀ μ) - F (μ, y₀ μ)
      let H_fst : E × Y → X := (-H_base) ∘ Prod.fst
      let G₁ : E × Y → X := fun q ↦ F (q.1, y₀ q.1 + ev q.2)
      let G₀ : E × Y → X := fun q ↦ F (q.1, y₀ q.1 + (0 : Y →L[ℝ] X) q.2)
      have hM_split : jointPointwiseResidual A₀ F y₀ w₀ ev = H_fst + (G₁ - G₀) := by
        ext q
        simp [jointPointwiseResidual_apply, H_fst, H_base, G₁, G₀]
        abel
      have hy_at : ContDiffAt ℝ (m2 : ℕ∞) y₀ p.1 :=
        (hy₀_cd.contDiffAt (hS.mem_nhds hpS)).of_le (by norm_cast)
      have hw_at : ContDiffAt ℝ (m2 : ℕ∞) w₀ p.1 :=
        (hw₀_cd.contDiffAt (hS.mem_nhds hpS)).of_le (by norm_cast)
      have hF_m2 : ContDiffOn ℝ (m2 : ℕ∞) F (S ×ˢ univ) := hF_cd.of_le (by norm_cast)
      have hG₁_cd : ContDiffAt ℝ (m2 : ℕ∞) G₁ p :=
        (hF_m2.contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hpS, mem_univ _⟩)).comp p
          ((ContinuousLinearMap.fst ℝ E Y).contDiff.contDiffAt.prodMk
            ((hy_at.comp p (ContinuousLinearMap.fst ℝ E Y).contDiff.contDiffAt).add
              (ev.comp (ContinuousLinearMap.snd ℝ E Y)).contDiff.contDiffAt))
      have hG₀_cd : ContDiffAt ℝ (m2 : ℕ∞) G₀ p :=
        (hF_m2.contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hpS, mem_univ _⟩)).comp p
          ((ContinuousLinearMap.fst ℝ E Y).contDiff.contDiffAt.prodMk
            ((hy_at.comp p (ContinuousLinearMap.fst ℝ E Y).contDiff.contDiffAt).add
              ((0 : Y →L[ℝ] X).comp (ContinuousLinearMap.snd ℝ E Y)).contDiff.contDiffAt))
      have hH_cd : ContDiffAt ℝ (m2 : ℕ∞) H_fst p := by
        have hH1 : ContDiffAt ℝ (m2 : ℕ∞) H_base p.1 :=
          (hw_at.sub (A₀.contDiff.contDiffAt.comp p.1 hy_at)).sub
            ((hF_m2.contDiffAt ((hS.prod isOpen_univ).mem_nhds ⟨hpS, mem_univ _⟩)).comp p.1
              (contDiffAt_id.prodMk hy_at))
        exact (hH1.neg).comp p (ContinuousLinearMap.fst ℝ E Y).contDiff.contDiffAt
      have hD_cd : ContDiffAt ℝ (m2 : ℕ∞) (G₁ - G₀) p := hG₁_cd.sub hG₀_cd
      rw [hM_split, iteratedFDeriv_add_apply (f := H_fst) (g := G₁ - G₀) hH_cd hD_cd,
        iteratedFDeriv_sub_apply (f := G₁) (g := G₀) hG₁_cd hG₀_cd]
      have hb_H : ‖iteratedFDeriv ℝ m2 H_fst p‖ ≤ C₀ * ε₀ := by
        refine (TauCeti.norm_iteratedFDeriv_comp_fst_le p).trans ?_
        rw [iteratedFDeriv_neg_apply, norm_neg]
        exact hH₀_bd p.1 hp_lam m2 (by omega) hm_le
      have hb_G₁ := norm_iteratedFDeriv_comp_jointGraph_le hS ev hev hm2 hpS hC₀ hε₀ hc₀ hM1
        hF_m2 (hF_lip p.1 hp_lam)
        (fun r l hr2 hr_le hl x ↦ hF_bd r l hr2 (hr_le.trans hm_le) hl p.1 hp_lam x)
        hy_at (fun j hj1 hj_le ↦ hy₀_bd p.1 hp_lam j hj1 (hj_le.trans hm_le))
      have hb_G₀ := norm_iteratedFDeriv_comp_jointGraph_le hS (0 : Y →L[ℝ] X)
        (by simp) hm2 hpS hC₀ hε₀ hc₀ hM1
        hF_m2 (hF_lip p.1 hp_lam)
        (fun r l hr2 hr_le hl x ↦ hF_bd r l hr2 (hr_le.trans hm_le) hl p.1 hp_lam x)
        hy_at (fun j hj1 hj_le ↦ hy₀_bd p.1 hp_lam j hj1 (hj_le.trans hm_le))
      have h_tri : ‖iteratedFDeriv ℝ m2 H_fst p +
          (iteratedFDeriv ℝ m2 G₁ p - iteratedFDeriv ℝ m2 G₀ p)‖ ≤
          C₀ * ε₀ + 2 * ((Fintype.card (OrderedFinpartition m2) : ℝ) *
            ((2 : ℝ) ^ m2 * (C₀ * ε₀) + c₀) * (M + 1) ^ m2) := by
        calc ‖iteratedFDeriv ℝ m2 H_fst p +
              (iteratedFDeriv ℝ m2 G₁ p - iteratedFDeriv ℝ m2 G₀ p)‖
            ≤ ‖iteratedFDeriv ℝ m2 H_fst p‖ +
                (‖iteratedFDeriv ℝ m2 G₁ p‖ + ‖iteratedFDeriv ℝ m2 G₀ p‖) :=
              (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
          _ ≤ C₀ * ε₀ + 2 * ((Fintype.card (OrderedFinpartition m2) : ℝ) *
                ((2 : ℝ) ^ m2 * (C₀ * ε₀) + c₀) * (M + 1) ^ m2) := by
              linarith
      refine h_tri.trans ?_
      have hm_mem : m2 ∈ Finset.Icc 2 (k + 1) := Finset.mem_Icc.mpr ⟨hm2, hm_le⟩
      have hterm_in_sum :
          2 * (Fintype.card (OrderedFinpartition m2) : ℝ) *
            ((2 : ℝ) ^ m2 * C₀ + 1) * (M + 1) ^ m2 ≤
          ∑ r ∈ Finset.Icc 2 (k + 1),
            2 * (Fintype.card (OrderedFinpartition r) : ℝ) *
              ((2 : ℝ) ^ r * C₀ + 1) * (M + 1) ^ r :=
        Finset.single_le_sum (f := fun r : ℕ ↦
          2 * (Fintype.card (OrderedFinpartition r) : ℝ) *
            ((2 : ℝ) ^ r * C₀ + 1) * (M + 1) ^ r)
          (fun r _ ↦ by positivity) hm_mem
      have h2m_bd : (2 : ℝ) ^ m2 * (C₀ * ε₀) + c₀ ≤
          ((2 : ℝ) ^ m2 * C₀ + 1) * (ε₀ + c₀) := by
        have hrem : 0 ≤ (2 : ℝ) ^ m2 * C₀ * c₀ + ε₀ := by positivity
        have hid : ((2 : ℝ) ^ m2 * C₀ + 1) * (ε₀ + c₀) =
            (2 : ℝ) ^ m2 * (C₀ * ε₀) + c₀ + ((2 : ℝ) ^ m2 * C₀ * c₀ + ε₀) := by ring
        linarith
      have hG_part : 2 * ((Fintype.card (OrderedFinpartition m2) : ℝ) *
            ((2 : ℝ) ^ m2 * (C₀ * ε₀) + c₀) * (M + 1) ^ m2) ≤
          (2 * (Fintype.card (OrderedFinpartition m2) : ℝ) *
            ((2 : ℝ) ^ m2 * C₀ + 1) * (M + 1) ^ m2) * (ε₀ + c₀) := by
        calc 2 * ((Fintype.card (OrderedFinpartition m2) : ℝ) *
              ((2 : ℝ) ^ m2 * (C₀ * ε₀) + c₀) * (M + 1) ^ m2)
            = (2 * (Fintype.card (OrderedFinpartition m2) : ℝ) * (M + 1) ^ m2) *
                ((2 : ℝ) ^ m2 * (C₀ * ε₀) + c₀) := by ring
          _ ≤ (2 * (Fintype.card (OrderedFinpartition m2) : ℝ) * (M + 1) ^ m2) *
                (((2 : ℝ) ^ m2 * C₀ + 1) * (ε₀ + c₀)) := by gcongr
          _ = (2 * (Fintype.card (OrderedFinpartition m2) : ℝ) *
                ((2 : ℝ) ^ m2 * C₀ + 1) * (M + 1) ^ m2) * (ε₀ + c₀) := by ring
      have hH_part : C₀ * ε₀ ≤ (C₀ * (1 + highDerivConst 1 * M * (‖z₀‖ + R))) * (ε₀ + c₀) := by
        have : 0 ≤ C₀ * highDerivConst 1 * M * (‖z₀‖ + R) * (ε₀ + c₀) := by positivity
        nlinarith
      have hfactor2 :
          C₀ * (1 + highDerivConst 1 * M * (‖z₀‖ + R)) +
            ∑ r ∈ Finset.Icc 2 (k + 1),
              2 * (Fintype.card (OrderedFinpartition r) : ℝ) *
                ((2 : ℝ) ^ r * C₀ + 1) * (M + 1) ^ r ≤
          jointResidualFactor C₀ M (‖z₀‖ + R) k := by
        unfold jointResidualFactor
        linarith
      calc C₀ * ε₀ + 2 * ((Fintype.card (OrderedFinpartition m2) : ℝ) *
              ((2 : ℝ) ^ m2 * (C₀ * ε₀) + c₀) * (M + 1) ^ m2)
          ≤ (C₀ * (1 + highDerivConst 1 * M * (‖z₀‖ + R))) * (ε₀ + c₀) +
              (∑ r ∈ Finset.Icc 2 (k + 1),
                2 * (Fintype.card (OrderedFinpartition r) : ℝ) *
                  ((2 : ℝ) ^ r * C₀ + 1) * (M + 1) ^ r) * (ε₀ + c₀) :=
            add_le_add hH_part
              (hG_part.trans (mul_le_mul_of_nonneg_right hterm_in_sum (by positivity)))
        _ = (C₀ * (1 + highDerivConst 1 * M * (‖z₀‖ + R)) +
              ∑ r ∈ Finset.Icc 2 (k + 1),
                2 * (Fintype.card (OrderedFinpartition r) : ℝ) *
                  ((2 : ℝ) ^ r * C₀ + 1) * (M + 1) ^ r) * (ε₀ + c₀) := by ring
        _ ≤ jointResidualFactor C₀ M (‖z₀‖ + R) k * (ε₀ + c₀) :=
            mul_le_mul_of_nonneg_right hfactor2 (by positivity)

end PointwiseResidualJets

end Papers.arxiv_2302_12603
end
