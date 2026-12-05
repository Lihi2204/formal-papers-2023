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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

import PaperLib.Dynamics.NonautonomousDichotomy.HomologicalMultilinear
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# Parameterized Contraction Fixed-Point Regularity and Mixed Partial Derivatives

This module develops the general Banach-space calculus shared by the continuous-time (Section 3)
and discrete-time (Section 4) parameterized shadowing proofs in `arXiv:2302.12603`:

1. Partial $C^k$ regularity predicates (`IsPartialContDiffOnFst`, `IsPartialContDiffOnSnd`),
   mixed partial Fréchet derivatives (`mixedPartialFDeriv`), the multilinear expansion bound
   `norm_iteratedFDeriv_prod_le_of_mixedPartialFDeriv`, and the quadratic Taylor remainder bound
   `norm_sub_fderiv_le_of_norm_iteratedFDeriv_two_le`.
2. Parameterized Banach contraction fixed-point continuity (`\label{lem: cont fixed point}`) and
   $C^k$ regularity (`\label{lem: diff fixed point}`, `\label{rem: L1 and L2 are general results}`,
   `\label{lem: diff fixed point disc}`), together with the explicit first-derivative formula
   (`hasStrictFDerivAt_fixedPoint_of_contracting`).

## Main declarations

- `Papers.arxiv_2302_12603.IsPartialContDiffOnFst`,
  `Papers.arxiv_2302_12603.IsPartialContDiffOnSnd`,
  `Papers.arxiv_2302_12603.iteratedFDeriv_slice_fst`,
  `Papers.arxiv_2302_12603.iteratedFDeriv_slice_snd`,
  `Papers.arxiv_2302_12603.mixedPartialFDeriv`,
  `Papers.arxiv_2302_12603.norm_iteratedFDeriv_prod_le_of_mixedPartialFDeriv`,
  `Papers.arxiv_2302_12603.norm_sub_fderiv_le_of_norm_iteratedFDeriv_two_le`.
- `Papers.arxiv_2302_12603.norm_fixedPoint_sub_le_of_contracting`,
  `Papers.arxiv_2302_12603.continuousOn_fixedPoint_of_contracting`,
  `Papers.arxiv_2302_12603.norm_fderiv_le_of_norm_sub_le`,
  `Papers.arxiv_2302_12603.isInvertible_id_sub_fderiv_of_contracting`,
  `Papers.arxiv_2302_12603.hasStrictFDerivAt_fixedPoint_of_contracting`,
  `Papers.arxiv_2302_12603.contDiffOn_fixedPoint_of_contracting`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.12603`):
- Section 3.1 lines 239–241 (partial $C^k$ regularity) and `\label{bounded-deriva-f}`.
- Lemma 1 (`\label{lem: cont fixed point}`), Lemma 2 (`\label{lem: diff fixed point}`),
  Remark 2 (`\label{rem: L1 and L2 are general results}`), and Lemma 6
  (`\label{lem: diff fixed point disc}`).

-/

public section
noncomputable section

namespace Papers.arxiv_2302_12603

open Dynamics Filter Function Set
open scoped ContDiff NNReal Topology

/-! ### 1. Partial $C^k$ regularity and mixed partial Fréchet derivatives -/

section PartialAndMixedDerivs

variable {Y₁ Y₂ Z : Type*} [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
  [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Slice $y_1 \mapsto \phi(y_1, y_2)$ is $C^k$ on $U \subseteq Y_1 \times Y_2$:
$y_1' \mapsto \phi(y_1', y_2)$ is $C^k$ at $y_1$ for every $(y_1, y_2) \in U$, and
$(y_1, y_2) \mapsto \frac{\partial^i \phi}{\partial y_1^i}(y_1, y_2)$ is continuous on $U$ for all
$1 \le i \le k$. -/
def IsPartialContDiffOnFst (k : ℕ) (φ : Y₁ × Y₂ → Z) (U : Set (Y₁ × Y₂)) : Prop :=
  (∀ p ∈ U, ContDiffAt ℝ (k : ℕ∞) (fun y₁ ↦ φ (y₁, p.2)) p.1) ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ k →
      ContinuousOn (fun p : Y₁ × Y₂ ↦ iteratedFDeriv ℝ i (fun y₁ ↦ φ (y₁, p.2)) p.1) U

omit [NormedSpace ℝ Y₂] in
lemma isPartialContDiffOnFst_def (k : ℕ) (φ : Y₁ × Y₂ → Z) (U : Set (Y₁ × Y₂)) :
    IsPartialContDiffOnFst k φ U =
      ((∀ p ∈ U, ContDiffAt ℝ (k : ℕ∞) (fun y₁ ↦ φ (y₁, p.2)) p.1) ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ k →
          ContinuousOn (fun p : Y₁ × Y₂ ↦ iteratedFDeriv ℝ i (fun y₁ ↦ φ (y₁, p.2)) p.1) U) := by
  rfl

omit [NormedSpace ℝ Y₂] in
@[simp, grind =] lemma isPartialContDiffOnFst_iff {k : ℕ} {φ : Y₁ × Y₂ → Z}
    {U : Set (Y₁ × Y₂)} :
    IsPartialContDiffOnFst k φ U ↔
      (∀ p ∈ U, ContDiffAt ℝ (k : ℕ∞) (fun y₁ ↦ φ (y₁, p.2)) p.1) ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ k →
          ContinuousOn (fun p : Y₁ × Y₂ ↦ iteratedFDeriv ℝ i (fun y₁ ↦ φ (y₁, p.2)) p.1) U := by
  rfl

/-- Slice $y_2 \mapsto \phi(y_1, y_2)$ is $C^k$ on $U \subseteq Y_1 \times Y_2$:
$y_2' \mapsto \phi(y_1, y_2')$ is $C^k$ at $y_2$ for every $(y_1, y_2) \in U$, and
$(y_1, y_2) \mapsto \frac{\partial^i \phi}{\partial y_2^i}(y_1, y_2)$ is continuous on $U$ for all
$1 \le i \le k$. -/
def IsPartialContDiffOnSnd (k : ℕ) (φ : Y₁ × Y₂ → Z) (U : Set (Y₁ × Y₂)) : Prop :=
  (∀ p ∈ U, ContDiffAt ℝ (k : ℕ∞) (fun y₂ ↦ φ (p.1, y₂)) p.2) ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ k →
      ContinuousOn (fun p : Y₁ × Y₂ ↦ iteratedFDeriv ℝ i (fun y₂ ↦ φ (p.1, y₂)) p.2) U

omit [NormedSpace ℝ Y₁] in
lemma isPartialContDiffOnSnd_def (k : ℕ) (φ : Y₁ × Y₂ → Z) (U : Set (Y₁ × Y₂)) :
    IsPartialContDiffOnSnd k φ U =
      ((∀ p ∈ U, ContDiffAt ℝ (k : ℕ∞) (fun y₂ ↦ φ (p.1, y₂)) p.2) ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ k →
          ContinuousOn (fun p : Y₁ × Y₂ ↦ iteratedFDeriv ℝ i (fun y₂ ↦ φ (p.1, y₂)) p.2) U) := by
  rfl

omit [NormedSpace ℝ Y₁] in
@[simp, grind =] lemma isPartialContDiffOnSnd_iff {k : ℕ} {φ : Y₁ × Y₂ → Z}
    {U : Set (Y₁ × Y₂)} :
    IsPartialContDiffOnSnd k φ U ↔
      (∀ p ∈ U, ContDiffAt ℝ (k : ℕ∞) (fun y₂ ↦ φ (p.1, y₂)) p.2) ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ k →
          ContinuousOn (fun p : Y₁ × Y₂ ↦ iteratedFDeriv ℝ i (fun y₂ ↦ φ (p.1, y₂)) p.2) U := by
  rfl

/-- Iterated Fréchet derivative of the first-coordinate slice $y_1 \mapsto \phi(y_1, y_2)$ when
$\phi$ is $C^i$ at $p = (y_1, y_2)$. -/
theorem iteratedFDeriv_slice_fst {φ : Y₁ × Y₂ → Z} {i : ℕ} {p : Y₁ × Y₂}
    (hφ : ContDiffAt ℝ (i : ℕ∞) φ p) :
    iteratedFDeriv ℝ i (fun y₁ ↦ φ (y₁, p.2)) p.1 =
      (iteratedFDeriv ℝ i φ p).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inl ℝ Y₁ Y₂) := by
  induction i generalizing p with
  | zero =>
    ext m
    simp
  | succ i ih =>
    rcases hφ.contDiffOn (m := ((i + 1 : ℕ) : ℕ∞ω)) le_rfl (by simp) with ⟨V, hV_nhds, hV_cd⟩
    rcases mem_nhds_iff.mp hV_nhds with ⟨V₀, hV₀_sub, hV₀_open, hpV₀⟩
    have hcd_V₀ : ContDiffOn ℝ ((i + 1 : ℕ) : ℕ∞) φ V₀ := hV_cd.mono hV₀_sub
    let L := ContinuousMultilinearMap.compContinuousLinearMapL (F := Z)
      (fun _ : Fin i ↦ ContinuousLinearMap.inl ℝ Y₁ Y₂)
    have hev : iteratedFDeriv ℝ i (fun y₁ ↦ φ (y₁, p.2)) =ᶠ[𝓝 p.1]
        fun y₁ ↦ L (iteratedFDeriv ℝ i φ (y₁, p.2)) := by
      have hpre : ContinuousAt (fun y₁ : Y₁ ↦ (y₁, p.2)) p.1 :=
        continuous_id.continuousAt.prodMk continuousAt_const
      filter_upwards [hpre.preimage_mem_nhds (hV₀_open.mem_nhds hpV₀)] with y₁ hy₁
      exact ih ((hcd_V₀.contDiffAt (hV₀_open.mem_nhds hy₁)).of_le (by norm_cast; omega))
    have hdiff_i : DifferentiableAt ℝ (iteratedFDeriv ℝ i φ) p :=
      hφ.differentiableAt_iteratedFDeriv (by norm_cast; omega)
    have hinl : HasFDerivAt (fun y₁ : Y₁ ↦ (y₁, p.2)) (ContinuousLinearMap.inl ℝ Y₁ Y₂) p.1 :=
      (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
    have hcomp_d : HasFDerivAt (fun y₁ ↦ L (iteratedFDeriv ℝ i φ (y₁, p.2)))
        (L.comp ((fderiv ℝ (iteratedFDeriv ℝ i φ) p).comp
          (ContinuousLinearMap.inl ℝ Y₁ Y₂))) p.1 :=
      L.hasFDerivAt.comp p.1 (HasFDerivAt.comp (g := iteratedFDeriv ℝ i φ) p.1
        hdiff_i.hasFDerivAt hinl)
    ext m
    rw [iteratedFDeriv_succ_apply_left, hev.fderiv_eq, hcomp_d.fderiv]
    simp only [L, ContinuousLinearMap.comp_apply,
      ContinuousMultilinearMap.compContinuousLinearMapL_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousLinearMap.inl_apply,
      iteratedFDeriv_succ_apply_left]
    rfl

/-- Iterated Fréchet derivative of the second-coordinate slice $y_2 \mapsto \phi(y_1, y_2)$ when
$\phi$ is $C^i$ at $p = (y_1, y_2)$. -/
theorem iteratedFDeriv_slice_snd {φ : Y₁ × Y₂ → Z} {i : ℕ} {p : Y₁ × Y₂}
    (hφ : ContDiffAt ℝ (i : ℕ∞) φ p) :
    iteratedFDeriv ℝ i (fun y₂ ↦ φ (p.1, y₂)) p.2 =
      (iteratedFDeriv ℝ i φ p).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inr ℝ Y₁ Y₂) := by
  let S_swap : (Y₂ × Y₁) ≃L[ℝ] (Y₁ × Y₂) := ContinuousLinearEquiv.prodComm ℝ Y₂ Y₁
  have hswap_cd : ContDiffAt ℝ (i : ℕ∞) (φ ∘ S_swap) (p.2, p.1) :=
    (show ContDiffAt ℝ (i : ℕ∞) φ (S_swap (p.2, p.1)) from hφ).comp (p.2, p.1)
      S_swap.contDiff.contDiffAt
  have h1 := iteratedFDeriv_slice_fst (p := (p.2, p.1)) hswap_cd
  have h2 : iteratedFDeriv ℝ i (φ ∘ S_swap) (p.2, p.1) =
      (iteratedFDeriv ℝ i φ (S_swap (p.2, p.1))).compContinuousLinearMap
        fun _ ↦ (S_swap : _ →L[ℝ] _) := by
    simpa only [preimage_univ, iteratedFDerivWithin_univ] using
      S_swap.iteratedFDerivWithin_comp_right φ uniqueDiffOn_univ (mem_univ _) i
  change iteratedFDeriv ℝ i (fun y₂ ↦ φ (p.1, y₂)) p.2 = _ at h1
  rw [h1, h2]
  ext m
  simp [S_swap]

/-- Joint $C^k$ regularity on an open set implies first-variable partial $C^k$ regularity. -/
theorem isPartialContDiffOnFst_of_contDiffOn {k : ℕ} {φ : Y₁ × Y₂ → Z} {U : Set (Y₁ × Y₂)}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ (k : ℕ∞) φ U) :
    IsPartialContDiffOnFst k φ U := by
  rw [isPartialContDiffOnFst_iff]
  refine ⟨fun p hp ↦ ?_, fun i _ hik ↦ ?_⟩
  · exact (hφ.contDiffAt (hU.mem_nhds hp)).comp p.1 (contDiff_id.prodMk contDiff_const).contDiffAt
  · have hcont : ContinuousOn (iteratedFDeriv ℝ i φ) U := by
      have hc := hφ.continuousOn_iteratedFDerivWithin (m := i) (mod_cast hik) hU.uniqueDiffOn
      exact hc.congr fun p hp ↦ (iteratedFDerivWithin_of_isOpen i hU hp).symm
    let L := ContinuousMultilinearMap.compContinuousLinearMapL (F := Z)
      (fun _ : Fin i ↦ ContinuousLinearMap.inl ℝ Y₁ Y₂)
    exact (L.continuous.comp_continuousOn hcont).congr fun p hp ↦
      iteratedFDeriv_slice_fst ((hφ.contDiffAt (hU.mem_nhds hp)).of_le (by norm_cast))

/-- Joint $C^k$ regularity on an open set implies second-variable partial $C^k$ regularity. -/
theorem isPartialContDiffOnSnd_of_contDiffOn {k : ℕ} {φ : Y₁ × Y₂ → Z} {U : Set (Y₁ × Y₂)}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ (k : ℕ∞) φ U) :
    IsPartialContDiffOnSnd k φ U := by
  rw [isPartialContDiffOnSnd_iff]
  refine ⟨fun p hp ↦ ?_, fun i _ hik ↦ ?_⟩
  · exact (hφ.contDiffAt (hU.mem_nhds hp)).comp p.2 (contDiff_const.prodMk contDiff_id).contDiffAt
  · have hcont : ContinuousOn (iteratedFDeriv ℝ i φ) U := by
      have hc := hφ.continuousOn_iteratedFDerivWithin (m := i) (mod_cast hik) hU.uniqueDiffOn
      exact hc.congr fun p hp ↦ (iteratedFDerivWithin_of_isOpen i hU hp).symm
    let L := ContinuousMultilinearMap.compContinuousLinearMapL (F := Z)
      (fun _ : Fin i ↦ ContinuousLinearMap.inr ℝ Y₁ Y₂)
    exact (L.continuous.comp_continuousOn hcont).congr fun p hp ↦
      iteratedFDeriv_slice_snd ((hφ.contDiffAt (hU.mem_nhds hp)).of_le (by norm_cast))

/-- Mixed partial Fréchet derivative
$\frac{\partial^{a+b} \Phi}{\partial y_1^a \partial y_2^b}(y_1, y_2)$, defined as the $a$-th
iterated Fréchet derivative in $y_1$ of the $b$-th partial derivative in $y_2$. -/
def mixedPartialFDeriv (a b : ℕ) (Φ : Y₁ × Y₂ → Z) (y₁ : Y₁) (y₂ : Y₂) :
    Y₁ [×a]→L[ℝ] (Y₂ [×b]→L[ℝ] Z) :=
  iteratedFDeriv ℝ a (fun μ ↦ iteratedFDeriv ℝ b (fun y ↦ Φ (μ, y)) y₂) y₁

lemma mixedPartialFDeriv_def (a b : ℕ) (Φ : Y₁ × Y₂ → Z) (y₁ : Y₁) (y₂ : Y₂) :
    mixedPartialFDeriv a b Φ y₁ y₂ =
      iteratedFDeriv ℝ a (fun μ ↦ iteratedFDeriv ℝ b (fun y ↦ Φ (μ, y)) y₂) y₁ := by
  rfl

private lemma iteratedFDeriv_congr_arity {n₁ n₂ : ℕ} (h : n₁ = n₂) (f₁ : Fin n₁ → Y₁ × Y₂)
    (f₂ : Fin n₂ → Y₁ × Y₂) (hf : ∀ k (hk : k < n₁), f₁ ⟨k, hk⟩ = f₂ ⟨k, h ▸ hk⟩)
    (Φ : Y₁ × Y₂ → Z) (p : Y₁ × Y₂) :
    iteratedFDeriv ℝ n₁ Φ p f₁ = iteratedFDeriv ℝ n₂ Φ p f₂ := by
  subst h
  exact congrArg (iteratedFDeriv ℝ n₁ Φ p) (funext fun ⟨k, hk⟩ ↦ hf k hk)

/-- Evaluation of `mixedPartialFDeriv a b Φ y₁ y₂` on tuples `u : Fin a → Y₁` and `v : Fin b → Y₂`
equals the joint `(a + b)`-th Fréchet derivative evaluated at `((u_r, 0), (0, v_s))`. -/
theorem mixedPartialFDeriv_apply {a b : ℕ} {Φ : Y₁ × Y₂ → Z} {y₁ : Y₁} {y₂ : Y₂}
    (hΦ : ContDiffAt ℝ ((a + b : ℕ) : ℕ∞) Φ (y₁, y₂)) (u : Fin a → Y₁) (v : Fin b → Y₂) :
    mixedPartialFDeriv a b Φ y₁ y₂ u v =
      iteratedFDeriv ℝ (a + b) Φ (y₁, y₂)
        (Fin.append (fun r ↦ (u r, (0 : Y₂))) (fun s ↦ ((0 : Y₁), v s))) := by
  induction a generalizing y₁ with
  | zero =>
    rw [mixedPartialFDeriv_def, iteratedFDeriv_zero_apply]
    have hΦ_b : ContDiffAt ℝ (b : ℕ∞) Φ (y₁, y₂) := by simpa using hΦ
    have hslice := DFunLike.congr_fun (iteratedFDeriv_slice_snd hΦ_b) v
    dsimp only at hslice
    rw [hslice]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.inr_apply]
    refine iteratedFDeriv_congr_arity (Nat.zero_add b).symm _ _ (fun k hk ↦ ?_) Φ (y₁, y₂)
    simp [Fin.append, Fin.addCases]
  | succ a ih =>
    have hne_top : (((a + 1 + b : ℕ) : ℕ∞) : ℕ∞ω) ≠ (⊤ : ℕ∞) := by
      exact_mod_cast ENat.natCast_ne_top (a + 1 + b)
    rcases hΦ.contDiffOn le_rfl (fun h ↦ absurd h hne_top) with ⟨V, hV_nhds, hV_cd⟩
    rcases mem_nhds_iff.mp hV_nhds with ⟨V₀, hV₀_sub, hV₀_open, hyV₀⟩
    have hcd_V₀ : ContDiffOn ℝ ((a + 1 + b : ℕ) : ℕ∞) Φ V₀ := hV_cd.mono hV₀_sub
    let ev_tail : (Y₁ [×a]→L[ℝ] (Y₂ [×b]→L[ℝ] Z)) →L[ℝ] Z :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin b ↦ Y₂) Z v).comp
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin a ↦ Y₁) (Y₂ [×b]→L[ℝ] Z) (Fin.tail u))
    let g_slice : Y₁ → Y₂ [×b]→L[ℝ] Z := fun μ ↦ iteratedFDeriv ℝ b (fun y ↦ Φ (μ, y)) y₂
    have hpre : ContinuousAt (fun μ : Y₁ ↦ (μ, y₂)) y₁ :=
      continuous_id.continuousAt.prodMk continuousAt_const
    have hdiff_iter : DifferentiableAt ℝ (iteratedFDeriv ℝ a g_slice) y₁ := by
      let L_inr := ContinuousMultilinearMap.compContinuousLinearMapL (F := Z)
        (fun _ : Fin b ↦ ContinuousLinearMap.inr ℝ Y₁ Y₂)
      have hg_ev : g_slice =ᶠ[𝓝 y₁] fun μ ↦ L_inr (iteratedFDeriv ℝ b Φ (μ, y₂)) := by
        filter_upwards [hpre.preimage_mem_nhds (hV₀_open.mem_nhds hyV₀)] with μ hμ
        exact iteratedFDeriv_slice_snd
          ((hcd_V₀.contDiffAt (hV₀_open.mem_nhds hμ)).of_le (by norm_cast; omega))
      have hiter_at : ContDiffAt ℝ ((a + 1 : ℕ) : ℕ∞) (iteratedFDeriv ℝ b Φ) (y₁, y₂) :=
        hΦ.iteratedFDeriv_right (m := ((a + 1 : ℕ) : ℕ∞ω)) (by norm_cast)
      have hg_rhs_cd : ContDiffAt ℝ ((a + 1 : ℕ) : ℕ∞)
          (fun μ ↦ L_inr (iteratedFDeriv ℝ b Φ (μ, y₂))) y₁ :=
        L_inr.contDiff.contDiffAt.comp y₁
          (hiter_at.comp y₁ (contDiff_id.prodMk contDiff_const).contDiffAt)
      exact (hg_rhs_cd.congr_of_eventuallyEq hg_ev).differentiableAt_iteratedFDeriv
        (by norm_cast; omega)
    have hstep1 : mixedPartialFDeriv (a + 1) b Φ y₁ y₂ u v =
        fderiv ℝ (fun μ ↦ mixedPartialFDeriv a b Φ μ y₂ (Fin.tail u) v) y₁ (u 0) := by
      have hd_ev : HasFDerivAt (fun μ ↦ ev_tail (iteratedFDeriv ℝ a g_slice μ))
          (ev_tail.comp (fderiv ℝ (iteratedFDeriv ℝ a g_slice) y₁)) y₁ :=
        ev_tail.hasFDerivAt.comp y₁ hdiff_iter.hasFDerivAt
      change _ = fderiv ℝ (fun μ ↦ ev_tail (iteratedFDeriv ℝ a g_slice μ)) y₁ (u 0)
      rw [hd_ev.fderiv, ContinuousLinearMap.comp_apply,
        mixedPartialFDeriv_def, iteratedFDeriv_succ_apply_left]
      rfl
    rw [hstep1]
    let w' : Fin (a + b) → Y₁ × Y₂ :=
      Fin.append (fun r ↦ (Fin.tail u r, (0 : Y₂))) (fun s ↦ ((0 : Y₁), v s))
    have hev_eq : (fun μ ↦ mixedPartialFDeriv a b Φ μ y₂ (Fin.tail u) v) =ᶠ[𝓝 y₁]
        fun μ ↦ iteratedFDeriv ℝ (a + b) Φ (μ, y₂) w' := by
      filter_upwards [hpre.preimage_mem_nhds (hV₀_open.mem_nhds hyV₀)] with μ hμ
      exact ih ((hcd_V₀.contDiffAt (hV₀_open.mem_nhds hμ)).of_le (by norm_cast; omega)) (Fin.tail u)
    rw [hev_eq.fderiv_eq]
    let ev_w' : ((Y₁ × Y₂) [×(a + b)]→L[ℝ] Z) →L[ℝ] Z :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin (a + b) ↦ Y₁ × Y₂) Z w'
    have hdiff_ab : DifferentiableAt ℝ (iteratedFDeriv ℝ (a + b) Φ) (y₁, y₂) :=
      hΦ.differentiableAt_iteratedFDeriv (by norm_cast; omega)
    have hinl_y : HasFDerivAt (fun μ : Y₁ ↦ (μ, y₂)) (ContinuousLinearMap.inl ℝ Y₁ Y₂) y₁ :=
      (hasFDerivAt_id y₁).prodMk (hasFDerivAt_const y₂ y₁)
    have hcomp_deriv : HasFDerivAt (fun μ ↦ ev_w' (iteratedFDeriv ℝ (a + b) Φ (μ, y₂)))
        (ev_w'.comp ((fderiv ℝ (iteratedFDeriv ℝ (a + b) Φ) (y₁, y₂)).comp
          (ContinuousLinearMap.inl ℝ Y₁ Y₂))) y₁ :=
      ev_w'.hasFDerivAt.comp y₁
        (HasFDerivAt.comp (g := iteratedFDeriv ℝ (a + b) Φ) y₁ hdiff_ab.hasFDerivAt hinl_y)
    change fderiv ℝ (fun μ ↦ ev_w' (iteratedFDeriv ℝ (a + b) Φ (μ, y₂))) y₁ (u 0) = _
    rw [hcomp_deriv.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ev_w',
      ContinuousMultilinearMap.apply_apply]
    have hsucc : iteratedFDeriv ℝ ((a + b) + 1) Φ (y₁, y₂) (Fin.cons (u 0, 0) w') =
        (fderiv ℝ (iteratedFDeriv ℝ (a + b) Φ) (y₁, y₂) (u 0, 0)) w' := by
      simp [iteratedFDeriv_succ_apply_left]
    rw [← hsucc]
    refine iteratedFDeriv_congr_arity (by omega) _ _ (fun k hk ↦ ?_) Φ (y₁, y₂)
    rcases k with _ | k
    · simp [Fin.cons, Fin.append, Fin.addCases]
      rfl
    · by_cases hka : k < a
      · have hk1 : k + 1 < a + 1 := Nat.succ_lt_succ hka
        simp [Fin.cons, w', Fin.append, Fin.addCases, hka, hk1, Fin.tail]
      · have hk1 : ¬ k + 1 < a + 1 := by omega
        simp [Fin.cons, w', Fin.append, Fin.addCases, hka, hk1]

/-- Operator norm of `mixedPartialFDeriv a b Φ y₁ y₂` is bounded by the joint `(a + b)`-th
iterated Fréchet derivative norm. -/
theorem norm_mixedPartialFDeriv_le {a b : ℕ} {Φ : Y₁ × Y₂ → Z} {y₁ : Y₁} {y₂ : Y₂}
    (hΦ : ContDiffAt ℝ ((a + b : ℕ) : ℕ∞) Φ (y₁, y₂)) :
    ‖mixedPartialFDeriv a b Φ y₁ y₂‖ ≤ ‖iteratedFDeriv ℝ (a + b) Φ (y₁, y₂)‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun u ↦ ?_
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [mixedPartialFDeriv_apply hΦ u v]
  refine ((iteratedFDeriv ℝ (a + b) Φ (y₁, y₂)).le_opNorm _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (norm_nonneg _)
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp [Fin.append_left]
  · refine Finset.prod_congr rfl fun s _ ↦ ?_
    simp [Fin.append_right]

private def tripleTuple {a m b : ℕ} (u : Fin a → Y₁) (w : Fin m → Y₁ × Y₂) (v : Fin b → Y₂) :
    Fin (a + m + b) → Y₁ × Y₂ :=
  Fin.append (Fin.append (fun r ↦ (u r, (0 : Y₂))) w) (fun s ↦ ((0 : Y₁), v s))

omit [NormedSpace ℝ Y₁] [NormedSpace ℝ Y₂] in
private lemma tripleTuple_zero_eq {a b : ℕ} (u : Fin a → Y₁) (w : Fin 0 → Y₁ × Y₂)
    (v : Fin b → Y₂) (k : ℕ) (hk : k < a + 0 + b) :
    tripleTuple u w v ⟨k, hk⟩ =
      Fin.append (fun r ↦ (u r, (0 : Y₂))) (fun s ↦ ((0 : Y₁), v s)) ⟨k, by omega⟩ := by
  by_cases hka : k < a
  · simp [tripleTuple, Fin.append, Fin.addCases, hka]
  · simp [tripleTuple, Fin.append, Fin.addCases, hka]

private def cyclePermFun (a m : ℕ) (k : ℕ) : ℕ :=
  if k < a then k
  else if k < a + m then k + 1
  else if k = a + m then a
  else k

private def cyclePermInvFun (a m : ℕ) (k : ℕ) : ℕ :=
  if k < a then k
  else if k = a then a + m
  else if k ≤ a + m then k - 1
  else k

private lemma cyclePermFun_lt {a m b k : ℕ} (hk : k < a + (m + 1) + b) :
    cyclePermFun a m k < a + (m + 1) + b := by
  unfold cyclePermFun
  split_ifs <;> omega

private lemma cyclePermInvFun_lt {a m b k : ℕ} (hk : k < a + (m + 1) + b) :
    cyclePermInvFun a m k < a + (m + 1) + b := by
  unfold cyclePermInvFun
  split_ifs <;> omega

private lemma cyclePermInvFun_cyclePermFun (a m k : ℕ) :
    cyclePermInvFun a m (cyclePermFun a m k) = k := by
  unfold cyclePermFun
  split_ifs <;> simp only [cyclePermInvFun] <;> split_ifs <;> omega

private lemma cyclePermFun_cyclePermInvFun (a m k : ℕ) :
    cyclePermFun a m (cyclePermInvFun a m k) = k := by
  unfold cyclePermInvFun
  split_ifs <;> simp only [cyclePermFun] <;> split_ifs <;> omega

private def cyclePerm (a m b : ℕ) : Equiv.Perm (Fin (a + (m + 1) + b)) where
  toFun x := ⟨cyclePermFun a m x.1, cyclePermFun_lt x.2⟩
  invFun x := ⟨cyclePermInvFun a m x.1, cyclePermInvFun_lt x.2⟩
  left_inv x := Fin.ext (cyclePermInvFun_cyclePermFun a m x.1)
  right_inv x := Fin.ext (cyclePermFun_cyclePermInvFun a m x.1)

@[simp] private lemma cyclePerm_apply (a m b : ℕ) (x : Fin (a + (m + 1) + b)) :
    cyclePerm a m b x = ⟨cyclePermFun a m x.1, cyclePermFun_lt x.2⟩ := rfl

private lemma norm_iteratedFDeriv_tripleTuple_le {i : ℕ} {Φ : Y₁ × Y₂ → Z} {y₁ : Y₁} {y₂ : Y₂}
    {B : ℝ} (hB0 : 0 ≤ B) (hΦ : ContDiffAt ℝ (i : ℕ∞) Φ (y₁, y₂))
    (hmix : ∀ j ≤ i, ‖mixedPartialFDeriv (i - j) j Φ y₁ y₂‖ ≤ B) :
    ∀ (m a b : ℕ), a + m + b = i → ∀ (u : Fin a → Y₁) (w : Fin m → Y₁ × Y₂) (v : Fin b → Y₂),
      ‖iteratedFDeriv ℝ (a + m + b) Φ (y₁, y₂) (tripleTuple u w v)‖ ≤
        (2 : ℝ) ^ m * B * (∏ r, ‖u r‖) * (∏ t, ‖w t‖) * (∏ s, ‖v s‖) := by
  intro m
  induction m with
  | zero =>
    intro a b hsum u w v
    have hΦ' : ContDiffAt ℝ ((a + b : ℕ) : ℕ∞) Φ (y₁, y₂) := by
      have hi : a + b = i := by omega
      simpa [hi] using hΦ
    have hab_eq : a = i - b := by omega
    have hbi : b ≤ i := by omega
    have h_eval : iteratedFDeriv ℝ (a + 0 + b) Φ (y₁, y₂) (tripleTuple u w v) =
        mixedPartialFDeriv a b Φ y₁ y₂ u v := by
      rw [mixedPartialFDeriv_apply hΦ' u v]
      exact iteratedFDeriv_congr_arity (by omega) _ _ (tripleTuple_zero_eq u w v) Φ (y₁, y₂)
    rw [h_eval, pow_zero, one_mul, Fin.prod_univ_zero, mul_one]
    have h1 := (mixedPartialFDeriv a b Φ y₁ y₂).le_opNorm u
    have h2 := (mixedPartialFDeriv a b Φ y₁ y₂ u).le_opNorm v
    calc ‖mixedPartialFDeriv a b Φ y₁ y₂ u v‖
        ≤ ‖mixedPartialFDeriv a b Φ y₁ y₂ u‖ * ∏ s, ‖v s‖ := h2
      _ ≤ (‖mixedPartialFDeriv a b Φ y₁ y₂‖ * ∏ r, ‖u r‖) * ∏ s, ‖v s‖ :=
          mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      _ ≤ (B * ∏ r, ‖u r‖) * ∏ s, ‖v s‖ := by
          gcongr
          rw [hab_eq]
          exact hmix b hbi
  | succ m ih =>
    intro a b hsum u w v
    let idx0 : Fin (a + (m + 1) + b) := ⟨a, by omega⟩
    have hw0_at : tripleTuple u w v idx0 = w 0 := by
      have h1 : a < a + (m + 1) := by omega
      simp [tripleTuple, idx0, Fin.append, Fin.addCases, h1]
    have hdecomp : w 0 = ((w 0).1, (0 : Y₂)) + ((0 : Y₁), (w 0).2) := by ext <;> simp
    have hupdate : tripleTuple u w v = Function.update (tripleTuple u w v) idx0
        (((w 0).1, (0 : Y₂)) + ((0 : Y₁), (w 0).2)) := by
      rw [← hdecomp, ← hw0_at, Function.update_eq_self]
    rw [hupdate, (iteratedFDeriv ℝ (a + (m + 1) + b) Φ (y₁, y₂)).map_update_add]
    let u' : Fin (a + 1) → Y₁ := Fin.snoc u (w 0).1
    let w' : Fin m → Y₁ × Y₂ := Fin.tail w
    let v' : Fin (b + 1) → Y₂ := Fin.cons (w 0).2 v
    have hterm1 :
        ‖iteratedFDeriv ℝ (a + (m + 1) + b) Φ (y₁, y₂)
            (Function.update (tripleTuple u w v) idx0 ((w 0).1, 0))‖ ≤
          (2 : ℝ) ^ m * B * (∏ r, ‖u r‖) * (‖w 0‖ * ∏ t, ‖w' t‖) * (∏ s, ‖v s‖) := by
      have hM_eq :
          iteratedFDeriv ℝ (a + (m + 1) + b) Φ (y₁, y₂)
              (Function.update (tripleTuple u w v) idx0 ((w 0).1, 0)) =
            iteratedFDeriv ℝ (a + 1 + m + b) Φ (y₁, y₂) (tripleTuple u' w' v) := by
        refine iteratedFDeriv_congr_arity (by omega) _ _ (fun k hk ↦ ?_) Φ (y₁, y₂)
        by_cases hka : k < a
        · have hne : (⟨k, hk⟩ : Fin _) ≠ idx0 := fun h ↦ hka.ne (congrArg Fin.val h)
          have hk1 : k < a + (m + 1) := by omega
          have hk2 : k < a + 1 + m := by omega
          have hk3 : k < a + 1 := by omega
          simp [Function.update_of_ne hne, tripleTuple, u', Fin.append, Fin.addCases,
            hk1, hk2, hk3, hka, Fin.snoc]
        · by_cases hkeq : k = a
          · have heq_idx : (⟨k, hk⟩ : Fin _) = idx0 := Fin.ext hkeq
            rw [heq_idx, Function.update_self]
            have hk2 : k < a + 1 + m := by omega
            have hk3 : k < a + 1 := by omega
            simp [tripleTuple, u', Fin.append, Fin.addCases, hk2, hk3, hka, Fin.snoc]
          · have hne : (⟨k, hk⟩ : Fin _) ≠ idx0 := fun h ↦ hkeq (congrArg Fin.val h)
            by_cases hkm : k < a + (m + 1)
            · have hk2 : k < a + 1 + m := by omega
              have hk3 : ¬ k < a + 1 := by omega
              simp [Function.update_of_ne hne, tripleTuple, w', Fin.append, Fin.addCases,
                hkm, hk2, hk3, hka, Fin.tail]
              congr 2
              omega
            · have hk2 : ¬ k < a + 1 + m := by omega
              simp [Function.update_of_ne hne, tripleTuple, Fin.append, Fin.addCases, hkm, hk2]
              congr 2
              omega
      rw [hM_eq]
      have h_ih1 := ih (a + 1) b (by omega) u' w' v
      have hprod_u' : (∏ r, ‖u' r‖) = (∏ r, ‖u r‖) * ‖(w 0).1‖ := by
        simp [u', Fin.prod_univ_castSucc]
      have hw1_le : ‖(w 0).1‖ ≤ ‖w 0‖ := norm_fst_le (w 0)
      refine h_ih1.trans ?_
      rw [hprod_u']
      calc (2 : ℝ) ^ m * B * ((∏ r, ‖u r‖) * ‖(w 0).1‖) * (∏ t, ‖w' t‖) * (∏ s, ‖v s‖)
          = (2 : ℝ) ^ m * B * (∏ r, ‖u r‖) * (‖(w 0).1‖ * ∏ t, ‖w' t‖) * (∏ s, ‖v s‖) := by
            ring
        _ ≤ (2 : ℝ) ^ m * B * (∏ r, ‖u r‖) * (‖w 0‖ * ∏ t, ‖w' t‖) * (∏ s, ‖v s‖) := by
            gcongr
    have hterm2 :
        ‖iteratedFDeriv ℝ (a + (m + 1) + b) Φ (y₁, y₂)
            (Function.update (tripleTuple u w v) idx0 (0, (w 0).2))‖ ≤
          (2 : ℝ) ^ m * B * (∏ r, ‖u r‖) * (‖w 0‖ * ∏ t, ‖w' t‖) * (∏ s, ‖v s‖) := by
      have hΦ_cur : ContDiffAt ℝ ((a + (m + 1) + b : ℕ) : ℕ∞) Φ (y₁, y₂) := by
        simpa [hsum] using hΦ
      have hperm := normFormIteratedFDeriv_comp_perm hΦ_cur
        (Function.update (tripleTuple u w v) idx0 (0, (w 0).2)) (cyclePerm a m b)
      have hM_eq2 :
          iteratedFDeriv ℝ (a + (m + 1) + b) Φ (y₁, y₂)
              (Function.update (tripleTuple u w v) idx0 (0, (w 0).2)) =
            iteratedFDeriv ℝ (a + m + (b + 1)) Φ (y₁, y₂) (tripleTuple u w' v') := by
        rw [← hperm]
        refine iteratedFDeriv_congr_arity (by omega) _ _ (fun k hk ↦ ?_) Φ (y₁, y₂)
        rw [Function.comp_apply, cyclePerm_apply]
        by_cases hka : k < a
        · have hcf : cyclePermFun a m k = k := by simp [cyclePermFun, hka]
          have hfin : (⟨cyclePermFun a m k, cyclePermFun_lt hk⟩ : Fin _) = ⟨k, hk⟩ := Fin.ext hcf
          have hne : (⟨k, hk⟩ : Fin _) ≠ idx0 := fun h ↦ hka.ne (congrArg Fin.val h)
          have hk1 : k < a + (m + 1) := by omega
          have hk2 : k < a + m := by omega
          rw [hfin]
          simp [hka, Function.update_of_ne hne, tripleTuple, Fin.append, Fin.addCases, hk1, hk2]
        · by_cases hkm : k < a + m
          · have hcf : cyclePermFun a m k = k + 1 := by simp [cyclePermFun, hka, hkm]
            have hfin : (⟨cyclePermFun a m k, cyclePermFun_lt hk⟩ : Fin _) =
                ⟨k + 1, by omega⟩ := Fin.ext hcf
            have hne : (⟨k + 1, by omega⟩ : Fin _) ≠ idx0 := fun h ↦ by
              have hv := congrArg Fin.val h
              dsimp [idx0] at hv
              omega
            have hk1 : k + 1 < a + (m + 1) := by omega
            have hk2 : ¬ k + 1 < a := by omega
            rw [hfin]
            simp [hka, hkm, Function.update_of_ne hne, tripleTuple, w', Fin.append, Fin.addCases,
              hk1, hk2, Fin.tail]
            congr 2
            omega
          · by_cases hkeq : k = a + m
            · have hcf : cyclePermFun a m k = a := by simp [cyclePermFun, hkeq]
              have hfin : (⟨cyclePermFun a m k, cyclePermFun_lt hk⟩ : Fin _) = idx0 :=
                Fin.ext hcf
              rw [hfin, Function.update_self]
              have hk2 : ¬ k < a + m := hkm
              have hsub : (⟨k - (a + m), by omega⟩ : Fin (b + 1)) = 0 := by
                ext
                dsimp
                omega
              simp [tripleTuple, Fin.append, Fin.addCases, hk2, hsub, v']
            · have hcf : cyclePermFun a m k = k := by simp [cyclePermFun, hka, hkm, hkeq]
              have hfin : (⟨cyclePermFun a m k, cyclePermFun_lt hk⟩ : Fin _) = ⟨k, hk⟩ :=
                Fin.ext hcf
              have hne : (⟨k, hk⟩ : Fin _) ≠ idx0 := fun h ↦ by
                have hv := congrArg Fin.val h
                dsimp [idx0] at hv
                omega
              have hk1 : ¬ k < a + (m + 1) := by omega
              have hk2 : ¬ k < a + m := hkm
              have hidx : (⟨k - (a + m), by omega⟩ : Fin (b + 1)) =
                  Fin.succ ⟨k - (a + (m + 1)), by omega⟩ := by
                apply Fin.ext
                dsimp
                omega
              rw [hfin]
              have hv_eq : v ⟨k - (a + (m + 1)), by omega⟩ = v' ⟨k - (a + m), by omega⟩ := by
                dsimp only [v']
                rw [hidx, Fin.cons_succ]
              simpa [Function.update_of_ne hne, tripleTuple, Fin.append, Fin.addCases, hk1, hk2]
                using hv_eq
      rw [hM_eq2]
      have h_ih2 := ih a (b + 1) (by omega) u w' v'
      have hprod_v' : (∏ s, ‖v' s‖) = ‖(w 0).2‖ * ∏ s, ‖v s‖ := by
        simp [v', Fin.prod_univ_succ]
      have hw2_le : ‖(w 0).2‖ ≤ ‖w 0‖ := norm_snd_le (w 0)
      refine h_ih2.trans ?_
      rw [hprod_v']
      calc (2 : ℝ) ^ m * B * (∏ r, ‖u r‖) * (∏ t, ‖w' t‖) * (‖(w 0).2‖ * ∏ s, ‖v s‖)
          = (2 : ℝ) ^ m * B * (∏ r, ‖u r‖) * (‖(w 0).2‖ * ∏ t, ‖w' t‖) * (∏ s, ‖v s‖) := by
            ring
        _ ≤ (2 : ℝ) ^ m * B * (∏ r, ‖u r‖) * (‖w 0‖ * ∏ t, ‖w' t‖) * (∏ s, ‖v s‖) := by
            gcongr
    have hprod_w : ‖w 0‖ * (∏ t, ‖w' t‖) = ∏ t, ‖w t‖ :=
      (Fin.prod_univ_succ (f := fun t ↦ ‖w t‖)).symm
    refine (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq ?_)
    rw [pow_succ]
    calc (2 : ℝ) ^ m * B * (∏ r, ‖u r‖) * (‖w 0‖ * ∏ t, ‖w' t‖) * (∏ s, ‖v s‖) +
          (2 : ℝ) ^ m * B * (∏ r, ‖u r‖) * (‖w 0‖ * ∏ t, ‖w' t‖) * (∏ s, ‖v s‖)
        = (2 : ℝ) ^ m * 2 * B * (∏ r, ‖u r‖) * (‖w 0‖ * ∏ t, ‖w' t‖) * (∏ s, ‖v s‖) := by ring
      _ = (2 : ℝ) ^ m * 2 * B * (∏ r, ‖u r‖) * (∏ t, ‖w t‖) * (∏ s, ‖v s‖) := by rw [hprod_w]

/-- Bounding all mixed partial Fréchet derivatives
$\frac{\partial^i \Phi}{\partial y_1^{i-j} \partial y_2^j}$ ($0 \le j \le i$) by $B \ge 0$
bounds the full $i$-th iterated Fréchet derivative on $Y_1 \times Y_2$ by $2^i B$. -/
theorem norm_iteratedFDeriv_prod_le_of_mixedPartialFDeriv {i : ℕ} {Φ : Y₁ × Y₂ → Z}
    {y₁ : Y₁} {y₂ : Y₂} {B : ℝ} (hB0 : 0 ≤ B) (hΦ : ContDiffAt ℝ (i : ℕ∞) Φ (y₁, y₂))
    (hmix : ∀ j ≤ i, ‖mixedPartialFDeriv (i - j) j Φ y₁ y₂‖ ≤ B) :
    ‖iteratedFDeriv ℝ i Φ (y₁, y₂)‖ ≤ (2 : ℝ) ^ i * B := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w ↦ ?_
  let u0 : Fin 0 → Y₁ := Fin.elim0
  let v0 : Fin 0 → Y₂ := Fin.elim0
  have hcast : 0 + i + 0 = i := by omega
  have h_tr := norm_iteratedFDeriv_tripleTuple_le hB0 hΦ hmix i 0 0 hcast u0 w v0
  simp only [Fin.prod_univ_zero, mul_one] at h_tr
  have heq : iteratedFDeriv ℝ i Φ (y₁, y₂) w =
      iteratedFDeriv ℝ (0 + i + 0) Φ (y₁, y₂) (tripleTuple u0 w v0) := by
    refine iteratedFDeriv_congr_arity hcast.symm _ _ (fun k hk ↦ ?_) Φ (y₁, y₂)
    have hx_eq : (⟨k, hcast.symm ▸ hk⟩ : Fin (0 + i + 0)) =
        Fin.castAdd 0 (Fin.natAdd 0 ⟨k, hk⟩) := by
      ext
      simp
    rw [hx_eq]
    simp only [tripleTuple, Fin.append_left, Fin.append_right]
  rwa [heq]

omit [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] in
/-- Quadratic first-order Taylor remainder bound on an open convex set: if $\psi$ is $C^2$ on an
open convex set $U$ with $\|D^2 \psi(x)\| \le B$ on $U$, then
$\|\psi(q) - \psi(p) - D\psi(p)(q - p)\| \le B \|q - p\|^2$ for all $p, q \in U$. -/
theorem norm_sub_fderiv_le_of_norm_iteratedFDeriv_two_le {U : Set Y₁} (hU_open : IsOpen U)
    (hU_conv : Convex ℝ U) {ψ : Y₁ → Z} {B : ℝ}
    (hψ : ContDiffOn ℝ (2 : ℕ∞) ψ U) (hbd : ∀ x ∈ U, ‖iteratedFDeriv ℝ 2 ψ x‖ ≤ B)
    {p q : Y₁} (hp : p ∈ U) (hq : q ∈ U) :
    ‖ψ q - ψ p - fderiv ℝ ψ p (q - p)‖ ≤ B * ‖q - p‖ ^ 2 := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hbd p hp)
  have hseg_sub : segment ℝ p q ⊆ U := hU_conv.segment_subset hp hq
  have hseg_conv : Convex ℝ (segment ℝ p q) := convex_segment p q
  have hψ_at : ∀ x ∈ segment ℝ p q, ContDiffAt ℝ (2 : ℕ∞) ψ x := fun x hx ↦
    hψ.contDiffAt (hU_open.mem_nhds (hseg_sub hx))
  have hdiff1 : ∀ x ∈ segment ℝ p q, DifferentiableAt ℝ ψ x := fun x hx ↦
    (hψ_at x hx).differentiableAt (by simp)
  have hdiff2 : ∀ x ∈ segment ℝ p q, DifferentiableAt ℝ (fderiv ℝ ψ) x := fun x hx ↦ by
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 ψ) x :=
      (hψ_at x hx).differentiableAt_iteratedFDeriv (by norm_cast)
    have heq : fderiv ℝ ψ =
        (continuousMultilinearCurryFin1 ℝ Y₁ Z) ∘ iteratedFDeriv ℝ 1 ψ := by
      ext y v
      simp
    rw [heq]
    exact (continuousMultilinearCurryFin1 ℝ Y₁ Z).differentiableAt.comp x hd
  have hbd2 : ∀ x ∈ segment ℝ p q, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ B := fun x hx ↦ by
    rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
      LinearIsometryEquiv.norm_map]
    exact hbd x (hseg_sub hx)
  have hfderiv_diff : ∀ x ∈ segment ℝ p q, ‖fderiv ℝ ψ x - fderiv ℝ ψ p‖ ≤ B * ‖q - p‖ :=
    fun x hx ↦ by
      have h1 := hseg_conv.norm_image_sub_le_of_norm_fderiv_le hdiff2 hbd2
        (left_mem_segment ℝ p q) hx
      have hxp : ‖x - p‖ ≤ ‖q - p‖ := by
        rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
        have hsub : a • p + b • q - p = b • (q - p) := by
          calc a • p + b • q - p = a • p + b • q - (a + b) • p := by rw [hab, one_smul]
            _ = b • (q - p) := by rw [add_smul, smul_sub]; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg hb]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      exact h1.trans (mul_le_mul_of_nonneg_left hxp hB0)
  simpa [sq, mul_assoc] using hseg_conv.norm_image_sub_le_of_norm_fderiv_le' hdiff1 hfderiv_diff
    (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)

end PartialAndMixedDerivs

/-! ### 2. Parameterized contraction fixed-point regularity -/

section ContractionFixedPoint

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℝ Y] in
/-- Quantitative stability bound
`‖z lam - z lam₀‖ ≤ (1 - q)⁻¹ * ‖T lam (z lam₀) - T lam₀ (z lam₀)‖` for fixed points of a
family of $q$-contractions (`\label{eq: cont z lambda}`). -/
theorem norm_fixedPoint_sub_le_of_contracting {S : Set E} {T : E → Y → Y} {z : E → Y} {q : ℝ}
    (hq : q < 1) (hfix : ∀ lam ∈ S, T lam (z lam) = z lam)
    (hlip : ∀ lam ∈ S, ∀ w₁ w₂ : Y, ‖T lam w₁ - T lam w₂‖ ≤ q * ‖w₁ - w₂‖)
    {lam lam₀ : E} (hlam : lam ∈ S) (hlam₀ : lam₀ ∈ S) :
    ‖z lam - z lam₀‖ ≤ (1 / (1 - q)) * ‖T lam (z lam₀) - T lam₀ (z lam₀)‖ := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  have hstep : ‖z lam - z lam₀‖ ≤ q * ‖z lam - z lam₀‖ + ‖T lam (z lam₀) - T lam₀ (z lam₀)‖ := by
    calc ‖z lam - z lam₀‖
        = ‖T lam (z lam) - T lam₀ (z lam₀)‖ := by rw [hfix lam hlam, hfix lam₀ hlam₀]
      _ ≤ ‖T lam (z lam) - T lam (z lam₀)‖ + ‖T lam (z lam₀) - T lam₀ (z lam₀)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ q * ‖z lam - z lam₀‖ + ‖T lam (z lam₀) - T lam₀ (z lam₀)‖ :=
          add_le_add (hlip lam hlam (z lam) (z lam₀)) le_rfl
  rw [one_div, inv_mul_eq_div, le_div_iff₀ h1q]
  linarith

omit [NormedSpace ℝ E] [NormedSpace ℝ Y] in
/-- Continuity of the fixed point $\lambda \mapsto z_\lambda$ of a parameterized contraction
(`\label{lem: cont fixed point}`, `\label{rem: L1 and L2 are general results}`). -/
theorem continuousOn_fixedPoint_of_contracting {S : Set E} {T : E → Y → Y} {z : E → Y} {q : ℝ}
    (hq : q < 1) (hfix : ∀ lam ∈ S, T lam (z lam) = z lam)
    (hlip : ∀ lam ∈ S, ∀ w₁ w₂ : Y, ‖T lam w₁ - T lam w₂‖ ≤ q * ‖w₁ - w₂‖)
    (hcont : ∀ lam₀ ∈ S, ContinuousWithinAt (fun lam ↦ T lam (z lam₀)) S lam₀) :
    ContinuousOn z S := by
  intro lam₀ hlam₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  obtain ⟨δ, hδ, hδ_bd⟩ := Metric.continuousWithinAt_iff.mp (hcont lam₀ hlam₀)
    ((1 - q) * ε) (mul_pos h1q hε)
  refine ⟨δ, hδ, fun lam hlam hdist ↦ ?_⟩
  rw [dist_eq_norm]
  have h_est := norm_fixedPoint_sub_le_of_contracting hq hfix hlip hlam hlam₀
  have hT_lt : ‖T lam (z lam₀) - T lam₀ (z lam₀)‖ < (1 - q) * ε := by
    simpa [dist_eq_norm] using hδ_bd hlam hdist
  calc ‖z lam - z lam₀‖
      ≤ (1 / (1 - q)) * ‖T lam (z lam₀) - T lam₀ (z lam₀)‖ := h_est
    _ < (1 / (1 - q)) * ((1 - q) * ε) := mul_lt_mul_of_pos_left hT_lt (one_div_pos.mpr h1q)
    _ = ε := by field_simp [h1q.ne']

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Operator norm bound `‖fderiv ℝ g y₀‖ ≤ c` for any globally $c$-Lipschitz map
(`\label{exp}`). -/
theorem norm_fderiv_le_of_norm_sub_le {g : Y → Y} {c : ℝ} (hc : 0 ≤ c)
    (hlip : ∀ w₁ w₂ : Y, ‖g w₁ - g w₂‖ ≤ c * ‖w₁ - w₂‖) (y₀ : Y) :
    ‖fderiv ℝ g y₀‖ ≤ c := by
  have hlip' : LipschitzWith (Real.toNNReal c) g :=
    LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal c hc] using hlip w₁ w₂
  simpa [Real.coe_toNNReal c hc] using norm_fderiv_le_of_lipschitz ℝ hlip'

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Invertibility of $\mathrm{Id} - D_z \mathcal{T}_\lambda(y_0)$ on a Banach space when
$\mathcal{T}_\lambda$ is $q$-contracting with $0 \le q < 1$ (`\label{exp}`). -/
theorem isInvertible_id_sub_fderiv_of_contracting [CompleteSpace Y] {g : Y → Y} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hlip : ∀ w₁ w₂ : Y, ‖g w₁ - g w₂‖ ≤ q * ‖w₁ - w₂‖) (y₀ : Y) :
    (ContinuousLinearMap.id ℝ Y - fderiv ℝ g y₀).IsInvertible := by
  have hnorm : ‖fderiv ℝ g y₀‖ < 1 := (norm_fderiv_le_of_norm_sub_le hq0 hlip y₀).trans_lt hq1
  have hu : IsUnit ((1 : Y →L[ℝ] Y) - fderiv ℝ g y₀) := isUnit_one_sub_of_norm_lt_one hnorm
  exact ⟨ContinuousLinearEquiv.unitsEquiv ℝ Y hu.unit, rfl⟩

/-- Explicit strict Fréchet derivative of the fixed point $\lambda \mapsto z_\lambda$ at
$\lambda_0 \in S$:
$D z(\lambda_0) = (\mathrm{Id} - D_z \mathcal{T}_{\lambda_0}(z_{\lambda_0}))^{-1} \circ
  D_\lambda(\mathcal{T}_\cdot(z_{\lambda_0}))(\lambda_0)$
(`main.tex` line 368). -/
theorem hasStrictFDerivAt_fixedPoint_of_contracting [CompleteSpace E] [CompleteSpace Y]
    {S : Set E} (hS_open : IsOpen S) {W : Set (E × Y)} (hW : IsOpen W)
    {T : E → Y → Y} {z : E → Y} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hS : {p : E × Y | p.1 ∈ S ∧ ∃ lam' ∈ S, p.2 = z lam'} ⊆ W)
    (hfix : ∀ lam ∈ S, T lam (z lam) = z lam)
    (hlip : ∀ lam ∈ S, ∀ w₁ w₂ : Y, ‖T lam w₁ - T lam w₂‖ ≤ q * ‖w₁ - w₂‖)
    (hT_c1 : ContDiffOn ℝ (1 : ℕ∞) (Function.uncurry T) W) {lam₀ : E} (hlam₀ : lam₀ ∈ S) :
    HasStrictFDerivAt z
      ((ContinuousLinearMap.id ℝ Y - fderiv ℝ (T lam₀) (z lam₀)).inverse.comp
        (fderiv ℝ (fun lam ↦ T lam (z lam₀)) lam₀)) lam₀ := by
  have hz_cont : ContinuousOn z S := by
    refine continuousOn_fixedPoint_of_contracting hq1 hfix hlip fun μ₀ hμ₀ ↦ ?_
    have hp₀ : (μ₀, z μ₀) ∈ W := hS ⟨hμ₀, μ₀, hμ₀, rfl⟩
    have hc : ContinuousAt (Function.uncurry T) (μ₀, z μ₀) :=
      hT_c1.continuousOn.continuousAt (hW.mem_nhds hp₀)
    have hcomp : ContinuousAt (fun μ : E ↦ (μ, z μ₀)) μ₀ :=
      continuous_id.continuousAt.prodMk continuousAt_const
    exact (ContinuousAt.comp (g := Function.uncurry T) (f := fun μ : E ↦ (μ, z μ₀))
      hc hcomp).continuousWithinAt
  set u : E × Y := (lam₀, z lam₀)
  have huW : u ∈ W := hS ⟨hlam₀, lam₀, hlam₀, rfl⟩
  let F : E × Y → Y := fun p ↦ p.2 - T p.1 p.2
  have hT_at : ContDiffAt ℝ (1 : ℕ∞) (Function.uncurry T) u := hT_c1.contDiffAt (hW.mem_nhds huW)
  have hF_at : ContDiffAt ℝ (1 : ℕ∞) F u := contDiff_snd.contDiffAt.sub hT_at
  have hpn : ((1 : ℕ∞) : ℕ∞ω) ≠ 0 := by simp
  have hT_diff : DifferentiableAt ℝ (Function.uncurry T) u := hT_at.differentiableAt (by simp)
  have hinr : HasFDerivAt (fun w : Y ↦ (lam₀, w)) (ContinuousLinearMap.inr ℝ E Y) (z lam₀) :=
    (hasFDerivAt_const lam₀ (z lam₀)).prodMk (hasFDerivAt_id (z lam₀))
  have hinl : HasFDerivAt (fun lam : E ↦ (lam, z lam₀)) (ContinuousLinearMap.inl ℝ E Y) lam₀ :=
    (hasFDerivAt_id lam₀).prodMk (hasFDerivAt_const (z lam₀) lam₀)
  have hF_inr : fderiv ℝ F u ∘L ContinuousLinearMap.inr ℝ E Y =
      ContinuousLinearMap.id ℝ Y - fderiv ℝ (T lam₀) (z lam₀) := by
    have hd1 : HasFDerivAt (fun w : Y ↦ F (lam₀, w))
        ((fderiv ℝ F u).comp (ContinuousLinearMap.inr ℝ E Y)) (z lam₀) :=
      HasFDerivAt.comp (g := F) (z lam₀) (hF_at.differentiableAt (by simp)).hasFDerivAt hinr
    have hdT : HasFDerivAt (T lam₀)
        ((fderiv ℝ (Function.uncurry T) u).comp (ContinuousLinearMap.inr ℝ E Y)) (z lam₀) :=
      HasFDerivAt.comp (g := Function.uncurry T) (z lam₀) hT_diff.hasFDerivAt hinr
    have hd2 : HasFDerivAt (fun w : Y ↦ w - T lam₀ w)
        (ContinuousLinearMap.id ℝ Y - fderiv ℝ (T lam₀) (z lam₀)) (z lam₀) := by
      rw [hdT.fderiv]
      exact (hasFDerivAt_id (z lam₀)).sub hdT
    exact hd1.unique hd2
  have hF_inl : fderiv ℝ F u ∘L ContinuousLinearMap.inl ℝ E Y =
      -(fderiv ℝ (fun lam ↦ T lam (z lam₀)) lam₀) := by
    have hd1 : HasFDerivAt (fun lam : E ↦ F (lam, z lam₀))
        ((fderiv ℝ F u).comp (ContinuousLinearMap.inl ℝ E Y)) lam₀ :=
      HasFDerivAt.comp (g := F) lam₀ (hF_at.differentiableAt (by simp)).hasFDerivAt hinl
    have hdT : HasFDerivAt (fun lam : E ↦ T lam (z lam₀))
        ((fderiv ℝ (Function.uncurry T) u).comp (ContinuousLinearMap.inl ℝ E Y)) lam₀ :=
      HasFDerivAt.comp (g := Function.uncurry T) lam₀ hT_diff.hasFDerivAt hinl
    have hd2 : HasFDerivAt (fun lam : E ↦ z lam₀ - T lam (z lam₀))
        (-(fderiv ℝ (fun lam ↦ T lam (z lam₀)) lam₀)) lam₀ := by
      rw [hdT.fderiv]
      exact hdT.const_sub (z lam₀)
    exact hd1.unique hd2
  have hif₂ : (fderiv ℝ F u ∘L ContinuousLinearMap.inr ℝ E Y).IsInvertible := by
    rw [hF_inr]
    exact isInvertible_id_sub_fderiv_of_contracting hq0 hq1 (hlip lam₀ hlam₀) (z lam₀)
  have hev_iff := hF_at.eventually_apply_eq_iff_implicitFunction hpn hif₂
  have hz_cont_at : ContinuousAt z lam₀ := hz_cont.continuousAt (hS_open.mem_nhds hlam₀)
  have hprod_cont : ContinuousAt (fun lam : E ↦ (lam, z lam)) lam₀ :=
    continuous_id.continuousAt.prodMk hz_cont_at
  have heq_nhds : hF_at.implicitFunction hpn hif₂ =ᶠ[𝓝 lam₀] z := by
    filter_upwards [hS_open.mem_nhds hlam₀, hprod_cont.preimage_mem_nhds hev_iff]
      with lam hlam hiff
    exact hiff.mp (by simp [F, u, hfix lam hlam, hfix lam₀ hlam₀])
  have hstrict : HasStrictFDerivAt (hF_at.implicitFunction hpn hif₂)
      (-(fderiv ℝ F u ∘L ContinuousLinearMap.inr ℝ E Y).inverse ∘L
        (fderiv ℝ F u ∘L ContinuousLinearMap.inl ℝ E Y)) lam₀ :=
    hF_at.hasStrictFDerivAt_implicitFunction hpn hif₂
  have hstrict' := hstrict.congr_of_eventuallyEq heq_nhds
  simpa [hF_inr, hF_inl, ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp, neg_neg]
    using hstrict'

/-- Smoothness ($C^k$) of the fixed point $\lambda \mapsto z_\lambda$ of a parameterized Banach
contraction (`\label{lem: diff fixed point}`, `\label{rem: L1 and L2 are general results}`,
`\label{lem: diff fixed point disc}`). -/
theorem contDiffOn_fixedPoint_of_contracting [CompleteSpace E] [CompleteSpace Y] {k : ℕ}
    {S : Set E} (hS_open : IsOpen S) {W : Set (E × Y)} (hW : IsOpen W)
    {T : E → Y → Y} {z : E → Y} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hS : {p : E × Y | p.1 ∈ S ∧ ∃ lam' ∈ S, p.2 = z lam'} ⊆ W)
    (hfix : ∀ lam ∈ S, T lam (z lam) = z lam)
    (hlip : ∀ lam ∈ S, ∀ w₁ w₂ : Y, ‖T lam w₁ - T lam w₂‖ ≤ q * ‖w₁ - w₂‖)
    (hT_ck : ContDiffOn ℝ (k : ℕ∞) (Function.uncurry T) W) :
    ContDiffOn ℝ (k : ℕ∞) z S := by
  have hz_cont : ContinuousOn z S := by
    refine continuousOn_fixedPoint_of_contracting hq1 hfix hlip fun μ₀ hμ₀ ↦ ?_
    have hp₀ : (μ₀, z μ₀) ∈ W := hS ⟨hμ₀, μ₀, hμ₀, rfl⟩
    have hc : ContinuousAt (Function.uncurry T) (μ₀, z μ₀) :=
      hT_ck.continuousOn.continuousAt (hW.mem_nhds hp₀)
    have hcomp : ContinuousAt (fun μ : E ↦ (μ, z μ₀)) μ₀ :=
      continuous_id.continuousAt.prodMk continuousAt_const
    exact (ContinuousAt.comp (g := Function.uncurry T) (f := fun μ : E ↦ (μ, z μ₀))
      hc hcomp).continuousWithinAt
  rcases eq_or_ne k 0 with rfl | hk0
  · simpa [show (((0 : ℕ) : ℕ∞) : ℕ∞ω) = 0 from rfl, contDiffOn_zero] using hz_cont
  · intro lam₀ hlam₀
    set u : E × Y := (lam₀, z lam₀)
    have huW : u ∈ W := hS ⟨hlam₀, lam₀, hlam₀, rfl⟩
    let F : E × Y → Y := fun p ↦ p.2 - T p.1 p.2
    have hT_at : ContDiffAt ℝ (k : ℕ∞) (Function.uncurry T) u :=
      hT_ck.contDiffAt (hW.mem_nhds huW)
    have hF_at : ContDiffAt ℝ (k : ℕ∞) F u := contDiff_snd.contDiffAt.sub hT_at
    have hpn : ((k : ℕ∞) : ℕ∞ω) ≠ 0 := by exact_mod_cast hk0
    have hT_diff : DifferentiableAt ℝ (Function.uncurry T) u := hT_at.differentiableAt hpn
    have hinr : HasFDerivAt (fun w : Y ↦ (lam₀, w)) (ContinuousLinearMap.inr ℝ E Y) (z lam₀) :=
      (hasFDerivAt_const lam₀ (z lam₀)).prodMk (hasFDerivAt_id (z lam₀))
    have hF_inr : fderiv ℝ F u ∘L ContinuousLinearMap.inr ℝ E Y =
        ContinuousLinearMap.id ℝ Y - fderiv ℝ (T lam₀) (z lam₀) := by
      have hd1 : HasFDerivAt (fun w : Y ↦ F (lam₀, w))
          ((fderiv ℝ F u).comp (ContinuousLinearMap.inr ℝ E Y)) (z lam₀) :=
        HasFDerivAt.comp (g := F) (z lam₀) (hF_at.differentiableAt hpn).hasFDerivAt hinr
      have hdT : HasFDerivAt (T lam₀)
          ((fderiv ℝ (Function.uncurry T) u).comp (ContinuousLinearMap.inr ℝ E Y)) (z lam₀) :=
        HasFDerivAt.comp (g := Function.uncurry T) (z lam₀) hT_diff.hasFDerivAt hinr
      have hd2 : HasFDerivAt (fun w : Y ↦ w - T lam₀ w)
          (ContinuousLinearMap.id ℝ Y - fderiv ℝ (T lam₀) (z lam₀)) (z lam₀) := by
        rw [hdT.fderiv]
        exact (hasFDerivAt_id (z lam₀)).sub hdT
      exact hd1.unique hd2
    have hif₂ : (fderiv ℝ F u ∘L ContinuousLinearMap.inr ℝ E Y).IsInvertible := by
      rw [hF_inr]
      exact isInvertible_id_sub_fderiv_of_contracting hq0 hq1 (hlip lam₀ hlam₀) (z lam₀)
    have hev_iff := hF_at.eventually_apply_eq_iff_implicitFunction hpn hif₂
    have hz_cont_at : ContinuousAt z lam₀ := hz_cont.continuousAt (hS_open.mem_nhds hlam₀)
    have hprod_cont : ContinuousAt (fun lam : E ↦ (lam, z lam)) lam₀ :=
      continuous_id.continuousAt.prodMk hz_cont_at
    have heq_nhds : hF_at.implicitFunction hpn hif₂ =ᶠ[𝓝 lam₀] z := by
      filter_upwards [hS_open.mem_nhds hlam₀, hprod_cont.preimage_mem_nhds hev_iff]
        with lam hlam hiff
      exact hiff.mp (by simp [F, u, hfix lam hlam, hfix lam₀ hlam₀])
    exact ((hF_at.contDiffAt_implicitFunction hpn hif₂).congr_of_eventuallyEq
      heq_nhds.symm).contDiffWithinAt

end ContractionFixedPoint

end Papers.arxiv_2302_12603
end
