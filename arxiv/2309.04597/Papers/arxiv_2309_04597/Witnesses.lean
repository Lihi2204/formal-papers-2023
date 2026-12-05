module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: YR. Bai, S. Migorski, VT. Nguyen, JW. Peng,
   "Existence of solution to a new class of coupled variational-hemivariational inequalities",
   arXiv:2309.04597 (v1), https://arxiv.org/abs/2309.04597. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2309_04597.MainResults

import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Operator.Compact.Basic

/-!
# Infinite-Dimensional Hilbert Witnesses and Corollary Hypothesis Sharpness

This module constructs, under standard Lean axioms, infinite-dimensional real Hilbert space
witnesses on $\ell^2(\mathbb{N}, \mathbb{R})$ (`SeqHilbert`) for the coupled
variational-hemivariational inequality framework of Y. R. Bai, S. Migórski, V. T. Nguyen, and
J. W. Peng, *Existence of solution to a new class of coupled variational-hemivariational
inequalities* (`arXiv:2309.04597v1`).

## Main declarations

* **Infinite-dimensional real Hilbert space infrastructure (`SeqHilbert`)**:
  `surjective_inclusionInDoubleDual_of_innerProductSpace`, `SeqHilbert`,
  `surjective_inclusionInDoubleDual_seqHilbert`, `not_finiteDimensional_seqHilbert`,
  `seqCoordCLM`, `seqSingleCLM`, `seqProjCLM`, `isCompactOperator_seqProjCLM`,
  `seqProjCLM_ne_zero`, and `seqProjCLM_zero_ne_one`.
* **Infinite-dimensional intended-domain coupled witness**:
  `seqHalfSpace`, `isClosedConvexNonempty_seqHalfSpace`, `seqHalfSpace_ne_univ`,
  `seqPotential`, `isProperConvexLSCOn_seqPotential`, `exists_seqPotential_eq_top`,
  `seqCouplingWeight`, `seqClarkePotential`, `clarkeDirDeriv_seqClarkePotential`,
  `seqClarkePotential_coupled`, `not_convexOn_seqClarkePotential`,
  `nontrivial_clarkeSubdiff_seqClarkePotential`, `isParamClarkeRegular_seqClarkePotential`,
  `isUnparamClarkeRegular_seqClarkePotential_zero`, `seqCoupledOp`, `seqCoupledOp_coupled`,
  `isCoupledOperatorRegular_seqCoupledOp`, `isCoupledOperatorRegular_seqCoupledOp_zero_pot`,
  `isUnparamCoupledOperatorRegular_seqCoupledOp`,
  `isVariationalCoupledOperatorRegular_seqCoupledOp`, and
  `seqHilbert_intended_domain_nonempty_and_weaklyCompact`.
* **Hypothesis-sharpness counterexamples on `SeqHilbert`**:
  `corollary_discrepancy_without_coercivity_seqHilbert` and
  `corollary_discrepancy_without_linear_growth_seqHilbert`.

## Source correspondence

* `main.tex`, Section 3 (`\label{Section3}`, lines 349–995):
  joint infinite-dimensional satisfiability and nontriviality of all standing assumptions and data
  hypotheses of Theorem 2 and Corollaries 3.1–3.3 on $V = E = X = Y = Z_1 = Z_2 =
  \ell^2(\mathbb{N})$.

## Formalization Notes

* In `main.tex` (`arXiv:2309.04597v1`), Corollary 3.1 (line 933)
  lists the operator hypotheses as `H(A)(i), (ii)', (iii), (iv)'` (and `H(B)(i), (ii)', (iii),
  (iv)'`), and Corollary 3.3 (line 993) lists `H(A)(i), (ii)'', (iii), (iv)''` (and
  `H(B)(i), (ii)'', (iii), (iv)''`), writing a single fourth label where the preceding text defines
  coercivity as `(v)'` (lines 890–930) and `(v)''` (lines 949–990) alongside unchanged affine-linear
  growth `(iv)` (lines 441–445, 484–488). Both conditions `(iv)` and `(v)'` (resp. `(v)''`) are
  needed: `corollary_discrepancy_without_coercivity_seqHilbert` shows that under `(i), (ii)',
  (ii)'', (iii), (iv)` alone on `SeqHilbert`, both existence and weak compactness can fail, while
  `corollary_discrepancy_without_linear_growth_seqHilbert` shows that under `(i), (ii)', (ii)'',
  (iii), (v)', (v)''` alone (omitting `(iv)`) on `SeqHilbert`, the solution sets can be empty.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function Metric Set Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2309_04597

/-! ### 1. Infinite-dimensional real Hilbert space infrastructure (`SeqHilbert`) -/

section SeqHilbertInfra

/-- Every real Hilbert space is reflexive: the canonical isometric inclusion into the continuous
bidual is surjective via the Fréchet–Riesz representation equivalence. -/
theorem surjective_inclusionInDoubleDual_of_innerProductSpace
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let T : H →L[ℝ] StrongDual ℝ H := (InnerProductSpace.toDualMap ℝ H).toContinuousLinearMap
  let x : H := (InnerProductSpace.toDual ℝ H).symm (Φ.comp T)
  refine ⟨x, ContinuousLinearMap.ext fun f ↦ ?_⟩
  let y : H := (InnerProductSpace.toDual ℝ H).symm f
  have hfx : f x = inner ℝ y x := (InnerProductSpace.toDual_symm_apply (x := x) (y := f)).symm
  have hxy : inner ℝ x y = (Φ.comp T) y := InnerProductSpace.toDual_symm_apply
  have hTy : T y = f := LinearIsometryEquiv.apply_symm_apply (InnerProductSpace.toDual ℝ H) f
  calc NormedSpace.inclusionInDoubleDual ℝ H x f
      = f x := rfl
    _ = inner ℝ x y := by rw [hfx, real_inner_comm]
    _ = Φ (T y) := hxy
    _ = Φ f := by rw [hTy]

/-- The real sequence Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$. -/
abbrev SeqHilbert : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- Reflexivity of `SeqHilbert` via `surjective_inclusionInDoubleDual_of_innerProductSpace`. -/
theorem surjective_inclusionInDoubleDual_seqHilbert :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ SeqHilbert) :=
  surjective_inclusionInDoubleDual_of_innerProductSpace

/-- `SeqHilbert` is genuinely infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_seqHilbert : ¬ FiniteDimensional ℝ SeqHilbert := by
  intro hfd
  have hcpt : IsCompactOperator (ContinuousLinearMap.id ℝ SeqHilbert) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ) (E := SeqHilbert)).mpr hfd
  let e : ℕ → SeqHilbert := fun n ↦ lp.single 2 n (1 : ℝ)
  have he_norm : ∀ n, ‖e n‖ ≤ 1 := fun n ↦ by
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2) (E := fun _ : ℕ ↦ ℝ), norm_one]
  obtain ⟨z, ψ, hψ, hlim⟩ := hcpt.exists_subseq_tendsto he_norm
  have hev : ∀ᶠ k in atTop, dist (e (ψ k)) z < 1 / 2 :=
    Metric.tendsto_nhds.mp hlim (1 / 2) (by norm_num)
  obtain ⟨k, hk₁, hk₂⟩ := (hev.and ((tendsto_add_atTop_nat 1).eventually hev)).exists
  have hlt : ‖e (ψ k) - e (ψ (k + 1))‖ < 1 := by
    rw [← dist_eq_norm]; linarith [dist_triangle_right (e (ψ k)) (e (ψ (k + 1))) z]
  have hne : ψ k ≠ ψ (k + 1) := (hψ (Nat.lt_succ_self k)).ne
  have hge : (1 : ℝ) ≤ ‖e (ψ k) - e (ψ (k + 1))‖ := by
    have hap := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (e (ψ k) - e (ψ (k + 1))) (ψ k)
    have hval : (e (ψ k) - e (ψ (k + 1))) (ψ k) = 1 := by
      change e (ψ k) (ψ k) - e (ψ (k + 1)) (ψ k) = 1
      rw [lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 2 (ψ k) 1,
        lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 (ψ (k + 1)) 1 hne, sub_zero]
    rwa [hval, norm_one] at hap
  linarith

/-- Coordinate evaluation functional $u \mapsto u_i$ on `SeqHilbert` as a continuous linear map. -/
def seqCoordCLM (i : ℕ) : SeqHilbert →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 i

/-- Definitional formula for `seqCoordCLM`. -/
theorem seqCoordCLM_def (i : ℕ) : seqCoordCLM i = lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 i := rfl

/-- Coordinate evaluation formula for `seqCoordCLM`. -/
@[simp, grind =]
theorem seqCoordCLM_apply (i : ℕ) (u : SeqHilbert) : seqCoordCLM i u = u i := rfl

/-- Isometric coordinate embedding $c \mapsto c\,e_i$ into `SeqHilbert` as a continuous linear
map. -/
def seqSingleCLM (i : ℕ) : ℝ →L[ℝ] SeqHilbert :=
  lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 i

/-- Definitional formula for `seqSingleCLM`. -/
theorem seqSingleCLM_def (i : ℕ) :
    seqSingleCLM i = lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 i := rfl

/-- Evaluation of `seqSingleCLM` as `lp.single`. -/
@[simp, grind =]
theorem seqSingleCLM_apply (i : ℕ) (c : ℝ) : seqSingleCLM i c = lp.single 2 i c := rfl

/-- Norm of a single-coordinate vector `seqSingleCLM i c`. -/
theorem norm_seqSingleCLM_apply (i : ℕ) (c : ℝ) : ‖seqSingleCLM i c‖ = |c| := by
  rw [seqSingleCLM_apply, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2) (E := fun _ : ℕ ↦ ℝ),
    Real.norm_eq_abs]

/-- Diagonal coordinate evaluation `seqCoordCLM i (seqSingleCLM i c) = c`. -/
@[grind =]
theorem seqCoordCLM_seqSingleCLM_same (i : ℕ) (c : ℝ) :
    seqCoordCLM i (seqSingleCLM i c) = c :=
  lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 2 i c

/-- Off-diagonal coordinate evaluation `seqCoordCLM i (seqSingleCLM j c) = 0` for `i ≠ j`. -/
theorem seqCoordCLM_seqSingleCLM_ne {i j : ℕ} (hij : i ≠ j) (c : ℝ) :
    seqCoordCLM i (seqSingleCLM j c) = 0 :=
  lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 j c hij

/-- Pointwise coordinate bound `|seqCoordCLM i u| ≤ ‖u‖` on `SeqHilbert`. -/
theorem abs_seqCoordCLM_le_norm (i : ℕ) (u : SeqHilbert) : |seqCoordCLM i u| ≤ ‖u‖ := by
  simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) u i

/-- Operator-norm bound `‖seqCoordCLM i‖ ≤ 1` for every coordinate functional on `SeqHilbert`. -/
@[simp]
theorem norm_seqCoordCLM_le (i : ℕ) : ‖seqCoordCLM i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, Real.norm_eq_abs]; exact abs_seqCoordCLM_le_norm i u

/-- Rank-one orthogonal coordinate projection $u \mapsto u_i e_i$ on `SeqHilbert`. -/
def seqProjCLM (i : ℕ) : SeqHilbert →L[ℝ] SeqHilbert := (seqSingleCLM i).comp (seqCoordCLM i)

/-- Definitional formula for `seqProjCLM`. -/
theorem seqProjCLM_def (i : ℕ) : seqProjCLM i = (seqSingleCLM i).comp (seqCoordCLM i) := rfl

/-- Evaluation formula for `seqProjCLM`. -/
@[simp, grind =]
theorem seqProjCLM_apply (i : ℕ) (u : SeqHilbert) :
    seqProjCLM i u = seqSingleCLM i (seqCoordCLM i u) := rfl

/-- Every rank-one projection `seqProjCLM i` on `SeqHilbert` is a compact linear operator. -/
theorem isCompactOperator_seqProjCLM (i : ℕ) : IsCompactOperator (seqProjCLM i) :=
  (isCompactOperator_of_locallyCompactSpace_dom (seqCoordCLM i)).clm_comp (seqSingleCLM i)

/-- Every rank-one projection `seqProjCLM i` is nonzero. -/
theorem seqProjCLM_ne_zero (i : ℕ) : seqProjCLM i ≠ 0 := fun h0 ↦ by
  have h1 := congr_arg (seqCoordCLM i) (DFunLike.congr_fun h0 (seqSingleCLM i 1)); simp at h1

/-- Distinctness of the first two rank-one projections `seqProjCLM 0` and `seqProjCLM 1`. -/
theorem seqProjCLM_zero_ne_one : seqProjCLM 0 ≠ seqProjCLM 1 := fun heq ↦ by
  have h1 := congr_arg (seqCoordCLM 0) (DFunLike.congr_fun heq (seqSingleCLM 0 1)); simp at h1

end SeqHilbertInfra

/-! ### 2. Infinite-dimensional intended-domain witness on `SeqHilbert` -/

section IntendedDomainWitness

/-- Proper closed convex half-space $\{u \in \ell^2(\mathbb{N}) \mid u_0 \ge 0\}$ in
`SeqHilbert`. -/
def seqHalfSpace : Set SeqHilbert := {u : SeqHilbert | 0 ≤ seqCoordCLM 0 u}

/-- Definitional formula for `seqHalfSpace`. -/
theorem seqHalfSpace_def : seqHalfSpace = {u : SeqHilbert | 0 ≤ seqCoordCLM 0 u} := rfl

/-- Membership characterization for `seqHalfSpace`. -/
@[simp, grind =]
theorem mem_seqHalfSpace_iff {u : SeqHilbert} : u ∈ seqHalfSpace ↔ 0 ≤ seqCoordCLM 0 u := Iff.rfl

/-- `seqHalfSpace` is nonempty, norm-closed, and convex. -/
theorem isClosedConvexNonempty_seqHalfSpace : IsClosedConvexNonempty seqHalfSpace := by
  rw [isClosedConvexNonempty_iff]
  refine ⟨⟨0, by simp⟩, isClosed_le continuous_const (seqCoordCLM 0).continuous, ?_⟩
  intro u hu v hv a b ha hb _
  rw [mem_seqHalfSpace_iff] at hu hv ⊢
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; positivity

/-- `seqHalfSpace` is a proper subset of `SeqHilbert`. -/
theorem seqHalfSpace_ne_univ : seqHalfSpace ≠ Set.univ := fun huniv ↦ by
  have hmem : seqSingleCLM 0 (-1) ∈ seqHalfSpace := huniv ▸ mem_univ _
  rw [mem_seqHalfSpace_iff, seqCoordCLM_seqSingleCLM_same] at hmem; linarith

/-- Extended-real proper convex lower-semicontinuous potential on `SeqHilbert` taking the value
`‖u‖` on the slab $\{u \mid u_1 \le 1\}$ and `⊤` outside it. -/
def seqPotential (u : SeqHilbert) : EReal :=
  if seqCoordCLM 1 u ≤ 1 then (‖u‖ : EReal) else ⊤

/-- Definitional formula for `seqPotential`. -/
theorem seqPotential_def (u : SeqHilbert) :
    seqPotential u = if seqCoordCLM 1 u ≤ 1 then (‖u‖ : EReal) else ⊤ := rfl

/-- `seqPotential` genuinely attains `⊤` on `SeqHilbert`. -/
theorem exists_seqPotential_eq_top : ∃ u : SeqHilbert, seqPotential u = ⊤ :=
  ⟨seqSingleCLM 1 2, by rw [seqPotential_def, seqCoordCLM_seqSingleCLM_same]; norm_num⟩

/-- `seqPotential` satisfies `IsProperConvexLSCOn seqHalfSpace`. -/
theorem isProperConvexLSCOn_seqPotential : IsProperConvexLSCOn seqHalfSpace seqPotential := by
  rw [isProperConvexLSCOn_iff]
  have htop_nbot : (⊤ : EReal) ≠ ⊥ :=
    ((EReal.bot_lt_coe 0).trans (EReal.coe_lt_top 0)).ne'
  have hle_coe : ∀ (u : SeqHilbert) (r : ℝ),
      seqPotential u ≤ (r : EReal) ↔ seqCoordCLM 1 u ≤ 1 ∧ ‖u‖ ≤ r := fun u r ↦ by
    rw [seqPotential_def]; split_ifs with h1
    · exact ⟨fun hr ↦ ⟨h1, EReal.coe_le_coe_iff.mp hr⟩, fun ⟨_, hr⟩ ↦ EReal.coe_le_coe_iff.mpr hr⟩
    · exact ⟨fun htop ↦ absurd htop (EReal.coe_lt_top r).not_ge, fun ⟨h1', _⟩ ↦ absurd h1' h1⟩
  have hbot : ∀ u : SeqHilbert, seqPotential u ≠ ⊥ := fun u ↦ by
    rw [seqPotential_def]; split_ifs <;> [exact EReal.coe_ne_bot _; exact htop_nbot]
  refine ⟨hbot, ?_, ?_, ⟨0, by simp [seqPotential_def], by simp⟩⟩
  · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, hle_coe] at hp₁ hp₂ ⊢
    refine ⟨?_, ?_⟩
    · change seqCoordCLM 1 (a • p₁.1 + b • p₂.1) ≤ 1
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; nlinarith [hp₁.1, hp₂.1]
    · calc ‖a • p₁.1 + b • p₂.1‖
          ≤ ‖a • p₁.1‖ + ‖b • p₂.1‖ := norm_add_le _ _
        _ = a * ‖p₁.1‖ + b * ‖p₂.1‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * p₁.2 + b * p₂.2 :=
            add_le_add (mul_le_mul_of_nonneg_left hp₁.2 ha) (mul_le_mul_of_nonneg_left hp₂.2 hb)
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    induction y with
    | bot =>
      have hemp : seqPotential ⁻¹' Iic (⊥ : EReal) = ∅ :=
        Set.ext fun u ↦ iff_false_intro (not_le.mpr (bot_lt_iff_ne_bot.mpr (hbot u)))
      rw [hemp]; exact isClosed_empty
    | top =>
      rw [show seqPotential ⁻¹' Iic (⊤ : EReal) = Set.univ by ext u; simp]; exact isClosed_univ
    | coe r =>
      rw [show seqPotential ⁻¹' Iic (r : EReal) =
          {u : SeqHilbert | seqCoordCLM 1 u ≤ 1} ∩ {u : SeqHilbert | ‖u‖ ≤ r} from
        Set.ext fun u ↦ hle_coe u r]
      exact (isClosed_le (seqCoordCLM 1).continuous continuous_const).inter
        (isClosed_le continuous_norm continuous_const)

/-- Bounded smooth coupling weight $z \mapsto \frac{1}{2} + \frac{\|z\|}{2(1 + \|z\|)} \in
[\frac{1}{2}, 1)$ on `SeqHilbert`. -/
def seqCouplingWeight (z : SeqHilbert) : ℝ := 1 / 2 + ‖z‖ / (2 * (1 + ‖z‖))

/-- Definitional formula for `seqCouplingWeight`. -/
theorem seqCouplingWeight_def (z : SeqHilbert) :
    seqCouplingWeight z = 1 / 2 + ‖z‖ / (2 * (1 + ‖z‖)) := rfl

private lemma seqCouplingWeight_bounds (z : SeqHilbert) :
    1 / 2 ≤ seqCouplingWeight z ∧ seqCouplingWeight z < 1 := by
  rw [seqCouplingWeight_def]
  have hd : 0 < 2 * (1 + ‖z‖) := by positivity
  have hnn : 0 ≤ ‖z‖ / (2 * (1 + ‖z‖)) := div_nonneg (norm_nonneg z) hd.le
  have hlt : ‖z‖ / (2 * (1 + ‖z‖)) < 1 / 2 := by rw [div_lt_div_iff₀ hd two_pos]; linarith
  exact ⟨by linarith, by linarith⟩

private lemma continuous_seqCouplingWeight : Continuous seqCouplingWeight := by
  unfold seqCouplingWeight
  exact continuous_const.add
    (continuous_norm.div (continuous_const.mul (continuous_const.add continuous_norm))
      fun z ↦ by positivity)

/-- Parameterized nonsmooth and nonconvex Clarke superpotential
$J(z, x) := \mathrm{seqCouplingWeight}(z)\,|x_0| - \frac{1}{4} x_0^2$ on `SeqHilbert`. -/
def seqClarkePotential (z x : SeqHilbert) : ℝ :=
  seqCouplingWeight z * |seqCoordCLM 0 x| - (1 / 4) * (seqCoordCLM 0 x) ^ 2

/-- Definitional formula for `seqClarkePotential`. -/
theorem seqClarkePotential_def (z x : SeqHilbert) :
    seqClarkePotential z x =
      seqCouplingWeight z * |seqCoordCLM 0 x| - (1 / 4) * (seqCoordCLM 0 x) ^ 2 := rfl

private lemma map_seqCoordCLM_nhds (i : ℕ) (x : SeqHilbert) :
    Filter.map (seqCoordCLM i) (𝓝 x) = 𝓝 (seqCoordCLM i x) := by
  refine le_antisymm ((seqCoordCLM i).continuous.tendsto x) ?_
  let σ : ℝ → SeqHilbert := fun s ↦ x + seqSingleCLM i (s - seqCoordCLM i x)
  have hσ_cont : Continuous σ :=
    continuous_const.add ((seqSingleCLM i).continuous.comp (continuous_id.sub continuous_const))
  have hσ_tend : Tendsto σ (𝓝 (seqCoordCLM i x)) (𝓝 x) := by
    convert hσ_cont.tendsto (seqCoordCLM i x) using 2; simp [σ]
  calc 𝓝 (seqCoordCLM i x)
      = Filter.map id (𝓝 (seqCoordCLM i x)) := Filter.map_id.symm
    _ = Filter.map ((seqCoordCLM i) ∘ σ) (𝓝 (seqCoordCLM i x)) := by congr 1; ext s; simp [σ]
    _ = Filter.map (seqCoordCLM i) (Filter.map σ (𝓝 (seqCoordCLM i x))) := Filter.map_map.symm
    _ ≤ Filter.map (seqCoordCLM i) (𝓝 x) := Filter.map_mono hσ_tend

private lemma clarkeDirDeriv_comp_seqCoordCLM (i : ℕ) (φ : ℝ → ℝ) (x v : SeqHilbert) :
    TauCeti.clarkeDirDeriv (fun y : SeqHilbert ↦ φ (seqCoordCLM i y)) x v =
      TauCeti.clarkeDirDeriv φ (seqCoordCLM i x) (seqCoordCLM i v) := by
  rw [TauCeti.clarkeDirDeriv_def, TauCeti.clarkeDirDeriv_def]
  have hq : (fun p : SeqHilbert × ℝ ↦
      (φ (seqCoordCLM i (p.1 + p.2 • v)) - φ (seqCoordCLM i p.1)) / p.2) =
      (fun q : ℝ × ℝ ↦ (φ (q.1 + q.2 • seqCoordCLM i v) - φ q.1) / q.2) ∘
        (fun p : SeqHilbert × ℝ ↦ (seqCoordCLM i p.1, id p.2)) := by
    ext p; dsimp only [Function.comp_apply, id_eq]; rw [map_add, map_smul]
  rw [hq]
  change Filter.limsup (fun q : ℝ × ℝ ↦ (φ (q.1 + q.2 • seqCoordCLM i v) - φ q.1) / q.2)
      (Filter.map (fun p : SeqHilbert × ℝ ↦ (seqCoordCLM i p.1, id p.2))
        (𝓝 x ×ˢ 𝓝[>] (0 : ℝ))) = _
  rw [← Filter.prod_map_map_eq, map_seqCoordCLM_nhds i x, Filter.map_id]

private lemma locallyLipschitz_neg_quarter_sq :
    LocallyLipschitz (fun s : ℝ ↦ -(1 / 4 : ℝ) * s ^ 2) := fun s ↦ by
  let K : ℝ≥0 := ⟨(1 / 2) * (|s| + 1), by positivity⟩
  refine ⟨K, Metric.ball s 1, Metric.ball_mem_nhds s zero_lt_one,
    lipschitzOnWith_iff_dist_le_mul.mpr fun a ha b hb ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at ha hb
  rw [Real.dist_eq, Real.dist_eq]
  have hab_sum : |a + b| ≤ 2 * (|s| + 1) := by
    rw [show a + b = (a - s) + (b - s) + 2 * s by ring]
    have h4 : |2 * s| = 2 * |s| := by rw [abs_mul, abs_of_pos two_pos]
    linarith [abs_add_le ((a - s) + (b - s)) (2 * s), abs_add_le (a - s) (b - s)]
  calc |-(1 / 4 : ℝ) * a ^ 2 - -(1 / 4 : ℝ) * b ^ 2|
      = (1 / 4) * |a + b| * |a - b| := by
        rw [show -(1 / 4 : ℝ) * a ^ 2 - -(1 / 4 : ℝ) * b ^ 2 =
          -(1 / 4 : ℝ) * ((a + b) * (a - b)) by ring, abs_mul, abs_mul]
        norm_num; ring
    _ ≤ (1 / 4) * (2 * (|s| + 1)) * |a - b| := by gcongr
    _ = (K : ℝ) * |a - b| := by change _ = ((1 / 2 : ℝ) * (|s| + 1)) * |a - b|; ring

/-- Closed-form Clarke generalized directional derivative of `seqClarkePotential z` on
`SeqHilbert`. -/
theorem clarkeDirDeriv_seqClarkePotential (z x v : SeqHilbert) :
    TauCeti.clarkeDirDeriv (seqClarkePotential z) x v =
      seqCouplingWeight z * TauCeti.clarkeDirDeriv abs (seqCoordCLM 0 x) (seqCoordCLM 0 v) -
        (1 / 2) * seqCoordCLM 0 x * seqCoordCLM 0 v := by
  let c : ℝ := seqCouplingWeight z
  have hc_nn : 0 ≤ c := by linarith [(seqCouplingWeight_bounds z).1]
  let f₁ : ℝ → ℝ := c • (abs : ℝ → ℝ)
  let f₂ : ℝ → ℝ := fun s ↦ -(1 / 4 : ℝ) * s ^ 2
  have hcomp : seqClarkePotential z = fun y ↦ (f₁ + f₂) (seqCoordCLM 0 y) := by
    ext y; simp [seqClarkePotential_def, f₁, f₂, c, sub_eq_add_neg]
  rw [hcomp, clarkeDirDeriv_comp_seqCoordCLM 0 (f₁ + f₂) x v]
  set s := seqCoordCLM 0 x
  set r := seqCoordCLM 0 v
  have hf₁_lip : LocallyLipschitzOn Set.univ f₁ := by
    have hlip : LipschitzWith ⟨c, hc_nn⟩ f₁ :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        rw [Real.dist_eq, Real.dist_eq]
        change |(c * |a| - c * |b|)| ≤ c * |a - b|
        rw [← mul_sub, abs_mul, abs_of_nonneg hc_nn]
        exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub a b) hc_nn
    exact hlip.locallyLipschitz.locallyLipschitzOn
  have hf₂_lip : LocallyLipschitzOn Set.univ f₂ :=
    locallyLipschitz_neg_quarter_sq.locallyLipschitzOn
  have hnf₂_lip : LocallyLipschitzOn Set.univ (-f₂) := fun y hy ↦ by
    obtain ⟨K, U, hU, hl⟩ := hf₂_lip hy
    exact ⟨K, U, hU, fun a ha b hb ↦ by simpa [edist_neg_neg] using hl ha hb⟩
  have hsq_lip : LocallyLipschitzOn Set.univ (fun t : ℝ ↦ t ^ 2) := fun y _ ↦ by
    obtain ⟨K, U, hU, hl⟩ := locallyLipschitz_neg_quarter_sq.locallyLipschitzOn (mem_univ y)
    refine ⟨4 * K, U, hU, lipschitzOnWith_iff_dist_le_mul.mpr fun a ha b hb ↦ ?_⟩
    have hd := hl.dist_le_mul a ha b hb
    rw [Real.dist_eq] at hd ⊢
    rw [show a ^ 2 - b ^ 2 = (-4 : ℝ) * (-(1 / 4 : ℝ) * a ^ 2 - -(1 / 4 : ℝ) * b ^ 2) by ring,
      abs_mul]
    push_cast; norm_num at *; linarith
  have hnf₂_eq : -f₂ = (1 / 4 : ℝ) • (fun t : ℝ ↦ t ^ 2) := by ext t; simp [f₂, smul_eq_mul]
  have hdf₂ : TauCeti.clarkeDirDeriv f₂ s r = -(1 / 2 : ℝ) * s * r := by
    rw [show f₂ = -(-f₂) from (neg_neg f₂).symm, TauCeti.clarkeDirDeriv_neg_left, hnf₂_eq,
      TauCeti.clarkeDirDeriv_smul_fun_of_nonneg isOpen_univ hsq_lip (mem_univ s) (by norm_num) (-r),
      TauCeti.clarkeDirDeriv_sq]; ring
  have hdnf₂ : TauCeti.clarkeDirDeriv (-f₂) s r = (1 / 2 : ℝ) * s * r := by
    rw [hnf₂_eq,
      TauCeti.clarkeDirDeriv_smul_fun_of_nonneg isOpen_univ hsq_lip (mem_univ s) (by norm_num) r,
      TauCeti.clarkeDirDeriv_sq]; ring
  have hub := TauCeti.clarkeDirDeriv_add_fun_le isOpen_univ hf₁_lip hf₂_lip (mem_univ s) r
  have hf12_lip : LocallyLipschitzOn Set.univ (f₁ + f₂) := fun y hy ↦ by
    obtain ⟨K₁, r₁, hr₁, _, hl₁⟩ :=
      TauCeti.exists_lipschitzOnWith_ball_of_locallyLipschitzOn isOpen_univ hf₁_lip hy
    obtain ⟨K₂, r₂, hr₂, _, hl₂⟩ :=
      TauCeti.exists_lipschitzOnWith_ball_of_locallyLipschitzOn isOpen_univ hf₂_lip hy
    rw [nhdsWithin_univ]
    exact ⟨K₁ + K₂, Metric.ball y (min r₁ r₂), Metric.ball_mem_nhds y (lt_min hr₁ hr₂),
      (hl₁.mono (Metric.ball_subset_ball (min_le_left _ _))).add
        (hl₂.mono (Metric.ball_subset_ball (min_le_right _ _)))⟩
  have hlb : TauCeti.clarkeDirDeriv f₁ s r ≤
      TauCeti.clarkeDirDeriv (f₁ + f₂) s r + TauCeti.clarkeDirDeriv (-f₂) s r := by
    conv_lhs => rw [show f₁ = (f₁ + f₂) + (-f₂) by ext t; simp]
    exact TauCeti.clarkeDirDeriv_add_fun_le isOpen_univ hf12_lip hnf₂_lip (mem_univ s) r
  have hdf₁ : TauCeti.clarkeDirDeriv f₁ s r = c * TauCeti.clarkeDirDeriv abs s r :=
    TauCeti.clarkeDirDeriv_smul_fun_of_nonneg isOpen_univ
      isUnparamClarkeRegular_abs.1.locallyLipschitzOn (mem_univ s) hc_nn r
  linarith

/-- `seqClarkePotential` genuinely depends on its coupling parameter `z`. -/
theorem seqClarkePotential_coupled :
    seqClarkePotential 0 (seqSingleCLM 0 1) ≠
      seqClarkePotential (seqSingleCLM 0 1) (seqSingleCLM 0 1) := by
  rw [seqClarkePotential_def, seqClarkePotential_def, seqCouplingWeight_def, seqCouplingWeight_def]
  simp only [seqCoordCLM_seqSingleCLM_same, norm_zero, norm_seqSingleCLM_apply, abs_one]
  norm_num

/-- `seqClarkePotential 0` is genuinely nonconvex on `SeqHilbert`. -/
theorem not_convexOn_seqClarkePotential : ¬ ConvexOn ℝ Set.univ (seqClarkePotential 0) := by
  intro hconv
  let u : SeqHilbert := seqSingleCLM 0 4
  let v : SeqHilbert := seqSingleCLM 0 (-4)
  have hmid := hconv.2 (mem_univ u) (mem_univ v)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hsum : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = 0 := by
    change (1 / 2 : ℝ) • seqSingleCLM 0 4 + (1 / 2 : ℝ) • seqSingleCLM 0 (-4) = 0
    rw [← map_smul, ← map_smul, ← map_add]; norm_num
  rw [hsum] at hmid
  simp only [u, v, seqClarkePotential_def, seqCouplingWeight_def, norm_zero, map_zero,
    seqCoordCLM_seqSingleCLM_same, smul_eq_mul] at hmid
  norm_num at hmid

/-- `seqClarkePotential 0` is genuinely nonsmooth at `0`: its Clarke generalized gradient contains
distinct continuous linear functionals. -/
theorem nontrivial_clarkeSubdiff_seqClarkePotential :
    (TauCeti.clarkeSubdiff (seqClarkePotential 0) 0).Nontrivial := by
  have hd : ∀ v : SeqHilbert,
      TauCeti.clarkeDirDeriv (seqClarkePotential 0) 0 v = (1 / 2) * |seqCoordCLM 0 v| := fun v ↦ by
    rw [clarkeDirDeriv_seqClarkePotential, seqCouplingWeight_def, norm_zero, map_zero,
      TauCeti.clarkeDirDeriv_abs_zero]; ring
  refine ⟨(1 / 2 : ℝ) • seqCoordCLM 0, ?_, -((1 / 2 : ℝ) • seqCoordCLM 0), ?_, ?_⟩
  · rw [TauCeti.mem_clarkeSubdiff_iff]; intro v
    rw [hd, smul_apply, smul_eq_mul]; nlinarith [le_abs_self (seqCoordCLM 0 v)]
  · rw [TauCeti.mem_clarkeSubdiff_iff]; intro v
    rw [hd, neg_apply, smul_apply, smul_eq_mul]; nlinarith [neg_le_abs (seqCoordCLM 0 v)]
  · intro heq; have h1 := DFunLike.congr_fun heq (seqSingleCLM 0 1); simp at h1; norm_num at h1

private lemma lipschitzOnWith_ball_seqClarkePotential (z x : SeqHilbert) :
    LipschitzOnWith (⟨(3 / 2 : ℝ) + (1 / 2) * ‖x‖, by positivity⟩ : ℝ≥0)
      (seqClarkePotential z) (Metric.ball x 1) := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun a ha b hb ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm] at ha hb
  rw [Real.dist_eq, dist_eq_norm, seqClarkePotential_def, seqClarkePotential_def]
  have hc_nn : 0 ≤ seqCouplingWeight z := by linarith [(seqCouplingWeight_bounds z).1]
  have hc_lt : seqCouplingWeight z ≤ 1 := (seqCouplingWeight_bounds z).2.le
  have hbd : ∀ y : SeqHilbert, ‖y - x‖ < 1 → |seqCoordCLM 0 y| ≤ ‖x‖ + 1 := fun y hy ↦ by
    rw [show seqCoordCLM 0 y = seqCoordCLM 0 x + seqCoordCLM 0 (y - x) by
      rw [← map_add, add_sub_cancel]]
    linarith [abs_add_le (seqCoordCLM 0 x) (seqCoordCLM 0 (y - x)),
      abs_seqCoordCLM_le_norm 0 x, abs_seqCoordCLM_le_norm 0 (y - x)]
  have hab_diff : |seqCoordCLM 0 a - seqCoordCLM 0 b| ≤ ‖a - b‖ := by
    rw [← map_sub]; exact abs_seqCoordCLM_le_norm 0 (a - b)
  have h1 : |seqCouplingWeight z * (|seqCoordCLM 0 a| - |seqCoordCLM 0 b|)| ≤ ‖a - b‖ := by
    rw [abs_mul, abs_of_nonneg hc_nn]
    calc seqCouplingWeight z * |(|seqCoordCLM 0 a| - |seqCoordCLM 0 b|)|
        ≤ 1 * |seqCoordCLM 0 a - seqCoordCLM 0 b| :=
          mul_le_mul hc_lt (abs_abs_sub_abs_le_abs_sub _ _) (abs_nonneg _) zero_le_one
      _ ≤ ‖a - b‖ := by linarith
  have h2 : |(1 / 4 : ℝ) * ((seqCoordCLM 0 a) ^ 2 - (seqCoordCLM 0 b) ^ 2)| ≤
      ((1 / 2) * (‖x‖ + 1)) * ‖a - b‖ := by
    rw [show (1 / 4 : ℝ) * ((seqCoordCLM 0 a) ^ 2 - (seqCoordCLM 0 b) ^ 2) =
      (1 / 4 : ℝ) * (seqCoordCLM 0 a + seqCoordCLM 0 b) *
        (seqCoordCLM 0 a - seqCoordCLM 0 b) by ring, abs_mul, abs_mul]
    have hsum : |seqCoordCLM 0 a + seqCoordCLM 0 b| ≤ 2 * (‖x‖ + 1) := by
      linarith [abs_add_le (seqCoordCLM 0 a) (seqCoordCLM 0 b), hbd a ha, hbd b hb]
    calc |(1 / 4 : ℝ)| * |seqCoordCLM 0 a + seqCoordCLM 0 b| *
          |seqCoordCLM 0 a - seqCoordCLM 0 b|
        = (1 / 4) * |seqCoordCLM 0 a + seqCoordCLM 0 b| *
            |seqCoordCLM 0 a - seqCoordCLM 0 b| := by norm_num
      _ ≤ (1 / 4) * (2 * (‖x‖ + 1)) * ‖a - b‖ := by gcongr
      _ = ((1 / 2) * (‖x‖ + 1)) * ‖a - b‖ := by ring
  rw [show (seqCouplingWeight z * |seqCoordCLM 0 a| - (1 / 4) * (seqCoordCLM 0 a) ^ 2) -
      (seqCouplingWeight z * |seqCoordCLM 0 b| - (1 / 4) * (seqCoordCLM 0 b) ^ 2) =
      seqCouplingWeight z * (|seqCoordCLM 0 a| - |seqCoordCLM 0 b|) -
        (1 / 4) * ((seqCoordCLM 0 a) ^ 2 - (seqCoordCLM 0 b) ^ 2) by ring]
  change _ ≤ ((3 / 2 : ℝ) + (1 / 2) * ‖x‖) * ‖a - b‖
  linarith [abs_sub (seqCouplingWeight z * (|seqCoordCLM 0 a| - |seqCoordCLM 0 b|))
    ((1 / 4) * ((seqCoordCLM 0 a) ^ 2 - (seqCoordCLM 0 b) ^ 2))]

/-- `seqClarkePotential` satisfies parametric Clarke regularity `IsParamClarkeRegular` on
`SeqHilbert`. -/
theorem isParamClarkeRegular_seqClarkePotential : IsParamClarkeRegular seqClarkePotential := by
  rw [isParamClarkeRegular_iff]
  refine ⟨fun z x ↦ ⟨_, Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one,
    lipschitzOnWith_ball_seqClarkePotential z x⟩, ⟨3 / 2, by norm_num, ?_⟩, ?_⟩
  · intro z x ξ hξ
    have hnorm := TauCeti.norm_le_of_mem_clarkeSubdiff_of_lipschitzOnWith
      (Metric.ball_mem_nhds x zero_lt_one) (lipschitzOnWith_ball_seqClarkePotential z x) hξ
    change ‖ξ‖ ≤ (3 / 2 : ℝ) + (1 / 2) * ‖x‖ at hnorm
    linarith [norm_nonneg x, norm_nonneg z]
  · intro u v w wSeq hw
    have ht : Tendsto
        (fun n ↦ (TauCeti.clarkeDirDeriv (seqClarkePotential (wSeq n)) u v : EReal))
        atTop (𝓝 (TauCeti.clarkeDirDeriv (seqClarkePotential w) u v : EReal)) := by
      simp only [clarkeDirDeriv_seqClarkePotential]
      refine continuous_coe_real_ereal.continuousAt.tendsto.comp ?_
      exact (((continuous_seqCouplingWeight.tendsto w).comp hw).mul tendsto_const_nhds).sub
        tendsto_const_nhds
    exact le_of_eq ht.limsup_eq

/-- `seqClarkePotential 0` satisfies unparameterized Clarke regularity `IsUnparamClarkeRegular` on
`SeqHilbert`. -/
theorem isUnparamClarkeRegular_seqClarkePotential_zero :
    IsUnparamClarkeRegular (seqClarkePotential 0) := by
  rw [isUnparamClarkeRegular_iff]
  refine ⟨fun x ↦ ⟨_, Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one,
      lipschitzOnWith_ball_seqClarkePotential 0 x⟩,
    3 / 2, by norm_num, fun x ξ hξ ↦ ?_⟩
  have hnorm := TauCeti.norm_le_of_mem_clarkeSubdiff_of_lipschitzOnWith
    (Metric.ball_mem_nhds x zero_lt_one) (lipschitzOnWith_ball_seqClarkePotential 0 x) hξ
  change ‖ξ‖ ≤ (3 / 2 : ℝ) + (1 / 2) * ‖x‖ at hnorm
  linarith [norm_nonneg x]

/-- Coupled nonlinear operator $A(w, u) := 2\langle u, \cdot\rangle + \sqrt{|w_0|}\,e_0^*$ on
`SeqHilbert`. -/
def seqCoupledOp (w u : SeqHilbert) : StrongDual ℝ SeqHilbert :=
  (2 : ℝ) • (InnerProductSpace.toDual ℝ SeqHilbert u : StrongDual ℝ SeqHilbert) +
    Real.sqrt |seqCoordCLM 0 w| • seqCoordCLM 0

/-- Definitional formula for `seqCoupledOp`. -/
theorem seqCoupledOp_def (w u : SeqHilbert) :
    seqCoupledOp w u =
      (2 : ℝ) • (InnerProductSpace.toDual ℝ SeqHilbert u : StrongDual ℝ SeqHilbert) +
        Real.sqrt |seqCoordCLM 0 w| • seqCoordCLM 0 := rfl

/-- `seqCoupledOp` genuinely depends on its coupling argument `w`. -/
theorem seqCoupledOp_coupled : seqCoupledOp 0 0 ≠ seqCoupledOp (seqSingleCLM 0 1) 0 := fun heq ↦ by
  have h1 := DFunLike.congr_fun heq (seqSingleCLM 0 1); simp [seqCoupledOp_def] at h1

private lemma clarkeDirDeriv_abs_le_sub (u d : ℝ) :
    TauCeti.clarkeDirDeriv (abs : ℝ → ℝ) u d ≤ |u + d| - |u| := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 u ×ˢ 𝓝[>] (0 : ℝ),
      (|p.1 + p.2 • d| - |p.1|) / p.2 ≤ |u + d| - |u| + ε := by
    filter_upwards [prod_mem_prod (Metric.ball_mem_nhds u (half_pos hε))
      (Ioo_mem_nhdsGT zero_lt_one)] with p ⟨hy, ht0, ht1⟩
    rw [Metric.mem_ball, Real.dist_eq] at hy
    have hconv : |p.1 + p.2 • d| ≤ (1 - p.2) * |p.1| + p.2 * |p.1 + d| := by
      rw [show p.1 + p.2 • d = (1 - p.2) * p.1 + p.2 * (p.1 + d) by simp [smul_eq_mul]; ring]
      calc |(1 - p.2) * p.1 + p.2 * (p.1 + d)|
          ≤ |(1 - p.2) * p.1| + |p.2 * (p.1 + d)| := abs_add_le _ _
        _ = (1 - p.2) * |p.1| + p.2 * |p.1 + d| := by
            rw [abs_mul, abs_mul, abs_of_pos (sub_pos.mpr ht1), abs_of_pos ht0]
    have hq : (|p.1 + p.2 • d| - |p.1|) / p.2 ≤ |p.1 + d| - |p.1| := by
      rw [div_le_iff₀ ht0]; nlinarith
    have hd1 : |p.1 + d| - |u + d| ≤ |p.1 - u| := by
      have h := (le_abs_self (|p.1 + d| - |u + d|)).trans
        (abs_abs_sub_abs_le_abs_sub (p.1 + d) (u + d))
      rwa [add_sub_add_right_eq_sub] at h
    have hd2 : |u| - |p.1| ≤ |p.1 - u| := by
      have h := (le_abs_self (|u| - |p.1|)).trans (abs_abs_sub_abs_le_abs_sub u p.1)
      rwa [abs_sub_comm] at h
    linarith
  exact Filter.limsup_le_of_le
    (TauCeti.isCoboundedUnder_le_clarkeDirDeriv isOpen_univ
      isUnparamClarkeRegular_abs.1.locallyLipschitzOn (mem_univ u) d) hev

private lemma monotone_clarkeSubdiff_abs_real {u v : ℝ} {ξ η : StrongDual ℝ ℝ}
    (hξ : ξ ∈ TauCeti.clarkeSubdiff (abs : ℝ → ℝ) u)
    (hη : η ∈ TauCeti.clarkeSubdiff (abs : ℝ → ℝ) v) :
    0 ≤ (η - ξ) (v - u) := by
  have h1 : ξ (v - u) ≤ |v| - |u| :=
    (TauCeti.mem_clarkeSubdiff_iff.mp hξ (v - u)).trans
      (by simpa [add_sub_cancel] using clarkeDirDeriv_abs_le_sub u (v - u))
  have h2 : η (u - v) ≤ |u| - |v| :=
    (TauCeti.mem_clarkeSubdiff_iff.mp hη (u - v)).trans
      (by simpa [add_sub_cancel] using clarkeDirDeriv_abs_le_sub v (u - v))
  rw [show u - v = -(v - u) by ring, map_neg] at h2
  rw [sub_apply]; linarith

private lemma tendsto_dual_of_tendsto_toWeakSpace {F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (f : StrongDual ℝ F)
    {uSeq : ℕ → F} {u : F}
    (hu : Tendsto (toWeakSpace ℝ F ∘ uSeq) atTop (𝓝 (toWeakSpace ℝ F u))) :
    Tendsto (fun n ↦ f (uSeq n)) atTop (𝓝 (f u)) := by
  have heval : Continuous (fun w : WeakSpace ℝ F ↦ f ((toWeakSpace ℝ F).symm w)) :=
    WeakBilin.eval_continuous (topDualPairing ℝ F).flip f
  simpa [Function.comp_def] using (heval.tendsto (toWeakSpace ℝ F u)).comp hu

private lemma exists_abs_subdiff_of_seqClarkePotential {z u : SeqHilbert}
    {ξ : StrongDual ℝ SeqHilbert}
    (hξ : ξ ∈ TauCeti.clarkeSubdiff (seqClarkePotential z) (seqProjCLM 0 u)) :
    ∃ ζ ∈ TauCeti.clarkeSubdiff (abs : ℝ → ℝ) (seqCoordCLM 0 u), ∀ d : SeqHilbert,
      (ξ.comp (seqProjCLM 0)) d =
        seqCouplingWeight z * ζ (seqCoordCLM 0 d) -
          (1 / 2) * seqCoordCLM 0 u * seqCoordCLM 0 d := by
  have hc_pos : 0 < seqCouplingWeight z := by linarith [(seqCouplingWeight_bounds z).1]
  let ζ : StrongDual ℝ ℝ :=
    (seqCouplingWeight z)⁻¹ •
      ((ξ + ((1 / 2) * seqCoordCLM 0 u) • seqCoordCLM 0).comp (seqSingleCLM 0))
  have hζ_eval : ∀ r : ℝ, ζ r =
      (seqCouplingWeight z)⁻¹ * (ξ (seqSingleCLM 0 r) + (1 / 2) * seqCoordCLM 0 u * r) :=
    fun r ↦ by
      change ((seqCouplingWeight z)⁻¹ •
        ((ξ + ((1 / 2) * seqCoordCLM 0 u) • seqCoordCLM 0).comp (seqSingleCLM 0))) r = _
      rw [smul_apply, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
        seqCoordCLM_seqSingleCLM_same, smul_eq_mul, smul_eq_mul]
  refine ⟨ζ, ?_, fun d ↦ ?_⟩
  · rw [TauCeti.mem_clarkeSubdiff_iff]; intro r
    have hξd := TauCeti.mem_clarkeSubdiff_iff.mp hξ (seqSingleCLM 0 r)
    rw [clarkeDirDeriv_seqClarkePotential, seqProjCLM_apply,
      seqCoordCLM_seqSingleCLM_same, seqCoordCLM_seqSingleCLM_same] at hξd
    rw [hζ_eval r]
    calc (seqCouplingWeight z)⁻¹ * (ξ (seqSingleCLM 0 r) + (1 / 2) * seqCoordCLM 0 u * r)
        ≤ (seqCouplingWeight z)⁻¹ *
            (seqCouplingWeight z * TauCeti.clarkeDirDeriv abs (seqCoordCLM 0 u) r) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hc_pos).le
      _ = TauCeti.clarkeDirDeriv abs (seqCoordCLM 0 u) r := inv_mul_cancel_left₀ hc_pos.ne' _
  · have hcζ : seqCouplingWeight z * ζ (seqCoordCLM 0 d) =
        ξ (seqSingleCLM 0 (seqCoordCLM 0 d)) + (1 / 2) * seqCoordCLM 0 u * seqCoordCLM 0 d := by
      rw [hζ_eval, mul_inv_cancel_left₀ hc_pos.ne']
    rw [ContinuousLinearMap.comp_apply, seqProjCLM_apply]; linarith

private lemma seqCoupledOp_self_and_lower (w u : SeqHilbert) :
    seqCoupledOp w u u = 2 * ‖u‖ ^ 2 + Real.sqrt |seqCoordCLM 0 w| * seqCoordCLM 0 u ∧
      -(Real.sqrt ‖w‖ * ‖u‖) ≤ Real.sqrt |seqCoordCLM 0 w| * seqCoordCLM 0 u := by
  refine ⟨by rw [seqCoupledOp_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq], ?_⟩
  have habs : |Real.sqrt |seqCoordCLM 0 w| * seqCoordCLM 0 u| ≤ Real.sqrt ‖w‖ * ‖u‖ := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (Real.sqrt_le_sqrt (abs_seqCoordCLM_le_norm 0 w))
      (abs_seqCoordCLM_le_norm 0 u) (abs_nonneg _) (Real.sqrt_nonneg _)
  linarith [neg_abs_le (Real.sqrt |seqCoordCLM 0 w| * seqCoordCLM 0 u)]

private lemma isCoupledOperatorRegular_seqCoupledOp_aux
    (δ₁ : SeqHilbert →L[ℝ] SeqHilbert) {ψ : SeqHilbert → EReal}
    (hψ_bot : ∀ u : SeqHilbert, ψ u ≠ ⊥) :
    IsCoupledOperatorRegular seqCoupledOp seqClarkePotential (seqProjCLM 0) δ₁ ψ
      (seqCoordCLM 2) := by
  rw [isCoupledOperatorRegular_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w v u
    have hcont : Continuous (seqCoupledOp w) := by
      have heq : seqCoupledOp w = fun u ↦
          (2 : ℝ) • (InnerProductSpace.toDualMap ℝ SeqHilbert).toContinuousLinearMap u +
            Real.sqrt |seqCoordCLM 0 w| • seqCoordCLM 0 := by ext u; rfl
      rw [heq]; fun_prop
    exact limsup_nhdsGT_dual_segment_le_of_continuous seqCoupledOp w hcont u v
  · intro w
    refine isStablePsiPseudomonotone_of_monotone hψ_bot {seqCoordCLM 2} ?_
    rintro u v _ ⟨ξ, hξ, rfl⟩ _ ⟨η, hη, rfl⟩
    obtain ⟨ζu, hζu, hξ_proj⟩ := exists_abs_subdiff_of_seqClarkePotential hξ
    obtain ⟨ζv, hζv, hη_proj⟩ := exists_abs_subdiff_of_seqClarkePotential hη
    have hc_nn : 0 ≤ seqCouplingWeight (δ₁ w) := by linarith [(seqCouplingWeight_bounds (δ₁ w)).1]
    have hA_diff : (seqCoupledOp w v - seqCoupledOp w u) (v - u) = 2 * ‖v - u‖ ^ 2 := by
      simp only [seqCoupledOp_def, sub_apply, add_apply, smul_apply,
        InnerProductSpace.toDual_apply_apply, smul_eq_mul]
      have hinner : inner ℝ v (v - u) - inner ℝ u (v - u) = ‖v - u‖ ^ 2 := by
        rw [← inner_sub_left, real_inner_self_eq_norm_sq]
      linarith
    have hproj_diff : (η.comp (seqProjCLM 0) - ξ.comp (seqProjCLM 0)) (v - u) =
        seqCouplingWeight (δ₁ w) * (ζv - ζu) (seqCoordCLM 0 v - seqCoordCLM 0 u) -
          (1 / 2) * (seqCoordCLM 0 v - seqCoordCLM 0 u) ^ 2 := by
      rw [sub_apply, hη_proj, hξ_proj, map_sub, sub_apply]; ring
    have hcoord_sq : (seqCoordCLM 0 v - seqCoordCLM 0 u) ^ 2 ≤ ‖v - u‖ ^ 2 := by
      rw [← map_sub, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_seqCoordCLM_le_norm 0 (v - u)) 2
    have hmono_abs :
        0 ≤ seqCouplingWeight (δ₁ w) * (ζv - ζu) (seqCoordCLM 0 v - seqCoordCLM 0 u) :=
      mul_nonneg hc_nn (monotone_clarkeSubdiff_abs_real hζu hζv)
    have htot : (seqCoupledOp w v + η.comp (seqProjCLM 0) -
        (seqCoupledOp w u + ξ.comp (seqProjCLM 0))) (v - u) =
        (seqCoupledOp w v - seqCoupledOp w u) (v - u) +
          (η.comp (seqProjCLM 0) - ξ.comp (seqProjCLM 0)) (v - u) := by
      simp only [sub_apply, add_apply]; ring
    rw [htot, hA_diff, hproj_diff]
    linarith [sq_nonneg (seqCoordCLM 0 v - seqCoordCLM 0 u)]
  · intro wSeq uSeq w u v hw hu
    let fv : StrongDual ℝ SeqHilbert := InnerProductSpace.toDual ℝ SeqHilbert v
    have hval : ∀ w' u' : SeqHilbert, seqCoupledOp w' v (v - u') =
        2 * (fv v - fv u') + Real.sqrt |seqCoordCLM 0 w'| * (seqCoordCLM 0 v - seqCoordCLM 0 u') :=
      fun w' u' ↦ by
        rw [seqCoupledOp_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          map_sub, map_sub]
    have ht : Tendsto (fun n ↦ ((seqCoupledOp (wSeq n) v (v - uSeq n) : ℝ) : EReal))
        atTop (𝓝 (seqCoupledOp w v (v - u) : EReal)) := by
      refine continuous_coe_real_ereal.continuousAt.tendsto.comp ?_
      simp only [hval]
      have hfv := tendsto_dual_of_tendsto_toWeakSpace fv hu
      have hw0 := tendsto_dual_of_tendsto_toWeakSpace (seqCoordCLM 0) hw
      have hu0 := tendsto_dual_of_tendsto_toWeakSpace (seqCoordCLM 0) hu
      exact (tendsto_const_nhds.mul (tendsto_const_nhds.sub hfv)).add
        ((((Real.continuous_sqrt.comp continuous_abs).tendsto _).comp hw0).mul
          (tendsto_const_nhds.sub hu0))
    exact le_of_eq ht.limsup_eq
  · refine ⟨2, two_pos, fun w u ↦ ?_⟩
    rw [seqCoupledOp_def]
    have h1 : ‖(2 : ℝ) • (InnerProductSpace.toDual ℝ SeqHilbert u : StrongDual ℝ SeqHilbert)‖ =
        2 * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg two_pos.le, LinearIsometryEquiv.norm_map]
    have h2 : ‖Real.sqrt |seqCoordCLM 0 w| • seqCoordCLM 0‖ ≤ 1 + ‖w‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hsw := Real.sqrt_le_sqrt (abs_seqCoordCLM_le_norm 0 w)
      have hsq : Real.sqrt ‖w‖ ≤ 1 + ‖w‖ := by
        nlinarith [sq_nonneg (Real.sqrt ‖w‖ - 1), Real.sq_sqrt (norm_nonneg w)]
      linarith [mul_le_mul_of_nonneg_left (norm_seqCoordCLM_le 0)
        (Real.sqrt_nonneg |seqCoordCLM 0 w|)]
    linarith [norm_add_le
      ((2 : ℝ) • (InnerProductSpace.toDual ℝ SeqHilbert u : StrongDual ℝ SeqHilbert))
      (Real.sqrt |seqCoordCLM 0 w| • seqCoordCLM 0), norm_nonneg w]
  · refine ⟨fun t s ↦ (3 / 2) * t - 1 * Real.sqrt s - 1,
      isCoercivityRate_linear_sub_sqrt (by norm_num) zero_le_one 1, fun w u ↦ ?_⟩
    obtain ⟨hAuu, hsw⟩ := seqCoupledOp_self_and_lower w u
    have hdir : TauCeti.clarkeDirDeriv (seqClarkePotential (δ₁ w)) (seqProjCLM 0 u)
        (-seqProjCLM 0 u) ≤ ‖u‖ + (1 / 2) * ‖u‖ ^ 2 := by
      rw [clarkeDirDeriv_seqClarkePotential]
      simp only [map_neg, seqProjCLM_apply, seqCoordCLM_seqSingleCLM_same]
      have habs_dir : TauCeti.clarkeDirDeriv abs (seqCoordCLM 0 u) (-seqCoordCLM 0 u) ≤ ‖u‖ := by
        have h1 := clarkeDirDeriv_abs_le_sub (seqCoordCLM 0 u) (-seqCoordCLM 0 u)
        rw [add_neg_cancel, abs_zero, zero_sub] at h1
        linarith [abs_nonneg (seqCoordCLM 0 u), norm_nonneg u]
      have hc_nn : 0 ≤ seqCouplingWeight (δ₁ w) := by linarith [(seqCouplingWeight_bounds (δ₁ w)).1]
      have hc_le : seqCouplingWeight (δ₁ w) ≤ 1 := (seqCouplingWeight_bounds (δ₁ w)).2.le
      have hterm1 : seqCouplingWeight (δ₁ w) *
          TauCeti.clarkeDirDeriv abs (seqCoordCLM 0 u) (-seqCoordCLM 0 u) ≤ ‖u‖ :=
        (mul_le_mul_of_nonneg_left habs_dir hc_nn).trans
          ((mul_le_mul_of_nonneg_right hc_le (norm_nonneg u)).trans_eq (one_mul _))
      have hsq : (seqCoordCLM 0 u) ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_seqCoordCLM_le_norm 0 u) 2
      nlinarith
    rw [hAuu]; nlinarith

/-- `seqCoupledOp` satisfies `IsCoupledOperatorRegular` on `SeqHilbert` with respect to
`seqClarkePotential`, `seqProjCLM 0`, `seqProjCLM 1`, `seqPotential`, and `seqCoordCLM 2`. -/
theorem isCoupledOperatorRegular_seqCoupledOp :
    IsCoupledOperatorRegular seqCoupledOp seqClarkePotential (seqProjCLM 0) (seqProjCLM 1)
      seqPotential (seqCoordCLM 2) :=
  isCoupledOperatorRegular_seqCoupledOp_aux (seqProjCLM 1) isProperConvexLSCOn_seqPotential.1

/-- `seqCoupledOp` satisfies `IsCoupledOperatorRegular` with zero convex potential on
`SeqHilbert`. -/
theorem isCoupledOperatorRegular_seqCoupledOp_zero_pot :
    IsCoupledOperatorRegular seqCoupledOp seqClarkePotential (seqProjCLM 0) (seqProjCLM 1)
      0 (seqCoordCLM 2) :=
  isCoupledOperatorRegular_seqCoupledOp_aux (seqProjCLM 1) fun _ ↦ EReal.coe_ne_bot 0

/-- `seqCoupledOp` satisfies `IsUnparamCoupledOperatorRegular` with respect to
`seqClarkePotential 0`, `seqProjCLM 0`, `seqPotential`, and `seqCoordCLM 2`. -/
theorem isUnparamCoupledOperatorRegular_seqCoupledOp :
    IsUnparamCoupledOperatorRegular seqCoupledOp (seqClarkePotential 0) (seqProjCLM 0)
      seqPotential (seqCoordCLM 2) :=
  isCoupledOperatorRegular_seqCoupledOp_aux 0 isProperConvexLSCOn_seqPotential.1

/-- `seqCoupledOp` satisfies `IsVariationalCoupledOperatorRegular` with respect to `seqPotential`
and `seqCoordCLM 2`. -/
theorem isVariationalCoupledOperatorRegular_seqCoupledOp :
    IsVariationalCoupledOperatorRegular seqCoupledOp seqPotential (seqCoordCLM 2) := by
  rw [isVariationalCoupledOperatorRegular_iff]
  have hbase := isCoupledOperatorRegular_iff.mp isCoupledOperatorRegular_seqCoupledOp
  refine ⟨hbase.1, ?_, hbase.2.2.1, hbase.2.2.2.1, ?_⟩
  · intro w
    refine isStablePsiPseudomonotone_of_monotone isProperConvexLSCOn_seqPotential.1
      {seqCoordCLM 2} ?_
    rintro u v _ ⟨rfl⟩ _ ⟨rfl⟩
    simp only [seqCoupledOp_def, sub_apply, add_apply, smul_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    have hinner : inner ℝ v (v - u) - inner ℝ u (v - u) = ‖v - u‖ ^ 2 := by
      rw [← inner_sub_left, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖v - u‖]
  · refine ⟨fun t s ↦ 2 * t - 1 * Real.sqrt s - 0,
      isCoercivityRate_linear_sub_sqrt two_pos zero_le_one 0, fun w u ↦ ?_⟩
    obtain ⟨hAuu, hsw⟩ := seqCoupledOp_self_and_lower w u; rw [hAuu]; nlinarith

/-- **Master infinite-dimensional intended-domain witness on `SeqHilbert`**: on the reflexive,
genuinely infinite-dimensional Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$, all standing
assumptions, non-degeneracy witnesses (proper half-space constraint, extended-real potential taking
`⊤`, coupled nonconvex nonsmooth Clarke superpotential, coupled nonlinear operator), and operator
regularity hypotheses hold simultaneously, and all four coupled solution sets (`coupledVHISolSet`,
`unparamCoupledVHISolSet`, `coupledHemivariationalSolSet`, `coupledVariationalSolSet`) are nonempty
and weakly compact. -/
theorem seqHilbert_intended_domain_nonempty_and_weaklyCompact :
    let S₁ := coupledVHISolSet seqHalfSpace seqHalfSpace seqCoupledOp seqCoupledOp
      seqClarkePotential seqClarkePotential (seqProjCLM 0) (seqProjCLM 0)
      (seqProjCLM 1) (seqProjCLM 1) seqPotential seqPotential (seqCoordCLM 2) (seqCoordCLM 2)
    let S₂ := unparamCoupledVHISolSet seqHalfSpace seqHalfSpace seqCoupledOp seqCoupledOp
      (seqClarkePotential 0) (seqClarkePotential 0) (seqProjCLM 0) (seqProjCLM 0)
      seqPotential seqPotential (seqCoordCLM 2) (seqCoordCLM 2)
    let S₃ := coupledHemivariationalSolSet seqHalfSpace seqHalfSpace seqCoupledOp seqCoupledOp
      seqClarkePotential seqClarkePotential (seqProjCLM 0) (seqProjCLM 0)
      (seqProjCLM 1) (seqProjCLM 1) (seqCoordCLM 2) (seqCoordCLM 2)
    let S₄ := coupledVariationalSolSet seqHalfSpace seqHalfSpace seqCoupledOp seqCoupledOp
      seqPotential seqPotential (seqCoordCLM 2) (seqCoordCLM 2)
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ SeqHilbert) ∧
      ¬ FiniteDimensional ℝ SeqHilbert ∧
      IsClosedConvexNonempty seqHalfSpace ∧ seqHalfSpace ≠ Set.univ ∧
      IsCompactOperator (seqProjCLM 0) ∧ IsCompactOperator (seqProjCLM 1) ∧
      seqProjCLM 0 ≠ seqProjCLM 1 ∧
      IsProperConvexLSCOn seqHalfSpace seqPotential ∧ (∃ u : SeqHilbert, seqPotential u = ⊤) ∧
      IsParamClarkeRegular seqClarkePotential ∧ IsUnparamClarkeRegular (seqClarkePotential 0) ∧
      seqClarkePotential 0 (seqSingleCLM 0 1) ≠
        seqClarkePotential (seqSingleCLM 0 1) (seqSingleCLM 0 1) ∧
      ¬ ConvexOn ℝ Set.univ (seqClarkePotential 0) ∧
      (TauCeti.clarkeSubdiff (seqClarkePotential 0) 0).Nontrivial ∧
      seqCoupledOp 0 0 ≠ seqCoupledOp (seqSingleCLM 0 1) 0 ∧
      IsCoupledOperatorRegular seqCoupledOp seqClarkePotential (seqProjCLM 0) (seqProjCLM 1)
        seqPotential (seqCoordCLM 2) ∧
      IsCoupledOperatorRegular seqCoupledOp seqClarkePotential (seqProjCLM 0) (seqProjCLM 1)
        0 (seqCoordCLM 2) ∧
      IsUnparamCoupledOperatorRegular seqCoupledOp (seqClarkePotential 0) (seqProjCLM 0)
        seqPotential (seqCoordCLM 2) ∧
      IsVariationalCoupledOperatorRegular seqCoupledOp seqPotential (seqCoordCLM 2) ∧
      S₁.Nonempty ∧ IsCompact (toWeakSpace ℝ (SeqHilbert × SeqHilbert) '' S₁) ∧
      S₂.Nonempty ∧ IsCompact (toWeakSpace ℝ (SeqHilbert × SeqHilbert) '' S₂) ∧
      S₃.Nonempty ∧ IsCompact (toWeakSpace ℝ (SeqHilbert × SeqHilbert) '' S₃) ∧
      S₄.Nonempty ∧ IsCompact (toWeakSpace ℝ (SeqHilbert × SeqHilbert) '' S₄) := by
  intro S₁ S₂ S₃ S₄
  have hrefl := surjective_inclusionInDoubleDual_seqHilbert
  have hC := isClosedConvexNonempty_seqHalfSpace
  have hc0 := isCompactOperator_seqProjCLM 0
  have hc1 := isCompactOperator_seqProjCLM 1
  have hψ := isProperConvexLSCOn_seqPotential
  have hJ := isParamClarkeRegular_seqClarkePotential
  have hJ0 := isUnparamClarkeRegular_seqClarkePotential_zero
  have hA := isCoupledOperatorRegular_seqCoupledOp
  have hA0 := isCoupledOperatorRegular_seqCoupledOp_zero_pot
  have hAu := isUnparamCoupledOperatorRegular_seqCoupledOp
  have hAv := isVariationalCoupledOperatorRegular_seqCoupledOp
  have h₁ := coupledVHISolSet_nonempty_and_weaklyCompact hrefl hrefl hC hC hc0 hc0 hc1 hc1
    hψ hψ hJ hJ hA hA
  have h₂ := unparamCoupledVHISolSet_nonempty_and_weaklyCompact hrefl hrefl hC hC hc0 hc0
    hψ hψ hJ0 hJ0 hAu hAu
  have h₃ := coupledHemivariationalSolSet_nonempty_and_weaklyCompact hrefl hrefl hC hC
    hc0 hc0 hc1 hc1 hJ hJ hA0 hA0
  have h₄ := coupledVariationalSolSet_nonempty_and_weaklyCompact hrefl hrefl hC hC hψ hψ hAv hAv
  exact ⟨hrefl, not_finiteDimensional_seqHilbert, hC, seqHalfSpace_ne_univ, hc0, hc1,
    seqProjCLM_zero_ne_one, hψ, exists_seqPotential_eq_top, hJ, hJ0, seqClarkePotential_coupled,
    not_convexOn_seqClarkePotential, nontrivial_clarkeSubdiff_seqClarkePotential,
    seqCoupledOp_coupled, hA, hA0, hAu, hAv, h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2⟩

end IntendedDomainWitness

/-! ### 3. Infinite-dimensional counterexamples on `SeqHilbert` omitting coercivity or growth -/

section CorollarySharpnessCounterexamples

/-- **Infinite-dimensional sharpness witness omitting coercivity**: on `SeqHilbert` with
`C = D = Set.univ`, `A = B = 0`, `J' = H' = 0`, `γ₁ = γ₂ = seqProjCLM 0`, and `ψ = θ = 0`, all
standing reflexivity, infinite-dimensionality, constraint, compactness, Clarke regularity, and
convex potential assumptions hold together with operator conditions `(i)`, `(ii)'`, `(ii)''`,
`(iii)`, and affine-linear growth `(iv)` (`bA = 1 > 0`) for both `h = l = seqCoordCLM 0` and
`h = l = 0`; yet for `h = l = seqCoordCLM 0` both `unparamCoupledVHISolSet` and
`coupledVariationalSolSet` are empty, while for `h = l = 0` neither solution set is weakly
compact. -/
theorem corollary_discrepancy_without_coercivity_seqHilbert :
    let C : Set SeqHilbert := Set.univ
    let A : SeqHilbert → SeqHilbert → StrongDual ℝ SeqHilbert := 0
    let J' : SeqHilbert → ℝ := 0
    let γ₁ : SeqHilbert →L[ℝ] SeqHilbert := seqProjCLM 0
    let ψ : SeqHilbert → EReal := 0
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ SeqHilbert) ∧
      ¬ FiniteDimensional ℝ SeqHilbert ∧
      IsClosedConvexNonempty C ∧
      IsCompactOperator γ₁ ∧
      IsUnparamClarkeRegular J' ∧
      IsProperConvexLSCOn C ψ ∧
      (∀ w v u : SeqHilbert,
        Filter.limsup (fun t : ℝ ↦ ((A w (t • v + (1 - t) • u) (v - u) : ℝ) : EReal))
          (𝓝[>] (0 : ℝ)) ≤ (A w u (v - u) : EReal)) ∧
      (∀ h ∈ ({seqCoordCLM 0, 0} : Set (StrongDual ℝ SeqHilbert)),
        (∀ w : SeqHilbert, IsStablePsiPseudomonotone ψ {h}
          (fun u : SeqHilbert ↦ {f : StrongDual ℝ SeqHilbert |
            ∃ ξ ∈ TauCeti.clarkeSubdiff J' (γ₁ u), f = A w u + ξ.comp γ₁})) ∧
        (∀ w : SeqHilbert, IsStablePsiPseudomonotone ψ {h} (fun u : SeqHilbert ↦ {A w u}))) ∧
      (∀ (wSeq uSeq : ℕ → SeqHilbert) (w u v : SeqHilbert),
        Filter.Tendsto (toWeakSpace ℝ SeqHilbert ∘ wSeq) Filter.atTop
          (𝓝 (toWeakSpace ℝ SeqHilbert w)) →
        Filter.Tendsto (toWeakSpace ℝ SeqHilbert ∘ uSeq) Filter.atTop
          (𝓝 (toWeakSpace ℝ SeqHilbert u)) →
        Filter.limsup (fun n ↦ ((A (wSeq n) v (v - uSeq n) : ℝ) : EReal)) Filter.atTop ≤
          (A w v (v - u) : EReal)) ∧
      (∃ bA : ℝ, 0 < bA ∧ ∀ w u : SeqHilbert, ‖A w u‖ ≤ bA * (1 + ‖u‖ + ‖w‖)) ∧
      unparamCoupledVHISolSet C C A A J' J' γ₁ γ₁ ψ ψ (seqCoordCLM 0) (seqCoordCLM 0) = ∅ ∧
      coupledVariationalSolSet C C A A ψ ψ (seqCoordCLM 0) (seqCoordCLM 0) = ∅ ∧
      ¬ IsCompact (toWeakSpace ℝ (SeqHilbert × SeqHilbert) ''
        unparamCoupledVHISolSet C C A A J' J' γ₁ γ₁ ψ ψ 0 0) ∧
      ¬ IsCompact (toWeakSpace ℝ (SeqHilbert × SeqHilbert) ''
        coupledVariationalSolSet C C A A ψ ψ 0 0) := by
  dsimp only
  have heq_sol : ∀ h l : StrongDual ℝ SeqHilbert,
      unparamCoupledVHISolSet (Set.univ : Set SeqHilbert) Set.univ
        (0 : SeqHilbert → SeqHilbert → StrongDual ℝ SeqHilbert) 0
        (0 : SeqHilbert → ℝ) 0 (seqProjCLM 0) (seqProjCLM 0) 0 0 h l =
      coupledVariationalSolSet Set.univ Set.univ 0 0 0 0 h l := fun h l ↦ by
    ext p; simp [mem_unparamCoupledVHISolSet_iff, mem_coupledVariationalSolSet_iff,
      TauCeti.clarkeDirDeriv_zero_left]
  have hemp : coupledVariationalSolSet (Set.univ : Set SeqHilbert) Set.univ
      (0 : SeqHilbert → SeqHilbert → StrongDual ℝ SeqHilbert) 0 0 0
      (seqCoordCLM 0) (seqCoordCLM 0) = ∅ := by
    ext p; simp only [mem_coupledVariationalSolSet_iff, mem_empty_iff_false, iff_false]
    rintro ⟨⟨-, hp⟩, -⟩
    have h1 := hp (p.1 + seqSingleCLM 0 1) (mem_univ _)
    simp only [add_sub_cancel_left, seqCoordCLM_seqSingleCLM_same, Pi.zero_apply,
      zero_apply, EReal.coe_zero, add_zero, sub_zero] at h1
    exact (EReal.coe_lt_coe_iff.mpr zero_lt_one).not_ge h1
  have hncpt : ¬ IsCompact (toWeakSpace ℝ (SeqHilbert × SeqHilbert) ''
      coupledVariationalSolSet (Set.univ : Set SeqHilbert) Set.univ
        (0 : SeqHilbert → SeqHilbert → StrongDual ℝ SeqHilbert) 0 0 0 0 0) := by
    intro hcpt
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hcpt.isBounded_toWeakSpace_preimage
    obtain ⟨n, hn⟩ := exists_nat_gt M
    let p : SeqHilbert × SeqHilbert := ((n : ℝ) • seqSingleCLM 0 1, 0)
    have hp_sol : p ∈ coupledVariationalSolSet (Set.univ : Set SeqHilbert) Set.univ
        (0 : SeqHilbert → SeqHilbert → StrongDual ℝ SeqHilbert) 0 0 0 0 0 := by
      rw [mem_coupledVariationalSolSet_iff]; simp
    have hp_le := hM p (mem_preimage.mpr (mem_image_of_mem _ hp_sol))
    have hp_norm : ‖p‖ = (n : ℝ) := by simp [p, Prod.norm_def, norm_smul]
    linarith
  refine ⟨surjective_inclusionInDoubleDual_seqHilbert, not_finiteDimensional_seqHilbert,
    isClosedConvexNonempty_univ SeqHilbert, isCompactOperator_seqProjCLM 0,
    isUnparamClarkeRegular_zero SeqHilbert, isProperConvexLSCOn_zero univ_nonempty,
    ?_, ?_, ?_, ?_, ?_, hemp, ?_, hncpt⟩
  · intro _ _ _; simp only [Pi.zero_apply, zero_apply]; exact le_of_eq tendsto_const_nhds.limsup_eq
  · intro h _
    have hmono : ∀ w : SeqHilbert, IsStablePsiPseudomonotone (0 : SeqHilbert → EReal) {h}
        (fun _ : SeqHilbert ↦ {(0 : StrongDual ℝ SeqHilbert)}) := fun _ ↦
      isStablePsiPseudomonotone_of_monotone (fun _ ↦ EReal.coe_ne_bot 0) {h}
        fun _ _ _ h₁ _ h₂ ↦ by simp [mem_singleton_iff.mp h₁, mem_singleton_iff.mp h₂]
    exact ⟨fun w ↦ by simpa only [Pi.zero_apply, precomp_clarkeSubdiff_zero] using hmono w, hmono⟩
  · intro _ _ _ _ _ _ _; simp only [Pi.zero_apply, zero_apply]
    exact le_of_eq tendsto_const_nhds.limsup_eq
  · refine ⟨1, zero_lt_one, fun w u ↦ ?_⟩; simp only [Pi.zero_apply, norm_zero]; positivity
  · rw [heq_sol, hemp]
  · rwa [heq_sol]

private lemma inner_skewRot_self (u : SeqHilbert) :
    inner ℝ
      ((-(seqSingleCLM 0).comp (seqCoordCLM 1) + (seqSingleCLM 1).comp (seqCoordCLM 0)) u) u =
      0 := by
  have hS₀ : (-(seqSingleCLM 0).comp (seqCoordCLM 1) + (seqSingleCLM 1).comp (seqCoordCLM 0)) u =
      -lp.single 2 0 (u 1) + lp.single 2 1 (u 0) := by simp
  rw [hS₀, inner_add_left, inner_neg_left, lp.inner_single_left, lp.inner_single_left]
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-- **Infinite-dimensional sharpness witness omitting affine-linear growth**: on `SeqHilbert` with
affine hyperplane `C = D = {u | seqCoordCLM 0 u = 1}`, `J' = H' = 0`, `γ₁ = γ₂ = seqProjCLM 0`,
`ψ = θ = 0`, `h = l = 0`, skew-symmetric plane rotation
`S₀ = -(seqSingleCLM 0).comp (seqCoordCLM 1) + (seqSingleCLM 1).comp (seqCoordCLM 0)`, and coupled
bilinear-plus-affine operator `A w u = ⟪u, ·⟫ - (seqCoordCLM 1 w + 1) • ⟪S₀ u, ·⟫` (`B = A`), all
standing reflexivity, infinite-dimensionality, constraint, compactness, Clarke regularity, and
convex potential assumptions hold together with operator conditions `(i)`, `(ii)'`, `(ii)''`,
`(iii)`, and coercivity `(v)'` / `(v)''` (`rA t _ = 1 * t - 0`), whereas affine-linear growth `(iv)`
fails and both `unparamCoupledVHISolSet` and `coupledVariationalSolSet` are empty. -/
theorem corollary_discrepancy_without_linear_growth_seqHilbert :
    let C : Set SeqHilbert := {u : SeqHilbert | seqCoordCLM 0 u = 1}
    let S₀ : SeqHilbert →L[ℝ] SeqHilbert :=
      -(seqSingleCLM 0).comp (seqCoordCLM 1) + (seqSingleCLM 1).comp (seqCoordCLM 0)
    let A : SeqHilbert → SeqHilbert → StrongDual ℝ SeqHilbert := fun w u ↦
      (InnerProductSpace.toDual ℝ SeqHilbert u : StrongDual ℝ SeqHilbert) -
        (seqCoordCLM 1 w + 1) •
          (InnerProductSpace.toDual ℝ SeqHilbert (S₀ u) : StrongDual ℝ SeqHilbert)
    let J' : SeqHilbert → ℝ := 0
    let γ₁ : SeqHilbert →L[ℝ] SeqHilbert := seqProjCLM 0
    let ψ : SeqHilbert → EReal := 0
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ SeqHilbert) ∧
      ¬ FiniteDimensional ℝ SeqHilbert ∧ IsClosedConvexNonempty C ∧ IsCompactOperator γ₁ ∧
      IsUnparamClarkeRegular J' ∧ IsProperConvexLSCOn C ψ ∧
      (∀ w v u : SeqHilbert,
        Filter.limsup (fun t : ℝ ↦ ((A w (t • v + (1 - t) • u) (v - u) : ℝ) : EReal))
          (𝓝[>] (0 : ℝ)) ≤ (A w u (v - u) : EReal)) ∧
      (∀ w : SeqHilbert, IsStablePsiPseudomonotone ψ {0}
        (fun u : SeqHilbert ↦ {f : StrongDual ℝ SeqHilbert |
          ∃ ξ ∈ TauCeti.clarkeSubdiff J' (γ₁ u), f = A w u + ξ.comp γ₁})) ∧
      (∀ w : SeqHilbert, IsStablePsiPseudomonotone ψ {0} (fun u : SeqHilbert ↦ {A w u})) ∧
      (∀ (wSeq uSeq : ℕ → SeqHilbert) (w u v : SeqHilbert),
        Filter.Tendsto (toWeakSpace ℝ SeqHilbert ∘ wSeq) Filter.atTop
          (𝓝 (toWeakSpace ℝ SeqHilbert w)) →
        Filter.Tendsto (toWeakSpace ℝ SeqHilbert ∘ uSeq) Filter.atTop
          (𝓝 (toWeakSpace ℝ SeqHilbert u)) →
        Filter.limsup (fun n ↦ ((A (wSeq n) v (v - uSeq n) : ℝ) : EReal)) Filter.atTop ≤
          (A w v (v - u) : EReal)) ∧
      (∃ rA : ℝ → ℝ → ℝ, IsCoercivityRate rA ∧
        (∀ w u : SeqHilbert,
          rA ‖u‖ ‖w‖ * ‖u‖ ≤ A w u u - TauCeti.clarkeDirDeriv J' (γ₁ u) (-γ₁ u)) ∧
        (∀ w u : SeqHilbert, rA ‖u‖ ‖w‖ * ‖u‖ ≤ A w u u)) ∧
      unparamCoupledVHISolSet C C A A J' J' γ₁ γ₁ ψ ψ 0 0 = ∅ ∧
      coupledVariationalSolSet C C A A ψ ψ 0 0 = ∅ := by
  intro C S₀ A J' γ₁ ψ
  have hA_apply : ∀ w u z : SeqHilbert,
      A w u z = inner ℝ u z - (seqCoordCLM 1 w + 1) * inner ℝ (S₀ u) z := fun w u z ↦ by
    change ((InnerProductSpace.toDual ℝ SeqHilbert u : StrongDual ℝ SeqHilbert) -
      (seqCoordCLM 1 w + 1) •
        (InnerProductSpace.toDual ℝ SeqHilbert (S₀ u) : StrongDual ℝ SeqHilbert)) z = _
    rw [sub_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  have hC : IsClosedConvexNonempty C := by
    rw [isClosedConvexNonempty_iff]
    refine ⟨⟨seqSingleCLM 0 1, by simp [C]⟩,
      isClosed_eq (seqCoordCLM 0).continuous continuous_const, fun u hu v hv a b _ _ hab ↦ ?_⟩
    simp only [C, Set.mem_ofPred_eq] at hu hv ⊢
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hu, hv]; linarith
  have hdiag : ∀ w u : SeqHilbert, A w u u = ‖u‖ ^ 2 := fun w u ↦ by
    rw [hA_apply, real_inner_self_eq_norm_sq, show inner ℝ (S₀ u) u = 0 from inner_skewRot_self u,
      mul_zero, sub_zero]
  have hA_sub : ∀ w u v : SeqHilbert, A w v - A w u = A w (v - u) := fun w u v ↦ by
    ext z; rw [sub_apply, hA_apply, hA_apply, hA_apply, map_sub, inner_sub_left, inner_sub_left]
    ring
  have hmono_var : ∀ w : SeqHilbert,
      IsStablePsiPseudomonotone ψ {0} (fun u : SeqHilbert ↦ {A w u}) := fun w ↦
    isStablePsiPseudomonotone_of_monotone (fun _ ↦ EReal.coe_ne_bot 0) {0} fun u v _ h₁ _ h₂ ↦ by
      rcases h₁ with ⟨rfl⟩; rcases h₂ with ⟨rfl⟩; rw [hA_sub, hdiag]; exact sq_nonneg _
  have hemp_var : coupledVariationalSolSet C C A A ψ ψ 0 0 = ∅ := by
    ext ⟨u, w⟩; simp only [mem_coupledVariationalSolSet_iff, mem_empty_iff_false, iff_false]
    rintro ⟨⟨huC, hu_sol⟩, ⟨hwC, hw_sol⟩⟩
    have hu0 : seqCoordCLM 0 u = 1 := huC
    have hw0 : seqCoordCLM 0 w = 1 := hwC
    have htest : ∀ x y : SeqHilbert, seqCoordCLM 0 x = 1 →
        A y x (seqSingleCLM 1 1) = seqCoordCLM 1 x - seqCoordCLM 1 y - 1 := fun x y hx0 ↦ by
      rw [hA_apply, seqSingleCLM_apply, lp.inner_single_right, lp.inner_single_right]
      have hS₀1 : (S₀ x) 1 = seqCoordCLM 0 x := by
        change ((-(seqSingleCLM 0).comp (seqCoordCLM 1) +
          (seqSingleCLM 1).comp (seqCoordCLM 0)) x) 1 = seqCoordCLM 0 x; simp
      simp only [RCLike.inner_apply, conj_trivial, one_mul, hS₀1, hx0]
      rw [← seqCoordCLM_apply 1 x]; ring
    have hmem : ∀ x : SeqHilbert, seqCoordCLM 0 x = 1 → x + seqSingleCLM 1 1 ∈ C := fun x hx0 ↦ by
      change seqCoordCLM 0 (x + seqSingleCLM 1 1) = 1
      rw [map_add, hx0, seqCoordCLM_seqSingleCLM_ne (by decide)]; ring
    have hineq1 := hu_sol (u + seqSingleCLM 1 1) (hmem u hu0)
    have hineq2 := hw_sol (w + seqSingleCLM 1 1) (hmem w hw0)
    simp only [ψ, add_sub_cancel_left, zero_apply, Pi.zero_apply,
      add_zero, sub_zero, EReal.coe_zero, EReal.coe_nonneg] at hineq1 hineq2
    rw [htest u w hu0] at hineq1; rw [htest w u hw0] at hineq2; linarith
  have heq_sol : unparamCoupledVHISolSet C C A A J' J' γ₁ γ₁ ψ ψ 0 0 =
      coupledVariationalSolSet C C A A ψ ψ 0 0 := by
    ext p; simp [J', mem_unparamCoupledVHISolSet_iff, mem_coupledVariationalSolSet_iff,
      TauCeti.clarkeDirDeriv_zero_left]
  refine ⟨surjective_inclusionInDoubleDual_seqHilbert, not_finiteDimensional_seqHilbert, hC,
    isCompactOperator_seqProjCLM 0, isUnparamClarkeRegular_zero SeqHilbert,
    isProperConvexLSCOn_zero hC.1, ?_, ?_, hmono_var, ?_, ?_, ?_, hemp_var⟩
  · intro w v u
    have hcont : Continuous (A w) := by
      have heq : A w = fun x ↦
          (InnerProductSpace.toDualMap ℝ SeqHilbert).toContinuousLinearMap x -
            (seqCoordCLM 1 w + 1) •
              (InnerProductSpace.toDualMap ℝ SeqHilbert).toContinuousLinearMap (S₀ x) := by
        ext x; rfl
      rw [heq]; fun_prop
    exact limsup_nhdsGT_dual_segment_le_of_continuous A w hcont u v
  · intro w; simpa only [J', precomp_clarkeSubdiff_zero] using hmono_var w
  · intro wSeq uSeq w u v hw hu
    let fv : StrongDual ℝ SeqHilbert := InnerProductSpace.toDual ℝ SeqHilbert v
    let fSv : StrongDual ℝ SeqHilbert := InnerProductSpace.toDual ℝ SeqHilbert (S₀ v)
    have hval : ∀ w' u' : SeqHilbert, A w' v (v - u') =
        (fv v - fv u') - (seqCoordCLM 1 w' + 1) * (fSv v - fSv u') := fun w' u' ↦ by
      rw [hA_apply, inner_sub_right, inner_sub_right]; rfl
    have ht : Tendsto (fun n ↦ ((A (wSeq n) v (v - uSeq n) : ℝ) : EReal))
        atTop (𝓝 (A w v (v - u) : EReal)) := by
      refine continuous_coe_real_ereal.continuousAt.tendsto.comp ?_; simp only [hval]
      exact (tendsto_const_nhds.sub (tendsto_dual_of_tendsto_toWeakSpace fv hu)).sub
        (((tendsto_dual_of_tendsto_toWeakSpace (seqCoordCLM 1) hw).add tendsto_const_nhds).mul
          (tendsto_const_nhds.sub (tendsto_dual_of_tendsto_toWeakSpace fSv hu)))
    exact le_of_eq ht.limsup_eq
  · exact ⟨fun t _ ↦ 1 * t - 0, isCoercivityRate_linear_sub zero_lt_one 0,
      fun w u ↦ by simp only [J', TauCeti.clarkeDirDeriv_zero_left, sub_zero, hdiag]; nlinarith,
      fun w u ↦ by rw [hdiag]; nlinarith⟩
  · rw [heq_sol, hemp_var]

end CorollarySharpnessCounterexamples

end Papers.arxiv_2309_04597
