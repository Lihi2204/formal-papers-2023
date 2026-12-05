module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Cristina Câmara, André Guimarães,
   Jonathan R. Partington, "Paired operators and paired kernels", arXiv:2304.07252v2,
   https://arxiv.org/abs/2304.07252v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.Sarason
public import Papers.arxiv_2304_07252.Basic

import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness

/-!
# Brown–Halmos Type Theorems and Model-Space Multipliers for Paired Operators

Formalizes the algebraic product and commutativity theory (Brown–Halmos type theorems), pointwise
commutativity on orthogonal complements of model spaces $K_\theta^\perp$, and surjective
multipliers between model spaces $K_{\theta_1}$ and $K_{\theta_2}$ on $L^2(\mathbb{T})$ in Lean
with standard axioms, following Section 3 of M. C. Câmara, A. Guimarães, and J. R. Partington,
*Paired operators and paired kernels* (`arXiv:2304.07252`).

## Main declarations

- `Papers.«arxiv-2304.07252».pairedOp_comp_pairedOp_self_left`,
  `Papers.«arxiv-2304.07252».transposedPairedOp_comp_transposedPairedOp_self_right`
- `Papers.«arxiv-2304.07252».pairedOp_comp_pairedOp_eq_iff`,
  `Papers.«arxiv-2304.07252».transposedPairedOp_comp_transposedPairedOp_eq_iff`,
  `Papers.«arxiv-2304.07252».pairedOp_and_transposedPairedOp_comp_eq_iff`
- `Papers.«arxiv-2304.07252».commute_pairedOp_of_mem`,
  `Papers.«arxiv-2304.07252».commute_transposedPairedOp_of_mem`,
  `Papers.«arxiv-2304.07252».pairedOp_comp_sub_comm`,
  `Papers.«arxiv-2304.07252».commute_pairedOp_iff`,
  `Papers.«arxiv-2304.07252».multiplicationOperator_comp_pairedOp_eq_iff`
- `Papers.«arxiv-2304.07252».multiplicationOperator_pairedOp_comm_tfae`,
  `Papers.«arxiv-2304.07252».multiplicationOperator_pairedOp_eq_iff_mem_hankelKerSum`
- `Papers.«arxiv-2304.07252».ambientModelSpace`,
  `Papers.«arxiv-2304.07252».mem_ambientModelSpace_orthogonal_iff`,
  `Papers.«arxiv-2304.07252».hardyProj_and_cohardyProj_mul_of_mem_ambientModelSpace_orthogonal`,
  `Papers.«arxiv-2304.07252».multiplicationOperator_pairedOp_of_mem_ambientModelSpace_orthogonal`,
  `Papers.«arxiv-2304.07252».exists_ambientModelSpace_orthogonal_comm_witness`
- `Papers.«arxiv-2304.07252».surjective_modelSpace_multiplier_forward`,
  `Papers.«arxiv-2304.07252».mapsTo_ambientModelSpace_of_eq_mul_star`,
  `Papers.«arxiv-2304.07252».image_ambientModelSpace_eq_iff_of_isUnit`,
  `Papers.«arxiv-2304.07252».multiplicationOperator_pairedOp_of_surjective_modelSpace_multiplier`,
  `Papers.«arxiv-2304.07252».exists_crofoot_surjective_modelSpace_multiplier_witness`,
  `Papers.«arxiv-2304.07252».exists_counterexample_surjective_modelSpace_multiplier_converse`,
  `Papers.«arxiv-2304.07252».exists_counterexample_surjective_modelSpace_multiplier_bot`,
  `Papers.«arxiv-2304.07252».not_surjective_modelSpace_multiplier_converse`,
  `Papers.«arxiv-2304.07252».not_surjective_modelSpace_multiplier_forward_of_bot`

## Source correspondence

- Section 3, degenerate product remarks (`main.tex` lines 301–310, `\label{eq:n3.1}`,
  `\label{eq:n3.2}`): `pairedOp_comp_pairedOp_self_left`,
  `transposedPairedOp_comp_transposedPairedOp_self_right`.
- Proposition 3.1 (`\label{prop:n4.1}`, `\label{eq:n3.4}`, lines 313–341):
  `pairedOp_comp_pairedOp_eq_iff`, `transposedPairedOp_comp_transposedPairedOp_eq_iff`,
  `pairedOp_and_transposedPairedOp_comp_eq_iff`.
- Commutativity remarks (lines 343–346): `commute_pairedOp_of_mem`,
  `commute_transposedPairedOp_of_mem`.
- Proposition 3.2 (`\label{prop:A2}`, lines 349–365): `pairedOp_comp_sub_comm`,
  `commute_pairedOp_iff`.
- Corollary 3.3 (`\label{cor:A3}`, lines 367–380): `multiplicationOperator_comp_pairedOp_eq_iff`.
- Proposition 3.4 (`\label{prop:A4}`, lines 384–413): `multiplicationOperator_pairedOp_comm_tfae`,
  `multiplicationOperator_pairedOp_eq_iff_mem_hankelKerSum`,
  `multiplicationOperator_pairedOp_eq_iff_hardyProj_mul_eq`,
  `multiplicationOperator_pairedOp_eq_iff_cohardyProj_mul_eq`.
- Proposition 3.5 (`\label{prop:13apr3.5}`, lines 418–435): `ambientModelSpace`,
  `mem_ambientModelSpace_orthogonal_iff`,
  `hardyProj_and_cohardyProj_mul_of_mem_ambientModelSpace_orthogonal`,
  `multiplicationOperator_pairedOp_of_mem_ambientModelSpace_orthogonal`,
  `exists_ambientModelSpace_orthogonal_comm_witness`.
- Remark 3.6 (lines 437–445): `surjective_modelSpace_multiplier_forward`,
  `mapsTo_ambientModelSpace_of_eq_mul_star`, `image_ambientModelSpace_eq_iff_of_isUnit`,
  `multiplicationOperator_pairedOp_of_surjective_modelSpace_multiplier`,
  `exists_crofoot_surjective_modelSpace_multiplier_witness`,
  `exists_counterexample_surjective_modelSpace_multiplier_converse`,
  `exists_counterexample_surjective_modelSpace_multiplier_bot`,
  `not_surjective_modelSpace_multiplier_converse`,
  `not_surjective_modelSpace_multiplier_forward_of_bot`.
  (Remark 3.6 states $w K_{\theta_1} = K_{\theta_2} \iff w \in H^\infty \land
  \exists |\gamma| = 1,\, w = \gamma \theta_2 \overline{\theta_1} \bar w$ without repeating
  $K_{\theta_1} \ne \{0\}$ for the forward implication or $w \in (H^\infty)^\times$ for the
  converse; both directions are formalized in sharp form alongside compiling counterexamples, see
  `README.md#formalization-notes`.)
-/

public section
noncomputable section

open MeasureTheory Metric Submodule
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2304_07252

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

/-! ### Private Hankel, inner-multiplier, and operator cancellation helpers -/

private lemma comp_eq_zero_iff_of_ae_ne_zero {c : CircleLinf}
    (hc : ∀ᵐ t ∂μT, c t ≠ 0) (T : CircleL2 →L[ℂ] CircleL2) :
    Lp.multiplicationOperator c ∘L T = 0 ↔ T = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, ContinuousLinearMap.comp_zero]⟩
  ext f : 1
  have hf := DFunLike.congr_fun h f
  rw [ContinuousLinearMap.comp_apply, zero_apply] at hf
  exact (multiplicationOperator_eq_zero_iff_of_ae_ne_zero hc (T f)).mp hf

private lemma ambientDualHankel_sub_ambientHankel_eq_zero_iff (a' b' : CircleLinf) :
    ambientDualHankel b' - ambientHankel a' = 0 ↔
      a' ∈ TauCeti.hardyMultiplierAlgebra ∧ b' ∈ coanalyticMultiplierAlgebra := by
  rw [← ambientHankel_eq_zero_iff, ← ambientDualHankel_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun ⟨ha', hb'⟩ ↦ by rw [ha', hb', sub_zero]⟩
  have heq : ambientDualHankel b' = ambientHankel a' := sub_eq_zero.mp h
  have hb0 : ambientDualHankel b' = 0 := by
    ext f : 1
    have hf := DFunLike.congr_fun heq f
    have hpos : ambientDualHankel b' f ∈ TauCeti.hardySubmodule := by
      rw [ambientDualHankel_apply]; exact hardyProj_mem _
    have hneg : ambientDualHankel b' f ∈ TauCeti.hardySubmoduleᗮ := by
      rw [hf, ambientHankel_apply]; exact cohardyProj_mem _
    exact eq_zero_of_mem_hardySubmodule_of_mem_orthogonal hpos hneg
  exact ⟨heq.symm.trans hb0, hb0⟩

private lemma ambientHankel_sub_ambientDualHankel_eq_zero_iff (a' b' : CircleLinf) :
    ambientHankel a' - ambientDualHankel b' = 0 ↔
      a' ∈ TauCeti.hardyMultiplierAlgebra ∧ b' ∈ coanalyticMultiplierAlgebra := by
  rw [← neg_eq_zero, neg_sub, ambientDualHankel_sub_ambientHankel_eq_zero_iff]

private lemma star_mul_self_of_isInnerMultiplier {θ : CircleLinf}
    (hθ : TauCeti.IsInnerMultiplier θ) : star θ * θ = 1 := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_mul (star θ) θ, Lp.coeFn_star θ, hθ.ae_norm_eq_one,
    Lp.coeFn_one (E := ℂ) (μ := μT)] with t hmul hstar hnorm hone
  rw [hmul, Pi.mul_apply, hstar, Pi.star_apply, hone, Pi.one_apply, mul_comm,
    RCLike.star_def, RCLike.mul_conj, hnorm]
  norm_num

/-! ### Section 3: Brown–Halmos type product and commutativity theorems -/

/-- When the left paired operator is diagonal ($a = b$), composition on the left multiplies both
symbols of $S_{a', b'}$ by $a$. -/
theorem pairedOp_comp_pairedOp_self_left (a a' b' : CircleLinf) :
    pairedOp a a ∘L pairedOp a' b' = pairedOp (a * a') (a * b') := by
  rw [pairedOp_comp_pairedOp, sub_self, Lp.multiplicationOperator_zero,
    ContinuousLinearMap.zero_comp, add_zero]

/-- When the right transposed paired operator is diagonal ($a' = b'$), composition on the right
multiplies both symbols of $\Sigma_{a, b}$ by $a'$. -/
theorem transposedPairedOp_comp_transposedPairedOp_self_right (a b a' : CircleLinf) :
    transposedPairedOp a b ∘L transposedPairedOp a' a' =
      transposedPairedOp (a * a') (b * a') := by
  rw [transposedPairedOp_comp_transposedPairedOp, sub_self, Lp.multiplicationOperator_zero,
    ContinuousLinearMap.comp_zero, add_zero]

/-- Multiplicativity $S_{a,b} S_{a',b'} = S_{a a', b b'}$ under the weaker condition that $a - b$
is nonzero almost everywhere on $\mathbb{T}$. -/
theorem pairedOp_comp_pairedOp_eq_iff_of_ae_sub_ne_zero {a b a' b' : CircleLinf}
    (hab : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), (a - b) t ≠ 0) :
    pairedOp a b ∘L pairedOp a' b' = pairedOp (a * a') (b * b') ↔
      a' ∈ TauCeti.hardyMultiplierAlgebra ∧ b' ∈ coanalyticMultiplierAlgebra := by
  rw [pairedOp_comp_pairedOp, add_eq_left, comp_eq_zero_iff_of_ae_ne_zero hab,
    ambientDualHankel_sub_ambientHankel_eq_zero_iff]

/-- **Brown–Halmos product theorem for paired operators.** When $\{a, b\}$ is nondegenerate,
$S_{a,b} S_{a',b'} = S_{a a', b b'}$ holds if and only if $a' \in H^\infty(\mathbb{T})$ and
$b' \in \overline{H^\infty(\mathbb{T})}$. -/
theorem pairedOp_comp_pairedOp_eq_iff {a b a' b' : CircleLinf}
    (hab : IsNondegeneratePair a b) :
    pairedOp a b ∘L pairedOp a' b' = pairedOp (a * a') (b * b') ↔
      a' ∈ TauCeti.hardyMultiplierAlgebra ∧ b' ∈ coanalyticMultiplierAlgebra :=
  pairedOp_comp_pairedOp_eq_iff_of_ae_sub_ne_zero hab.ae_sub_ne_zero

/-- **Brown–Halmos product theorem for transposed paired operators.** When $\{a', b'\}$ is
nondegenerate, $\Sigma_{a,b} \Sigma_{a',b'} = \Sigma_{a a', b b'}$ holds if and only if
$a \in \overline{H^\infty(\mathbb{T})}$ and $b \in H^\infty(\mathbb{T})$. -/
theorem transposedPairedOp_comp_transposedPairedOp_eq_iff {a b a' b' : CircleLinf}
    (ha'b' : IsNondegeneratePair a' b') :
    transposedPairedOp a b ∘L transposedPairedOp a' b' =
      transposedPairedOp (a * a') (b * b') ↔
      a ∈ coanalyticMultiplierAlgebra ∧ b ∈ TauCeti.hardyMultiplierAlgebra := by
  rw [← ContinuousLinearMap.adjoint.injective.eq_iff, ContinuousLinearMap.adjoint_comp,
    adjoint_transposedPairedOp, adjoint_transposedPairedOp, adjoint_transposedPairedOp,
    star_mul, star_mul, pairedOp_comp_pairedOp_eq_iff ha'b'.star,
    star_mem_hardyMultiplierAlgebra_iff, star_mem_coanalyticMultiplierAlgebra_iff]

/-- Combined Brown–Halmos product characterizations for $S_{a,b} S_{a',b'}$ and
$\Sigma_{a,b} \Sigma_{a',b'}$ when both $\{a, b\}$ and $\{a', b'\}$ are nondegenerate. -/
theorem pairedOp_and_transposedPairedOp_comp_eq_iff {a b a' b' : CircleLinf}
    (hab : IsNondegeneratePair a b) (ha'b' : IsNondegeneratePair a' b') :
    (pairedOp a b ∘L pairedOp a' b' = pairedOp (a * a') (b * b') ↔
      a' ∈ TauCeti.hardyMultiplierAlgebra ∧ b' ∈ coanalyticMultiplierAlgebra) ∧
    (transposedPairedOp a b ∘L transposedPairedOp a' b' =
      transposedPairedOp (a * a') (b * b') ↔
      a ∈ coanalyticMultiplierAlgebra ∧ b ∈ TauCeti.hardyMultiplierAlgebra) :=
  ⟨pairedOp_comp_pairedOp_eq_iff hab, transposedPairedOp_comp_transposedPairedOp_eq_iff ha'b'⟩

/-- Two paired operators $S_{a,b}$ and $S_{a',b'}$ commute whenever $a, a' \in H^\infty(\mathbb{T})$
and $b, b' \in \overline{H^\infty(\mathbb{T})}$. -/
theorem commute_pairedOp_of_mem {a b a' b' : CircleLinf}
    (ha : a ∈ TauCeti.hardyMultiplierAlgebra) (ha' : a' ∈ TauCeti.hardyMultiplierAlgebra)
    (hb : b ∈ coanalyticMultiplierAlgebra) (hb' : b' ∈ coanalyticMultiplierAlgebra) :
    Commute (pairedOp a b) (pairedOp a' b') := by
  change pairedOp a b ∘L pairedOp a' b' = pairedOp a' b' ∘L pairedOp a b
  simp only [pairedOp_comp_pairedOp,
    (ambientHankel_eq_zero_iff a').mpr ha', (ambientDualHankel_eq_zero_iff b').mpr hb',
    (ambientHankel_eq_zero_iff a).mpr ha, (ambientDualHankel_eq_zero_iff b).mpr hb,
    sub_self, ContinuousLinearMap.comp_zero, add_zero, mul_comm a a', mul_comm b b']

/-- Two transposed paired operators $\Sigma_{a,b}$ and $\Sigma_{a',b'}$ commute whenever
$a, a' \in \overline{H^\infty(\mathbb{T})}$ and $b, b' \in H^\infty(\mathbb{T})$. -/
theorem commute_transposedPairedOp_of_mem {a b a' b' : CircleLinf}
    (ha : a ∈ coanalyticMultiplierAlgebra) (ha' : a' ∈ coanalyticMultiplierAlgebra)
    (hb : b ∈ TauCeti.hardyMultiplierAlgebra) (hb' : b' ∈ TauCeti.hardyMultiplierAlgebra) :
    Commute (transposedPairedOp a b) (transposedPairedOp a' b') := by
  change transposedPairedOp a b ∘L transposedPairedOp a' b' =
    transposedPairedOp a' b' ∘L transposedPairedOp a b
  simp only [transposedPairedOp_comp_transposedPairedOp,
    (ambientHankel_eq_zero_iff b).mpr hb, (ambientDualHankel_eq_zero_iff a).mpr ha,
    (ambientHankel_eq_zero_iff b').mpr hb', (ambientDualHankel_eq_zero_iff a').mpr ha',
    sub_self, ContinuousLinearMap.zero_comp, add_zero, mul_comm a a', mul_comm b b']

/-- Exact commutator formula expressing $S_{a,b} S_{a',b'} - S_{a',b'} S_{a,b}$ in terms of
multiplication by $a - b$ and $a' - b'$ against ambient Hankel differences. -/
theorem pairedOp_comp_sub_comm (a b a' b' : CircleLinf) :
    pairedOp a b ∘L pairedOp a' b' - pairedOp a' b' ∘L pairedOp a b =
      -(Lp.multiplicationOperator (a - b) ∘L (ambientHankel a' - ambientDualHankel b')) -
        Lp.multiplicationOperator (a' - b') ∘L (ambientDualHankel b - ambientHankel a) := by
  rw [pairedOp_comp_pairedOp, pairedOp_comp_pairedOp, mul_comm a' a, mul_comm b' b]
  have hneg : Lp.multiplicationOperator (a - b) ∘L (ambientDualHankel b' - ambientHankel a') =
      -(Lp.multiplicationOperator (a - b) ∘L (ambientHankel a' - ambientDualHankel b')) := by
    rw [← ContinuousLinearMap.comp_neg, neg_sub]
  rw [hneg]
  abel

/-- Two paired operators $S_{a,b}$ and $S_{a',b'}$ commute if and only if
$M_{a - b} (H_{a'} - \tilde H_{b'}) = M_{a' - b'} (H_a - \tilde H_b)$. -/
theorem commute_pairedOp_iff (a b a' b' : CircleLinf) :
    pairedOp a b ∘L pairedOp a' b' = pairedOp a' b' ∘L pairedOp a b ↔
      Lp.multiplicationOperator (a - b) ∘L (ambientHankel a' - ambientDualHankel b') =
        Lp.multiplicationOperator (a' - b') ∘L (ambientHankel a - ambientDualHankel b) := by
  rw [← sub_eq_zero, pairedOp_comp_sub_comm]
  have hneg : Lp.multiplicationOperator (a' - b') ∘L (ambientDualHankel b - ambientHankel a) =
      -(Lp.multiplicationOperator (a' - b') ∘L (ambientHankel a - ambientDualHankel b)) := by
    rw [← ContinuousLinearMap.comp_neg, neg_sub]
  rw [hneg, sub_neg_eq_add, neg_add_eq_zero]

/-- `Commute` formulation of `commute_pairedOp_iff`. -/
theorem commute_pairedOp_iff_commute (a b a' b' : CircleLinf) :
    Commute (pairedOp a b) (pairedOp a' b') ↔
      Lp.multiplicationOperator (a - b) ∘L (ambientHankel a' - ambientDualHankel b') =
        Lp.multiplicationOperator (a' - b') ∘L (ambientHankel a - ambientDualHankel b) :=
  commute_pairedOp_iff a b a' b'

/-- For a nondegenerate pair $\{a, b\}$, multiplication by $\eta \in L^\infty(\mathbb{T})$ commutes
with $S_{a,b}$ if and only if $\eta$ is a constant symbol. -/
theorem multiplicationOperator_comp_pairedOp_eq_iff (η : CircleLinf) {a b : CircleLinf}
    (hab : IsNondegeneratePair a b) :
    Lp.multiplicationOperator η ∘L pairedOp a b = pairedOp a b ∘L Lp.multiplicationOperator η ↔
      ∃ c : ℂ, η = algebraMap ℂ CircleLinf c := by
  rw [← pairedOp_self η, commute_pairedOp_iff, sub_self, Lp.multiplicationOperator_zero,
    ContinuousLinearMap.zero_comp, eq_comm, comp_eq_zero_iff_of_ae_ne_zero hab.ae_sub_ne_zero,
    ambientHankel_sub_ambientDualHankel_eq_zero_iff,
    mem_hardyMultiplierAlgebra_and_coanalyticMultiplierAlgebra_iff]

/-! ### Pointwise commutation of $M_\eta$ and $S_{a,b}$ at a vector $f \in L^2(\mathbb{T})$ -/

private lemma multiplicationOperator_pairedOp_sub_apply (η a b : CircleLinf) (f : CircleL2) :
    Lp.multiplicationOperator η (pairedOp a b f) - pairedOp a b (Lp.multiplicationOperator η f) =
      Lp.multiplicationOperator (a - b) (ambientHankel η f - ambientDualHankel η f) := by
  have h := DFunLike.congr_fun (pairedOp_comp_sub_comm η η a b) f
  rw [pairedOp_self, sub_self, Lp.multiplicationOperator_zero, ContinuousLinearMap.zero_comp,
    neg_zero, zero_sub] at h
  simp only [sub_apply, ContinuousLinearMap.comp_apply, neg_apply] at h
  rw [h, ← map_neg, neg_sub]

/-- For a nondegenerate pair $\{a, b\}$, $\eta S_{a,b} f = S_{a,b}(\eta f)$ holds if and only if
$f \in \ker H_\eta \oplus \ker \tilde H_\eta$. -/
theorem multiplicationOperator_pairedOp_eq_iff_mem_hankelKerSum (η : CircleLinf)
    {a b : CircleLinf} (hab : IsNondegeneratePair a b) (f : CircleL2) :
    Lp.multiplicationOperator η (pairedOp a b f) = pairedOp a b (Lp.multiplicationOperator η f) ↔
      f ∈ hankelKerSum η := by
  rw [← sub_eq_zero, multiplicationOperator_pairedOp_sub_apply,
    multiplicationOperator_eq_zero_iff_of_ae_ne_zero hab.ae_sub_ne_zero, sub_eq_zero,
    ambientHankel_apply_eq_ambientDualHankel_apply_iff]

/-- Pointwise identity $\eta P^+ f = P^+(\eta f)$ is equivalent to
$\eta P^- f = P^-(\eta f)$ for every $\eta \in L^\infty(\mathbb{T})$ and $f \in L^2(\mathbb{T})$. -/
theorem multiplicationOperator_hardyProj_eq_iff_cohardyProj_eq (η : CircleLinf) (f : CircleL2) :
    Lp.multiplicationOperator η (hardyProj f) = hardyProj (Lp.multiplicationOperator η f) ↔
      Lp.multiplicationOperator η (cohardyProj f) =
        cohardyProj (Lp.multiplicationOperator η f) := by
  have hsum : Lp.multiplicationOperator η (hardyProj f) +
      Lp.multiplicationOperator η (cohardyProj f) =
      hardyProj (Lp.multiplicationOperator η f) +
        cohardyProj (Lp.multiplicationOperator η f) := by
    rw [← map_add, hardyProj_apply_add_cohardyProj_apply, hardyProj_apply_add_cohardyProj_apply]
  refine ⟨fun h ↦ add_left_cancel (by rwa [h] at hsum),
    fun h ↦ add_right_cancel (by rwa [h] at hsum)⟩

/-- Membership $f \in \ker H_\eta \oplus \ker \tilde H_\eta$ holds if and only if
$\eta P^+ f = P^+(\eta f)$. -/
theorem mem_hankelKerSum_iff_hardyProj_mul_eq (η : CircleLinf) (f : CircleL2) :
    f ∈ hankelKerSum η ↔
      Lp.multiplicationOperator η (hardyProj f) = hardyProj (Lp.multiplicationOperator η f) := by
  rw [mem_hankelKerSum_iff_mem_submodules]
  constructor
  · rintro ⟨hpos, hneg⟩
    conv_rhs => rw [← hardyProj_apply_add_cohardyProj_apply f, map_add]
    exact (hardyProj_add_eq_left hpos hneg).symm
  · intro hpos_eq
    have hneg_eq := (multiplicationOperator_hardyProj_eq_iff_cohardyProj_eq η f).mp hpos_eq
    exact ⟨hpos_eq ▸ hardyProj_mem _, hneg_eq ▸ cohardyProj_mem _⟩

/-- Membership $f \in \ker H_\eta \oplus \ker \tilde H_\eta$ holds if and only if
$\eta P^- f = P^-(\eta f)$. -/
theorem mem_hankelKerSum_iff_cohardyProj_mul_eq (η : CircleLinf) (f : CircleL2) :
    f ∈ hankelKerSum η ↔
      Lp.multiplicationOperator η (cohardyProj f) =
        cohardyProj (Lp.multiplicationOperator η f) := by
  rw [mem_hankelKerSum_iff_hardyProj_mul_eq,
    multiplicationOperator_hardyProj_eq_iff_cohardyProj_eq]

/-- For nondegenerate $\{a, b\}$, $\eta S_{a,b} f = S_{a,b}(\eta f)$ holds if and only if
$\eta P^+ f = P^+(\eta f)$. -/
theorem multiplicationOperator_pairedOp_eq_iff_hardyProj_mul_eq (η : CircleLinf)
    {a b : CircleLinf} (hab : IsNondegeneratePair a b) (f : CircleL2) :
    Lp.multiplicationOperator η (pairedOp a b f) = pairedOp a b (Lp.multiplicationOperator η f) ↔
      Lp.multiplicationOperator η (hardyProj f) = hardyProj (Lp.multiplicationOperator η f) := by
  rw [multiplicationOperator_pairedOp_eq_iff_mem_hankelKerSum η hab f,
    mem_hankelKerSum_iff_hardyProj_mul_eq]

/-- For nondegenerate $\{a, b\}$, $\eta S_{a,b} f = S_{a,b}(\eta f)$ holds if and only if
$\eta P^- f = P^-(\eta f)$. -/
theorem multiplicationOperator_pairedOp_eq_iff_cohardyProj_mul_eq (η : CircleLinf)
    {a b : CircleLinf} (hab : IsNondegeneratePair a b) (f : CircleL2) :
    Lp.multiplicationOperator η (pairedOp a b f) = pairedOp a b (Lp.multiplicationOperator η f) ↔
      Lp.multiplicationOperator η (cohardyProj f) =
        cohardyProj (Lp.multiplicationOperator η f) := by
  rw [multiplicationOperator_pairedOp_eq_iff_mem_hankelKerSum η hab f,
    mem_hankelKerSum_iff_cohardyProj_mul_eq]

/-- Five-way equivalence characterizing vectors $f \in L^2(\mathbb{T})$ at which multiplication by
$\eta \in L^\infty(\mathbb{T})$ commutes with a nondegenerate paired operator $S_{a,b}$. -/
theorem multiplicationOperator_pairedOp_comm_tfae (η : CircleLinf) {a b : CircleLinf}
    (hab : IsNondegeneratePair a b) (f : CircleL2) :
    List.TFAE
      [Lp.multiplicationOperator η (pairedOp a b f) =
          pairedOp a b (Lp.multiplicationOperator η f),
        f ∈ hankelKerSum η,
        Lp.multiplicationOperator η (hardyProj f) ∈ TauCeti.hardySubmodule ∧
          Lp.multiplicationOperator η (cohardyProj f) ∈ TauCeti.hardySubmoduleᗮ,
        Lp.multiplicationOperator η (hardyProj f) = hardyProj (Lp.multiplicationOperator η f),
        Lp.multiplicationOperator η (cohardyProj f) =
          cohardyProj (Lp.multiplicationOperator η f)] := by
  tfae_have 1 ↔ 2 := multiplicationOperator_pairedOp_eq_iff_mem_hankelKerSum η hab f
  tfae_have 2 ↔ 3 := mem_hankelKerSum_iff_mem_submodules η f
  tfae_have 2 ↔ 4 := mem_hankelKerSum_iff_hardyProj_mul_eq η f
  tfae_have 4 ↔ 5 := multiplicationOperator_hardyProj_eq_iff_cohardyProj_eq η f
  tfae_finish

/-! ### Ambient model spaces $K_\theta \subseteq L^2(\mathbb{T})$ and orthogonal complements -/

/-- Ambient embedding of the model space $K_\theta = H^2(\mathbb{T}) \ominus \theta H^2(\mathbb{T})$
as a subspace of $L^2(\mathbb{T})$. -/
def ambientModelSpace (θ : CircleLinf) : Submodule ℂ CircleL2 :=
  (TauCeti.innerModelSpace θ).map TauCeti.hardySubmodule.subtypeL.toLinearMap

/-- Explicit definition of `ambientModelSpace`. -/
theorem ambientModelSpace_def (θ : CircleLinf) :
    ambientModelSpace θ =
      (TauCeti.innerModelSpace θ).map TauCeti.hardySubmodule.subtypeL.toLinearMap := by rfl

@[simp, grind =] theorem mem_ambientModelSpace_iff (θ : CircleLinf) (f : CircleL2) :
    f ∈ ambientModelSpace θ ↔ ∃ g ∈ TauCeti.innerModelSpace θ, (g : CircleL2) = f := by
  simp only [ambientModelSpace_def, Submodule.mem_map, ContinuousLinearMap.coe_coe,
    Submodule.subtypeL_apply]

/-- Every ambient model space $K_\theta$ is contained in $H^2(\mathbb{T})$. -/
theorem ambientModelSpace_le_hardySubmodule (θ : CircleLinf) :
    ambientModelSpace θ ≤ TauCeti.hardySubmodule := by
  rintro _ ⟨g, -, rfl⟩
  exact g.property

/-- For an inner multiplier $\theta$, the orthogonal complement $K_\theta^\perp$ in
$L^2(\mathbb{T})$ decomposes as $\overline{H^2_0(\mathbb{T})} \oplus \theta H^2(\mathbb{T})$. -/
theorem mem_ambientModelSpace_orthogonal_iff {θ : CircleLinf}
    (hθ : TauCeti.IsInnerMultiplier θ) (f : CircleL2) :
    f ∈ (ambientModelSpace θ)ᗮ ↔
      ∃ (f_neg : CircleL2) (f_pos : TauCeti.HardySpace),
        f_neg ∈ TauCeti.hardySubmoduleᗮ ∧
          f = f_neg + (TauCeti.toeplitz θ f_pos : CircleL2) := by
  constructor
  · intro hf
    set g : TauCeti.HardySpace := TauCeti.hardySubmodule.orthogonalProjectionOnto f
    have hg_orth : g ∈ (TauCeti.innerModelSpace θ)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro k hk
      have hkf : ⟪(k : CircleL2), f⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ _).mp hf (k : CircleL2) ⟨k, hk, rfl⟩
      rw [← hardyProj_apply_add_cohardyProj_apply f, inner_add_right,
        TauCeti.hardySubmodule.inner_right_of_mem_orthogonal k.property (cohardyProj_mem f),
        add_zero, hardyProj_def, ← Submodule.coe_orthogonalProjectionOnto_apply] at hkf
      exact hkf
    let R : Submodule ℂ TauCeti.HardySpace := LinearMap.range (TauCeti.toeplitz θ).toLinearMap
    have hR_comp : CompleteSpace R :=
      (TauCeti.isClosed_range_toeplitz_of_isInnerMultiplier hθ).completeSpace_coe
    rw [TauCeti.innerModelSpace_def, Submodule.orthogonal_orthogonal R] at hg_orth
    obtain ⟨f_pos, hf_pos⟩ := hg_orth
    change TauCeti.toeplitz θ f_pos = g at hf_pos
    refine ⟨cohardyProj f, f_pos, cohardyProj_mem f, ?_⟩
    rw [hf_pos, add_comm, Submodule.coe_orthogonalProjectionOnto_apply, ← hardyProj_def,
      hardyProj_apply_add_cohardyProj_apply]
  · rintro ⟨f_neg, f_pos, hf_neg, rfl⟩
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨k, hk, rfl⟩
    change ⟪(k : CircleL2), f_neg + (TauCeti.toeplitz θ f_pos : CircleL2)⟫_ℂ = 0
    rw [inner_add_right, TauCeti.hardySubmodule.inner_right_of_mem_orthogonal k.property hf_neg,
      zero_add]
    rw [SetLike.mem_coe, TauCeti.innerModelSpace_def, Submodule.mem_orthogonal] at hk
    have hmem : ⟪TauCeti.toeplitz θ f_pos, k⟫_ℂ = 0 := hk _ ⟨f_pos, rfl⟩
    exact inner_eq_zero_symm.mp hmem

/-- If $\theta$ and $\alpha$ are inner multipliers, $h \in H^\infty(\mathbb{T})$, and
$\eta = \alpha \bar\theta h \in \overline{H^\infty(\mathbb{T})}$, then multiplication by $\eta$
commutes with both $P^+$ and $P^-$ at every $f \in K_\theta^\perp \subseteq L^2(\mathbb{T})$. -/
theorem hardyProj_and_cohardyProj_mul_of_mem_ambientModelSpace_orthogonal
    {θ α h η : CircleLinf} (hθ : TauCeti.IsInnerMultiplier θ)
    (hα : TauCeti.IsInnerMultiplier α) (hh : h ∈ TauCeti.hardyMultiplierAlgebra)
    (hη : η ∈ coanalyticMultiplierAlgebra) (hη_eq : η = α * star θ * h)
    {f : CircleL2} (hf : f ∈ (ambientModelSpace θ)ᗮ) :
    hardyProj (Lp.multiplicationOperator η f) = Lp.multiplicationOperator η (hardyProj f) ∧
      cohardyProj (Lp.multiplicationOperator η f) =
        Lp.multiplicationOperator η (cohardyProj f) := by
  obtain ⟨f_neg, f_pos, hf_neg, hf_eq⟩ := (mem_ambientModelSpace_orthogonal_iff hθ f).mp hf
  have hpos_coe : (TauCeti.toeplitz θ f_pos : CircleL2) =
      Lp.multiplicationOperator θ (f_pos : CircleL2) :=
    TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ.mem_hardyMultiplierAlgebra f_pos
  have hPpos : hardyProj f = Lp.multiplicationOperator θ (f_pos : CircleL2) := by
    rw [hf_eq, add_comm, ← hpos_coe]
    exact hardyProj_add_eq_left (TauCeti.toeplitz θ f_pos).property hf_neg
  have hPneg : cohardyProj f = f_neg := by
    rw [hf_eq, add_comm]
    exact cohardyProj_add_eq_right (TauCeti.toeplitz θ f_pos).property hf_neg
  have hηθ : η * θ = α * h := by
    calc η * θ = (α * star θ * h) * θ := by rw [hη_eq]
      _ = (α * h) * (star θ * θ) := by ring
      _ = α * h := by rw [star_mul_self_of_isInnerMultiplier hθ, mul_one]
  have hmul_pos : Lp.multiplicationOperator η (hardyProj f) ∈ TauCeti.hardySubmodule := by
    rw [hPpos, ← ContinuousLinearMap.comp_apply,
      Lp.multiplicationOperator_comp_multiplicationOperator, hηθ]
    exact multiplicationOperator_mem_hardySubmodule
      (TauCeti.hardyMultiplierAlgebra.mul_mem hα.mem_hardyMultiplierAlgebra hh) f_pos.property
  have hmul_neg : Lp.multiplicationOperator η (cohardyProj f) ∈ TauCeti.hardySubmoduleᗮ := by
    rw [hPneg]
    exact multiplicationOperator_mem_hardySubmodule_orthogonal hη hf_neg
  have hf_mem : f ∈ hankelKerSum η :=
    (mem_hankelKerSum_iff_mem_submodules η f).mpr ⟨hmul_pos, hmul_neg⟩
  exact ⟨((mem_hankelKerSum_iff_hardyProj_mul_eq η f).mp hf_mem).symm,
    ((mem_hankelKerSum_iff_cohardyProj_mul_eq η f).mp hf_mem).symm⟩

/-- Under the hypotheses of `hardyProj_and_cohardyProj_mul_of_mem_ambientModelSpace_orthogonal`,
multiplication by $\eta$ commutes with every paired operator $S_{a,b}$ at $f \in K_\theta^\perp$. -/
theorem multiplicationOperator_pairedOp_of_mem_ambientModelSpace_orthogonal
    (a b : CircleLinf) {θ α h η : CircleLinf} (hθ : TauCeti.IsInnerMultiplier θ)
    (hα : TauCeti.IsInnerMultiplier α) (hh : h ∈ TauCeti.hardyMultiplierAlgebra)
    (hη : η ∈ coanalyticMultiplierAlgebra) (hη_eq : η = α * star θ * h)
    {f : CircleL2} (hf : f ∈ (ambientModelSpace θ)ᗮ) :
    Lp.multiplicationOperator η (pairedOp a b f) =
      pairedOp a b (Lp.multiplicationOperator η f) := by
  obtain ⟨hpos, hneg⟩ :=
    hardyProj_and_cohardyProj_mul_of_mem_ambientModelSpace_orthogonal hθ hα hh hη hη_eq hf
  have hca := DFunLike.congr_fun (Lp.commute_multiplicationOperator (E := ℂ) η a) (hardyProj f)
  have hcb := DFunLike.congr_fun (Lp.commute_multiplicationOperator (E := ℂ) η b) (cohardyProj f)
  simp only [mul_apply_eq_comp] at hca hcb
  rw [pairedOp_apply, pairedOp_apply, map_add, hpos, hneg, hca, hcb]

/-- Intended-domain non-vacuity witness with non-constant inner $\theta = z^2$, $\alpha = z$,
$h = 1$, $\eta = \bar z$, and $f = e_{-1} + e_2 \in K_{z^2}^\perp$ having nonzero $H^2$ and
$\overline{H^2_0}$ projections. -/
theorem exists_ambientModelSpace_orthogonal_comm_witness :
    let θ := circleZ ^ 2
    let α := circleZ
    let h : CircleLinf := 1
    let η := circleZBar
    TauCeti.IsInnerMultiplier θ ∧
      ambientModelSpace θ ≠ ⊥ ∧
      TauCeti.IsInnerMultiplier α ∧
      h ∈ TauCeti.hardyMultiplierAlgebra ∧
      η ∈ coanalyticMultiplierAlgebra ∧
      η = α * star θ * h ∧
      ∃ f ∈ (ambientModelSpace θ)ᗮ,
        f ≠ 0 ∧ hardyProj f ≠ 0 ∧ cohardyProj f ≠ 0 ∧
        hardyProj (Lp.multiplicationOperator η f) = Lp.multiplicationOperator η (hardyProj f) ∧
        cohardyProj (Lp.multiplicationOperator η f) =
          Lp.multiplicationOperator η (cohardyProj f) := by
  have hα : TauCeti.IsInnerMultiplier circleZ := by
    rw [circleZ_def]; exact_mod_cast TauCeti.isInnerMultiplier_fourierLp_natCast 1
  have hθ : TauCeti.IsInnerMultiplier (circleZ ^ 2) := by
    rw [sq]; exact hα.mul hα
  have hh : (1 : CircleLinf) ∈ TauCeti.hardyMultiplierAlgebra :=
    TauCeti.hardyMultiplierAlgebra.one_mem
  have hη : circleZBar ∈ coanalyticMultiplierAlgebra := circleZBar_mem_coanalyticMultiplierAlgebra
  have hη_eq : circleZBar = circleZ * star (circleZ ^ 2) * 1 := by
    rw [mul_one, star_pow, star_circleZ, sq, ← mul_assoc, circleZ_mul_circleZBar, one_mul]
  have he0_mem : fourierBasis (T := 1) 0 ∈ ambientModelSpace (circleZ ^ 2) := by
    rw [mem_ambientModelSpace_iff]
    refine ⟨TauCeti.hardyBasis 0, ?_, TauCeti.coe_hardyBasis 0⟩
    rw [TauCeti.innerModelSpace_def, Submodule.mem_orthogonal]
    rintro _ ⟨g, rfl⟩
    change ⟪TauCeti.toeplitz (circleZ ^ 2) g, TauCeti.hardyBasis 0⟫_ℂ = 0
    have hmul : TauCeti.toeplitz (circleZ ^ 2) g =
        TauCeti.toeplitz circleZ (TauCeti.toeplitz circleZ g) := by
      rw [sq, ← TauCeti.toeplitz_comp_of_analytic circleZ circleZ
        ((TauCeti.mem_hardyMultiplierAlgebra_iff circleZ).mp circleZ_mem_hardyMultiplierAlgebra),
        ContinuousLinearMap.comp_apply]
    rw [hmul, inner_eq_zero_symm, ← HilbertBasis.repr_apply_apply,
      TauCeti.hardyBasis_repr_toeplitz_apply, circleZ_def, TauCeti.fourierCoeff_fourierLp_smul]
    exact TauCeti.HardySpace.fourierCoeff_eq_zero _ (by norm_num)
  have hK_ne : ambientModelSpace (circleZ ^ 2) ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at he0_mem
    have hn : ‖fourierBasis (T := 1) 0‖ = 1 := (fourierBasis (T := 1)).orthonormal.1 0
    rw [he0_mem, norm_zero] at hn
    exact zero_ne_one hn
  set f : CircleL2 := fourierBasis (T := 1) (-1) + fourierBasis (T := 1) 2
  have hem1 : fourierBasis (T := 1) (-1) ∈ TauCeti.hardySubmoduleᗮ := by
    simpa using TauCeti.fourierBasis_mem_hardySubmodule_orthogonal 0
  have he2_eq : (TauCeti.toeplitz (circleZ ^ 2) (TauCeti.hardyBasis 0) : CircleL2) =
      fourierBasis (T := 1) 2 := by
    rw [sq, ← TauCeti.toeplitz_comp_of_analytic circleZ circleZ
      ((TauCeti.mem_hardyMultiplierAlgebra_iff circleZ).mp circleZ_mem_hardyMultiplierAlgebra),
      ContinuousLinearMap.comp_apply, circleZ_def, TauCeti.toeplitz_fourierLp_one_hardyBasis,
      TauCeti.toeplitz_fourierLp_one_hardyBasis, TauCeti.coe_hardyBasis]
    rfl
  have hf_mem : f ∈ (ambientModelSpace (circleZ ^ 2))ᗮ :=
    (mem_ambientModelSpace_orthogonal_iff hθ f).mpr
      ⟨fourierBasis (T := 1) (-1), TauCeti.hardyBasis 0, hem1, by rw [he2_eq]⟩
  have hPpos : hardyProj f = fourierBasis (T := 1) 2 := by
    change hardyProj (fourierBasis (T := 1) (-1) + fourierBasis (T := 1) 2) = _
    rw [add_comm]
    exact hardyProj_add_eq_left (TauCeti.fourierBasis_mem_hardySubmodule 2) hem1
  have hPneg : cohardyProj f = fourierBasis (T := 1) (-1) := by
    change cohardyProj (fourierBasis (T := 1) (-1) + fourierBasis (T := 1) 2) = _
    rw [add_comm]
    exact cohardyProj_add_eq_right (TauCeti.fourierBasis_mem_hardySubmodule 2) hem1
  have hpos_ne : hardyProj f ≠ 0 := by
    rw [hPpos, ← norm_ne_zero_iff, (fourierBasis (T := 1)).orthonormal.1 2]; exact one_ne_zero
  have hneg_ne : cohardyProj f ≠ 0 := by
    rw [hPneg, ← norm_ne_zero_iff, (fourierBasis (T := 1)).orthonormal.1 (-1)]; exact one_ne_zero
  have hf_ne : f ≠ 0 := fun h0 ↦ hpos_ne (by rw [h0, map_zero])
  have hcomm :=
    hardyProj_and_cohardyProj_mul_of_mem_ambientModelSpace_orthogonal hθ hα hh hη hη_eq hf_mem
  exact ⟨hθ, hK_ne, hα, hh, hη, hη_eq, f, hf_mem, hf_ne, hpos_ne, hneg_ne, hcomm.1, hcomm.2⟩

/-! ### Surjective multipliers between model spaces -/

private lemma fourierCoeff_l2_sub (f g : CircleL2) (n : ℤ) :
    fourierCoeff (f - g : CircleL2) n = fourierCoeff f n - fourierCoeff g n := by
  simp only [← fourierBasis_repr, HilbertBasis.repr_apply_apply, inner_sub_right]

private lemma fourierCoeff_l2_smul (c : ℂ) (f : CircleL2) (n : ℤ) :
    fourierCoeff (c • f : CircleL2) n = c * fourierCoeff f n := by
  simp only [← fourierBasis_repr, HilbertBasis.repr_apply_apply, inner_smul_right]

private lemma mulOp_mul_apply (a b : CircleLinf) (f : CircleL2) :
    Lp.multiplicationOperator (a * b) f =
      Lp.multiplicationOperator a (Lp.multiplicationOperator b f) :=
  DFunLike.congr_fun (Lp.multiplicationOperator_comp_multiplicationOperator a b).symm f

private lemma mem_ambientModelSpace_iff_hardy_and_star_mul {θ : CircleLinf}
    (hθ : TauCeti.IsInnerMultiplier θ) (f : CircleL2) :
    f ∈ ambientModelSpace θ ↔
      f ∈ TauCeti.hardySubmodule ∧
        Lp.multiplicationOperator (star θ) f ∈ TauCeti.hardySubmoduleᗮ := by
  constructor
  · intro hf
    obtain ⟨g, hg, rfl⟩ := (mem_ambientModelSpace_iff θ f).mp hf
    refine ⟨g.2, ?_⟩
    rw [Submodule.mem_orthogonal]
    intro h hh
    rw [← Lp.adjoint_multiplicationOperator, ContinuousLinearMap.adjoint_inner_right]
    rw [TauCeti.innerModelSpace_def, Submodule.mem_orthogonal] at hg
    have hmem := hg (TauCeti.toeplitz θ ⟨h, hh⟩) ⟨⟨h, hh⟩, rfl⟩
    change ⟪(TauCeti.toeplitz θ ⟨h, hh⟩ : CircleL2), (g : CircleL2)⟫_ℂ = 0 at hmem
    rwa [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra
      hθ.mem_hardyMultiplierAlgebra] at hmem
  · rintro ⟨hf_hardy, hf_orth⟩
    rw [mem_ambientModelSpace_iff]
    refine ⟨⟨f, hf_hardy⟩, ?_, rfl⟩
    rw [TauCeti.innerModelSpace_def, Submodule.mem_orthogonal]
    rintro _ ⟨h, rfl⟩
    change ⟪(TauCeti.toeplitz θ h : CircleL2), f⟫_ℂ = 0
    rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ.mem_hardyMultiplierAlgebra,
      ← ContinuousLinearMap.adjoint_inner_right, Lp.adjoint_multiplicationOperator]
    exact TauCeti.hardySubmodule.inner_right_of_mem_orthogonal h.property hf_orth

private lemma star_circleZBar_mul_conj_symm_mem_ambientModelSpace {θ : CircleLinf}
    (hθ : TauCeti.IsInnerMultiplier θ) {f : CircleL2} (hf : f ∈ ambientModelSpace θ) :
    Lp.multiplicationOperator (θ * circleZBar) (star f) ∈ ambientModelSpace θ := by
  obtain ⟨hf_hardy, hf_orth⟩ := (mem_ambientModelSpace_iff_hardy_and_star_mul hθ f).mp hf
  rw [mem_ambientModelSpace_iff_hardy_and_star_mul hθ]
  refine ⟨?_, ?_⟩
  · have hinv : Lp.multiplicationOperator circleZBar
        (star (Lp.multiplicationOperator (star θ) f)) ∈ TauCeti.hardySubmodule :=
      multiplicationOperator_circleZBar_star_mem_hardy hf_orth
    rwa [star_multiplicationOperator, star_star, ← mulOp_mul_apply, mul_comm circleZBar θ] at hinv
  · have h1 : Lp.multiplicationOperator (star θ)
        (Lp.multiplicationOperator (θ * circleZBar) (star f)) =
        Lp.multiplicationOperator circleZBar (star f) := by
      rw [← mulOp_mul_apply, show star θ * (θ * circleZBar) = circleZBar by
        rw [← mul_assoc, star_mul_self_of_isInnerMultiplier hθ, one_mul]]
    rw [h1]
    exact multiplicationOperator_circleZBar_star_mem_orthogonal hf_hardy

private lemma fourierLp_zero_eq_one_linf : fourierLp (T := 1) ∞ 0 = 1 := Lp.ext <| by
  filter_upwards [coeFn_fourierLp (T := 1) ∞ 0, Lp.coeFn_one (E := ℂ) (μ := μT)] with t h0 h1
  rw [h0, h1, fourier_zero, Pi.one_apply]

private lemma exists_invertible_mem_ambientModelSpace {θ : CircleLinf}
    (hθ : TauCeti.IsInnerMultiplier θ) (hK : ambientModelSpace θ ≠ ⊥) :
    ∃ k v : CircleLinf, v ∈ TauCeti.hardyMultiplierAlgebra ∧ k * v = 1 ∧
      linftyToL2 k ∈ ambientModelSpace θ := by
  set c₀ : ℂ := fourierCoeff (θ : UnitAddCircle → ℂ) 0
  have htoe0 : (TauCeti.toeplitz θ (TauCeti.hardyBasis 0) : CircleL2) = linftyToL2 θ := by
    rw [TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra hθ.mem_hardyMultiplierAlgebra,
      TauCeti.coe_hardyBasis, Nat.cast_zero, linftyToL2_apply]
  have hfc : fourierCoeff ((TauCeti.toeplitz θ (TauCeti.hardyBasis 0) : TauCeti.HardySpace) :
      CircleL2) 0 = c₀ := by
    rw [htoe0, fourierCoeff_linftyToL2]
  have hnorm : ‖TauCeti.toeplitz θ (TauCeti.hardyBasis 0)‖ = 1 := by
    rw [TauCeti.norm_toeplitz_apply_eq_of_isInnerMultiplier hθ, TauCeti.hardyBasis.orthonormal.1 0]
  have hle : ‖c₀‖ ≤ 1 := by
    have h0 := (TauCeti.toeplitz θ (TauCeti.hardyBasis 0)).norm_fourierCoeff_le 0
    change ‖fourierCoeff ((TauCeti.toeplitz θ (TauCeti.hardyBasis 0) : TauCeti.HardySpace) :
      CircleL2) 0‖ ≤ _ at h0
    rwa [hfc, hnorm] at h0
  have hc₀_lt : ‖c₀‖ < 1 := by
    refine lt_of_le_of_ne hle ?_
    intro heq
    have h1 : ⟪(TauCeti.toeplitz θ (TauCeti.hardyBasis 0) : CircleL2),
        (TauCeti.hardyBasis 0 : CircleL2)⟫_ℂ = starRingEnd ℂ c₀ := by
      rw [← inner_conj_symm, TauCeti.coe_hardyBasis, Nat.cast_zero,
        ← HilbertBasis.repr_apply_apply, fourierBasis_repr]
      exact congrArg (starRingEnd ℂ) hfc
    have hc₀_eq : (c₀ * ⟪(TauCeti.toeplitz θ (TauCeti.hardyBasis 0) : CircleL2),
        (TauCeti.hardyBasis 0 : CircleL2)⟫_ℂ).re = ‖c₀‖ ^ 2 := by
      rw [h1, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
    have hsq : ‖(TauCeti.toeplitz θ (TauCeti.hardyBasis 0) : CircleL2) -
        c₀ • (TauCeti.hardyBasis 0 : CircleL2)‖ ^ 2 = 0 := by
      rw [norm_sub_sq (𝕜 := ℂ), Submodule.norm_coe, hnorm, norm_smul, Submodule.norm_coe,
        TauCeti.hardyBasis.orthonormal.1 0, mul_one, heq, inner_smul_right (𝕜 := ℂ),
        RCLike.re_to_complex, hc₀_eq, heq]
      norm_num
    have hdiff0 : (TauCeti.toeplitz θ (TauCeti.hardyBasis 0) : CircleL2) -
        c₀ • (TauCeti.hardyBasis 0 : CircleL2) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hθ_eq : θ = algebraMap ℂ CircleLinf c₀ := by
      apply linftyToL2_injective
      rw [← htoe0, sub_eq_zero.mp hdiff0, Algebra.algebraMap_eq_smul_one, map_smul, linftyToL2_one,
        TauCeti.coe_hardyBasis, Nat.cast_zero]
    apply hK
    rw [eq_bot_iff]
    intro f hf
    rw [Submodule.mem_bot]
    obtain ⟨g, hg, rfl⟩ := (mem_ambientModelSpace_iff θ f).mp hf
    rw [TauCeti.innerModelSpace_def, Submodule.mem_orthogonal] at hg
    have hc₀_ne : c₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [heq]; exact one_ne_zero)
    have hg0 : ⟪TauCeti.toeplitz θ (c₀⁻¹ • g), g⟫_ℂ = 0 := hg _ ⟨c₀⁻¹ • g, rfl⟩
    rw [hθ_eq, TauCeti.toeplitz_algebraMap, smul_apply, ContinuousLinearMap.id_apply, smul_smul,
      mul_inv_cancel₀ hc₀_ne, one_smul, inner_self_eq_zero] at hg0
    rw [hg0, Submodule.coe_zero]
  let uAlg : TauCeti.hardyMultiplierAlgebra :=
    ⟨algebraMap ℂ CircleLinf (starRingEnd ℂ c₀) * θ,
      TauCeti.hardyMultiplierAlgebra.mul_mem
        (TauCeti.hardyMultiplierAlgebra.algebraMap_mem _) hθ.mem_hardyMultiplierAlgebra⟩
  have hu_norm : ‖uAlg‖ < 1 := by
    change ‖algebraMap ℂ CircleLinf (starRingEnd ℂ c₀) * θ‖ < 1
    calc ‖algebraMap ℂ CircleLinf (starRingEnd ℂ c₀) * θ‖
        ≤ ‖algebraMap ℂ CircleLinf (starRingEnd ℂ c₀)‖ * ‖θ‖ := norm_mul_le _ _
      _ = ‖starRingEnd ℂ c₀‖ * 1 := by
          rw [Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one, hθ.norm_eq_one]
          simp
      _ = ‖c₀‖ := by rw [Complex.norm_conj, mul_one]
      _ < 1 := hc₀_lt
  obtain ⟨vAlg, hvAlg⟩ := isUnit_one_sub_of_norm_lt_one hu_norm
  let kAlg : CircleLinf := 1 - (uAlg : CircleLinf)
  let wAlg : TauCeti.hardyMultiplierAlgebra := (vAlg⁻¹ : TauCeti.hardyMultiplierAlgebraˣ)
  have hkv : kAlg * (wAlg : CircleLinf) = 1 := by
    have hmul : (vAlg : TauCeti.hardyMultiplierAlgebra) * wAlg = 1 := vAlg.mul_inv
    have hcoe := congrArg (fun x : TauCeti.hardyMultiplierAlgebra ↦ (x : CircleLinf)) hmul
    rw [Subalgebra.coe_mul, Subalgebra.coe_one, hvAlg] at hcoe
    exact hcoe
  refine ⟨kAlg, (wAlg : CircleLinf), wAlg.property, hkv, ?_⟩
  rw [mem_ambientModelSpace_iff_hardy_and_star_mul hθ]
  refine ⟨(linftyToL2_mem_hardySubmodule_iff kAlg).mpr
    (TauCeti.hardyMultiplierAlgebra.sub_mem TauCeti.hardyMultiplierAlgebra.one_mem
      uAlg.property), ?_⟩
  have hmul : star θ * kAlg = star θ - algebraMap ℂ CircleLinf (starRingEnd ℂ c₀) := by
    change star θ * (1 - algebraMap ℂ CircleLinf (starRingEnd ℂ c₀) * θ) = _
    rw [mul_sub, mul_one, ← mul_assoc, mul_comm (star θ), mul_assoc,
      star_mul_self_of_isInnerMultiplier hθ, mul_one]
  rw [multiplicationOperator_linftyToL2, hmul, linftyToL2_mem_hardySubmodule_orthogonal_iff,
    mem_strictCoanalyticMultiplierSubmodule_iff]
  intro n hn
  lift n to ℕ using hn
  rw [← fourierCoeff_linftyToL2, map_sub, fourierCoeff_l2_sub, fourierCoeff_linftyToL2,
    fourierCoeff_linftyToL2]
  have hstar_fc (m : ℤ) : fourierCoeff ((star θ : CircleLinf) : UnitAddCircle → ℂ) m =
      starRingEnd ℂ (fourierCoeff (θ : UnitAddCircle → ℂ) (-m)) :=
    (congrFun (fourierCoeff_congr_ae (Lp.coeFn_star θ)) m).trans
      (TauCeti.fourierCoeff_star (θ : UnitAddCircle → ℂ) m)
  have h1_fc (m : ℤ) : fourierCoeff (algebraMap ℂ CircleLinf (starRingEnd ℂ c₀) :
      UnitAddCircle → ℂ) m = if m = 0 then starRingEnd ℂ c₀ else 0 := by
    rw [Algebra.algebraMap_eq_smul_one, ← fourierLp_zero_eq_one_linf, ← fourierCoeff_linftyToL2,
      map_smul, linftyToL2_fourierLp, fourierCoeff_l2_smul, coe_fourierBasis,
      TauCeti.fourierCoeff_fourierLp]
    simp
  rw [hstar_fc (n : ℤ), h1_fc (n : ℤ)]
  cases n with
  | zero => simp [c₀]
  | succ k =>
    have h0 : fourierCoeff (θ : UnitAddCircle → ℂ) (-((k + 1 : ℕ) : ℤ)) = 0 :=
      (TauCeti.mem_hardyMultiplierAlgebra_iff θ).mp hθ.mem_hardyMultiplierAlgebra
        (-((k + 1 : ℕ) : ℤ)) (by omega)
    have hne0 : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
    rw [ite_eq_right (fun h ↦ absurd h hne0), sub_zero, map_eq_zero]
    exact h0

/-- Any bounded multiplier $w \in L^\infty(\mathbb{T})$ mapping a nontrivial model space
$K_{\theta_1}$ surjectively onto $K_{\theta_2}$ ($w K_{\theta_1} = K_{\theta_2}$) belongs to
$H^\infty(\mathbb{T})$ and satisfies $w = \gamma \theta_2 \overline{\theta_1} \bar w$ for a
unimodular scalar $\gamma \in \mathbb{C}$ ($|\gamma| = 1$). -/
theorem surjective_modelSpace_multiplier_forward {θ₁ θ₂ w : CircleLinf}
    (hθ₁ : TauCeti.IsInnerMultiplier θ₁) (hθ₂ : TauCeti.IsInnerMultiplier θ₂)
    (hK₁ : ambientModelSpace θ₁ ≠ ⊥)
    (hsurj : Lp.multiplicationOperator w '' (ambientModelSpace θ₁ : Set CircleL2) =
      (ambientModelSpace θ₂ : Set CircleL2)) :
    w ∈ TauCeti.hardyMultiplierAlgebra ∧
      ∃ γ : ℂ, ‖γ‖ = 1 ∧ w = γ • (θ₂ * star θ₁ * star w) := by
  let K₁ := ambientModelSpace θ₁
  let K₂ := ambientModelSpace θ₂
  obtain ⟨k₁, v₁, hv₁_an, hkv₁, hk₁_mem⟩ := exists_invertible_mem_ambientModelSpace hθ₁ hK₁
  have hwk₁_mem : Lp.multiplicationOperator w (linftyToL2 k₁) ∈ K₂ := by
    have hmem : Lp.multiplicationOperator w (linftyToL2 k₁) ∈
        Lp.multiplicationOperator w '' (K₁ : Set CircleL2) := ⟨linftyToL2 k₁, hk₁_mem, rfl⟩
    rwa [hsurj] at hmem
  have hv₁k₁ : v₁ * k₁ = 1 := by rw [mul_comm, hkv₁]
  have hw_hardy : linftyToL2 w ∈ TauCeti.hardySubmodule := by
    have h1 : Lp.multiplicationOperator v₁ (Lp.multiplicationOperator w (linftyToL2 k₁)) =
        linftyToL2 w := by
      rw [← mulOp_mul_apply, multiplicationOperator_linftyToL2, mul_comm v₁ w, mul_assoc, hv₁k₁,
        mul_one]
    rw [← h1]
    exact multiplicationOperator_mem_hardySubmodule hv₁_an
      (ambientModelSpace_le_hardySubmodule θ₂ hwk₁_mem)
  have hw_an : w ∈ TauCeti.hardyMultiplierAlgebra :=
    (linftyToL2_mem_hardySubmodule_iff w).mp hw_hardy
  by_cases hK₂ : K₂ = ⊥
  · refine ⟨hw_an, 1, norm_one, ?_⟩
    have hwk₁_0 : Lp.multiplicationOperator w (linftyToL2 k₁) = 0 := by
      have hmem : Lp.multiplicationOperator w (linftyToL2 k₁) ∈ (⊥ : Submodule ℂ CircleL2) :=
        hK₂ ▸ hwk₁_mem
      rwa [Submodule.mem_bot] at hmem
    have hw0 : w = 0 := by
      apply linftyToL2_injective
      have h1 : linftyToL2 w =
          Lp.multiplicationOperator v₁ (Lp.multiplicationOperator w (linftyToL2 k₁)) := by
        rw [← mulOp_mul_apply, multiplicationOperator_linftyToL2, mul_comm v₁ w, mul_assoc, hv₁k₁,
          mul_one]
      rw [h1, hwk₁_0, map_zero, map_zero]
    rw [hw0, star_zero, mul_zero, smul_zero]
  have hw_ne : w ≠ 0 := by
    intro hw0
    obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK₂
    have hy_im : y ∈ Lp.multiplicationOperator w '' (K₁ : Set CircleL2) := by
      rw [hsurj]; exact hy_mem
    obtain ⟨x, -, rfl⟩ := hy_im
    rw [hw0, Lp.multiplicationOperator_zero, zero_apply] at hy_ne
    exact hy_ne rfl
  have hw_ae : ∀ᵐ t ∂μT, w t ≠ 0 := by
    have hw2_ne : (⟨linftyToL2 w, hw_hardy⟩ : TauCeti.HardySpace) ≠ 0 :=
      fun h0 ↦ hw_ne ((linftyToL2_eq_zero_iff w).mp (congrArg Subtype.val h0))
    filter_upwards [TauCeti.HardySpace.ae_ne_zero hw2_ne, coeFn_linftyToL2 w] with t h2 hlinf
    rwa [← hlinf]
  have hsym2 : Lp.multiplicationOperator (θ₂ * circleZBar)
      (star (Lp.multiplicationOperator w (linftyToL2 k₁))) ∈ K₂ :=
    star_circleZBar_mul_conj_symm_mem_ambientModelSpace hθ₂ hwk₁_mem
  have hsym2_im : Lp.multiplicationOperator (θ₂ * circleZBar)
      (star (Lp.multiplicationOperator w (linftyToL2 k₁))) ∈
      Lp.multiplicationOperator w '' (K₁ : Set CircleL2) := by
    rw [hsurj]; exact hsym2
  obtain ⟨g, hg_mem, hg_eq⟩ := hsym2_im
  let h : CircleL2 := Lp.multiplicationOperator (θ₁ * circleZBar) (star g)
  have hh_mem : h ∈ K₁ := star_circleZBar_mul_conj_symm_mem_ambientModelSpace hθ₁ hg_mem
  have hh_hardy : h ∈ TauCeti.hardySubmodule := ambientModelSpace_le_hardySubmodule θ₁ hh_mem
  let f₁ : CircleL2 := Lp.multiplicationOperator v₁ h
  have hf₁_hardy : f₁ ∈ TauCeti.hardySubmodule :=
    multiplicationOperator_mem_hardySubmodule hv₁_an hh_hardy
  have hstar_h : star h = Lp.multiplicationOperator (star θ₁ * circleZ) g := by
    dsimp only [h]
    rw [star_multiplicationOperator, star_mul', star_circleZBar, star_star]
  have hsym2_coe : Lp.multiplicationOperator (θ₂ * circleZBar)
      (star (Lp.multiplicationOperator w (linftyToL2 k₁))) =
      linftyToL2 (θ₂ * circleZBar * star w * star k₁) := by
    rw [star_multiplicationOperator, star_linftyToL2, multiplicationOperator_linftyToL2,
      multiplicationOperator_linftyToL2, mul_assoc (θ₂ * circleZBar) (star w) (star k₁)]
  have hwh : Lp.multiplicationOperator w (star h) =
      linftyToL2 (θ₂ * star θ₁ * star w * star k₁) := by
    calc Lp.multiplicationOperator w (star h)
        = Lp.multiplicationOperator (star θ₁ * circleZ) (Lp.multiplicationOperator w g) := by
          rw [hstar_h, ← mulOp_mul_apply, ← mulOp_mul_apply, mul_comm w _]
      _ = Lp.multiplicationOperator (star θ₁ * circleZ)
            (linftyToL2 (θ₂ * circleZBar * star w * star k₁)) := by rw [hg_eq, hsym2_coe]
      _ = linftyToL2 ((star θ₁ * circleZ) * (θ₂ * circleZBar * star w * star k₁)) :=
            multiplicationOperator_linftyToL2 _ _
      _ = linftyToL2 (θ₂ * star θ₁ * star w * star k₁) := by
            congr 1
            calc (star θ₁ * circleZ) * (θ₂ * circleZBar * star w * star k₁)
                = θ₂ * star θ₁ * (circleZ * circleZBar) * star w * star k₁ := by ring
              _ = θ₂ * star θ₁ * star w * star k₁ := by rw [circleZ_mul_circleZBar, mul_one]
  let u : CircleLinf := θ₂ * star θ₁ * star w
  have hstar_wh : Lp.multiplicationOperator (star w) h =
      linftyToL2 (star u * k₁) := by
    have hs := congrArg star hwh
    rw [star_multiplicationOperator, star_star, star_linftyToL2] at hs
    have hst : star (θ₂ * star θ₁ * star w * star k₁) = star u * k₁ := by
      simp only [u, star_mul', star_star]
    rwa [hst] at hs
  have hf₁_eq : Lp.multiplicationOperator u f₁ = linftyToL2 w := by
    have hprod : Lp.multiplicationOperator (star w) (Lp.multiplicationOperator u f₁) =
        Lp.multiplicationOperator (star w) (linftyToL2 w) := by
      calc Lp.multiplicationOperator (star w) (Lp.multiplicationOperator u f₁)
          = Lp.multiplicationOperator (u * v₁) (Lp.multiplicationOperator (star w) h) := by
            dsimp only [f₁]
            rw [← mulOp_mul_apply u v₁ h, ← mulOp_mul_apply (star w) (u * v₁) h,
              mul_comm (star w) (u * v₁), mulOp_mul_apply (u * v₁) (star w) h]
        _ = Lp.multiplicationOperator (u * v₁) (linftyToL2 (star u * k₁)) := by rw [hstar_wh]
        _ = linftyToL2 ((u * v₁) * (star u * k₁)) := multiplicationOperator_linftyToL2 _ _
        _ = linftyToL2 (star w * w) := by
            congr 1
            have huu : u * star u = w * star w := by
              have hsu : star u = star θ₂ * θ₁ * w := by simp only [u, star_mul', star_star]
              calc u * star u
                  = (θ₂ * star θ₁ * star w) * (star θ₂ * θ₁ * w) := by rw [hsu]
                _ = (star θ₂ * θ₂) * (star θ₁ * θ₁) * (w * star w) := by ring
                _ = w * star w := by
                    rw [star_mul_self_of_isInnerMultiplier hθ₂,
                      star_mul_self_of_isInnerMultiplier hθ₁, one_mul, one_mul]
            calc (u * v₁) * (star u * k₁)
                = (u * star u) * (v₁ * k₁) := by ring
              _ = (w * star w) * 1 := by rw [huu, hv₁k₁]
              _ = star w * w := by ring
        _ = Lp.multiplicationOperator (star w) (linftyToL2 w) :=
            (multiplicationOperator_linftyToL2 _ _).symm
    have hstar_w_ae : ∀ᵐ t ∂μT, (star w) t ≠ 0 := by
      filter_upwards [hw_ae, Lp.coeFn_star w] with t ht hst
      rwa [hst, Pi.star_apply, star_ne_zero]
    exact multiplicationOperator_injective_of_ae_ne_zero hstar_w_ae hprod
  have hf₁_ae_norm : ∀ᵐ t ∂μT, ‖f₁ t‖ = 1 := by
    have hu_ae : ∀ᵐ t ∂μT, ‖u t‖ = ‖w t‖ := by
      filter_upwards [Lp.coeFn_mul (θ₂ * star θ₁) (star w), Lp.coeFn_mul θ₂ (star θ₁),
        Lp.coeFn_star θ₁, Lp.coeFn_star w, hθ₂.ae_norm_eq_one, hθ₁.ae_norm_eq_one]
        with t hm1 hm2 hs1 hsw hn2 hn1
      change ‖(θ₂ * star θ₁ * star w) t‖ = ‖w t‖
      rw [hm1, Pi.mul_apply, hm2, Pi.mul_apply, hs1, hsw, Pi.star_apply, Pi.star_apply,
        norm_mul, norm_mul, norm_star, norm_star, hn2, hn1, mul_one, one_mul]
    filter_upwards [Lp.ext_iff.mp hf₁_eq, Lp.multiplicationOperator_ae u f₁, coeFn_linftyToL2 w,
      hw_ae, hu_ae] with t heq hm hlinf hwt hut
    rw [hm, smul_eq_mul, hlinf] at heq
    have hnorm := congrArg norm heq
    rw [norm_mul, hut] at hnorm
    exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hwt) (hnorm.trans (mul_one _).symm)
  have hf₁_mem_top : MemLp (f₁ : UnitAddCircle → ℂ) ∞ μT :=
    memLp_top_of_bound (Lp.aestronglyMeasurable f₁) 1 (hf₁_ae_norm.mono fun _ ht ↦ ht.le)
  let φ : CircleLinf := hf₁_mem_top.toLp f₁
  have hφ_ae : (φ : UnitAddCircle → ℂ) =ᵐ[μT] (f₁ : UnitAddCircle → ℂ) := hf₁_mem_top.coeFn_toLp
  have hφ_l2 : linftyToL2 φ = f₁ := Lp.ext ((coeFn_linftyToL2 φ).trans hφ_ae)
  have hφ_an : φ ∈ TauCeti.hardyMultiplierAlgebra :=
    (linftyToL2_mem_hardySubmodule_iff φ).mp (hφ_l2.symm ▸ hf₁_hardy)
  have huφ : u * φ = w := linftyToL2_injective <| by
    rw [← multiplicationOperator_linftyToL2, hφ_l2, hf₁_eq]
  have hφ_inner : TauCeti.IsInnerMultiplier φ :=
    TauCeti.isInnerMultiplier_iff.mpr
      ⟨hφ_an, by filter_upwards [hφ_ae, hf₁_ae_norm] with t ht1 ht2; rwa [ht1]⟩
  obtain ⟨k₂, v₂, hv₂_an, hkv₂, hk₂_mem⟩ := exists_invertible_mem_ambientModelSpace hθ₂ hK₂
  have hk₂_im : linftyToL2 k₂ ∈ Lp.multiplicationOperator w '' (K₁ : Set CircleL2) := by
    rw [hsurj]; exact hk₂_mem
  obtain ⟨p, hp_mem, hp_eq⟩ := hk₂_im
  let jp : CircleL2 := Lp.multiplicationOperator (θ₁ * circleZBar) (star p)
  have hjp_mem : jp ∈ K₁ := star_circleZBar_mul_conj_symm_mem_ambientModelSpace hθ₁ hp_mem
  have hwjp_mem : Lp.multiplicationOperator w jp ∈ K₂ := by
    have hmem : Lp.multiplicationOperator w jp ∈
        Lp.multiplicationOperator w '' (K₁ : Set CircleL2) := ⟨jp, hjp_mem, rfl⟩
    rwa [hsurj] at hmem
  have hstar_wjp : Lp.multiplicationOperator (star θ₂) (Lp.multiplicationOperator w jp) ∈
      TauCeti.hardySubmoduleᗮ :=
    ((mem_ambientModelSpace_iff_hardy_and_star_mul hθ₂ _).mp hwjp_mem).2
  have hup_hardy : Lp.multiplicationOperator u p ∈ TauCeti.hardySubmodule := by
    have hinv : Lp.multiplicationOperator circleZBar
        (star (Lp.multiplicationOperator (star θ₂) (Lp.multiplicationOperator w jp))) ∈
        TauCeti.hardySubmodule :=
      multiplicationOperator_circleZBar_star_mem_hardy hstar_wjp
    have hid : Lp.multiplicationOperator circleZBar
        (star (Lp.multiplicationOperator (star θ₂) (Lp.multiplicationOperator w jp))) =
        Lp.multiplicationOperator u p := by
      dsimp only [jp, u]
      rw [star_multiplicationOperator, star_multiplicationOperator, star_multiplicationOperator,
        star_star, star_star, star_mul', star_circleZBar, ← mulOp_mul_apply, ← mulOp_mul_apply,
        ← mulOp_mul_apply]
      congr 1
      apply congrArg Lp.multiplicationOperator
      calc circleZBar * θ₂ * star w * (star θ₁ * circleZ)
          = θ₂ * star θ₁ * star w * (circleZ * circleZBar) := by ring
        _ = θ₂ * star θ₁ * star w := by rw [circleZ_mul_circleZBar, mul_one]
    rwa [hid] at hinv
  have hu_eq : u = w * star φ := by
    calc u = u * (φ * star φ) := by
            rw [mul_comm φ _, star_mul_self_of_isInnerMultiplier hφ_inner, mul_one]
      _ = (u * φ) * star φ := by ring
      _ = w * star φ := by rw [huφ]
  have hstar_φ_mem : linftyToL2 (star φ) ∈ TauCeti.hardySubmodule := by
    have hv₂k₂ : v₂ * k₂ = 1 := by rw [mul_comm, hkv₂]
    have hmul_eq : Lp.multiplicationOperator v₂ (Lp.multiplicationOperator u p) =
        linftyToL2 (star φ) := by
      calc Lp.multiplicationOperator v₂ (Lp.multiplicationOperator u p)
          = Lp.multiplicationOperator (v₂ * star φ) (Lp.multiplicationOperator w p) := by
            rw [hu_eq, ← mulOp_mul_apply, ← mulOp_mul_apply]
            congr 1
            apply congrArg Lp.multiplicationOperator
            ring
        _ = Lp.multiplicationOperator (v₂ * star φ) (linftyToL2 k₂) := by rw [hp_eq]
        _ = linftyToL2 ((v₂ * star φ) * k₂) := multiplicationOperator_linftyToL2 _ _
        _ = linftyToL2 (star φ) := by
            congr 1
            calc (v₂ * star φ) * k₂ = star φ * (v₂ * k₂) := by ring
              _ = star φ := by rw [hv₂k₂, mul_one]
    rw [← hmul_eq]
    exact multiplicationOperator_mem_hardySubmodule hv₂_an hup_hardy
  have hφ_co : φ ∈ coanalyticMultiplierAlgebra := by
    rw [mem_coanalyticMultiplierAlgebra_iff, ← linftyToL2_mem_hardySubmodule_iff]
    exact hstar_φ_mem
  obtain ⟨γ, hγ⟩ := (mem_hardyMultiplierAlgebra_and_coanalyticMultiplierAlgebra_iff φ).mp
    ⟨hφ_an, hφ_co⟩
  have hγ_norm : ‖γ‖ = 1 := by
    have hn : ‖φ‖ = 1 := hφ_inner.norm_eq_one
    rw [hγ, Algebra.algebraMap_eq_smul_one, norm_smul, norm_one, mul_one] at hn
    exact hn
  have hw_eq : w = γ • u := by
    rw [← huφ, hγ, mul_comm u _, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  exact ⟨hw_an, γ, hγ_norm, hw_eq⟩

/-- Every $w \in H^\infty(\mathbb{T})$ satisfying $w = \gamma \theta_2 \overline{\theta_1} \bar w$
for inner multipliers $\theta_1, \theta_2$ maps $K_{\theta_1}$ into $K_{\theta_2}$
($w K_{\theta_1} \subseteq K_{\theta_2}$). -/
theorem mapsTo_ambientModelSpace_of_eq_mul_star {θ₁ θ₂ w : CircleLinf} {γ : ℂ}
    (hθ₁ : TauCeti.IsInnerMultiplier θ₁) (hθ₂ : TauCeti.IsInnerMultiplier θ₂)
    (hw : w ∈ TauCeti.hardyMultiplierAlgebra) (hw_eq : w = γ • (θ₂ * star θ₁ * star w)) :
    Set.MapsTo (Lp.multiplicationOperator w)
      (ambientModelSpace θ₁ : Set CircleL2) (ambientModelSpace θ₂ : Set CircleL2) := by
  intro f hf
  obtain ⟨hf_hardy, hf_orth⟩ := (mem_ambientModelSpace_iff_hardy_and_star_mul hθ₁ f).mp hf
  rw [SetLike.mem_coe, mem_ambientModelSpace_iff_hardy_and_star_mul hθ₂]
  refine ⟨multiplicationOperator_mem_hardySubmodule hw hf_hardy, ?_⟩
  have hmul : star θ₂ * w = γ • (star w * star θ₁) := by
    conv_lhs => rw [hw_eq]
    rw [mul_smul_comm]
    congr 1
    calc star θ₂ * (θ₂ * star θ₁ * star w)
        = (star θ₂ * θ₂) * (star w * star θ₁) := by ring
      _ = star w * star θ₁ := by rw [star_mul_self_of_isInnerMultiplier hθ₂, one_mul]
  rw [← mulOp_mul_apply, hmul, Lp.multiplicationOperator_smul, smul_apply, mulOp_mul_apply]
  refine Submodule.smul_mem _ γ
    (multiplicationOperator_mem_hardySubmodule_orthogonal ?_ hf_orth)
  rwa [star_mem_coanalyticMultiplierAlgebra_iff]

/-- For inner multipliers $\theta_1, \theta_2$ with $K_{\theta_1} \ne \{0\}$ and an invertible
symbol $w \in H^\infty(\mathbb{T})^\times$, multiplication by $w$ maps $K_{\theta_1}$ surjectively
onto $K_{\theta_2}$ ($w K_{\theta_1} = K_{\theta_2}$) if and only if
$w = \gamma \theta_2 \overline{\theta_1} \bar w$ for some $|\gamma| = 1$. -/
theorem image_ambientModelSpace_eq_iff_of_isUnit {θ₁ θ₂ w : CircleLinf}
    (hθ₁ : TauCeti.IsInnerMultiplier θ₁) (hθ₂ : TauCeti.IsInnerMultiplier θ₂)
    (hK₁ : ambientModelSpace θ₁ ≠ ⊥) (hw : w ∈ TauCeti.hardyMultiplierAlgebra)
    (hw_unit : IsUnit (⟨w, hw⟩ : TauCeti.hardyMultiplierAlgebra)) :
    Lp.multiplicationOperator w '' (ambientModelSpace θ₁ : Set CircleL2) =
      (ambientModelSpace θ₂ : Set CircleL2) ↔
      ∃ γ : ℂ, ‖γ‖ = 1 ∧ w = γ • (θ₂ * star θ₁ * star w) := by
  refine ⟨fun hsurj ↦ (surjective_modelSpace_multiplier_forward hθ₁ hθ₂ hK₁ hsurj).2, ?_⟩
  rintro ⟨γ, hγ, hw_eq⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨f, hf, rfl⟩
    exact mapsTo_ambientModelSpace_of_eq_mul_star hθ₁ hθ₂ hw hw_eq hf
  · intro g hg
    obtain ⟨vAlg, hvAlg⟩ := hw_unit.exists_right_inv
    let v : CircleLinf := vAlg.1
    have hv_an : v ∈ TauCeti.hardyMultiplierAlgebra := vAlg.2
    have hwv : w * v = 1 := by
      have hcoe := congrArg (fun x : TauCeti.hardyMultiplierAlgebra ↦ (x : CircleLinf)) hvAlg
      simpa only [Subalgebra.coe_mul, Subalgebra.coe_one] using hcoe
    have hstar_wv : star v * star w = 1 := by
      have hst := congrArg star hwv
      rw [star_mul', star_one, mul_comm] at hst
      exact hst
    have hγ_inv : starRingEnd ℂ γ * γ = 1 := by
      rw [mul_comm, Complex.mul_conj', hγ]
      norm_num
    have hv_rel : star θ₁ * v = (starRingEnd ℂ γ) • (star v * star θ₂) := by
      have h1 : (star v * star θ₂) * (v * w) =
          (star v * star θ₂) * (v * (γ • (θ₂ * star θ₁ * star w))) := by
        conv_lhs => rw [hw_eq]
      rw [mul_comm v w, hwv, mul_one, mul_smul_comm, mul_smul_comm] at h1
      have h2 : star v * star θ₂ = γ • (star θ₁ * v) := by
        rw [h1]
        congr 1
        calc (star v * star θ₂) * (v * (θ₂ * star θ₁ * star w))
            = (star v * star w) * (star θ₂ * θ₂) * (star θ₁ * v) := by ring
          _ = star θ₁ * v := by
              rw [hstar_wv, star_mul_self_of_isInnerMultiplier hθ₂, one_mul, one_mul]
      calc star θ₁ * v = (starRingEnd ℂ γ * γ) • (star θ₁ * v) := by rw [hγ_inv, one_smul]
        _ = (starRingEnd ℂ γ) • (γ • (star θ₁ * v)) := by rw [mul_smul]
        _ = (starRingEnd ℂ γ) • (star v * star θ₂) := by rw [← h2]
    refine ⟨Lp.multiplicationOperator v g, ?_, ?_⟩
    · obtain ⟨hg_hardy, hg_orth⟩ := (mem_ambientModelSpace_iff_hardy_and_star_mul hθ₂ g).mp hg
      rw [SetLike.mem_coe, mem_ambientModelSpace_iff_hardy_and_star_mul hθ₁]
      refine ⟨multiplicationOperator_mem_hardySubmodule hv_an hg_hardy, ?_⟩
      rw [← mulOp_mul_apply, hv_rel, Lp.multiplicationOperator_smul, smul_apply, mulOp_mul_apply]
      refine Submodule.smul_mem _ (starRingEnd ℂ γ)
        (multiplicationOperator_mem_hardySubmodule_orthogonal ?_ hg_orth)
      rwa [star_mem_coanalyticMultiplierAlgebra_iff]
    · rw [← mulOp_mul_apply, hwv, ← map_one (algebraMap ℂ CircleLinf),
        Lp.multiplicationOperator_algebraMap, one_smul, ContinuousLinearMap.id_apply]

/-- For every surjective multiplier $w \in L^\infty(\mathbb{T})$ from a nontrivial model space
$K_{\theta_1}$ onto $K_{\theta_2}$, its conjugate $\bar w \in \overline{H^\infty(\mathbb{T})}$
factors as $\alpha \overline{\theta_2} h$ with $\alpha$ inner and $h \in H^\infty(\mathbb{T})$,
and therefore commutes with every paired operator $S_{a,b}$ on $K_{\theta_2}^\perp$. -/
theorem multiplicationOperator_pairedOp_of_surjective_modelSpace_multiplier
    {θ₁ θ₂ w : CircleLinf} (hθ₁ : TauCeti.IsInnerMultiplier θ₁)
    (hθ₂ : TauCeti.IsInnerMultiplier θ₂) (hK₁ : ambientModelSpace θ₁ ≠ ⊥)
    (hsurj : Lp.multiplicationOperator w '' (ambientModelSpace θ₁ : Set CircleL2) =
      (ambientModelSpace θ₂ : Set CircleL2)) :
    star w ∈ coanalyticMultiplierAlgebra ∧
      ∃ α h : CircleLinf, TauCeti.IsInnerMultiplier α ∧ h ∈ TauCeti.hardyMultiplierAlgebra ∧
        star w = α * star θ₂ * h ∧
        ∀ a b : CircleLinf, ∀ f ∈ (ambientModelSpace θ₂)ᗮ,
          Lp.multiplicationOperator (star w) (pairedOp a b f) =
            pairedOp a b (Lp.multiplicationOperator (star w) f) := by
  obtain ⟨hw_an, γ, hγ_norm, hw_eq⟩ :=
    surjective_modelSpace_multiplier_forward hθ₁ hθ₂ hK₁ hsurj
  have hstar_w_co : star w ∈ coanalyticMultiplierAlgebra :=
    (star_mem_coanalyticMultiplierAlgebra_iff w).mpr hw_an
  let γc : Circle := ⟨starRingEnd ℂ γ, mem_sphere_zero_iff_norm.mpr (by
    rw [Complex.norm_conj, hγ_norm])⟩
  let α : CircleLinf := (γc : ℂ) • θ₁
  have hα : TauCeti.IsInnerMultiplier α := hθ₁.smul_circle γc
  have hstar_eq : star w = α * star θ₂ * w := by
    have hst := congrArg star hw_eq
    rw [star_smul, RCLike.star_def, star_mul', star_mul', star_star, star_star] at hst
    calc star w = (starRingEnd ℂ γ) • (star θ₂ * θ₁ * w) := hst
      _ = α * star θ₂ * w := by
          dsimp only [α, γc]
          rw [smul_mul_assoc, smul_mul_assoc]
          congr 1; ring
  refine ⟨hstar_w_co, α, w, hα, hw_an, hstar_eq, fun a b f hf ↦ ?_⟩
  exact multiplicationOperator_pairedOp_of_mem_ambientModelSpace_orthogonal
    a b hθ₂ hα hw_an hstar_w_co hstar_eq hf

/-- Non-constant Crofoot multiplier witness: with $\theta_1 = z$, $w = (1 - \tfrac{1}{2} z)^{-1}$,
and Frostman shift $\theta_2 = (z - \tfrac{1}{2})(1 - \tfrac{1}{2} z)^{-1}$, multiplication by $w$
maps $K_{\theta_1}$ surjectively onto $K_{\theta_2}$ and $\bar w$ commutes with all paired
operators on $K_{\theta_2}^\perp$. -/
theorem exists_crofoot_surjective_modelSpace_multiplier_witness :
    ∃ (θ₁ θ₂ w : CircleLinf) (hw : w ∈ TauCeti.hardyMultiplierAlgebra),
      TauCeti.IsInnerMultiplier θ₁ ∧
      TauCeti.IsInnerMultiplier θ₂ ∧
      ambientModelSpace θ₁ ≠ ⊥ ∧
      ambientModelSpace θ₂ ≠ ⊥ ∧
      IsUnit (⟨w, hw⟩ : TauCeti.hardyMultiplierAlgebra) ∧
      (¬ ∃ c : ℂ, w = algebraMap ℂ CircleLinf c) ∧
      Lp.multiplicationOperator w '' (ambientModelSpace θ₁ : Set CircleL2) =
        (ambientModelSpace θ₂ : Set CircleL2) ∧
      star w ∈ coanalyticMultiplierAlgebra ∧
      (∃ α h : CircleLinf, TauCeti.IsInnerMultiplier α ∧ h ∈ TauCeti.hardyMultiplierAlgebra ∧
        star w = α * star θ₂ * h ∧
        ∀ a b : CircleLinf, ∀ f ∈ (ambientModelSpace θ₂)ᗮ,
          Lp.multiplicationOperator (star w) (pairedOp a b f) =
            pairedOp a b (Lp.multiplicationOperator (star w) f)) := by
  have hz_inner : TauCeti.IsInnerMultiplier circleZ := by
    rw [circleZ_def]; exact_mod_cast TauCeti.isInnerMultiplier_fourierLp_natCast 1
  let zAlg : TauCeti.hardyMultiplierAlgebra :=
    ⟨(1 / 2 : ℂ) • circleZ,
      TauCeti.hardyMultiplierAlgebra.smul_mem circleZ_mem_hardyMultiplierAlgebra _⟩
  have hz_norm : ‖zAlg‖ < 1 := by
    change ‖(1 / 2 : ℂ) • circleZ‖ < 1
    rw [norm_smul, norm_circleZ, mul_one]; norm_num
  obtain ⟨uAlg, huAlg⟩ := isUnit_one_sub_of_norm_lt_one hz_norm
  let wAlg : TauCeti.hardyMultiplierAlgebra := (uAlg⁻¹ : TauCeti.hardyMultiplierAlgebraˣ)
  let w : CircleLinf := wAlg.1
  have hw_an : w ∈ TauCeti.hardyMultiplierAlgebra := wAlg.2
  have hw_unit : IsUnit (⟨w, hw_an⟩ : TauCeti.hardyMultiplierAlgebra) :=
    (uAlg⁻¹ : TauCeti.hardyMultiplierAlgebraˣ).isUnit
  have hvw : (1 - (1 / 2 : ℂ) • circleZ) * w = 1 := by
    have hmul : (uAlg : TauCeti.hardyMultiplierAlgebra) * wAlg = 1 := uAlg.mul_inv
    have hcoe := congrArg (fun x : TauCeti.hardyMultiplierAlgebra ↦ (x : CircleLinf)) hmul
    rw [Subalgebra.coe_mul, Subalgebra.coe_one, huAlg] at hcoe
    exact hcoe
  let θ₂ : CircleLinf := (circleZ - (1 / 2 : ℂ) • 1) * w
  have hθ₂_an : θ₂ ∈ TauCeti.hardyMultiplierAlgebra :=
    TauCeti.hardyMultiplierAlgebra.mul_mem
      (TauCeti.hardyMultiplierAlgebra.sub_mem circleZ_mem_hardyMultiplierAlgebra
        (TauCeti.hardyMultiplierAlgebra.smul_mem TauCeti.hardyMultiplierAlgebra.one_mem _))
      hw_an
  have hstar_v : star (1 - (1 / 2 : ℂ) • circleZ) = 1 - (1 / 2 : ℂ) • circleZBar := by
    rw [star_sub, star_one, star_smul, star_circleZ]
    congr 1; norm_num
  have hstar_vw : (1 - (1 / 2 : ℂ) • circleZBar) * star w = 1 := by
    have hst := congrArg star hvw
    rw [star_mul', hstar_v, star_one] at hst
    exact hst
  have hcb : (circleZ - (1 / 2 : ℂ) • 1) * circleZBar = 1 - (1 / 2 : ℂ) • circleZBar := by
    rw [sub_mul, circleZ_mul_circleZBar, smul_mul_assoc, one_mul]
  have hθ₂_unitary : θ₂ * star θ₂ = 1 := by
    have hsf : star (circleZ - (1 / 2 : ℂ) • 1) = circleZBar * (1 - (1 / 2 : ℂ) • circleZ) := by
      rw [star_sub, star_circleZ, star_smul, star_one]
      have hc : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
      rw [hc, mul_sub, mul_one, mul_smul_comm, circleZBar_mul_circleZ]
    calc θ₂ * star θ₂
        = ((circleZ - (1 / 2 : ℂ) • 1) * w) * (star (circleZ - (1 / 2 : ℂ) • 1) * star w) := by
          dsimp only [θ₂]; rw [star_mul']
      _ = ((circleZ - (1 / 2 : ℂ) • 1) * circleZBar) *
            ((1 - (1 / 2 : ℂ) • circleZ) * w) * star w := by
          rw [hsf]; ring
      _ = (1 - (1 / 2 : ℂ) • circleZBar) * 1 * star w := by rw [hvw, hcb]
      _ = 1 := by rw [mul_one, hstar_vw]
  have hθ₂_inner : TauCeti.IsInnerMultiplier θ₂ := by
    rw [TauCeti.isInnerMultiplier_iff]
    refine ⟨hθ₂_an, ?_⟩
    filter_upwards [Lp.ext_iff.mp hθ₂_unitary, Lp.coeFn_mul θ₂ (star θ₂), Lp.coeFn_star θ₂,
      Lp.coeFn_one (E := ℂ) (μ := μT)] with t heq hm hs h1
    rw [hm, Pi.mul_apply, hs, Pi.star_apply, h1, Pi.one_apply, RCLike.star_def,
      Complex.mul_conj'] at heq
    have hre : ‖θ₂ t‖ ^ 2 = 1 := by
      have hn' := congrArg Complex.re heq
      rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hn'
      exact hn'
    have hsq1 : (‖θ₂ t‖ - 1) * (‖θ₂ t‖ + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hsq1 with hsub | hadd
    · exact sub_eq_zero.mp hsub
    · linarith [norm_nonneg (θ₂ t)]
  have he0_mem : fourierBasis (T := 1) 0 ∈ ambientModelSpace circleZ := by
    rw [mem_ambientModelSpace_iff]
    refine ⟨TauCeti.hardyBasis 0, ?_, TauCeti.coe_hardyBasis 0⟩
    rw [TauCeti.innerModelSpace_def, Submodule.mem_orthogonal]
    rintro _ ⟨g, rfl⟩
    change ⟪TauCeti.toeplitz circleZ g, TauCeti.hardyBasis 0⟫_ℂ = 0
    rw [inner_eq_zero_symm, ← HilbertBasis.repr_apply_apply,
      TauCeti.hardyBasis_repr_toeplitz_apply, circleZ_def, TauCeti.fourierCoeff_fourierLp_smul]
    exact TauCeti.HardySpace.fourierCoeff_eq_zero _ (by norm_num)
  have hK₁_ne : ambientModelSpace circleZ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Submodule.mem_bot] at he0_mem
    have hn : ‖fourierBasis (T := 1) 0‖ = 1 := (fourierBasis (T := 1)).orthonormal.1 0
    rw [he0_mem, norm_zero] at hn
    exact zero_ne_one hn
  have hw_eq : w = (1 : ℂ) • (θ₂ * star circleZ * star w) := by
    rw [one_smul, star_circleZ]
    calc w = ((1 - (1 / 2 : ℂ) • circleZBar) * star w) * w := by rw [hstar_vw, one_mul]
      _ = (((circleZ - (1 / 2 : ℂ) • 1) * circleZBar) * star w) * w := by rw [hcb]
      _ = ((circleZ - (1 / 2 : ℂ) • 1) * w) * circleZBar * star w := by ring
  have hsurj : Lp.multiplicationOperator w '' (ambientModelSpace circleZ : Set CircleL2) =
      (ambientModelSpace θ₂ : Set CircleL2) :=
    (image_ambientModelSpace_eq_iff_of_isUnit hz_inner hθ₂_inner hK₁_ne hw_an hw_unit).mpr
      ⟨1, norm_one, hw_eq⟩
  have hK₂_ne : ambientModelSpace θ₂ ≠ ⊥ := by
    have hmem : linftyToL2 w ∈ ambientModelSpace θ₂ := by
      rw [← SetLike.mem_coe, ← hsurj]
      exact ⟨fourierBasis (T := 1) 0, he0_mem, (linftyToL2_apply w).symm⟩
    intro hbot
    rw [hbot, Submodule.mem_bot, linftyToL2_eq_zero_iff] at hmem
    simp [hmem] at hvw
  have hw_not_const : ¬ ∃ c : ℂ, w = algebraMap ℂ CircleLinf c := by
    rintro ⟨c, hc⟩
    have hvw' : c • (1 : CircleLinf) - ((1 / 2 : ℂ) * c) • circleZ = 1 := by
      calc c • (1 : CircleLinf) - ((1 / 2 : ℂ) * c) • circleZ
          = (1 - (1 / 2 : ℂ) • circleZ) * (c • (1 : CircleLinf)) := by
            rw [sub_mul, mul_smul_comm, mul_smul_comm, one_mul, mul_one, smul_smul,
              mul_comm c (1 / 2)]
        _ = 1 := by rwa [← Algebra.algebraMap_eq_smul_one, ← hc]
    have hfc := congrArg (fun x : CircleLinf ↦ fourierCoeff (linftyToL2 x) 1) hvw'
    rw [map_sub, map_smul, map_smul, circleZ_def, linftyToL2_fourierLp, linftyToL2_one,
      fourierCoeff_l2_sub, fourierCoeff_l2_smul, fourierCoeff_l2_smul] at hfc
    simp only [coe_fourierBasis, TauCeti.fourierCoeff_fourierLp] at hfc
    norm_num at hfc
    rw [hfc, zero_smul, mul_zero, zero_smul, sub_zero] at hvw'
    exact zero_ne_one hvw'
  have hprop := multiplicationOperator_pairedOp_of_surjective_modelSpace_multiplier
    hz_inner hθ₂_inner hK₁_ne hsurj
  exact ⟨circleZ, θ₂, w, hw_an, hz_inner, hθ₂_inner, hK₁_ne, hK₂_ne, hw_unit, hw_not_const,
    hsurj, hprop⟩

/-- Counterexample to the unrestricted converse of `surjective_modelSpace_multiplier_forward`:
for $\theta_1 = z$, $\theta_2 = z^3$, and $w = z \in H^\infty(\mathbb{T}) \setminus \{0\}$, one has
$w = 1 \cdot \theta_2 \overline{\theta_1} \bar w$, yet $w K_{\theta_1} = \mathbb{C} z \subsetneq
\mathrm{span}\{1, z, z^2\} = K_{\theta_2}$ because $w$ is not invertible in
$H^\infty(\mathbb{T})$. -/
theorem exists_counterexample_surjective_modelSpace_multiplier_converse :
    ∃ θ₁ θ₂ w : CircleLinf,
      TauCeti.IsInnerMultiplier θ₁ ∧
      TauCeti.IsInnerMultiplier θ₂ ∧
      ambientModelSpace θ₁ ≠ ⊥ ∧
      w ∈ TauCeti.hardyMultiplierAlgebra ∧
      w ≠ 0 ∧
      (∃ γ : ℂ, ‖γ‖ = 1 ∧ w = γ • (θ₂ * star θ₁ * star w)) ∧
      Lp.multiplicationOperator w '' (ambientModelSpace θ₁ : Set CircleL2) ≠
        (ambientModelSpace θ₂ : Set CircleL2) := by
  have hz_inner : TauCeti.IsInnerMultiplier circleZ := by
    rw [circleZ_def]; exact_mod_cast TauCeti.isInnerMultiplier_fourierLp_natCast 1
  have hz3_inner : TauCeti.IsInnerMultiplier (circleZ ^ 3) := by
    rw [show circleZ ^ 3 = circleZ * (circleZ * circleZ) by ring]
    exact hz_inner.mul (hz_inner.mul hz_inner)
  have he0_k1 : fourierBasis (T := 1) 0 ∈ ambientModelSpace circleZ := by
    rw [mem_ambientModelSpace_iff]
    refine ⟨TauCeti.hardyBasis 0, ?_, TauCeti.coe_hardyBasis 0⟩
    rw [TauCeti.innerModelSpace_def, Submodule.mem_orthogonal]
    rintro _ ⟨g, rfl⟩
    change ⟪TauCeti.toeplitz circleZ g, TauCeti.hardyBasis 0⟫_ℂ = 0
    rw [inner_eq_zero_symm, ← HilbertBasis.repr_apply_apply,
      TauCeti.hardyBasis_repr_toeplitz_apply, circleZ_def, TauCeti.fourierCoeff_fourierLp_smul]
    exact TauCeti.HardySpace.fourierCoeff_eq_zero _ (by norm_num)
  have hK₁_ne : ambientModelSpace circleZ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, Submodule.mem_bot] at he0_k1
    have hn : ‖fourierBasis (T := 1) 0‖ = 1 := (fourierBasis (T := 1)).orthonormal.1 0
    rw [he0_k1, norm_zero] at hn
    exact zero_ne_one hn
  have hz_ne : circleZ ≠ 0 := fun h0 ↦ by
    have hn := norm_circleZ; rw [h0, norm_zero] at hn; exact zero_ne_one hn
  have heq : circleZ = (1 : ℂ) • (circleZ ^ 3 * star circleZ * star circleZ) := by
    rw [one_smul, star_circleZ]
    calc circleZ = circleZ * (circleZ * circleZBar) * (circleZ * circleZBar) := by
          rw [circleZ_mul_circleZBar, mul_one, mul_one]
      _ = circleZ ^ 3 * circleZBar * circleZBar := by ring
  have hne : Lp.multiplicationOperator circleZ '' (ambientModelSpace circleZ : Set CircleL2) ≠
      (ambientModelSpace (circleZ ^ 3) : Set CircleL2) := by
    intro him
    have he0_k3 : fourierBasis (T := 1) 0 ∈ ambientModelSpace (circleZ ^ 3) := by
      rw [mem_ambientModelSpace_iff_hardy_and_star_mul hz3_inner]
      refine ⟨TauCeti.fourierBasis_mem_hardySubmodule 0, ?_⟩
      rw [TauCeti.mem_hardySubmodule_orthogonal_iff]
      intro k
      have hz3s : star (circleZ ^ 3) = fourierLp (T := 1) ∞ (-3) := by
        rw [show circleZ ^ 3 = (circleZ * circleZ) * circleZ by ring, star_mul', star_mul',
          star_circleZ, circleZBar_def, show (-3 : ℤ) = (-1) + (-1) + (-1) by rfl]
        apply Lp.ext
        filter_upwards [Lp.coeFn_mul (fourierLp (T := 1) ∞ (-1) * fourierLp (T := 1) ∞ (-1))
            (fourierLp (T := 1) ∞ (-1)),
          Lp.coeFn_mul (fourierLp (T := 1) ∞ (-1)) (fourierLp (T := 1) ∞ (-1)),
          coeFn_fourierLp (T := 1) ∞ (-1), coeFn_fourierLp (T := 1) ∞ ((-1) + (-1) + (-1))]
          with t hm2 hm1 h1 h3
        rw [hm2, Pi.mul_apply, hm1, Pi.mul_apply, h1, h3, ← fourier_add, ← fourier_add]
      rw [hz3s, Lp.multiplicationOperator_apply, TauCeti.fourierLp_smul_fourierBasis,
        add_zero, coe_fourierBasis, TauCeti.fourierCoeff_fourierLp, ite_eq_right (by omega)]
    have him0 : fourierBasis (T := 1) 0 ∈
        Lp.multiplicationOperator circleZ '' (ambientModelSpace circleZ : Set CircleL2) := by
      rw [him]; exact he0_k3
    obtain ⟨f, hf_mem, hf⟩ := him0
    have hf_hardy : f ∈ TauCeti.hardySubmodule := ambientModelSpace_le_hardySubmodule circleZ hf_mem
    have h0 := congrArg (fun u : CircleL2 ↦ fourierCoeff u 0) hf
    rw [circleZ_def, Lp.multiplicationOperator_apply, TauCeti.fourierCoeff_fourierLp_smul,
      show (0 : ℤ) - 1 = -1 by rfl, (TauCeti.mem_hardySubmodule_iff f).mp hf_hardy (-1) (by omega),
      coe_fourierBasis, TauCeti.fourierCoeff_fourierLp, ite_eq_left rfl] at h0
    exact zero_ne_one h0
  exact ⟨circleZ, circleZ ^ 3, circleZ, hz_inner, hz3_inner, hK₁_ne,
    circleZ_mem_hardyMultiplierAlgebra, hz_ne, ⟨1, norm_one, heq⟩, hne⟩

/-- Counterexample showing that $K_{\theta_1} \ne \{0\}$ cannot be dropped in
`surjective_modelSpace_multiplier_forward`: for $\theta_1 = \theta_2 = 1$ ($K_1 = \{0\}$),
$w = \bar z \notin H^\infty(\mathbb{T})$ trivially satisfies $w K_1 = K_1$. -/
theorem exists_counterexample_surjective_modelSpace_multiplier_bot :
    ∃ θ₁ θ₂ w : CircleLinf,
      TauCeti.IsInnerMultiplier θ₁ ∧
      TauCeti.IsInnerMultiplier θ₂ ∧
      ambientModelSpace θ₁ = ⊥ ∧
      Lp.multiplicationOperator w '' (ambientModelSpace θ₁ : Set CircleL2) =
        (ambientModelSpace θ₂ : Set CircleL2) ∧
      w ∉ TauCeti.hardyMultiplierAlgebra := by
  have h1_inner : TauCeti.IsInnerMultiplier (1 : CircleLinf) := TauCeti.isInnerMultiplier_one
  have hK1_bot : ambientModelSpace (1 : CircleLinf) = ⊥ := by
    rw [eq_bot_iff]; intro f hf
    obtain ⟨g, hg, rfl⟩ := (mem_ambientModelSpace_iff 1 f).mp hf
    rw [TauCeti.innerModelSpace_def, Submodule.mem_orthogonal] at hg
    have hg0 : ⟪TauCeti.toeplitz (1 : CircleLinf) g, g⟫_ℂ = 0 := hg _ ⟨g, rfl⟩
    rw [show (1 : CircleLinf) = algebraMap ℂ CircleLinf 1 by rw [map_one],
      TauCeti.toeplitz_algebraMap, one_smul, ContinuousLinearMap.id_apply, inner_self_eq_zero]
      at hg0
    rw [hg0, Submodule.coe_zero, Submodule.mem_bot]
  refine ⟨1, 1, circleZBar, h1_inner, h1_inner, hK1_bot, ?_, fun hmem ↦ ?_⟩
  · rw [hK1_bot]
    ext f
    simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_bot]
    exact ⟨by
        rintro ⟨x, rfl, rfl⟩
        exact map_zero (Lp.multiplicationOperator circleZBar : CircleL2 →L[ℂ] CircleL2),
      by
        rintro rfl
        exact ⟨0, rfl,
          map_zero (Lp.multiplicationOperator circleZBar : CircleL2 →L[ℂ] CircleL2)⟩⟩
  · rw [circleZBar_def, TauCeti.fourierLp_mem_hardyMultiplierAlgebra_iff] at hmem
    omega

/-- Negated universal form of the unrestricted converse to
`surjective_modelSpace_multiplier_forward`: it is false that every $w \in H^\infty(\mathbb{T})$
satisfying $w = \gamma \theta_2 \overline{\theta_1} \bar w$ with $|\gamma| = 1$ maps
$K_{\theta_1}$ surjectively onto $K_{\theta_2}$ whenever $K_{\theta_1} \ne \{0\}$. -/
theorem not_surjective_modelSpace_multiplier_converse :
    ¬ ∀ θ₁ θ₂ w : CircleLinf,
      TauCeti.IsInnerMultiplier θ₁ →
      TauCeti.IsInnerMultiplier θ₂ →
      ambientModelSpace θ₁ ≠ ⊥ →
      w ∈ TauCeti.hardyMultiplierAlgebra →
      (∃ γ : ℂ, ‖γ‖ = 1 ∧ w = γ • (θ₂ * star θ₁ * star w)) →
      Lp.multiplicationOperator w '' (ambientModelSpace θ₁ : Set CircleL2) =
        (ambientModelSpace θ₂ : Set CircleL2) := by
  intro hall
  obtain ⟨θ₁, θ₂, w, hθ₁, hθ₂, hK₁, hw, _, hγ, hne⟩ :=
    exists_counterexample_surjective_modelSpace_multiplier_converse
  exact hne (hall θ₁ θ₂ w hθ₁ hθ₂ hK₁ hw hγ)

/-- Negated universal form of the unrestricted forward implication in
`surjective_modelSpace_multiplier_forward`: without assuming $K_{\theta_1} \ne \{0\}$,
$w K_{\theta_1} = K_{\theta_2}$ does not imply $w \in H^\infty(\mathbb{T})$. -/
theorem not_surjective_modelSpace_multiplier_forward_of_bot :
    ¬ ∀ θ₁ θ₂ w : CircleLinf,
      TauCeti.IsInnerMultiplier θ₁ →
      TauCeti.IsInnerMultiplier θ₂ →
      Lp.multiplicationOperator w '' (ambientModelSpace θ₁ : Set CircleL2) =
        (ambientModelSpace θ₂ : Set CircleL2) →
      w ∈ TauCeti.hardyMultiplierAlgebra := by
  intro hall
  obtain ⟨θ₁, θ₂, w, hθ₁, hθ₂, _, hsurj, hw_not_mem⟩ :=
    exists_counterexample_surjective_modelSpace_multiplier_bot
  exact hw_not_mem (hall θ₁ θ₂ w hθ₁ hθ₂ hsurj)

end Papers.arxiv_2304_07252
