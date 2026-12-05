module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. J. Pan-Collantes, C. Muriel, A. Ruiz, J.
   L. Romero, "$\mathcal{C}^{\infty}$-structures in the integration of involutive
   distributions", arXiv:2305.07509, https://arxiv.org/abs/2305.07509, DOI:
   https://doi.org/10.1088/1402-4896/ace403. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07509.CInfStructures
public import Papers.arxiv_2305_07509.CorankOneAndExistence

import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Relative Integrating Factors and Relative Symmetrizing Factors

This module formalizes Section 4 of Pan-Collantes, Muriel, Ruiz, and Romero
(`arXiv:2305.07509v1`), establishing the reciprocal correspondence between relative symmetrizing
factors of a primal $\mathcal{C}^{\infty}$-structure and relative integrating factors of a
$\mathcal{Z}$-related dual $\mathcal{C}^{\infty}$-structure of 1-forms:

1. **Relative integrating factors (Definition 4.1 & Remark 4.1)**:
   - `Papers.arxiv_2305_07509.IsRelativeIntegratingFactor`: a nowhere-vanishing smooth function
     $\mu$ satisfying $d(\mu\,\omega_{i_0}) \in \mathcal{I}(\Lambda_{i_0})$.
   - `Papers.arxiv_2305_07509.isRelativeIntegratingFactor_last_iff_isIntegratingFactor` and
     `Papers.arxiv_2305_07509.pullback_relativeIntegratingFactor_isIntegratingFactor`: equivalence
     with ordinary integrating factors at the final index $i_0 = n - r$ and under pullback to an
     integral manifold of $\Lambda_{i_0}$.

2. **Inverse-product correspondence for normalized pairings (Lemma 4.1 & Remark 4.2)**:
   - `Papers.arxiv_2305_07509.isSymmetrizingFactor_iff_isRelativeIntegratingFactor_inv`: when
     $X_{i_0} \lrcorner \omega_{i_0} = 1$, $f$ is a symmetrizing factor of $X_{i_0}$ with respect
     to $\mathcal{S}(\mathcal{X}_{i_0 - 1})$ if and only if $1/f$ is a relative integrating
     factor of $\omega_{i_0}$ with respect to $\mathcal{S}(\Lambda_{i_0})$.
   - `Papers.arxiv_2305_07509.lemma_relacioninversa_corank_one` and
     `Papers.arxiv_2305_07509.areDuallyZRelated_isSymmetrizingFactor_iff`: corank-1
     specialization and application to dually $\mathcal{Z}$-related structures.

3. **General inverse-product theorem and solvable structures (Theorem 4.1 & Remark 4.3)**:
   - `Papers.arxiv_2305_07509.isSymmetrizingFactor_iff_isRelativeIntegratingFactor`: without
     assuming $X_{i_0} \lrcorner \omega_{i_0} = 1$, $f_{i_0}$ is a symmetrizing factor of
     $X_{i_0}$ w.r.t. $\mathcal{S}(\mathcal{X}_{i_0 - 1})$ if and only if
     $\mu_{i_0} = 1 / (f_{i_0}(X_{i_0} \lrcorner \omega_{i_0}))$ is a relative integrating factor
     of $\omega_{i_0}$ w.r.t. $\mathcal{S}(\Lambda_{i_0})$.
   - `Papers.arxiv_2305_07509.isRelativeIntegratingFactor_inv_diag_of_symmetry` and
     `Papers.arxiv_2305_07509.isSolvableStructure_of_symmetrizingFactors`: explicit relative
     integrating factor $1/(X_{i_0} \lrcorner \omega_{i_0})$ when $X_{i_0}$ is a symmetry, and
     construction of a solvable structure $\langle f_1 X_1, \ldots, f_{n-r} X_{n-r} \rangle$ from
     relative symmetrizing factors.

## Source correspondence

- `01_estilo_Arxiv_original.tex` (`arXiv:2305.07509v1`):
  - Section 4, Definition 4.1 (line 1140): `IsRelativeIntegratingFactor`.
  - Remark 4.1 (`\label{relativeIF}`, lines 1144--1159):
    `isRelativeIntegratingFactor_last_iff_isIntegratingFactor`,
    `pullback_relativeIntegratingFactor_isIntegratingFactor`.
  - Lemma 4.1 (`\label{relacioninversa}`, lines 1186--1258):
    `isSymmetrizingFactor_iff_isRelativeIntegratingFactor_inv`.
  - Remark 4.2 (`\label{notasT43}`, lines 1261--1266):
    `lemma_relacioninversa_corank_one`, `lemma_relacioninversa_corank_one_kernel`,
    `areDuallyZRelated_isSymmetrizingFactor_iff`.
  - Theorem 4.1 (`\label{relacioninversa2}`, lines 1289--1292):
    `isSymmetrizingFactor_iff_isRelativeIntegratingFactor`.
  - Remark 4.3 (`\label{rem_ventajaSim}`, lines 1294--1296):
    `isRelativeIntegratingFactor_inv_diag_of_symmetry`,
    `isSolvableStructure_of_symmetrizingFactors`.

## Formalization Notes

None in this section.
-/

@[expose] public section

open Bundle Filter Manifold VectorField TauCeti
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2305_07509

section RelativeIntegratingFactors

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem partialFrame_left_apply {r m : ℕ} (Z : Fin r → SmoothVF I M)
    (X : Fin m → SmoothVF I M) (k : Fin (m + 1)) (b : Fin r) :
    partialFrame Z X k (Fin.castAdd k.1 b) = Z b := by
  change Fin.append Z _ (Fin.castAdd k.1 b) = Z b
  rw [Fin.append_left]

private theorem partialFrame_castSucc_left_apply {r m : ℕ} (Z : Fin r → SmoothVF I M)
    (X : Fin m → SmoothVF I M) (i₀ : Fin m) (b : Fin r) :
    partialFrame Z X i₀.castSucc (Fin.castAdd i₀.1 b) = Z b :=
  partialFrame_left_apply Z X i₀.castSucc b

private theorem partialFrame_right_apply {r m : ℕ} (Z : Fin r → SmoothVF I M)
    (X : Fin m → SmoothVF I M) (k : Fin (m + 1)) (b : Fin k.1) :
    partialFrame Z X k (Fin.natAdd r b) =
      X ⟨b.1, lt_of_lt_of_le b.2 (Nat.le_of_lt_succ k.2)⟩ := by
  change Fin.append Z _ (Fin.natAdd r b) = _
  rw [Fin.append_right]

private theorem tailForms_apply {m : ℕ} (eta : Fin m → SmoothForm I M ℝ 1)
    (k : Fin (m + 1)) (j : Fin (m - k.1)) :
    tailForms eta k j = eta ⟨k.1 + j.1, by have := j.2; omega⟩ := rfl

private theorem isSymmetrizingFactor_def {r : ℕ} (Z : Fin r → SmoothVF I M)
    (X : SmoothVF I M) (f : C^∞⟮I, M; ℝ⟯) :
    IsSymmetrizingFactor Z X f ↔
      (∀ x : M, f x ≠ 0) ∧ IsDistributionSymmetry Z (f • X) := Iff.rfl

private theorem spanDistribution_le_of_forall {r s : ℕ}
    {A : Fin r → SmoothVF I M} {B : Fin s → SmoothVF I M} {x : M}
    (h : ∀ i : Fin r, A i x ∈ spanDistribution B x) :
    spanDistribution A x ≤ spanDistribution B x := by
  intro v hv
  obtain ⟨c, rfl⟩ := (mem_spanDistribution_iff A x v).mp hv
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (h i)

/-- Definition 4.1 (Section 4, `arXiv:2305.07509v1`): given a tuple of smooth 1-forms
$\langle \omega_1,\ldots,\omega_{n-r}\rangle$ and $i_0 \in \{1,\ldots,n-r\}$, a
nowhere-vanishing smooth function $\mu \in C^\infty(M, \mathbb{R})$ is a relative integrating
factor (or $\mathcal{S}(\Lambda_{i_0})$-integrating factor) of $\omega_{i_0}$ if
$d(\mu\,\omega_{i_0}) \in \mathcal{I}(\Lambda_{i_0})$, i.e.,
$d(\mu\,\omega_{i_0}) = \sum_{j = i_0 + 1}^{n - r} \theta_j \wedge \omega_j$ for some smooth
1-forms $\theta_j$. -/
def IsRelativeIntegratingFactor {m : ℕ} (eta : Fin m → SmoothForm I M ℝ 1) (i₀ : Fin m)
    (mu : C^∞⟮I, M; ℝ⟯) : Prop :=
  (∀ x : M, mu x ≠ 0) ∧
    ∃ theta : Fin (m - i₀.succ.1) → SmoothForm I M ℝ 1,
      ∀ x : M, mextDeriv (mu • eta i₀).1 x =
        ∑ j : Fin (m - i₀.succ.1),
          RoughForm.wedge (theta j).1 (tailForms eta i₀.succ j).1 x

/-- Remark 4.1 (1): since $\Lambda_{n-r} = \emptyset$, at the last index
$i_0 = \mathrm{Fin.last}\,k$ a relative integrating factor of $\omega_{k+1}$ is simply an
ordinary integrating factor of $\omega_{k+1}$ ($d(\mu\,\omega_{k+1}) = 0$). -/
theorem isRelativeIntegratingFactor_last_iff_isIntegratingFactor {k : ℕ}
    (eta : Fin (k + 1) → SmoothForm I M ℝ 1) (mu : C^∞⟮I, M; ℝ⟯) :
    IsRelativeIntegratingFactor eta (Fin.last k) mu ↔
      IsIntegratingFactor (eta (Fin.last k)) mu := by
  refine and_congr_right fun _ ↦ ?_
  have hemp : IsEmpty (Fin ((k + 1) - (Fin.last k).succ.1)) :=
    ⟨fun j ↦ by have := j.2; simp at this⟩
  constructor
  · rintro ⟨_, htheta⟩
    ext x v
    rw [mextDerivₗ_apply, htheta x, Finset.sum_eq_zero (fun j _ ↦ False.elim (hemp.false j))]
    rfl
  · intro hd0
    refine ⟨fun j ↦ False.elim (hemp.false j), fun x ↦ ?_⟩
    rw [Finset.sum_eq_zero (fun j _ ↦ False.elim (hemp.false j))]
    ext v
    have hxv := congrArg (fun φ : SmoothForm I M ℝ 2 ↦ φ.1 x v) hd0
    simpa only [mextDerivₗ_apply, Submodule.coe_zero, Pi.zero_apply] using hxv

private theorem finset_sum_smoothForm_val {ι : Type*} {d : ℕ}
    (s : Finset ι) (F : ι → SmoothForm I M ℝ d) (x : M) :
    (∑ a ∈ s, F a).1 x = ∑ a ∈ s, (F a).1 x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothForm.add_toRoughForm,
        Pi.add_apply, ih]

/-- Remark 4.1 (2): pulling back a relative integrating factor $\mu$ of
$\omega_{i_0}$ w.r.t. $\mathcal{S}(\Lambda_{i_0})$ along a smooth map $\iota : N \to M$ whose
pullback annihilates $\Lambda_{i_0}$ yields an ordinary integrating factor $\iota^*\mu$ of
$\iota^*\omega_{i_0}$. -/
theorem pullback_relativeIntegratingFactor_isIntegratingFactor
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    {m : ℕ} {eta : Fin m → SmoothForm I M ℝ 1} {i₀ : Fin m} {mu : C^∞⟮I, M; ℝ⟯}
    (hrel : IsRelativeIntegratingFactor eta i₀ mu)
    (ι : N → M) (hι : ContMDiff I' I ∞ ι)
    (htail : ∀ j : Fin (m - i₀.succ.1),
      SmoothForm.mpullback ι hι (tailForms eta i₀.succ j) = 0) :
    IsIntegratingFactor (SmoothForm.mpullback ι hι (eta i₀))
      ⟨fun y ↦ mu (ι y), mu.contMDiff.comp hι⟩ := by
  obtain ⟨hmu, theta, htheta⟩ := hrel
  refine ⟨fun y ↦ hmu (ι y), ?_⟩
  let mu_pb : C^∞⟮I', N; ℝ⟯ := ⟨fun y ↦ mu (ι y), mu.contMDiff.comp hι⟩
  have hpb_smul : SmoothForm.mpullback ι hι (mu • eta i₀) =
      mu_pb • SmoothForm.mpullback ι hι (eta i₀) := by
    ext y v
    rw [SmoothForm.mpullback_apply, SmoothForm.smul_contMDiffMap_apply,
      SmoothForm.smul_contMDiffMap_apply, SmoothForm.mpullback_apply]
    rfl
  have hd_eq : mextDerivₗ I 1 (mu • eta i₀) =
      ∑ j : Fin (m - i₀.succ.1),
        SmoothForm.wedge (theta j) (tailForms eta i₀.succ j) := by
    ext x v
    rw [mextDerivₗ_apply, htheta x, finset_sum_smoothForm_val]
    simp only [SmoothForm.coe_wedge]
  rw [← hpb_smul, SmoothForm.mextDerivₗ_mpullback, hd_eq, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [SmoothForm.mpullback_wedge, htail j, map_zero]

/-! ### Helper lemmas for wedge expansions and dual frame decomposition -/

omit [IsManifold I ∞ M] in
private theorem roughForm_wedge_one_self (alpha : RoughForm I M ℝ 1) (x : M) :
    RoughForm.wedge alpha alpha x = 0 := by
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, RoughForm.wedge_apply_one_one]
  change alpha x ![v 0] * alpha x ![v 1] - alpha x ![v 1] * alpha x ![v 0] = 0
  ring

omit [IsManifold I ∞ M] in
private theorem roughForm_wedge_one_swap (alpha beta : RoughForm I M ℝ 1) (x : M) :
    RoughForm.wedge alpha beta x = -RoughForm.wedge beta alpha x := by
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, ContinuousAlternatingMap.neg_apply, RoughForm.wedge_apply_one_one,
    RoughForm.wedge_apply_one_one]
  ring

omit [IsManifold I ∞ M] in
private theorem roughForm_wedge_one_add_left (alpha₁ alpha₂ beta : RoughForm I M ℝ 1) (x : M) :
    RoughForm.wedge (alpha₁ + alpha₂) beta x =
      RoughForm.wedge alpha₁ beta x + RoughForm.wedge alpha₂ beta x := by
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, ContinuousAlternatingMap.add_apply, RoughForm.wedge_apply_one_one,
    RoughForm.wedge_apply_one_one, RoughForm.wedge_apply_one_one]
  simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply]
  ring

omit [IsManifold I ∞ M] in
private theorem roughForm_wedge_one_smul_left (c : ℝ) (alpha beta : RoughForm I M ℝ 1) (x : M) :
    RoughForm.wedge (c • alpha) beta x = c • RoughForm.wedge alpha beta x := by
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, ContinuousAlternatingMap.smul_apply, RoughForm.wedge_apply_one_one,
    RoughForm.wedge_apply_one_one]
  simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

omit [IsManifold I ∞ M] in
private theorem roughForm_wedge_one_congr_left {alpha₁ alpha₂ beta : RoughForm I M ℝ 1}
    {x : M} (h : alpha₁ x = alpha₂ x) :
    RoughForm.wedge alpha₁ beta x = RoughForm.wedge alpha₂ beta x := by
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, RoughForm.wedge_apply_one_one, RoughForm.wedge_apply_one_one, h]

omit [IsManifold I ∞ M] in
private theorem roughForm_wedge_one_sum_left {ι : Type*} (s : Finset ι)
    (F : ι → RoughForm I M ℝ 1) (beta : RoughForm I M ℝ 1) (x : M) :
    RoughForm.wedge (∑ a ∈ s, F a) beta x = ∑ a ∈ s, RoughForm.wedge (F a) beta x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      ext v
      have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
      rw [hv, Finset.sum_empty, Finset.sum_empty, RoughForm.wedge_apply_one_one]
      simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, roughForm_wedge_one_add_left, ih]

private theorem mextDeriv_smul_oneForm_apply (mu : C^∞⟮I, M; ℝ⟯)
    (alpha : SmoothForm I M ℝ 1) (x : M) :
    mextDeriv (mu • alpha).1 x =
      RoughForm.wedge (mextDerivₗ I 0 (SmoothForm.ofFunction mu)).1 alpha.1 x +
        mu x • mextDeriv alpha.1 x := by
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply]
  have hwedge : (mu • alpha).1 = (RoughForm.ofFunction I mu).wedge alpha.1 := by
    ext y b
    rw [SmoothForm.coe_smul_contMDiffMap, RoughForm.ofFunction_wedge_apply]
    rfl
  rw [hwedge]
  have hleib := SmoothForm.mextDeriv_wedge_apply (SmoothForm.ofFunction mu) alpha x ![v 0, v 1]
  have hof : (SmoothForm.ofFunction mu).1 = RoughForm.ofFunction I mu :=
    SmoothForm.coe_ofFunction mu
  have hcast :
      ((![v 0, v 1] : Fin 2 → TangentSpace I x) ∘ Fin.cast (zero_add 2).symm) = ![v 0, v 1] := by
    ext i; fin_cases i <;> rfl
  have hcast' : (fun i ↦ (![v 0, v 1] : Fin 2 → TangentSpace I x) (Fin.cast (zero_add 2).symm i)) =
      ![v 0, v 1] := hcast
  rw [hof, hcast, RoughForm.wedge_apply_one_one, RoughForm.ofFunction_wedge_apply,
    hcast'] at hleib
  rw [hleib, mextDerivₗ_apply, SmoothForm.coe_ofFunction, RoughForm.wedge_apply_one_one]
  simp only [smul_eq_mul]
  ring

private theorem vfDeriv_one_apply (X : SmoothVF I M) (x : M) :
    vfDeriv X (1 : C^∞⟮I, M; ℝ⟯) x = 0 := by
  rw [vfDeriv_apply]
  have h1 : (⇑(1 : C^∞⟮I, M; ℝ⟯) : M → ℝ) = fun _ ↦ (1 : ℝ) := rfl
  rw [h1, mvfderiv_const]
  rfl

private theorem vfDeriv_mul_apply (X : SmoothVF I M) (f g : C^∞⟮I, M; ℝ⟯) (x : M) :
    vfDeriv X (f * g) x = vfDeriv X f x * g x + f x * vfDeriv X g x := by
  rw [vfDeriv_apply, vfDeriv_apply, vfDeriv_apply]
  have hm := congrArg (· (X x))
    (mvfderiv_mul (f.contMDiff.mdifferentiableAt (by simp))
      (g.contMDiff.mdifferentiableAt (by simp)))
  change mvfderiv I (⇑f * ⇑g) x (X x) = _
  rw [hm, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- Pointwise dual basis existence: given linearly independent smooth 1-forms `beta` at `x`,
there exist tangent vectors `v_a` dual to `(beta b).1 x`. -/
private theorem exists_dual_vectors_of_linearIndependent {s : ℕ}
    {beta : Fin s → SmoothForm I M ℝ 1} {x : M}
    (hli : LinearIndependent ℝ (fun b : Fin s ↦ (beta b).1 x)) :
    ∃ v : Fin s → TangentSpace I x, ∀ a b : Fin s,
      (beta b).1 x ![v a] = if a = b then 1 else 0 := by
  let Φ : TangentSpace I x →ₗ[ℝ] (Fin s → ℝ) :=
    { toFun := fun w b ↦ (beta b).1 x ![w]
      map_add' := fun w₁ w₂ ↦ funext fun b ↦ oneForm_apply_add w₁ w₂
      map_smul' := fun c w ↦ funext fun b ↦ oneForm_apply_smul c w }
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨φ, hφ0, hφle⟩ :=
      @Submodule.exists_le_ker_of_lt_top ℝ (Fin s → ℝ) _ _ _ (LinearMap.range Φ)
        (lt_top_iff_ne_top.mpr hne)
    apply hφ0
    refine LinearMap.ext fun u ↦ ?_
    have hu : u = ∑ b : Fin s, u b • Pi.single b 1 := by
      ext a
      simp [Pi.single_apply]
    rw [hu, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    have hc0 : (fun b : Fin s ↦ φ (Pi.single b 1)) = 0 := by
      rw [Fintype.linearIndependent_iff] at hli
      refine funext (hli (fun b ↦ φ (Pi.single b 1)) ?_)
      ext f
      have hf : f = ![f 0] := by ext i; fin_cases i; rfl
      rw [hf]
      have hvan : φ (Φ (f 0)) = 0 := hφle ⟨f 0, rfl⟩
      have hdecomp : Φ (f 0) = ∑ b : Fin s, (beta b).1 x ![f 0] • Pi.single b 1 := by
        ext a
        simp [Φ, Pi.single_apply]
      rw [hdecomp, map_sum] at hvan
      simp only [map_smul, smul_eq_mul, ContinuousAlternatingMap.sum_apply,
        ContinuousAlternatingMap.smul_apply] at hvan ⊢
      have hcomm : (∑ b : Fin s, (beta b).1 x ![f 0] * φ (Pi.single b 1)) =
          ∑ b : Fin s, φ (Pi.single b 1) * (beta b).1 x ![f 0] :=
        Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
      rw [← hcomm]
      exact hvan
    have hcb : φ (Pi.single b 1) = 0 := congrFun hc0 b
    rw [hcb, mul_zero]
  choose v hv using fun a : Fin s ↦ hsurj (Pi.single a 1)
  refine ⟨v, fun a b ↦ ?_⟩
  have hab := congrFun (hv a) b
  simpa [Φ, Pi.single_apply, eq_comm] using hab

/-- Global smooth representation: if `beta : Fin s → SmoothForm I M ℝ 1` is pointwise linearly
independent with `characteristicDistribution beta x = spanDistribution P x`, then any smooth
1-form `alpha` annihilating `P` is a smooth `C^∞(M, ℝ)`-linear combination of `beta`. -/
private theorem exists_smooth_coords_of_annihilates_span {p s : ℕ}
    {P : Fin p → SmoothVF I M} {beta : Fin s → SmoothForm I M ℝ 1}
    (hbeta_li : ∀ x : M, LinearIndependent ℝ (fun b : Fin s ↦ (beta b).1 x))
    (hchar : ∀ x : M, characteristicDistribution beta x = spanDistribution P x)
    (alpha : SmoothForm I M ℝ 1)
    (hann : ∀ a : Fin p, ∀ x : M, alpha.1 x ![P a x] = 0) :
    ∃ g : Fin s → C^∞⟮I, M; ℝ⟯, alpha = ∑ b : Fin s, g b • beta b := by
  have hpoint : ∀ x : M, ∃ c : Fin s → ℝ,
      ∀ v : TangentSpace I x, alpha.1 x ![v] = ∑ b : Fin s, c b * (beta b).1 x ![v] := by
    intro x
    obtain ⟨u, hu⟩ := exists_dual_vectors_of_linearIndependent (hbeta_li x)
    refine ⟨fun b ↦ alpha.1 x ![u b], fun v ↦ ?_⟩
    let w : TangentSpace I x := v - ∑ b : Fin s, (beta b).1 x ![v] • u b
    have hw_char : w ∈ characteristicDistribution beta x := by
      rw [mem_characteristicDistribution_iff]
      intro a
      have hw_eq : w = v + (-1 : ℝ) • ∑ b : Fin s, (beta b).1 x ![v] • u b := by
        simp [w, sub_eq_add_neg]
      rw [hw_eq, oneForm_apply_add, oneForm_apply_smul]
      have hgen : ∀ t : Finset (Fin s),
          (beta a).1 x ![∑ b ∈ t, (beta b).1 x ![v] • u b] =
            ∑ b ∈ t, (beta b).1 x ![v] * (beta a).1 x ![u b] := by
        intro t
        induction t using Finset.induction_on with
        | empty => rw [Finset.sum_empty, Finset.sum_empty, oneForm_apply_zero]
        | insert b t hb ih =>
            rw [Finset.sum_insert hb, Finset.sum_insert hb, oneForm_apply_add,
              oneForm_apply_smul, ih]
      have hsum : (beta a).1 x ![∑ b : Fin s, (beta b).1 x ![v] • u b] = (beta a).1 x ![v] := by
        rw [hgen Finset.univ,
          Finset.sum_eq_single a
            (fun b _ hba ↦ by simp only [hu b a, hba, ↓reduceIte, mul_zero])
            (fun ha ↦ False.elim (ha (Finset.mem_univ a))),
          hu a a]
        simp only [↓reduceIte, mul_one]
      rw [hsum]
      ring
    rw [hchar x, mem_spanDistribution_iff] at hw_char
    obtain ⟨d, hd⟩ := hw_char
    have halpha_w : alpha.1 x ![w] = 0 := by
      rw [← hd]
      induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
      | empty =>
          rw [Finset.sum_empty, oneForm_apply_zero]
      | insert a t ha ih =>
          rw [Finset.sum_insert ha, oneForm_apply_add, oneForm_apply_smul, hann a x, ih]
          ring
    have hv_eq : v = w + ∑ b : Fin s, (beta b).1 x ![v] • u b := by simp [w]
    conv_lhs => rw [hv_eq]
    rw [oneForm_apply_add, halpha_w, zero_add]
    induction (Finset.univ : Finset (Fin s)) using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty, Finset.sum_empty, oneForm_apply_zero]
    | insert b t hb ih =>
        rw [Finset.sum_insert hb, Finset.sum_insert hb, oneForm_apply_add, oneForm_apply_smul, ih]
        ring
  let c : M → Fin s → ℝ := fun x ↦ Classical.choose (hpoint x)
  have hc : ∀ (x : M) (v : TangentSpace I x),
      alpha.1 x ![v] = ∑ b : Fin s, c x b * (beta b).1 x ![v] :=
    fun x ↦ Classical.choose_spec (hpoint x)
  have hc_smooth : ∀ b : Fin s, ContMDiff I 𝓘(ℝ) ∞ (fun x : M ↦ c x b) := by
    intro b x₀
    obtain ⟨u₀, hu₀⟩ := exists_dual_vectors_of_linearIndependent (hbeta_li x₀)
    let W : Fin s → (y : M) → TangentSpace I y := fun a y ↦ FiberBundle.extend E (u₀ a) y
    have hW_at : ∀ a : Fin s,
        ContMDiffAt I I.tangent ∞ (fun y : M ↦ (W a y : TangentBundle I M)) x₀ :=
      fun a ↦ FiberBundle.contMDiffAt_extend I E (u₀ a)
    have hW_apply : ∀ a : Fin s, W a x₀ = u₀ a := fun a ↦
      FiberBundle.extend_apply_self E (u₀ a)
    have hpair_at : ∀ (gamma : SmoothForm I M ℝ 1) (a : Fin s),
        ContMDiffAt I 𝓘(ℝ) ∞ (fun y : M ↦ gamma.1 y ![W a y]) x₀ := by
      intro gamma a
      have hz := ((SmoothForm.degreeOneEquiv gamma).contMDiff x₀).clm_bundle_apply
        (E₂ := Bundle.Trivial M ℝ) (hW_at a)
      rw [contMDiffAt_section_iff] at hz
      simpa only [Trivial.eq_trivialization M ℝ, Trivial.trivialization_apply,
        SmoothForm.degreeOneEquiv_apply_apply_vec] using hz
    let A : M → Matrix (Fin s) (Fin s) ℝ := fun x a b' ↦ (beta b').1 x ![W a x]
    have hA_at : ∀ a b' : Fin s, ContMDiffAt I 𝓘(ℝ) ∞ (fun x : M ↦ A x a b') x₀ :=
      fun a b' ↦ hpair_at (beta b') a
    have hAx₀ : A x₀ = 1 := by
      ext a b'
      dsimp only [A]
      rw [hW_apply a, hu₀ a b', Matrix.one_apply]
    have hdet_at : ContMDiffAt I 𝓘(ℝ) ∞ (fun x : M ↦ (A x).det) x₀ := by
      have hdet_fun : (fun x : M ↦ (A x).det) =
          fun x ↦ ∑ σ : Equiv.Perm (Fin s),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin s, A x (σ i) i :=
        funext fun x ↦ by
          rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Units.smul_def, zsmul_eq_mul]
      rw [hdet_fun]
      refine ContMDiffAt.sum fun σ _ ↦ ?_
      refine ContMDiffAt.mul contMDiffAt_const ?_
      exact ContMDiffAt.prod fun i _ ↦ hA_at (σ i) i
    have hx₀_det : (A x₀).det ≠ 0 := by
      rw [hAx₀, Matrix.det_one]
      exact one_ne_zero
    have hU_nhds : {x : M | (A x).det ≠ 0} ∈ 𝓝 x₀ :=
      hdet_at.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hx₀_det)
    have hadj_at : ∀ i j : Fin s, ContMDiffAt I 𝓘(ℝ) ∞ (fun x : M ↦ (A x).adjugate i j) x₀ := by
      intro i j
      have hadj_fun : (fun x : M ↦ (A x).adjugate i j) =
          fun x ↦ ∑ σ : Equiv.Perm (Fin s),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              ∏ k : Fin s, ((A x).updateRow j (Pi.single i 1)) (σ k) k :=
        funext fun x ↦ by
          rw [Matrix.adjugate_apply, Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Units.smul_def, zsmul_eq_mul]
      rw [hadj_fun]
      refine ContMDiffAt.sum fun σ _ ↦ ?_
      refine ContMDiffAt.mul contMDiffAt_const ?_
      refine ContMDiffAt.prod fun k _ ↦ ?_
      by_cases hkj : σ k = j
      · have hent : (fun x : M ↦ ((A x).updateRow j (Pi.single i 1)) (σ k) k) =
            fun _ : M ↦ (Pi.single i (1 : ℝ) : Fin s → ℝ) k := by
          ext x
          rw [hkj, Matrix.updateRow_self]
        rw [hent]
        exact contMDiffAt_const
      · have hent : (fun x : M ↦ ((A x).updateRow j (Pi.single i 1)) (σ k) k) =
            fun x ↦ A x (σ k) k := by
          ext x
          rw [Matrix.updateRow_ne hkj]
        rw [hent]
        exact hA_at (σ k) k
    let rhs : M → Fin s → ℝ := fun x a ↦ alpha.1 x ![W a x]
    have hrhs_at : ∀ a : Fin s, ContMDiffAt I 𝓘(ℝ) ∞ (fun x : M ↦ rhs x a) x₀ :=
      fun a ↦ hpair_at alpha a
    let formula : M → ℝ := fun x ↦
      ((A x).det)⁻¹ * ∑ a : Fin s, (A x).adjugate b a * rhs x a
    have hform_at : ContMDiffAt I 𝓘(ℝ) ∞ formula x₀ := by
      have hdet_inv : ContMDiffAt I 𝓘(ℝ) ∞ (fun x : M ↦ ((A x).det)⁻¹) x₀ :=
        hdet_at.inv₀ hx₀_det
      refine hdet_inv.mul ?_
      exact ContMDiffAt.sum fun a _ ↦ (hadj_at b a).mul (hrhs_at a)
    have hev : formula =ᶠ[𝓝 x₀] fun x : M ↦ c x b := by
      filter_upwards [hU_nhds] with x hx
      have hmul : Matrix.mulVec (A x) (c x) = rhs x := by
        ext a
        dsimp only [rhs, A, Matrix.mulVec, dotProduct]
        rw [hc x (W a x)]
        refine Finset.sum_congr rfl fun b' _ ↦ ?_
        rw [mul_comm]
      have hinv_mul := congrArg (fun u : Fin s → ℝ ↦ Matrix.mulVec (A x).adjugate u) hmul
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec] at hinv_mul
      have hcoord := congrFun hinv_mul b
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hcoord
      dsimp only [formula]
      rw [← hcoord, ← mul_assoc, inv_mul_cancel₀ hx, one_mul]
    exact hform_at.congr_of_eventuallyEq hev.symm
  let g : Fin s → C^∞⟮I, M; ℝ⟯ := fun b ↦ ⟨fun x ↦ c x b, hc_smooth b⟩
  refine ⟨g, ?_⟩
  ext x v
  have hv : v = ![v 0] := by ext i; fin_cases i; rfl
  rw [hv, hc x (v 0), finset_sum_smoothForm_val, ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [SmoothForm.smul_contMDiffMap_apply, smul_eq_mul]
  rfl

/-! ### Helper steps for Lemma 4.1 -/

private theorem partialFrame_eval_eta_zero {r m : ℕ}
    {Z : Fin r → SmoothVF I M} {X : Fin m → SmoothVF I M}
    {eta : Fin m → SmoothForm I M ℝ 1}
    (hrel : AreZRelated Z X eta) (i₀ : Fin m)
    (a : Fin (r + i₀.1)) (x : M) :
    (eta i₀).1 x ![partialFrame Z X i₀.castSucc a x] = 0 := by
  have ha_mem : partialFrame Z X i₀.castSucc a x ∈
      spanDistribution (partialFrame Z X i₀.castSucc) x :=
    generator_mem_spanDistribution (partialFrame Z X i₀.castSucc) a x
  rw [← hrel.2.2 i₀ x, mem_characteristicDistribution_iff] at ha_mem
  have h0 := ha_mem ⟨0, by simp⟩
  have hidx0 : (⟨i₀.castSucc.1 + 0, by simp⟩ : Fin m) = i₀ := Fin.ext (by simp)
  rwa [tailForms_apply, hidx0] at h0

private theorem partialFrame_eval_tailForms_zero {r m : ℕ}
    {Z : Fin r → SmoothVF I M} {X : Fin m → SmoothVF I M}
    {eta : Fin m → SmoothForm I M ℝ 1}
    (hrel : AreZRelated Z X eta) (i₀ : Fin m)
    (a : Fin (r + i₀.1)) (j : Fin (m - i₀.succ.1)) (x : M) :
    (tailForms eta i₀.succ j).1 x ![partialFrame Z X i₀.castSucc a x] = 0 := by
  rcases Nat.lt_or_ge i₀.succ.1 m with hlt | hge
  · let k : Fin m := ⟨i₀.succ.1, hlt⟩
    have hk_eq : k.castSucc = i₀.succ := Fin.ext rfl
    have ha_mem : partialFrame Z X i₀.castSucc a x ∈
        spanDistribution (partialFrame Z X k.castSucc) x := by
      refine Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) a
      · rw [partialFrame_castSucc_left_apply Z X i₀ b,
          ← partialFrame_castSucc_left_apply Z X k b]
        exact generator_mem_spanDistribution (partialFrame Z X k.castSucc) (Fin.castAdd k.1 b) x
      · let b' : Fin k.1 := ⟨b.1, Nat.lt_succ_of_lt b.2⟩
        have hp_eq : partialFrame Z X i₀.castSucc (Fin.natAdd r b) =
            partialFrame Z X k.castSucc (Fin.natAdd r b') := by
          rw [partialFrame_right_apply, partialFrame_right_apply]
        rw [hp_eq]
        exact generator_mem_spanDistribution (partialFrame Z X k.castSucc) (Fin.natAdd r b') x
    rw [← hrel.2.2 k x, mem_characteristicDistribution_iff] at ha_mem
    have h0 := ha_mem ⟨j.1, by dsimp [k]; exact j.2⟩
    have hidx : (⟨i₀.succ.1 + j.1, by have := j.2; omega⟩ : Fin m) =
        ⟨k.castSucc.1 + j.1, by simp only [Fin.val_castSucc, k]; have := j.2; omega⟩ :=
      Fin.ext (by simp only [Fin.val_castSucc, k])
    rw [tailForms_apply, hidx]
    rwa [tailForms_apply] at h0
  · exfalso; have := j.2; omega

private theorem diag_eval_tailForms_zero {r m : ℕ}
    {Z : Fin r → SmoothVF I M} {X : Fin m → SmoothVF I M}
    {eta : Fin m → SmoothForm I M ℝ 1}
    (hrel : AreZRelated Z X eta) (i₀ : Fin m)
    (j : Fin (m - i₀.succ.1)) (x : M) :
    (tailForms eta i₀.succ j).1 x ![X i₀ x] = 0 := by
  rcases Nat.lt_or_ge i₀.succ.1 m with hlt | hge
  · let k : Fin m := ⟨i₀.succ.1, hlt⟩
    have hk_eq : k.castSucc = i₀.succ := Fin.ext rfl
    have hX_mem : X i₀ x ∈ spanDistribution (partialFrame Z X k.castSucc) x := by
      let b' : Fin k.1 := ⟨i₀.1, Nat.lt_succ_self i₀.1⟩
      have hp' : partialFrame Z X k.castSucc (Fin.natAdd r b') = X i₀ := by
        rw [partialFrame_right_apply]
      rw [← hp']
      exact generator_mem_spanDistribution (partialFrame Z X k.castSucc) (Fin.natAdd r b') x
    rw [← hrel.2.2 k x, mem_characteristicDistribution_iff] at hX_mem
    have h0 := hX_mem ⟨j.1, by dsimp [k]; exact j.2⟩
    have hidx : (⟨i₀.succ.1 + j.1, by have := j.2; omega⟩ : Fin m) =
        ⟨k.castSucc.1 + j.1, by simp only [Fin.val_castSucc, k]; have := j.2; omega⟩ :=
      Fin.ext (by simp only [Fin.val_castSucc, k])
    rw [tailForms_apply, hidx]
    rwa [tailForms_apply] at h0
  · exfalso; have := j.2; omega

private theorem exists_mextDeriv_eta_decomp {r m : ℕ}
    {Z : Fin r → SmoothVF I M} {eta : Fin m → SmoothForm I M ℝ 1}
    (heta : IsCInfStructureOfForms Z eta) (i₀ : Fin m) :
    ∃ (sigma : SmoothForm I M ℝ 1) (sigma_tail : Fin (m - i₀.succ.1) → SmoothForm I M ℝ 1),
      ∀ x : M, mextDeriv (eta i₀).1 x =
        RoughForm.wedge sigma.1 (eta i₀).1 x +
          ∑ j : Fin (m - i₀.succ.1),
            RoughForm.wedge (sigma_tail j).1 (tailForms eta i₀.succ j).1 x := by
  obtain ⟨theta₀, htheta₀⟩ := heta.2.2 i₀ ⟨0, by simp⟩
  have htail0_eq : tailForms eta i₀.castSucc ⟨0, by simp⟩ = eta i₀ := by
    rw [tailForms_apply]
    exact congrArg eta (Fin.ext (by simp))
  rw [htail0_eq] at htheta₀
  refine ⟨theta₀ ⟨0, by simp⟩, fun j ↦ theta₀ ⟨j.1 + 1, by simp; omega⟩, fun x ↦ ?_⟩
  rw [htheta₀ x]
  have hdim : m - i₀.castSucc.1 = (m - i₀.succ.1) + 1 := by simp; omega
  have hreindex : ∑ b : Fin (m - i₀.castSucc.1),
      RoughForm.wedge (theta₀ b).1 (tailForms eta i₀.castSucc b).1 x =
      ∑ b : Fin ((m - i₀.succ.1) + 1),
        RoughForm.wedge (theta₀ (b.cast hdim.symm)).1
          (tailForms eta i₀.castSucc (b.cast hdim.symm)).1 x := by
    refine Finset.sum_bij (fun b _ ↦ b.cast hdim) (fun _ _ ↦ Finset.mem_univ _)
      (fun b₁ b₂ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun b _ ↦ ⟨b.cast hdim.symm, Finset.mem_univ _, by ext; simp⟩)
      (fun b _ ↦ by ext; simp)
  rw [hreindex, Fin.sum_univ_succ]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ ↦ ?_)
  · rw [tailForms_apply]
    rfl
  · rw [tailForms_apply, tailForms_apply]
    have hidx : (⟨i₀.castSucc.1 + (j.succ.cast hdim.symm).1,
        by have := (j.succ.cast hdim.symm).2; omega⟩ : Fin m) =
        ⟨i₀.succ.1 + j.1, by have := j.2; omega⟩ := by
      ext
      change i₀.1 + (j.1 + 1) = (i₀.1 + 1) + j.1
      omega
    rw [hidx]
    rfl

private theorem isRelativeIntegratingFactor_iff_annihilates {r m : ℕ}
    {Z : Fin r → SmoothVF I M} {X : Fin m → SmoothVF I M}
    {eta : Fin m → SmoothForm I M ℝ 1}
    (hrel : AreZRelated Z X eta) (i₀ : Fin m)
    (heta_diag : ∀ x : M, (eta i₀).1 x ![X i₀ x] = 1)
    {mu : C^∞⟮I, M; ℝ⟯} (hmu : ∀ x : M, mu x ≠ 0)
    (sigma alpha_mu : SmoothForm I M ℝ 1)
    (sigma_tail : Fin (m - i₀.succ.1) → SmoothForm I M ℝ 1)
    (halpha_eq : ∀ x : M,
      (mextDerivₗ I 0 (SmoothForm.ofFunction mu)).1 x + mu x • sigma.1 x = alpha_mu.1 x)
    (hd_eta : ∀ x : M, mextDeriv (eta i₀).1 x =
      RoughForm.wedge sigma.1 (eta i₀).1 x +
        ∑ j : Fin (m - i₀.succ.1),
          RoughForm.wedge (sigma_tail j).1 (tailForms eta i₀.succ j).1 x) :
    IsRelativeIntegratingFactor eta i₀ mu ↔
      ∀ a : Fin (r + i₀.castSucc.1), ∀ x : M,
        alpha_mu.1 x ![partialFrame Z X i₀.castSucc a x] = 0 := by
  have hd_mu_eta : ∀ x : M, mextDeriv (mu • eta i₀).1 x =
      RoughForm.wedge alpha_mu.1 (eta i₀).1 x +
        ∑ j : Fin (m - i₀.succ.1),
          RoughForm.wedge (mu • sigma_tail j).1 (tailForms eta i₀.succ j).1 x := by
    intro x
    rw [mextDeriv_smul_oneForm_apply, hd_eta x, smul_add, Finset.smul_sum,
      ← add_assoc, ← roughForm_wedge_one_smul_left, ← roughForm_wedge_one_add_left,
      roughForm_wedge_one_congr_left (halpha_eq x)]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [← roughForm_wedge_one_smul_left, SmoothForm.coe_smul_contMDiffMap]
    exact roughForm_wedge_one_congr_left rfl
  refine ⟨?_, ?_⟩
  · rintro ⟨_, theta, htheta⟩ a x
    have hdiff := (hd_mu_eta x).symm.trans (htheta x)
    have heval : (RoughForm.wedge alpha_mu.1 (eta i₀).1 x +
        ∑ j : Fin (m - i₀.succ.1),
          RoughForm.wedge (mu • sigma_tail j).1 (tailForms eta i₀.succ j).1 x)
        ![partialFrame Z X i₀.castSucc a x, X i₀ x] =
        (∑ j : Fin (m - i₀.succ.1),
          RoughForm.wedge (theta j).1 (tailForms eta i₀.succ j).1 x)
        ![partialFrame Z X i₀.castSucc a x, X i₀ x] := by
      rw [hdiff]
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply] at heval
    have hsum1 : ∑ j : Fin (m - i₀.succ.1),
        RoughForm.wedge (mu • sigma_tail j).1 (tailForms eta i₀.succ j).1 x
          ![partialFrame Z X i₀.castSucc a x, X i₀ x] = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [RoughForm.wedge_apply_one_one, partialFrame_eval_tailForms_zero hrel i₀ a j x,
        diag_eval_tailForms_zero hrel i₀ j x]
      ring
    have hsum2 : ∑ j : Fin (m - i₀.succ.1),
        RoughForm.wedge (theta j).1 (tailForms eta i₀.succ j).1 x
          ![partialFrame Z X i₀.castSucc a x, X i₀ x] = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [RoughForm.wedge_apply_one_one, partialFrame_eval_tailForms_zero hrel i₀ a j x,
        diag_eval_tailForms_zero hrel i₀ j x]
      ring
    rwa [hsum1, hsum2, add_zero, RoughForm.wedge_apply_one_one, heta_diag x,
      partialFrame_eval_eta_zero hrel i₀ a x, mul_one, mul_zero, sub_zero] at heval
  · intro hann
    refine ⟨hmu, ?_⟩
    have hbeta_li : ∀ x : M, LinearIndependent ℝ
        (fun b : Fin (m - i₀.castSucc.1) ↦ (tailForms eta i₀.castSucc b).1 x) := by
      intro x
      exact LinearIndependent.comp (hrel.2.1.1 x)
        (fun b : Fin (m - i₀.castSucc.1) ↦ ⟨i₀.castSucc.1 + b.1, by have := b.2; omega⟩)
        (fun b₁ b₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    have hex := @exists_smooth_coords_of_annihilates_span E H M _ _ _ I _ _ _
      (r + i₀.castSucc.1) (m - i₀.castSucc.1)
      (partialFrame Z X i₀.castSucc) (tailForms eta i₀.castSucc)
      hbeta_li (hrel.2.2 i₀) alpha_mu hann
    obtain ⟨g, hg⟩ := hex
    have hdim : m - i₀.castSucc.1 = (m - i₀.succ.1) + 1 := by simp; omega
    have htail0_eq : tailForms eta i₀.castSucc ⟨0, by simp⟩ = eta i₀ := by
      rw [tailForms_apply]
      exact congrArg eta (Fin.ext (by simp))
    let g_tail : Fin (m - i₀.succ.1) → C^∞⟮I, M; ℝ⟯ := fun j ↦ g ⟨j.1 + 1, by simp; omega⟩
    refine ⟨fun j ↦ mu • sigma_tail j - g_tail j • eta i₀, fun x ↦ ?_⟩
    rw [hd_mu_eta x]
    have halpha_decomp : alpha_mu =
        g ⟨0, by simp⟩ • eta i₀ +
          ∑ j : Fin (m - i₀.succ.1), g_tail j • tailForms eta i₀.succ j := by
      rw [hg]
      have hreindex : ∑ b : Fin (m - i₀.castSucc.1), g b • tailForms eta i₀.castSucc b =
          ∑ b : Fin ((m - i₀.succ.1) + 1),
            g (b.cast hdim.symm) • tailForms eta i₀.castSucc (b.cast hdim.symm) := by
        refine Finset.sum_bij (fun b _ ↦ b.cast hdim) (fun _ _ ↦ Finset.mem_univ _)
          (fun b₁ b₂ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun b _ ↦ ⟨b.cast hdim.symm, Finset.mem_univ _, by ext; simp⟩)
          (fun b _ ↦ by ext; simp)
      rw [hreindex, Fin.sum_univ_succ]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ ↦ ?_)
      · exact congrArg (g ⟨0, by simp⟩ • ·) htail0_eq
      · refine congrArg (g ⟨j.1 + 1, by simp; omega⟩ • ·) ?_
        rw [tailForms_apply, tailForms_apply]
        have hidx : (⟨i₀.castSucc.1 + (j.succ.cast hdim.symm).1,
            by have := (j.succ.cast hdim.symm).2; omega⟩ : Fin m) =
            ⟨i₀.succ.1 + j.1, by have := j.2; omega⟩ := by
          ext
          change i₀.1 + (j.1 + 1) = (i₀.1 + 1) + j.1
          omega
        rw [hidx]
    have hwedge_alpha : RoughForm.wedge alpha_mu.1 (eta i₀).1 x =
        ∑ j : Fin (m - i₀.succ.1),
          RoughForm.wedge (-(g_tail j • eta i₀)).1 (tailForms eta i₀.succ j).1 x := by
      rw [halpha_decomp, SmoothForm.add_toRoughForm, roughForm_wedge_one_add_left,
        SmoothForm.coe_smul_contMDiffMap,
        roughForm_wedge_one_congr_left (alpha₁ := fun y ↦ g ⟨0, by simp⟩ y • (eta i₀).1 y)
          (alpha₂ := g ⟨0, by simp⟩ x • (eta i₀).1) rfl,
        roughForm_wedge_one_smul_left, roughForm_wedge_one_self, smul_zero, zero_add,
        roughForm_wedge_one_congr_left
          (alpha₂ := ∑ j : Fin (m - i₀.succ.1), (g_tail j • tailForms eta i₀.succ j).1)
          (by rw [finset_sum_smoothForm_val, Finset.sum_apply]),
        roughForm_wedge_one_sum_left]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [SmoothForm.coe_smul_contMDiffMap,
        roughForm_wedge_one_congr_left
          (alpha₁ := fun y ↦ g_tail j y • (tailForms eta i₀.succ j).1 y)
          (alpha₂ := g_tail j x • (tailForms eta i₀.succ j).1) rfl,
        roughForm_wedge_one_smul_left, roughForm_wedge_one_swap, SmoothForm.neg_toRoughForm,
        SmoothForm.coe_smul_contMDiffMap,
        roughForm_wedge_one_congr_left
          (alpha₁ := -(fun y ↦ g_tail j y • (eta i₀).1 y))
          (alpha₂ := -(g_tail j x • (eta i₀).1)) rfl,
        ← neg_smul, roughForm_wedge_one_smul_left, neg_smul, smul_neg]
    rw [hwedge_alpha, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    symm
    dsimp only
    rw [sub_eq_add_neg, SmoothForm.add_toRoughForm, roughForm_wedge_one_add_left]
    exact add_comm _ _

private theorem contract_sigma_eq_lam {r m : ℕ}
    {Z : Fin r → SmoothVF I M} {X : Fin m → SmoothVF I M}
    {eta : Fin m → SmoothForm I M ℝ 1}
    (hrel : AreZRelated Z X eta) (i₀ : Fin m)
    (heta_diag : ∀ x : M, (eta i₀).1 x ![X i₀ x] = 1)
    {lam : Fin (r + i₀.1) → C^∞⟮I, M; ℝ⟯}
    {c : Fin (r + i₀.1) → Fin (r + i₀.1) → C^∞⟮I, M; ℝ⟯}
    (hbr : ∀ a : Fin (r + i₀.1), ∀ x : M,
      mlieBracket I (X i₀) (partialFrame Z X i₀.castSucc a) x =
        lam a x • X i₀ x + ∑ b : Fin (r + i₀.1), c a b x • partialFrame Z X i₀.castSucc b x)
    (sigma : SmoothForm I M ℝ 1) (sigma_tail : Fin (m - i₀.succ.1) → SmoothForm I M ℝ 1)
    (hd_eta : ∀ x : M, mextDeriv (eta i₀).1 x =
      RoughForm.wedge sigma.1 (eta i₀).1 x +
        ∑ j : Fin (m - i₀.succ.1),
          RoughForm.wedge (sigma_tail j).1 (tailForms eta i₀.succ j).1 x)
    (a : Fin (r + i₀.1)) (x : M) :
    contractOneForm (partialFrame Z X i₀.castSucc a) sigma x = lam a x := by
  have hbr_eta : (eta i₀).1 x ![mlieBracket I (partialFrame Z X i₀.castSucc a) (X i₀) x] =
      -lam a x := by
    have hswap : mlieBracket I (partialFrame Z X i₀.castSucc a) (X i₀) x =
        -mlieBracket I (X i₀) (partialFrame Z X i₀.castSucc a) x := by
      rw [mlieBracket_swap (V := ⇑(partialFrame Z X i₀.castSucc a)) (W := ⇑(X i₀)),
        Pi.neg_apply]
    rw [hswap, ← neg_one_smul ℝ (mlieBracket I (X i₀) (partialFrame Z X i₀.castSucc a) x),
      oneForm_apply_smul, hbr a x]
    have hsum0 : (eta i₀).1 x
        ![∑ b : Fin (r + i₀.1), c a b x • partialFrame Z X i₀.castSucc b x] = 0 := by
      induction (Finset.univ : Finset (Fin (r + i₀.1))) using Finset.induction_on with
      | empty => rw [Finset.sum_empty, oneForm_apply_zero]
      | insert b t hb ih =>
          rw [Finset.sum_insert hb, oneForm_apply_add, oneForm_apply_smul,
            partialFrame_eval_eta_zero hrel i₀ b x, ih]
          ring
    rw [oneForm_apply_add, oneForm_apply_smul, heta_diag x, hsum0]
    ring
  have hcartan := mextDeriv_oneForm_apply_pair (eta i₀) (partialFrame Z X i₀.castSucc a) (X i₀) x
  have hfunX : (fun y ↦ (eta i₀).1 y ![X i₀ y]) = fun _ ↦ (1 : ℝ) := funext heta_diag
  have hfunP : (fun y ↦ (eta i₀).1 y ![partialFrame Z X i₀.castSucc a y]) = fun _ ↦ (0 : ℝ) :=
    funext (partialFrame_eval_eta_zero hrel i₀ a)
  rw [hfunX, hfunP, mvfderiv_const, mvfderiv_const, hbr_eta] at hcartan
  simp only [zero_apply, sub_zero, zero_sub, neg_neg] at hcartan
  have hdw : mextDeriv (eta i₀).1 x ![partialFrame Z X i₀.castSucc a x, X i₀ x] =
      (RoughForm.wedge sigma.1 (eta i₀).1 x +
        ∑ j : Fin (m - i₀.succ.1),
          RoughForm.wedge (sigma_tail j).1 (tailForms eta i₀.succ j).1 x)
        ![partialFrame Z X i₀.castSucc a x, X i₀ x] := by
    rw [hd_eta x]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply] at hdw
  have hsum0 : ∑ j : Fin (m - i₀.succ.1),
      RoughForm.wedge (sigma_tail j).1 (tailForms eta i₀.succ j).1 x
        ![partialFrame Z X i₀.castSucc a x, X i₀ x] = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [RoughForm.wedge_apply_one_one, partialFrame_eval_tailForms_zero hrel i₀ a j x,
      diag_eval_tailForms_zero hrel i₀ j x]
    ring
  rw [hsum0, add_zero, RoughForm.wedge_apply_one_one, heta_diag x,
    partialFrame_eval_eta_zero hrel i₀ a x] at hdw
  rw [contractOneForm_apply]
  linarith

/-! ### Lemma 4.1 and Remark 4.2 -/

/-- **Lemma 4.1**: let $\langle X_1,\ldots,X_{n-r}\rangle$ and
$\langle \omega_1,\ldots,\omega_{n-r}\rangle$ be $\mathcal{Z}$-related
$\mathcal{C}^{\infty}$-structures, and suppose $X_{i_0} \lrcorner \omega_{i_0} = 1$ for some
$i_0 \in \{1,\ldots,n-r\}$. Then a nowhere-vanishing smooth function $f$ is a symmetrizing factor
for $X_{i_0}$ with respect to $\mathcal{S}(\mathcal{X}_{i_0 - 1})$ if and only if $\mu = 1/f$ is a
relative integrating factor of $\omega_{i_0}$ with respect to $\mathcal{S}(\Lambda_{i_0})$. -/
theorem isSymmetrizingFactor_iff_isRelativeIntegratingFactor_inv [FiniteDimensional ℝ E]
    {r m : ℕ} {Z : Fin r → SmoothVF I M} {X : Fin m → SmoothVF I M}
    {eta : Fin m → SmoothForm I M ℝ 1}
    (hrel : AreZRelated Z X eta) (i₀ : Fin m)
    (hdiag : ∀ x : M, contractOneForm (X i₀) (eta i₀) x = 1)
    {f : C^∞⟮I, M; ℝ⟯} (hf : ∀ x : M, f x ≠ 0) :
    IsSymmetrizingFactor (partialFrame Z X i₀.castSucc) (X i₀) f ↔
      IsRelativeIntegratingFactor eta i₀ ⟨fun x ↦ (f x)⁻¹, f.contMDiff.inv₀ hf⟩ := by
  let mu : C^∞⟮I, M; ℝ⟯ := ⟨fun x ↦ (f x)⁻¹, f.contMDiff.inv₀ hf⟩
  have hmu : ∀ x : M, mu x ≠ 0 := fun x ↦ inv_ne_zero (hf x)
  obtain ⟨hind, hX_br⟩ := hrel.1 i₀
  choose lam c hbr using hX_br
  have heta_diag : ∀ x : M, (eta i₀).1 x ![X i₀ x] = 1 := fun x ↦ by
    simpa only [contractOneForm_apply] using hdiag x
  obtain ⟨sigma, sigma_tail, hd_eta⟩ := exists_mextDeriv_eta_decomp hrel.2.1 i₀
  rw [isSymmetrizingFactor_iff hind hbr hf,
    isRelativeIntegratingFactor_iff_annihilates hrel i₀ heta_diag hmu sigma
      (mextDerivₗ I 0 (SmoothForm.ofFunction mu) + mu • sigma) sigma_tail
      (fun x ↦ by
        rw [SmoothForm.add_toRoughForm, Pi.add_apply, SmoothForm.coe_smul_contMDiffMap])
      hd_eta]
  have hf_mu_one : f * mu = 1 := by
    ext x
    change f x * (f x)⁻¹ = 1
    exact mul_inv_cancel₀ (hf x)
  refine forall₂_congr fun a x ↦ ?_
  have halpha_eval : (mextDerivₗ I 0 (SmoothForm.ofFunction mu) + mu • sigma).1 x
      ![partialFrame Z X i₀.castSucc a x] =
      vfDeriv (partialFrame Z X i₀.castSucc a) mu x + mu x * lam a x := by
    rw [SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply,
      mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction_apply,
      ← mvfderiv_apply_eq_mfderiv_apply, ← vfDeriv_apply,
      SmoothForm.smul_contMDiffMap_apply, smul_eq_mul, ← contractOneForm_apply,
      contract_sigma_eq_lam hrel i₀ heta_diag hbr sigma sigma_tail hd_eta a x]
  rw [halpha_eval]
  have hprod : vfDeriv (partialFrame Z X i₀.castSucc a) f x * mu x +
      f x * vfDeriv (partialFrame Z X i₀.castSucc a) mu x = 0 := by
    rw [← vfDeriv_mul_apply (partialFrame Z X i₀.castSucc a) f mu x, hf_mu_one, vfDeriv_one_apply]
  have hmux : mu x = (f x)⁻¹ := rfl
  constructor
  · intro hpf
    rw [hpf, hmux] at hprod
    have hcancel : lam a x * f x * (f x)⁻¹ = lam a x := mul_inv_cancel_right₀ (hf x) (lam a x)
    rw [hcancel] at hprod
    have hmul0 : f x * (vfDeriv (partialFrame Z X i₀.castSucc a) mu x + (f x)⁻¹ * lam a x) = 0 := by
      calc
        f x * (vfDeriv (partialFrame Z X i₀.castSucc a) mu x + (f x)⁻¹ * lam a x)
            = f x * vfDeriv (partialFrame Z X i₀.castSucc a) mu x +
                f x * (f x)⁻¹ * lam a x := by ring
        _ = f x * vfDeriv (partialFrame Z X i₀.castSucc a) mu x + 1 * lam a x := by
              rw [mul_inv_cancel₀ (hf x)]
        _ = lam a x + f x * vfDeriv (partialFrame Z X i₀.castSucc a) mu x := by ring
        _ = 0 := hprod
    exact (mul_eq_zero.mp hmul0).resolve_left (hf x)
  · intro hpmu
    rw [hmux] at hprod hpmu
    have hmu_eq : vfDeriv (partialFrame Z X i₀.castSucc a) mu x = -((f x)⁻¹ * lam a x) :=
      eq_neg_of_add_eq_zero_left hpmu
    rw [hmu_eq] at hprod
    have hmul0 : (vfDeriv (partialFrame Z X i₀.castSucc a) f x - lam a x * f x) * (f x)⁻¹ = 0 := by
      have hfx : f x * (f x)⁻¹ = 1 := mul_inv_cancel₀ (hf x)
      calc
        (vfDeriv (partialFrame Z X i₀.castSucc a) f x - lam a x * f x) * (f x)⁻¹
            = vfDeriv (partialFrame Z X i₀.castSucc a) f x * (f x)⁻¹ -
                lam a x * (f x * (f x)⁻¹) := by ring
        _ = vfDeriv (partialFrame Z X i₀.castSucc a) f x * (f x)⁻¹ - 1 * lam a x := by
              rw [hfx, mul_comm (lam a x) 1]
        _ = vfDeriv (partialFrame Z X i₀.castSucc a) f x * (f x)⁻¹ -
              f x * (f x)⁻¹ * lam a x := by rw [hfx]
        _ = vfDeriv (partialFrame Z X i₀.castSucc a) f x * (f x)⁻¹ +
              f x * -((f x)⁻¹ * lam a x) := by ring
        _ = 0 := hprod
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right (inv_ne_zero (hf x)))

/-- Remark 4.2 (1): in corank 1 (`m = 1`, `i₀ = 0`), Lemma 4.1 specializes
to the inverse relation between symmetrizing factors of $X_1$ w.r.t. $\mathcal{Z}$ and ordinary
integrating factors of $\omega_1$. -/
theorem lemma_relacioninversa_corank_one [FiniteDimensional ℝ E]
    {r : ℕ} {Z : Fin r → SmoothVF I M} {X : Fin 1 → SmoothVF I M}
    {eta : Fin 1 → SmoothForm I M ℝ 1}
    (hrel : AreZRelated Z X eta)
    (hdiag : ∀ x : M, contractOneForm (X 0) (eta 0) x = 1)
    {f : C^∞⟮I, M; ℝ⟯} (hf : ∀ x : M, f x ≠ 0) :
    IsSymmetrizingFactor (partialFrame Z X (0 : Fin 1).castSucc) (X 0) f ↔
      IsIntegratingFactor (eta 0) ⟨fun x ↦ (f x)⁻¹, f.contMDiff.inv₀ hf⟩ := by
  rw [isSymmetrizingFactor_iff_isRelativeIntegratingFactor_inv hrel 0 hdiag hf]
  exact isRelativeIntegratingFactor_last_iff_isIntegratingFactor eta
    ⟨fun x ↦ (f x)⁻¹, f.contMDiff.inv₀ hf⟩

/-- Remark 4.2 (1): on a Hausdorff $\sigma$-compact manifold, combining
`lemma_relacioninversa_corank_one` with Lemma 2.1
(`isSymmetryOfOneFormKernel_smul_iff_isIntegratingFactor_inv`) identifies symmetrizing factors of
$X_1$ w.r.t. $\mathcal{Z} = \ker(\omega_1)$ with symmetries of $\ker(\omega_1)$ of the form
$f X_1$. -/
theorem lemma_relacioninversa_corank_one_kernel [FiniteDimensional ℝ E]
    [T2Space M] [SigmaCompactSpace M]
    {r : ℕ} {Z : Fin r → SmoothVF I M} {X : Fin 1 → SmoothVF I M}
    {eta : Fin 1 → SmoothForm I M ℝ 1}
    (hrel : AreZRelated Z X eta)
    (hdiag : ∀ x : M, contractOneForm (X 0) (eta 0) x = 1)
    {f : C^∞⟮I, M; ℝ⟯} (hf : ∀ x : M, f x ≠ 0) :
    IsSymmetrizingFactor (partialFrame Z X (0 : Fin 1).castSucc) (X 0) f ↔
      IsSymmetryOfOneFormKernel (eta 0) (f • X 0) := by
  rw [lemma_relacioninversa_corank_one hrel hdiag hf]
  have heta_ne : ∀ x : M, (eta 0).1 x ≠ 0 := fun x ↦ (hrel.2.1.1 x).ne_zero 0
  have hFrob : IsFrobeniusIntegrableOneForm (eta 0) :=
    (isFrobeniusIntegrableOneForm_last hrel.2.1).1
  exact (isSymmetryOfOneFormKernel_smul_iff_isIntegratingFactor_inv heta_ne hFrob hdiag hf).symm

/-- Remark 4.2 (2): if $\langle X_1,\ldots,X_{n-r}\rangle$ and
$\langle \sigma_1,\ldots,\sigma_{n-r}\rangle$ are dually $\mathcal{Z}$-related, then
$X_{i_0} \lrcorner \sigma_{i_0} = 1$ holds automatically for every $i_0 \in \{1,\ldots,n-r\}$,
so $f$ is a symmetrizing factor of $X_{i_0}$ w.r.t. $\mathcal{S}(\mathcal{X}_{i_0 - 1})$ iff
$1/f$ is a relative integrating factor of $\sigma_{i_0}$. -/
theorem areDuallyZRelated_isSymmetrizingFactor_iff [FiniteDimensional ℝ E]
    {r m : ℕ} {Z : Fin r → SmoothVF I M} {X : Fin m → SmoothVF I M}
    {sigma : Fin m → SmoothForm I M ℝ 1}
    (hdual : AreDuallyZRelated Z X sigma) (i₀ : Fin m)
    {f : C^∞⟮I, M; ℝ⟯} (hf : ∀ x : M, f x ≠ 0) :
    IsSymmetrizingFactor (partialFrame Z X i₀.castSucc) (X i₀) f ↔
      IsRelativeIntegratingFactor sigma i₀ ⟨fun x ↦ (f x)⁻¹, f.contMDiff.inv₀ hf⟩ :=
  isSymmetrizingFactor_iff_isRelativeIntegratingFactor_inv hdual.1 i₀
    (fun x ↦ by simpa only [↓reduceIte] using hdual.2 i₀ i₀ x) hf

/-! ### Theorem 4.1 and Remark 4.3 -/

/-- **Theorem 4.1**: let $\langle X_1,\ldots,X_{n-r}\rangle$ and
$\langle \omega_1,\ldots,\omega_{n-r}\rangle$ be $\mathcal{Z}$-related
$\mathcal{C}^{\infty}$-structures. For any $i_0 \in \{1,\ldots,n-r\}$, a nowhere-vanishing smooth
function $f_{i_0}$ is a symmetrizing factor for $X_{i_0}$ with respect to
$\mathcal{S}(\mathcal{X}_{i_0 - 1})$ if and only if
$\mu_{i_0} = 1 / (f_{i_0}\,(X_{i_0} \lrcorner \omega_{i_0}))$ is a relative integrating factor
of $\omega_{i_0}$ with respect to $\mathcal{S}(\Lambda_{i_0})$. -/
theorem isSymmetrizingFactor_iff_isRelativeIntegratingFactor [FiniteDimensional ℝ E]
    {r m : ℕ} {Z : Fin r → SmoothVF I M} {X : Fin m → SmoothVF I M}
    {eta : Fin m → SmoothForm I M ℝ 1}
    (hrel : AreZRelated Z X eta) (i₀ : Fin m)
    {f : C^∞⟮I, M; ℝ⟯} (hf : ∀ x : M, f x ≠ 0) :
    IsSymmetrizingFactor (partialFrame Z X i₀.castSucc) (X i₀) f ↔
      IsRelativeIntegratingFactor eta i₀
        ⟨fun x ↦ (f x * contractOneForm (X i₀) (eta i₀) x)⁻¹,
          (f.contMDiff.mul (contractOneForm (X i₀) (eta i₀)).contMDiff).inv₀
            fun x ↦ mul_ne_zero (hf x) (hrel.contract_diag_ne_zero i₀ x)⟩ := by
  let d : C^∞⟮I, M; ℝ⟯ := contractOneForm (X i₀) (eta i₀)
  have hd : ∀ x : M, d x ≠ 0 := hrel.contract_diag_ne_zero i₀
  let h : C^∞⟮I, M; ℝ⟯ := ⟨fun x ↦ (d x)⁻¹, d.contMDiff.inv₀ hd⟩
  have hh : ∀ x : M, h x ≠ 0 := fun x ↦ inv_ne_zero (hd x)
  let X' : Fin m → SmoothVF I M := Function.update X i₀ (h • X i₀)
  have hrel' : AreZRelated Z X' eta := hrel.replace_smul i₀ hh
  have hdiag' : ∀ x : M, contractOneForm (X' i₀) (eta i₀) x = 1 := by
    intro x
    have hXi' : X' i₀ = h • X i₀ := Function.update_self i₀ (h • X i₀) X
    rw [hXi', contractOneForm_apply, smul_vf_apply, oneForm_apply_smul, ← contractOneForm_apply]
    exact inv_mul_cancel₀ (hd x)
  have hPf : partialFrame Z X' i₀.castSucc = partialFrame Z X i₀.castSucc := by
    ext a
    refine Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) a
    · rw [partialFrame_left_apply Z X' i₀.castSucc b,
        partialFrame_left_apply Z X i₀.castSucc b]
    · let idx : Fin m := ⟨b.1, lt_of_lt_of_le b.2 (Nat.le_of_lt_succ i₀.castSucc.2)⟩
      have hne : idx ≠ i₀ := Fin.ne_of_val_ne (by dsimp [idx]; exact Nat.ne_of_lt b.2)
      rw [partialFrame_right_apply, partialFrame_right_apply]
      dsimp only [X']
      rw [Function.update_of_ne hne]
  let f_tilde : C^∞⟮I, M; ℝ⟯ := f * d
  have hf_tilde : ∀ x : M, f_tilde x ≠ 0 := fun x ↦ mul_ne_zero (hf x) (hd x)
  have hsmul_eq : f_tilde • X' i₀ = f • X i₀ := by
    ext x
    have hXi' : X' i₀ = h • X i₀ := Function.update_self i₀ (h • X i₀) X
    rw [hXi', smul_vf_apply, smul_vf_apply, smul_vf_apply, smul_smul]
    congr 1
    change (f x * d x) * (d x)⁻¹ = f x
    exact mul_inv_cancel_right₀ (hd x) (f x)
  have hsym_iff : IsSymmetrizingFactor (partialFrame Z X i₀.castSucc) (X i₀) f ↔
      IsSymmetrizingFactor (partialFrame Z X' i₀.castSucc) (X' i₀) f_tilde := by
    rw [hPf, isSymmetrizingFactor_def, isSymmetrizingFactor_def, hsmul_eq]
    exact ⟨fun ⟨_, hsym⟩ ↦ ⟨hf_tilde, hsym⟩, fun ⟨_, hsym⟩ ↦ ⟨hf, hsym⟩⟩
  rw [hsym_iff, isSymmetrizingFactor_iff_isRelativeIntegratingFactor_inv hrel' i₀ hdiag' hf_tilde]
  rfl

/-- Remark 4.3: if $X_{i_0}$ is already a symmetry of
$\mathcal{S}(\mathcal{X}_{i_0 - 1})$ in a $\mathcal{Z}$-related pair, then
$1 / (X_{i_0} \lrcorner \omega_{i_0})$ is directly a relative integrating factor of
$\omega_{i_0}$ with respect to $\mathcal{S}(\Lambda_{i_0})$. -/
theorem isRelativeIntegratingFactor_inv_diag_of_symmetry [FiniteDimensional ℝ E]
    {r m : ℕ} {Z : Fin r → SmoothVF I M} {X : Fin m → SmoothVF I M}
    {eta : Fin m → SmoothForm I M ℝ 1}
    (hrel : AreZRelated Z X eta) (i₀ : Fin m)
    (hsym : IsDistributionSymmetry (partialFrame Z X i₀.castSucc) (X i₀)) :
    IsRelativeIntegratingFactor eta i₀
      ⟨fun x ↦ (contractOneForm (X i₀) (eta i₀) x)⁻¹,
        (contractOneForm (X i₀) (eta i₀)).contMDiff.inv₀
          (hrel.contract_diag_ne_zero i₀)⟩ := by
  have hf1 : ∀ x : M, (1 : C^∞⟮I, M; ℝ⟯) x ≠ 0 := fun _ ↦ one_ne_zero
  have hsym1 : IsSymmetrizingFactor (partialFrame Z X i₀.castSucc) (X i₀) 1 := by
    refine ⟨hf1, ?_⟩
    rwa [one_smul]
  have hres := (isSymmetrizingFactor_iff_isRelativeIntegratingFactor hrel i₀ hf1).mp hsym1
  have hmu_eq : (⟨fun x ↦ ((1 : C^∞⟮I, M; ℝ⟯) x * contractOneForm (X i₀) (eta i₀) x)⁻¹,
      ((1 : C^∞⟮I, M; ℝ⟯).contMDiff.mul (contractOneForm (X i₀) (eta i₀)).contMDiff).inv₀
        fun x ↦ mul_ne_zero (hf1 x) (hrel.contract_diag_ne_zero i₀ x)⟩ : C^∞⟮I, M; ℝ⟯) =
      ⟨fun x ↦ (contractOneForm (X i₀) (eta i₀) x)⁻¹,
        (contractOneForm (X i₀) (eta i₀)).contMDiff.inv₀
          (hrel.contract_diag_ne_zero i₀)⟩ := by
    ext x
    change (1 * contractOneForm (X i₀) (eta i₀) x)⁻¹ = (contractOneForm (X i₀) (eta i₀) x)⁻¹
    rw [one_mul]
  rwa [hmu_eq] at hres

/-- Remark 4.3 (`\label{rem_ventajaSim}`, solvable structure construction): given a
$\mathcal{C}^{\infty}$-structure $\langle X_1,\ldots,X_{n-r}\rangle$ for $\mathcal{Z}$ and
symmetrizing factors $f_k$ of $X_k$ with respect to $\mathcal{S}(\mathcal{X}_{k-1})$ for each
$k$, the rescaled tuple $\langle f_1 X_1, \ldots, f_{n-r} X_{n-r}\rangle$ is a solvable structure
for $\mathcal{Z}$. -/
theorem isSolvableStructure_of_symmetrizingFactors [FiniteDimensional ℝ E]
    {r m : ℕ} {Z : Fin r → SmoothVF I M} {X : Fin m → SmoothVF I M}
    (hX : IsCInfStructure Z X)
    {f : Fin m → C^∞⟮I, M; ℝ⟯}
    (hf : ∀ k : Fin m, IsSymmetrizingFactor (partialFrame Z X k.castSucc) (X k) (f k)) :
    IsSolvableStructure Z (fun k : Fin m ↦ f k • X k) := by
  let Y : Fin m → SmoothVF I M := fun k ↦ f k • X k
  intro k
  let scale : Fin (r + k.1) → C^∞⟮I, M; ℝ⟯ :=
    Fin.append (fun _ : Fin r ↦ (1 : C^∞⟮I, M; ℝ⟯))
      (fun b : Fin k.1 ↦ f ⟨b.1, lt_of_lt_of_le b.2 (Nat.le_of_lt_succ k.castSucc.2)⟩)
  have hscale_ne : ∀ a : Fin (r + k.1), ∀ x : M, scale a x ≠ 0 := by
    intro a x
    refine Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) a
    · simp [scale, Fin.append_left]
    · simp only [scale, Fin.append_right]
      exact (hf ⟨b.1, lt_of_lt_of_le b.2 (Nat.le_of_lt_succ k.castSucc.2)⟩).1 x
  have hPY_eq : ∀ a : Fin (r + k.1),
      partialFrame Z Y k.castSucc a = scale a • partialFrame Z X k.castSucc a := by
    intro a
    refine Fin.addCases (fun b ↦ ?_) (fun b ↦ ?_) a
    · rw [partialFrame_castSucc_left_apply Z Y k b,
        partialFrame_castSucc_left_apply Z X k b]
      simp [scale, Fin.append_left]
    · rw [partialFrame_right_apply, partialFrame_right_apply]
      simp [scale, Fin.append_right, Y]
  have hspan_eq : ∀ x : M,
      spanDistribution (partialFrame Z Y k.castSucc) x =
        spanDistribution (partialFrame Z X k.castSucc) x := by
    intro x
    apply le_antisymm
    · refine spanDistribution_le_of_forall fun a ↦ ?_
      rw [hPY_eq a, smul_vf_apply]
      exact Submodule.smul_mem _ _
        (generator_mem_spanDistribution (partialFrame Z X k.castSucc) a x)
    · refine spanDistribution_le_of_forall fun a ↦ ?_
      have hgen : partialFrame Z X k.castSucc a x =
          (scale a x)⁻¹ • partialFrame Z Y k.castSucc a x := by
        rw [hPY_eq a, smul_vf_apply, smul_smul, inv_mul_cancel₀ (hscale_ne a x), one_smul]
      rw [hgen]
      exact Submodule.smul_mem _ _
        (generator_mem_spanDistribution (partialFrame Z Y k.castSucc) a x)
  obtain ⟨hind, hX_br⟩ := hX k
  choose lam c hbr using hX_br
  have hpde : ∀ j : Fin (r + k.1), ∀ x : M,
      vfDeriv (partialFrame Z X k.castSucc j) (f k) x = lam j x * f k x :=
    (isSymmetrizingFactor_iff hind hbr (hf k).1).mp (hf k)
  refine ⟨fun x ↦ ?_, fun j x ↦ ?_, fun j ↦ ?_⟩
  · have hli := hind x
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro coeff hsum
    simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] at hsum
    let coeff' : Fin (r + k.1 + 1) → ℝ :=
      Fin.snoc (fun a : Fin (r + k.1) ↦ coeff a.castSucc * scale a x)
        (coeff (Fin.last (r + k.1)) * f k x)
    let vfam : Fin (r + k.1 + 1) → TangentSpace I x :=
      Fin.snoc (fun a : Fin (r + k.1) ↦ partialFrame Z X k.castSucc a x) (X k x)
    have hsum' : ∑ idx : Fin (r + k.1 + 1), coeff' idx • vfam idx = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [coeff', vfam, Fin.snoc_castSucc, Fin.snoc_last]
      have hterm : ∑ a : Fin (r + k.1), (coeff a.castSucc * scale a x) •
          partialFrame Z X k.castSucc a x =
          ∑ a : Fin (r + k.1), coeff a.castSucc •
            partialFrame Z (fun k ↦ f k • X k) k.castSucc a x := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hpa : partialFrame Z (fun k ↦ f k • X k) k.castSucc a =
            scale a • partialFrame Z X k.castSucc a := hPY_eq a
        rw [hpa, smul_vf_apply, mul_smul]
      rw [hterm]
      have hlast : (coeff (Fin.last (r + k.1)) * f k x) • X k x =
          coeff (Fin.last (r + k.1)) • (f k • X k) x := by
        rw [smul_vf_apply, mul_smul]
      rw [hlast]
      exact hsum
    have hzero := hli coeff' hsum'
    intro idx
    refine Fin.lastCases ?_ ?_ idx
    · have hl := hzero (Fin.last (r + k.1))
      simp only [coeff', Fin.snoc_last, mul_eq_zero] at hl
      exact hl.resolve_right ((hf k).1 x)
    · intro a
      have ha := hzero a.castSucc
      simp only [coeff', Fin.snoc_castSucc, mul_eq_zero] at ha
      exact ha.resolve_right (hscale_ne a x)
  · rw [hspan_eq x, hPY_eq j, mlieBracket_swap (V := ⇑(Y k))
        (W := ⇑(scale j • partialFrame Z X k.castSucc j)),
      Pi.neg_apply, mlieBracket_smul_left_apply, neg_add,
      mlieBracket_swap (V := ⇑(partialFrame Z X k.castSucc j)) (W := ⇑(Y k)),
      Pi.neg_apply, smul_neg, neg_neg, neg_smul, neg_neg]
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.smul_mem _ _
        (generator_mem_spanDistribution (partialFrame Z X k.castSucc) j x)
    · exact Submodule.smul_mem _ _ ((hf k).2 j x)
  · let scaleInv : Fin (r + k.1) → C^∞⟮I, M; ℝ⟯ :=
      fun l ↦ ⟨fun x ↦ (scale l x)⁻¹, (scale l).contMDiff.inv₀ (hscale_ne l)⟩
    have hscaleInv_apply : ∀ (l : Fin (r + k.1)) (x : M), scaleInv l x = (scale l x)⁻¹ :=
      fun _ _ ↦ rfl
    let cY : Fin (r + k.1) → C^∞⟮I, M; ℝ⟯ := fun l ↦
      (if l = j then vfDeriv (Y k) (scale j) * scaleInv j else 0) +
        scale j * (f k * c j l) * scaleInv l
    refine ⟨cY, fun x ↦ ?_⟩
    rw [hPY_eq j, mlieBracket_swap (V := ⇑(Y k))
        (W := ⇑(scale j • partialFrame Z X k.castSucc j)),
      Pi.neg_apply, mlieBracket_smul_left_apply, neg_add,
      mlieBracket_swap (V := ⇑(partialFrame Z X k.castSucc j)) (W := ⇑(Y k)),
      Pi.neg_apply, smul_neg, neg_neg, neg_smul, neg_neg]
    have hbr_Yk : mlieBracket I (Y k) (partialFrame Z X k.castSucc j) x =
        ∑ l : Fin (r + k.1), (f k x * c j l x) • partialFrame Z X k.castSucc l x := by
      dsimp only [Y]
      rw [mlieBracket_smul_left_apply, hbr j x, hpde j x]
      have hzero : -(lam j x * f k x) • X k x +
          f k x • (lam j x • X k x +
            ∑ l : Fin (r + k.1), c j l x • partialFrame Z X k.castSucc l x) =
          ∑ l : Fin (r + k.1), (f k x * c j l x) • partialFrame Z X k.castSucc l x := by
        rw [smul_add, Finset.smul_sum, neg_smul, mul_smul]
        simp only [mul_smul]
        module
      exact hzero
    rw [hbr_Yk, Finset.smul_sum]
    have hrhs : ∑ l : Fin (r + k.1), cY l x • partialFrame Z Y k.castSucc l x =
        ∑ l : Fin (r + k.1),
          ((if l = j then vfDeriv (Y k) (scale j) x • partialFrame Z X k.castSucc l x else 0) +
            (scale j x * (f k x * c j l x)) • partialFrame Z X k.castSucc l x) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hPY_eq l, smul_vf_apply, smul_smul]
      by_cases hlj : l = j
      · subst hlj
        have hcY_eq : cY l x =
            vfDeriv (Y k) (scale l) x * (scale l x)⁻¹ +
              scale l x * (f k x * c l l x) * (scale l x)⁻¹ := by
          dsimp only [cY]
          simp only [↓reduceIte]
          change vfDeriv (Y k) (scale l) x * scaleInv l x +
            scale l x * (f k x * c l l x) * scaleInv l x = _
          rw [hscaleInv_apply]
        rw [hcY_eq]
        simp only [↓reduceIte]
        have h1 : (vfDeriv (Y k) (scale l) x * (scale l x)⁻¹ +
            scale l x * (f k x * c l l x) * (scale l x)⁻¹) * scale l x =
            vfDeriv (Y k) (scale l) x + scale l x * (f k x * c l l x) := by
          calc
            (vfDeriv (Y k) (scale l) x * (scale l x)⁻¹ +
                scale l x * (f k x * c l l x) * (scale l x)⁻¹) * scale l x
                = vfDeriv (Y k) (scale l) x * ((scale l x)⁻¹ * scale l x) +
                    scale l x * (f k x * c l l x) * ((scale l x)⁻¹ * scale l x) := by ring
            _ = vfDeriv (Y k) (scale l) x + scale l x * (f k x * c l l x) := by
                  rw [inv_mul_cancel₀ (hscale_ne l x), mul_one, mul_one]
        rw [h1, add_smul]
      · have hcY_eq : cY l x = scale j x * (f k x * c j l x) * (scale l x)⁻¹ := by
          dsimp only [cY]
          simp only [hlj, ↓reduceIte, zero_add]
          change scale j x * (f k x * c j l x) * scaleInv l x = _
          rw [hscaleInv_apply]
        rw [hcY_eq]
        simp only [hlj, ↓reduceIte, zero_add]
        rw [inv_mul_cancel_right₀ (hscale_ne l x) (scale j x * (f k x * c j l x))]
    rw [hrhs, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j]
    simp only [Finset.mem_univ, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    exact (mul_smul (scale j x) (f k x * c j l x) (partialFrame Z X k.castSucc l x)).symm

end RelativeIntegratingFactors

end Papers.arxiv_2305_07509
