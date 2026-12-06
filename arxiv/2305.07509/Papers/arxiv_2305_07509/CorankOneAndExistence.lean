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

public import Papers.arxiv_2305_07509.DistributionsAndSymmetries

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.Distribution.FlatChart
import TauCeti.Geometry.Manifold.Distribution.VectorBundle
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Integrating Factors, Symmetrizing Factors in Corank One, and Local Existence

This module formalizes Section 2.1 and Section 2.2 of `arXiv:2305.07509v1`, relating integrating
factors of a Frobenius-
integrable 1-form to symmetries of its kernel distribution, establishing the inverse-product
correspondence for symmetrizing factors in corank 1, proving local existence of symmetrizing
factors for $\mathcal{C}^{\infty}$-symmetries of involutive distributions of arbitrary rank via
Frobenius flat charts, and exhibiting the global counterexample on $\mathbb{R}^4$ showing that
global symmetrizing factors need not exist even when local ones always do.

## Main declarations

- `Papers.arxiv_2305_07509.IsSymmetryOfOneFormKernel`: invariance of $\ker(\alpha)$ under
  Lie bracket with a smooth vector field `V`.
- `Papers.arxiv_2305_07509.isIntegratingFactor_iff_exists_symmetry`: Sherring--Prince theorem
  characterizing integrating factors $\mu$ of a nowhere-vanishing Frobenius-integrable 1-form
  $\alpha$ via symmetries $V$ of $\ker(\alpha)$ with $\mu = (V \lrcorner \alpha)^{-1}$.
- `Papers.arxiv_2305_07509.isSymmetryOfOneFormKernel_smul_iff_isIntegratingFactor_inv` and
  `Papers.arxiv_2305_07509.isSymmetryOfOneFormKernel_smul_iff_isIntegratingFactor`: reciprocal
  relation between symmetrizing factors $f$ of a transverse field $X$ and integrating factors
  $1/f$ (respectively $1/(f(X \lrcorner \alpha))$) of $\alpha$.
- `Papers.arxiv_2305_07509.exists_local_symmetrizingFactor` and
  `Papers.arxiv_2305_07509.exists_local_symmetrizingFactor_corank_one`: local existence of a
  symmetrizing factor for any $\mathcal{C}^{\infty}$-symmetry of an involutive distribution of
  rank $r < \dim M$.
- `Papers.arxiv_2305_07509.exists_local_symmetry_factorization`,
  `Papers.arxiv_2305_07509.exists_local_symmetrizing_pde_solution`, and
  `Papers.arxiv_2305_07509.isSymmetrizingFactor_iff_mul_firstIntegral`: local factorization
  $X = hY$, local compatibility of $Z_i(f) = \lambda_i f$, and global classification of
  symmetrizing factors modulo first integrals.
- `Papers.arxiv_2305_07509.counterexampleZ0`, `Papers.arxiv_2305_07509.counterexampleX`,
  `Papers.arxiv_2305_07509.not_exists_global_symmetrizing_pde_solution`, and
  `Papers.arxiv_2305_07509.not_exists_global_symmetrizingFactor_counterexample`: global
  counterexample on $\mathbb{R}^4$ with a periodic orbit forcing $\exp(2\pi) = 1$.

## Source correspondence

- `01_estilo_Arxiv_original.tex` (`arXiv:2305.07509v1`):
  - Section 2.1:
    - Theorem 2.1: `isIntegratingFactor_iff_exists_symmetry`.
    - Theorem 2.2: `exists_local_symmetrizingFactor_corank_one`.
    - Lemma 2.1:
      `isSymmetryOfOneFormKernel_smul_iff_isIntegratingFactor_inv`.
    - Theorem 2.3:
      `isSymmetryOfOneFormKernel_smul_iff_isIntegratingFactor`.
  - Section 2.2:
    - Theorem 2.4 (`\label{theor_symfactor}`, eq. `\label{cuenta}`):
      `exists_local_symmetrizingFactor`.
    - Corollary 2.2:
      - (1): `exists_local_symmetry_factorization`.
      - (2): `exists_local_symmetrizing_pde_solution`.
      - (3): `isSymmetrizingFactor_iff_mul_firstIntegral`.

## Formalization Notes

- Corollary 2.2 (`\label{corosymfactor}` (1)--(2), `arXiv:2305.07509v1`, lines 528--541) omits
  the local quantifier ("at least locally", present in Theorem 2.4) when stating that any
  $\mathcal{C}^\infty$-symmetry $X$ factors globally as $X = hY$ and that $Z_i(f) = \lambda_i f$
  is globally compatible. Formalized locally in `exists_local_symmetry_factorization` and
  `exists_local_symmetrizing_pde_solution`, with an explicit global obstruction on $\mathbb{R}^4$
  in `not_exists_global_symmetrizing_pde_solution` and
  `not_exists_global_symmetrizingFactor_counterexample`.
-/

@[expose] public section

open Bundle Filter Manifold VectorField TauCeti
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2305_07509

section CorankOne

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth vector field `V` is a symmetry of the kernel distribution $\ker(\alpha)$ of a
smooth 1-form $\alpha$ if $[V, Z](x) \in \ker(\alpha_x)$ whenever $Z(y) \in \ker(\alpha_y)$
for all $y \in M$. -/
def IsSymmetryOfOneFormKernel (alpha : SmoothForm I M ℝ 1) (V : SmoothVF I M) : Prop :=
  ∀ Z : SmoothVF I M, (∀ x : M, Z x ∈ RoughForm.ker alpha.1 x) →
    ∀ x : M, mlieBracket I V Z x ∈ RoughForm.ker alpha.1 x

/-- If $\mathcal{Z} = \mathcal{S}(Z)$ equals $\ker(\alpha)$, then any symmetry of $\ker(\alpha)$
is a symmetry of $\mathcal{Z}$. -/
theorem IsSymmetryOfOneFormKernel.isDistributionSymmetry {r : ℕ}
    {alpha : SmoothForm I M ℝ 1} {Z : Fin r → SmoothVF I M} {V : SmoothVF I M}
    (hker : ∀ x : M, spanDistribution Z x = RoughForm.ker alpha.1 x)
    (hV : IsSymmetryOfOneFormKernel alpha V) :
    IsDistributionSymmetry Z V := by
  intro i x
  rw [hker x]
  exact hV (Z i) (fun y ↦ hker y ▸ generator_mem_spanDistribution Z i y) x

/-- Cartan's evaluation identity for the exterior derivative of a smooth 1-form `eta`:
$d\eta_x(V_x, W_x) = V_x(\eta(W)) - W_x(\eta(V)) - \eta_x([V, W]_x)$. -/
theorem mextDeriv_oneForm_apply_pair (eta : SmoothForm I M ℝ 1)
    (V W : SmoothVF I M) (x : M) :
    mextDeriv eta.1 x ![V x, W x] =
      mvfderiv I (fun y ↦ eta.1 y ![W y]) x (V x) -
        mvfderiv I (fun y ↦ eta.1 y ![V y]) x (W x) -
        eta.1 x ![mlieBracket I V W x] := by
  have hcartan := SmoothForm.lieDeriv_eq_interior_mextDeriv_add V eta
  have hpt : (SmoothForm.lieDeriv V eta).1 x ![W x] =
      (((mextDerivₗ I 1 eta).interior V).1 x ![W x]) +
        ((mextDerivₗ I 0 (eta.interior V)).1 x ![W x]) := by
    rw [hcartan, SmoothForm.add_toRoughForm, Pi.add_apply, ContinuousAlternatingMap.add_apply]
  rw [SmoothForm.lieDeriv_apply_one V W eta x] at hpt
  have h1 : ((mextDerivₗ I 1 eta).interior V).1 x ![W x] = mextDeriv eta.1 x ![V x, W x] := by
    rw [SmoothForm.interior_apply, mextDerivₗ_apply]
  have h0_eq : eta.interior V = SmoothForm.ofFunction (contractOneForm V eta) := by
    ext y a
    have ha : a = 0 := Subsingleton.elim a 0
    rw [ha, SmoothForm.interior_apply, SmoothForm.coe_ofFunction,
      RoughForm.ofFunction_apply, contractOneForm_apply]
    have hcons : (Matrix.vecCons (V y) (0 : Fin 0 → TangentSpace I y)) = ![V y] := by
      ext j; fin_cases j; rfl
    rw [hcons]
  have h2 : (mextDerivₗ I 0 (eta.interior V)).1 x ![W x] =
      mvfderiv I (fun y ↦ eta.1 y ![V y]) x (W x) := by
    have hcf : (⇑(contractOneForm V eta) : M → ℝ) = fun y ↦ eta.1 y ![V y] :=
      funext fun y ↦ contractOneForm_apply V eta y
    rw [h0_eq, mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction_apply,
      ← mvfderiv_apply_eq_mfderiv_apply, hcf]
  rw [h1, h2] at hpt
  linarith

/-- If `eta` is a smooth 1-form, `V` is a smooth vector field with `eta(V) = 1`, and `d(eta)`
vanishes on pairs `(V x, p)` with `p ∈ ker(eta x)` and on pairs `(p, q)` with
`p, q ∈ ker(eta x)`, then `d(eta) = 0`. -/
theorem mextDeriv_eq_zero_of_transverse_and_ker (eta : SmoothForm I M ℝ 1)
    (V : SmoothVF I M) (hV1 : ∀ x : M, eta.1 x ![V x] = 1)
    (hVp : ∀ x : M, ∀ p ∈ RoughForm.ker eta.1 x, mextDeriv eta.1 x ![V x, p] = 0)
    (hpq : ∀ x : M, ∀ p ∈ RoughForm.ker eta.1 x, ∀ q ∈ RoughForm.ker eta.1 x,
      mextDeriv eta.1 x ![p, q] = 0) :
    mextDerivₗ I 1 eta = 0 := by
  ext x a
  have ha_eq : a = ![a 0, a 1] := by ext i; fin_cases i <;> rfl
  rw [ha_eq, mextDerivₗ_apply]
  let p : Fin 2 → TangentSpace I x := fun i ↦ a i - (eta.1 x ![a i]) • V x
  have hp_ker : ∀ i : Fin 2, p i ∈ RoughForm.ker eta.1 x := by
    intro i
    rw [RoughForm.mem_ker]
    have hsub : p i = a i + (-(eta.1 x ![a i])) • V x := by simp [p, sub_eq_add_neg]
    rw [hsub, oneForm_apply_add, oneForm_apply_smul, hV1 x]
    ring
  have ha_decomp : ∀ i : Fin 2, a i = p i + (eta.1 x ![a i]) • V x := fun i ↦ by simp [p]
  let β := mextDeriv eta.1 x
  have hstep1 : β ![a 0, a 1] = β ![p 0, a 1] + (eta.1 x ![a 0]) * β ![V x, a 1] := by
    have hupd : (![a 0, a 1] : Fin 2 → TangentSpace I x) =
        Function.update ![p 0, a 1] 0 (p 0 + (eta.1 x ![a 0]) • V x) := by
      ext k; fin_cases k
      · exact ha_decomp 0
      · rfl
    have hadd := β.map_update_add ![p 0, a 1] 0 (p 0) ((eta.1 x ![a 0]) • V x)
    rw [← hupd] at hadd
    have hupd2 : Function.update (![p 0, a 1] : Fin 2 → TangentSpace I x) 0
        ((eta.1 x ![a 0]) • V x) =
        Function.update ![V x, a 1] 0 ((eta.1 x ![a 0]) • V x) := by
      ext k; fin_cases k <;> rfl
    have hsm := β.map_update_smul ![V x, a 1] 0 (eta.1 x ![a 0]) (V x)
    rw [← hupd2] at hsm
    have h0 : Function.update (![p 0, a 1] : Fin 2 → TangentSpace I x) 0 (p 0) =
        ![p 0, a 1] := by ext k; fin_cases k <;> rfl
    have h1 : Function.update (![V x, a 1] : Fin 2 → TangentSpace I x) 0 (V x) =
        ![V x, a 1] := by ext k; fin_cases k <;> rfl
    rw [h0] at hadd
    rw [h1] at hsm
    rw [hadd, hsm, smul_eq_mul]
  have hstep2 : β ![p 0, a 1] = β ![p 0, p 1] + (eta.1 x ![a 1]) * β ![p 0, V x] := by
    have hupd : (![p 0, a 1] : Fin 2 → TangentSpace I x) =
        Function.update ![p 0, p 1] 1 (p 1 + (eta.1 x ![a 1]) • V x) := by
      ext k; fin_cases k
      · rfl
      · exact ha_decomp 1
    have hadd := β.map_update_add ![p 0, p 1] 1 (p 1) ((eta.1 x ![a 1]) • V x)
    rw [← hupd] at hadd
    have hupd2 : Function.update (![p 0, p 1] : Fin 2 → TangentSpace I x) 1
        ((eta.1 x ![a 1]) • V x) =
        Function.update ![p 0, V x] 1 ((eta.1 x ![a 1]) • V x) := by
      ext k; fin_cases k <;> rfl
    have hsm := β.map_update_smul ![p 0, V x] 1 (eta.1 x ![a 1]) (V x)
    rw [← hupd2] at hsm
    have h0 : Function.update (![p 0, p 1] : Fin 2 → TangentSpace I x) 1 (p 1) =
        ![p 0, p 1] := by ext k; fin_cases k <;> rfl
    have h1 : Function.update (![p 0, V x] : Fin 2 → TangentSpace I x) 1 (V x) =
        ![p 0, V x] := by ext k; fin_cases k <;> rfl
    rw [h0] at hadd
    rw [h1] at hsm
    rw [hadd, hsm, smul_eq_mul]
  have hstep3 : β ![V x, a 1] = β ![V x, p 1] + (eta.1 x ![a 1]) * β ![V x, V x] := by
    have hupd : (![V x, a 1] : Fin 2 → TangentSpace I x) =
        Function.update ![V x, p 1] 1 (p 1 + (eta.1 x ![a 1]) • V x) := by
      ext k; fin_cases k
      · rfl
      · exact ha_decomp 1
    have hadd := β.map_update_add ![V x, p 1] 1 (p 1) ((eta.1 x ![a 1]) • V x)
    rw [← hupd] at hadd
    have hupd2 : Function.update (![V x, p 1] : Fin 2 → TangentSpace I x) 1
        ((eta.1 x ![a 1]) • V x) =
        Function.update ![V x, V x] 1 ((eta.1 x ![a 1]) • V x) := by
      ext k; fin_cases k <;> rfl
    have hsm := β.map_update_smul ![V x, V x] 1 (eta.1 x ![a 1]) (V x)
    rw [← hupd2] at hsm
    have h0 : Function.update (![V x, p 1] : Fin 2 → TangentSpace I x) 1 (p 1) =
        ![V x, p 1] := by ext k; fin_cases k <;> rfl
    have h1 : Function.update (![V x, V x] : Fin 2 → TangentSpace I x) 1 (V x) =
        ![V x, V x] := by ext k; fin_cases k <;> rfl
    rw [h0] at hadd
    rw [h1] at hsm
    rw [hadd, hsm, smul_eq_mul]
  have hp0V : β ![p 0, V x] = -β ![V x, p 0] := by
    have hsw := β.map_swap ![V x, p 0] Fin.zero_ne_one
    have heq : ((![V x, p 0] : Fin 2 → TangentSpace I x) ∘ Equiv.swap 0 1) = ![p 0, V x] := by
      ext k; fin_cases k <;> rfl
    rw [heq] at hsw
    exact hsw
  have hVV : β ![V x, V x] = 0 := β.map_eq_zero_of_eq ![V x, V x] (by simp) Fin.zero_ne_one
  have hzero_val : ((0 : SmoothForm I M ℝ 2).1 x) ![a 0, a 1] = 0 := rfl
  rw [hstep1, hstep2, hstep3, hp0V, hVV, hpq x (p 0) (hp_ker 0) (p 1) (hp_ker 1),
    hVp x (p 0) (hp_ker 0), hVp x (p 1) (hp_ker 1), hzero_val]
  ring

/-- **Theorem 2.1** (`\label{sherring21}`, Sherring--Prince 1992): on a Hausdorff $\sigma$-compact
finite-dimensional smooth manifold `M`, a nowhere-vanishing smooth function $\mu$ is an integrating
factor for a nowhere-vanishing Frobenius-integrable 1-form $\alpha$ if and only if there exists
a smooth symmetry $V$ of $\ker(\alpha)$ with $V \lrcorner \alpha \neq 0$ everywhere and
$\mu = (V \lrcorner \alpha)^{-1}$. -/
theorem isIntegratingFactor_iff_exists_symmetry [FiniteDimensional ℝ E] [T2Space M]
    [SigmaCompactSpace M] {alpha : SmoothForm I M ℝ 1} (halpha : ∀ x : M, alpha.1 x ≠ 0)
    (hFrob : IsFrobeniusIntegrableOneForm alpha) {mu : C^∞⟮I, M; ℝ⟯}
    (hmu : ∀ x : M, mu x ≠ 0) :
    IsIntegratingFactor alpha mu ↔
      ∃ V : SmoothVF I M, IsSymmetryOfOneFormKernel alpha V ∧
        (∀ x : M, contractOneForm V alpha x ≠ 0) ∧
        (∀ x : M, mu x = (contractOneForm V alpha x)⁻¹) := by
  constructor
  · rintro ⟨_, hdeta⟩
    let t : ∀ x : M, Set (TangentSpace I x) :=
      fun x ↦ {v : TangentSpace I x | alpha.1 x ![v] = (mu x)⁻¹}
    have ht_conv : ∀ x : M, Convex ℝ (t x) := by
      intro x u hu w hw a b ha hb hab
      change alpha.1 x ![a • u + b • w] = (mu x)⁻¹
      rw [oneForm_apply_add, oneForm_apply_smul, oneForm_apply_smul, hu, hw]
      calc
        a * (mu x)⁻¹ + b * (mu x)⁻¹ = (a + b) * (mu x)⁻¹ := by ring
        _ = 1 * (mu x)⁻¹ := by rw [hab]
        _ = (mu x)⁻¹ := one_mul _
    have hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ s_loc : (x : M) → TangentSpace I x,
        (CMDiff[U] ∞ (T% s_loc)) ∧ (∀ y ∈ U, s_loc y ∈ t y) := by
      intro x₀
      obtain ⟨v₀, hv₀⟩ : ∃ v₀ : TangentSpace I x₀, alpha.1 x₀ ![v₀] ≠ 0 := by
        by_contra hall
        push Not at hall
        apply halpha x₀
        ext f
        have hf : f = ![f 0] := by ext i; fin_cases i; rfl
        rw [hf]
        exact hall (f 0)
      obtain ⟨W₀, hW₀⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := E) ∞ x₀ v₀
      have hW₀_apply : W₀ x₀ = v₀ := by
        simpa only [ContMDiffSection.evalLinearMap_apply] using hW₀
      let U : Set M := {y : M | contractOneForm W₀ alpha y ≠ 0}
      have hU_open : IsOpen U :=
        isOpen_ne_fun (contractOneForm W₀ alpha).contMDiff.continuous continuous_const
      have hx₀U : x₀ ∈ U := by
        change contractOneForm W₀ alpha x₀ ≠ 0
        rw [contractOneForm_apply, hW₀_apply]
        exact hv₀
      let denom : M → ℝ := fun y ↦ mu y * contractOneForm W₀ alpha y
      have hdenom_sm : ContMDiff I 𝓘(ℝ) ∞ denom :=
        mu.contMDiff.mul (contractOneForm W₀ alpha).contMDiff
      have hdenom_ne : ∀ y ∈ U, denom y ≠ 0 :=
        fun y hy ↦ mul_ne_zero (hmu y) hy
      let s_loc : (y : M) → TangentSpace I y := fun y ↦ (denom y)⁻¹ • W₀ y
      refine ⟨U, hU_open.mem_nhds hx₀U, s_loc, ?_, fun y hy ↦ ?_⟩
      · exact (hdenom_sm.contMDiffOn.inv₀ hdenom_ne).smul_section W₀.contMDiff.contMDiffOn
      · change alpha.1 y ![(denom y)⁻¹ • W₀ y] = (mu y)⁻¹
        rw [oneForm_apply_smul, ← contractOneForm_apply]
        dsimp only [denom]
        rw [mul_inv, mul_assoc, inv_mul_cancel₀ hy, mul_one]
    obtain ⟨V, hV⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (TangentSpace I) t
      ht_conv hloc
    have hV_ne : ∀ x : M, contractOneForm V alpha x ≠ 0 := by
      intro x
      rw [contractOneForm_apply, hV x]
      exact inv_ne_zero (hmu x)
    have hV_mu : ∀ x : M, mu x = (contractOneForm V alpha x)⁻¹ := by
      intro x
      rw [contractOneForm_apply, hV x, inv_inv]
    refine ⟨V, ?_, hV_ne, hV_mu⟩
    intro Z hZ x
    rw [RoughForm.mem_ker]
    let eta : SmoothForm I M ℝ 1 := mu • alpha
    have heta_Z : ∀ y : M, eta.1 y ![Z y] = 0 := by
      intro y
      rw [SmoothForm.smul_contMDiffMap_apply, RoughForm.mem_ker.mp (hZ y), smul_zero]
    have heta_V : ∀ y : M, eta.1 y ![V y] = 1 := by
      intro y
      rw [SmoothForm.smul_contMDiffMap_apply, hV y, smul_eq_mul, mul_inv_cancel₀ (hmu y)]
    have hd0 : mextDeriv eta.1 x ![V x, Z x] = 0 := by
      have h0 := congrArg (fun φ : SmoothForm I M ℝ 2 ↦ φ.1 x ![V x, Z x]) hdeta
      rw [mextDerivₗ_apply] at h0
      exact h0
    have hcartan := mextDeriv_oneForm_apply_pair eta V Z x
    have hfunZ : (fun y ↦ eta.1 y ![Z y]) = fun _ ↦ (0 : ℝ) := funext heta_Z
    have hfunV : (fun y ↦ eta.1 y ![V y]) = fun _ ↦ (1 : ℝ) := funext heta_V
    rw [hd0, hfunZ, hfunV, mvfderiv_const, mvfderiv_const] at hcartan
    simp only [zero_apply, sub_zero, zero_sub] at hcartan
    have heta_br : eta.1 x ![mlieBracket I V Z x] = 0 := neg_eq_zero.mp hcartan.symm
    rw [SmoothForm.smul_contMDiffMap_apply, smul_eq_mul, mul_eq_zero] at heta_br
    exact heta_br.resolve_left (hmu x)
  · rintro ⟨V, hV_sym, hV_ne, hV_mu⟩
    refine ⟨hmu, ?_⟩
    let eta : SmoothForm I M ℝ 1 := mu • alpha
    have heta_V : ∀ x : M, eta.1 x ![V x] = 1 := by
      intro x
      rw [SmoothForm.smul_contMDiffMap_apply, hV_mu x, ← contractOneForm_apply, smul_eq_mul,
        inv_mul_cancel₀ (hV_ne x)]
    have hker_eq : ∀ x : M, RoughForm.ker eta.1 x = RoughForm.ker alpha.1 x := by
      intro x
      ext v
      simp only [RoughForm.mem_ker, eta, SmoothForm.smul_contMDiffMap_apply, smul_eq_mul,
        mul_eq_zero, or_iff_right_iff_imp]
      exact fun h ↦ absurd h (hmu x)
    refine mextDeriv_eq_zero_of_transverse_and_ker eta V heta_V ?_ ?_
    · intro x₀ p hp
      rw [hker_eq x₀] at hp
      obtain ⟨W₀, hW₀⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := E) ∞ x₀ p
      have hW₀_apply : W₀ x₀ = p := by
        simpa only [ContMDiffSection.evalLinearMap_apply] using hW₀
      let coeff : C^∞⟮I, M; ℝ⟯ := contractOneForm W₀ eta
      let W : SmoothVF I M := W₀ - coeff • V
      have hW_ker : ∀ y : M, W y ∈ RoughForm.ker alpha.1 y := by
        intro y
        rw [← hker_eq y, RoughForm.mem_ker]
        have hWy : W y = W₀ y + (-coeff y) • V y := by
          simp [W, sub_eq_add_neg]
        rw [hWy, oneForm_apply_add, oneForm_apply_smul, heta_V y]
        have hcy : coeff y = eta.1 y ![W₀ y] := contractOneForm_apply W₀ eta y
        rw [hcy]
        ring
      have hWx₀ : W x₀ = p := by
        have hc0 : coeff x₀ = 0 := by
          rw [contractOneForm_apply, hW₀_apply, ← RoughForm.mem_ker, hker_eq x₀]
          exact hp
        simp [W, hc0, hW₀_apply]
      have hbr_ker : alpha.1 x₀ ![mlieBracket I V W x₀] = 0 :=
        RoughForm.mem_ker.mp (hV_sym W hW_ker x₀)
      have heta_W : ∀ y : M, eta.1 y ![W y] = 0 := by
        intro y
        rw [← RoughForm.mem_ker, hker_eq y]
        exact hW_ker y
      have hcartan := mextDeriv_oneForm_apply_pair eta V W x₀
      have hfunW : (fun y ↦ eta.1 y ![W y]) = fun _ ↦ (0 : ℝ) := funext heta_W
      have hfunV : (fun y ↦ eta.1 y ![V y]) = fun _ ↦ (1 : ℝ) := funext heta_V
      rw [hWx₀, hfunW, hfunV, mvfderiv_const, mvfderiv_const, SmoothForm.smul_contMDiffMap_apply,
        hbr_ker, smul_zero] at hcartan
      simp only [zero_apply, sub_zero] at hcartan
      exact hcartan
    · intro x₀ p hp q hq
      rw [hker_eq x₀] at hp hq
      have hdalpha : mextDeriv alpha.1 x₀ ![p, q] = 0 :=
        (isFrobeniusIntegrableOneForm_iff_ker halpha).mp hFrob x₀ p hp q hq
      have hwedge : eta.1 = (RoughForm.ofFunction I mu).wedge alpha.1 := by
        ext y b
        rw [SmoothForm.coe_smul_contMDiffMap, RoughForm.ofFunction_wedge_apply]
        rfl
      have hleib := SmoothForm.mextDeriv_wedge_apply (SmoothForm.ofFunction mu) alpha x₀ ![p, q]
      have hof : (SmoothForm.ofFunction mu).1 = RoughForm.ofFunction I mu :=
        SmoothForm.coe_ofFunction mu
      rw [hof] at hleib
      have hcast :
          ((![p, q] : Fin 2 → TangentSpace I x₀) ∘ Fin.cast (zero_add 2).symm) = ![p, q] := by
        ext i; fin_cases i <;> rfl
      have hcast' : (fun i ↦ (![p, q] : Fin 2 → TangentSpace I x₀) (Fin.cast (zero_add 2).symm i)) =
          ![p, q] := hcast
      have hdp : mextDeriv (RoughForm.ofFunction I mu) x₀ ![p] = mvfderiv I mu x₀ p := by
        rw [mextDeriv_ofFunction_apply]; rfl
      have hdq : mextDeriv (RoughForm.ofFunction I mu) x₀ ![q] = mvfderiv I mu x₀ q := by
        rw [mextDeriv_ofFunction_apply]; rfl
      change mextDeriv eta.1 x₀ ![p, q] = 0
      rw [hwedge, hleib, hcast, RoughForm.wedge_apply_one_one, hdp, hdq,
        RoughForm.ofFunction_wedge_apply, hcast', hdalpha,
        RoughForm.mem_ker.mp hp, RoughForm.mem_ker.mp hq]
      ring

/-- **Lemma 2.1**: if $\alpha$ is a nowhere-vanishing
Frobenius-integrable 1-form and $X$ is a smooth vector field with $X \lrcorner \alpha = 1$, then a
nowhere-vanishing smooth function $f$ makes $fX$ a symmetry of $\ker(\alpha)$ if and only if
$1/f$ is an integrating factor for $\alpha$. -/
theorem isSymmetryOfOneFormKernel_smul_iff_isIntegratingFactor_inv [FiniteDimensional ℝ E]
    [T2Space M] [SigmaCompactSpace M] {alpha : SmoothForm I M ℝ 1}
    (halpha : ∀ x : M, alpha.1 x ≠ 0) (hFrob : IsFrobeniusIntegrableOneForm alpha)
    {X : SmoothVF I M} (hX : ∀ x : M, contractOneForm X alpha x = 1)
    {f : C^∞⟮I, M; ℝ⟯} (hf : ∀ x : M, f x ≠ 0) :
    IsSymmetryOfOneFormKernel alpha (f • X) ↔
      IsIntegratingFactor alpha ⟨fun x ↦ (f x)⁻¹, f.contMDiff.inv₀ hf⟩ := by
  let mu : C^∞⟮I, M; ℝ⟯ := ⟨fun x ↦ (f x)⁻¹, f.contMDiff.inv₀ hf⟩
  have hmu : ∀ x : M, mu x ≠ 0 := fun x ↦ inv_ne_zero (hf x)
  rw [isIntegratingFactor_iff_exists_symmetry halpha hFrob hmu]
  constructor
  · intro hsym
    refine ⟨f • X, hsym, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [contractOneForm_apply, smul_vf_apply, oneForm_apply_smul, ← contractOneForm_apply,
        hX x, mul_one]
      exact hf x
    · rw [contractOneForm_apply, smul_vf_apply, oneForm_apply_smul, ← contractOneForm_apply,
        hX x, mul_one]
      rfl
  · rintro ⟨V, hV_sym, hV_ne, hV_mu⟩
    have hV_eq : ∀ x : M, contractOneForm V alpha x = f x := by
      intro x
      have h1 : (f x)⁻¹ = (contractOneForm V alpha x)⁻¹ := hV_mu x
      exact inv_injective h1.symm
    let W : SmoothVF I M := V - f • X
    have hW_ker : ∀ x : M, W x ∈ RoughForm.ker alpha.1 x := by
      intro x
      rw [RoughForm.mem_ker]
      have hWx : W x = V x + (-f x) • X x := by simp [W, sub_eq_add_neg]
      rw [hWx, oneForm_apply_add, oneForm_apply_smul, ← contractOneForm_apply,
        ← contractOneForm_apply, hV_eq x, hX x]
      ring
    intro Z hZ x
    rw [RoughForm.mem_ker]
    have hbr_eq : mlieBracket I (f • X) Z x = mlieBracket I V Z x - mlieBracket I W Z x := by
      have hfX : (⇑(f • X) : (y : M) → TangentSpace I y) = ⇑V + (-⇑W) := by
        ext y
        simp [W, sub_eq_add_neg]
      have hnegW_md : MDifferentiableAt I I.tangent (fun y ↦ ((-⇑W) y : TangentBundle I M)) x :=
        (-W).contMDiff.mdifferentiableAt (by simp)
      rw [hfX, mlieBracket_add_left (V.contMDiff.mdifferentiableAt (by simp)) hnegW_md,
        VectorField.mlieBracket_neg_left, sub_eq_add_neg]
    rw [hbr_eq, sub_eq_add_neg, oneForm_apply_add, ← neg_one_smul ℝ (mlieBracket I W Z x),
      oneForm_apply_smul]
    have hVZ0 : alpha.1 x ![mlieBracket I V Z x] = 0 :=
      RoughForm.mem_ker.mp (hV_sym Z hZ x)
    have hWZ0 : alpha.1 x ![mlieBracket I W Z x] = 0 := by
      have hd0 : mextDeriv alpha.1 x ![W x, Z x] = 0 :=
        (isFrobeniusIntegrableOneForm_iff_ker halpha).mp hFrob x (W x) (hW_ker x) (Z x) (hZ x)
      have hcartan := mextDeriv_oneForm_apply_pair alpha W Z x
      have hfunZ : (fun y ↦ alpha.1 y ![Z y]) = fun _ ↦ (0 : ℝ) :=
        funext fun y ↦ RoughForm.mem_ker.mp (hZ y)
      have hfunW : (fun y ↦ alpha.1 y ![W y]) = fun _ ↦ (0 : ℝ) :=
        funext fun y ↦ RoughForm.mem_ker.mp (hW_ker y)
      simp only [hd0, hfunZ, hfunW, mvfderiv_const, zero_apply, sub_zero, zero_sub] at hcartan
      exact neg_eq_zero.mp hcartan.symm
    rw [hVZ0, hWZ0]
    ring

/-- **Theorem 2.3**: without the normalization $X \lrcorner \alpha = 1$,
for any smooth vector field $X$ with $X \lrcorner \alpha \neq 0$ everywhere, a nowhere-vanishing
smooth function $f$ makes $fX$ a symmetry of $\ker(\alpha)$ if and only if
$\mu = (f (X \lrcorner \alpha))^{-1}$ is an integrating factor for $\alpha$. -/
theorem isSymmetryOfOneFormKernel_smul_iff_isIntegratingFactor [FiniteDimensional ℝ E]
    [T2Space M] [SigmaCompactSpace M] {alpha : SmoothForm I M ℝ 1}
    (halpha : ∀ x : M, alpha.1 x ≠ 0) (hFrob : IsFrobeniusIntegrableOneForm alpha)
    {X : SmoothVF I M} (hX : ∀ x : M, contractOneForm X alpha x ≠ 0)
    {f : C^∞⟮I, M; ℝ⟯} (hf : ∀ x : M, f x ≠ 0) :
    IsSymmetryOfOneFormKernel alpha (f • X) ↔
      IsIntegratingFactor alpha
        ⟨fun x ↦ (f x * contractOneForm X alpha x)⁻¹,
          (f.contMDiff.mul (contractOneForm X alpha).contMDiff).inv₀
            (fun x ↦ mul_ne_zero (hf x) (hX x))⟩ := by
  let h : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun x ↦ (contractOneForm X alpha x)⁻¹, (contractOneForm X alpha).contMDiff.inv₀ hX⟩
  have hhX : ∀ x : M, contractOneForm (h • X) alpha x = 1 := by
    intro x
    rw [contractOneForm_apply, smul_vf_apply, oneForm_apply_smul, ← contractOneForm_apply]
    exact inv_mul_cancel₀ (hX x)
  let fh : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun x ↦ f x * contractOneForm X alpha x, f.contMDiff.mul (contractOneForm X alpha).contMDiff⟩
  have hfh : ∀ x : M, fh x ≠ 0 := fun x ↦ mul_ne_zero (hf x) (hX x)
  have hsmul_eq : fh • (h • X) = f • X := by
    ext x
    rw [smul_vf_apply, smul_vf_apply, smul_vf_apply, smul_smul]
    have hfh_x : fh x = f x * contractOneForm X alpha x := rfl
    have hh_x : h x = (contractOneForm X alpha x)⁻¹ := rfl
    rw [hfh_x, hh_x, mul_assoc, mul_inv_cancel₀ (hX x), mul_one]
  rw [← hsmul_eq]
  exact isSymmetryOfOneFormKernel_smul_iff_isIntegratingFactor_inv halpha hFrob hhX hfh

end CorankOne

section ArbitraryRank

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Derivative of the reciprocal `x ↦ (g x)⁻¹` along a vector field `Z` at a nonvanishing point. -/
theorem mvfderiv_inv_apply {g : M → ℝ} {Z : SmoothVF I M} {y : M}
    (hg : MDifferentiableAt I 𝓘(ℝ) g y) (hgy : g y ≠ 0) :
    mvfderiv I (fun z ↦ (g z)⁻¹) y (Z y) = -(mvfderiv I g y (Z y)) / (g y) ^ 2 := by
  have hcomp : HasMFDerivAt I 𝓘(ℝ) (fun z ↦ (g z)⁻¹) y
      (((ContinuousLinearMap.id ℝ ℝ).smulRight (-(g y ^ 2)⁻¹)).comp (mfderiv I 𝓘(ℝ) g y)) :=
    (hasFDerivAt_inv hgy).hasMFDerivAt.comp y hg.hasMFDerivAt
  have hval : mvfderiv I (fun z ↦ (g z)⁻¹) y (Z y) =
      mvfderiv I g y (Z y) * -(g y ^ 2)⁻¹ := by
    change (mfderiv I 𝓘(ℝ) (fun z ↦ (g z)⁻¹) y) (Z y) = _
    rw [hcomp.mfderiv]
    rfl
  rw [hval]
  ring

/-- **Theorem 2.4**: let $\mathcal{Z} = \mathcal{S}(\{Z_1,\ldots,Z_r\})$
be an involutive distribution of rank $r < \dim M$ on a boundaryless Hausdorff smooth manifold `M`,
and let $X$ be a $\mathcal{C}^\infty$-symmetry of $\mathcal{Z}$. Around every point $x_0 \in M$,
there exist an open neighborhood $U$ and a smooth function $f \in C^\infty(M, \mathbb{R})$ that
is nonvanishing on $U$ and satisfies $[fX, Z_i](y) \in \mathcal{Z}(y)$ for all $i$ and all
$y \in U$. -/
theorem exists_local_symmetrizingFactor [FiniteDimensional ℝ E] [T2Space M]
    [BoundarylessManifold I M] {r : ℕ} (hr : r < Module.finrank ℝ E)
    {Z : Fin r → SmoothVF I M} (hZ : IsRankDistribution Z)
    (hinv : TauCeti.IsInvolutiveDistribution I (spanDistribution Z))
    {X : SmoothVF I M} (hX : IsCInfSymmetry Z X) (x₀ : M) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ f : C^∞⟮I, M; ℝ⟯,
      (∀ y ∈ U, f y ≠ 0) ∧
      ∀ i : Fin r, ∀ y ∈ U, mlieBracket I (f • X) (Z i) y ∈ spanDistribution Z y := by
  obtain ⟨e, W, he_atlas, hx₀e, _, hW_flat⟩ :=
    hinv.exists_flatChart (m := (⊤ : ℕ∞)) (n := ∞) le_top (by simp) hZ.isContMDiffDistribution
      (BoundarylessManifold.isInteriorPoint (I := I) (x := x₀))
  have _ := hr
  let L : TangentSpace I x₀ →L[ℝ] E := mfderiv I 𝓘(ℝ, E) (I ∘ e) x₀
  have hL_inv : L.IsInvertible :=
    isInvertible_mfderiv_extend (IsManifold.maximalAtlas_subset_of_le (by simp) he_atlas) hx₀e
  have hLX_not_mem : L (X x₀) ∉ W := by
    intro hmem
    have hW_x₀ : (spanDistribution Z x₀).map L.toLinearMap = W := hW_flat x₀ hx₀e
    rw [← hW_x₀, Submodule.mem_map] at hmem
    obtain ⟨v, hv, hvL⟩ := hmem
    have hvX : v = X x₀ := hL_inv.injective hvL
    rw [hvX, mem_spanDistribution_iff] at hv
    obtain ⟨c, hc⟩ := hv
    have hli := hX.1 x₀
    rw [Fintype.linearIndependent_iff] at hli
    let coeff : Fin (r + 1) → ℝ := Fin.snoc c (-1)
    let vfam : Fin (r + 1) → TangentSpace I x₀ := Fin.snoc (fun i : Fin r ↦ Z i x₀) (X x₀)
    have hsum0 : ∑ j : Fin (r + 1), coeff j • vfam j = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [coeff, vfam, Fin.snoc_castSucc, Fin.snoc_last, hc, neg_one_smul, add_neg_cancel]
    have hlast : coeff (Fin.last r) = 0 := hli coeff hsum0 (Fin.last r)
    simp only [coeff, Fin.snoc_last, neg_eq_zero, one_ne_zero] at hlast
  obtain ⟨ℓ₀, hℓ₀_ne, hℓ₀_ker⟩ := Submodule.exists_le_ker_of_notMem hLX_not_mem
  let ℓ : E →L[ℝ] ℝ := ℓ₀.toContinuousLinearMap
  obtain ⟨ρ₁, -, hρ₁_supp⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.mp
      (e.open_source.mem_nhds hx₀e)
  let F_fun : M → ℝ := fun y ↦ ρ₁ y * ℓ ((I ∘ e) y)
  have he_sm : ContMDiffOn I 𝓘(ℝ, E) ∞ (I ∘ e) e.source :=
    I.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he_atlas)
  have hF_sm : ContMDiff I 𝓘(ℝ) ∞ F_fun := by
    intro y
    by_cases hy : y ∈ e.source
    · exact ρ₁.contMDiffAt.mul
        ((ℓ.contMDiff.comp_contMDiffOn he_sm) y hy |>.contMDiffAt (e.open_source.mem_nhds hy))
    · have hy_not : y ∉ tsupport ρ₁ := fun hmem ↦ hy (hρ₁_supp hmem)
      have hev0 : F_fun =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy_not] with z hz
        simp [F_fun, hz]
      exact contMDiffAt_const.congr_of_eventuallyEq hev0
  let F : C^∞⟮I, M; ℝ⟯ := ⟨F_fun, hF_sm⟩
  obtain ⟨V₁, hV₁_sub_eq, hV₁_open, hx₀V₁⟩ := eventually_nhds_iff.mp ρ₁.eventuallyEq_one
  let U₁ : Set M := V₁ ∩ e.source
  have hU₁_open : IsOpen U₁ := hV₁_open.inter e.open_source
  have hx₀U₁ : x₀ ∈ U₁ := ⟨hx₀V₁, hx₀e⟩
  have hF_eq_U₁ : ∀ y ∈ U₁, F =ᶠ[𝓝 y] fun z ↦ ℓ ((I ∘ e) z) := by
    intro y hy
    filter_upwards [hU₁_open.mem_nhds hy] with z hz
    simp only [F, F_fun, ContMDiffMap.coeFn_mk, hV₁_sub_eq z hz.1, Pi.one_apply, one_mul]
  have hmvf_F : ∀ y ∈ U₁, ∀ v : TangentSpace I y,
      mvfderiv I F y v = ℓ (mfderiv I 𝓘(ℝ, E) (I ∘ e) y v) := by
    intro y hy v
    have hfev := hF_eq_U₁ y hy
    have hmd : MDifferentiableAt I 𝓘(ℝ, E) (I ∘ e) y :=
      (he_sm.mdifferentiableOn (by simp) y hy.2).mdifferentiableAt (e.open_source.mem_nhds hy.2)
    have hℓ_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) ℓ ((I ∘ e) y) :=
      ℓ.contMDiff.mdifferentiableAt (n := ∞) (by simp)
    have hcomp_v :=
      DFunLike.congr_fun ((hℓ_md.hasMFDerivAt.comp y hmd.hasMFDerivAt).mfderiv) v
    rw [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv, ℓ.fderiv] at hcomp_v
    exact (DFunLike.congr_fun hfev.mfderiv_eq v).trans hcomp_v
  have hZF_zero : ∀ i : Fin r, ∀ y ∈ U₁, vfDeriv (Z i) F y = 0 := by
    intro i y hy
    rw [vfDeriv_apply, hmvf_F y hy]
    have hmemW : mfderiv I 𝓘(ℝ, E) (I ∘ e) y (Z i y) ∈ W := by
      rw [← hW_flat y hy.2]
      exact Submodule.mem_map_of_mem (generator_mem_spanDistribution Z i y)
    exact hℓ₀_ker hmemW
  have hXF_ne_x₀ : vfDeriv X F x₀ ≠ 0 := by
    rw [vfDeriv_apply, hmvf_F x₀ hx₀U₁]
    exact hℓ₀_ne
  let V : Set M := U₁ ∩ {y : M | vfDeriv X F y ≠ 0}
  have hV_open : IsOpen V :=
    hU₁_open.inter (isOpen_ne_fun (vfDeriv X F).contMDiff.continuous continuous_const)
  have hx₀V : x₀ ∈ V := ⟨hx₀U₁, hXF_ne_x₀⟩
  obtain ⟨ρ₂, -, hρ₂_supp⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.mp (hV_open.mem_nhds hx₀V)
  obtain ⟨V₂, hV₂_eq, hV₂_open, hx₀V₂⟩ := eventually_nhds_iff.mp ρ₂.eventuallyEq_one
  let U : Set M := V₂ ∩ V
  have hU_open : IsOpen U := hV₂_open.inter hV_open
  have hx₀U : x₀ ∈ U := ⟨hx₀V₂, hx₀V⟩
  let f_fun : M → ℝ := fun y ↦ ρ₂ y * (vfDeriv X F y)⁻¹
  have hf_sm : ContMDiff I 𝓘(ℝ) ∞ f_fun := by
    intro y
    by_cases hy : y ∈ V
    · exact ρ₂.contMDiffAt.mul
        (((vfDeriv X F).contMDiff.contMDiffOn.inv₀ (fun z (hz : z ∈ V) ↦ hz.2)) y hy
          |>.contMDiffAt (hV_open.mem_nhds hy))
    · have hy_not : y ∉ tsupport ρ₂ := fun hmem ↦ hy (hρ₂_supp hmem)
      have hev0 : f_fun =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy_not] with z hz
        simp [f_fun, hz]
      exact contMDiffAt_const.congr_of_eventuallyEq hev0
  let f : C^∞⟮I, M; ℝ⟯ := ⟨f_fun, hf_sm⟩
  have hf_eq_inv : ∀ y ∈ U, f y = (vfDeriv X F y)⁻¹ := by
    intro y hy
    simp only [f, f_fun, ContMDiffMap.coeFn_mk, hV₂_eq y hy.1, Pi.one_apply, one_mul]
  refine ⟨U, hU_open, hx₀U, f, fun y hy ↦ ?_, fun i y hy ↦ ?_⟩
  · rw [hf_eq_inv y hy]
    exact inv_ne_zero hy.2.2
  · obtain ⟨lam, c, hbr⟩ := hX.2 i
    have hZF_ev : vfDeriv (Z i) F =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hU_open.mem_nhds hy] with z hz
      exact hZF_zero i z hz.2.1
    have hf_ev : (f : M → ℝ) =ᶠ[𝓝 y] fun z ↦ (vfDeriv X F z)⁻¹ := by
      filter_upwards [hU_open.mem_nhds hy] with z hz
      exact hf_eq_inv z hz
    have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    have hcomm := mvfderiv_mlieBracket (I := I) (f := (F : M → ℝ))
      (V := X) (W := Z i) (x := y) F.contMDiff.contMDiffAt (by simp)
      (X.contMDiff.mdifferentiableAt (by simp)) ((Z i).contMDiff.mdifferentiableAt (by simp))
    have hXZF : mvfderiv I (fun z ↦ mvfderiv I F z (Z i z)) y (X y) = 0 := by
      have heq : (fun z ↦ mvfderiv I F z (Z i z)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hZF_ev] with z hz
        simpa only [vfDeriv_apply] using hz
      change (mfderiv I 𝓘(ℝ) (fun z ↦ mvfderiv I F z (Z i z)) y) (X y) = 0
      rw [heq.mfderiv_eq, mfderiv_const]
      rfl
    have hbrF : mvfderiv I F y (mlieBracket I X (Z i) y) = lam y * vfDeriv X F y := by
      have hlin : (mfderiv I 𝓘(ℝ) F y) (mlieBracket I X (Z i) y) =
          lam y • (mfderiv I 𝓘(ℝ) F y) (X y) +
            ∑ k : Fin r, (mfderiv I 𝓘(ℝ) F y) (c k y • Z k y) := by
        rw [hbr y, map_add, map_smul, map_sum]
      have hlin' : mvfderiv I F y (mlieBracket I X (Z i) y) =
          lam y * mvfderiv I F y (X y) + ∑ k : Fin r, mvfderiv I F y (c k y • Z k y) := hlin
      have hsum0 : ∑ k : Fin r, mvfderiv I F y (c k y • Z k y) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        change (mfderiv I 𝓘(ℝ) F y) (c k y • Z k y) = 0
        rw [map_smul]
        change c k y * mvfderiv I F y (Z k y) = 0
        rw [← vfDeriv_apply, hZF_zero k y hy.2.1, mul_zero]
      rw [hlin', ← vfDeriv_apply, hsum0, add_zero]
    have hZiXF : mvfderiv I (fun z ↦ mvfderiv I F z (X z)) y (Z i y) =
        -(lam y * vfDeriv X F y) := by
      linarith [hcomm, hXZF, hbrF]
    have hZif : vfDeriv (Z i) f y = lam y * f y := by
      rw [vfDeriv_apply]
      change (mfderiv I 𝓘(ℝ) f y) (Z i y) = lam y * f y
      rw [hf_ev.mfderiv_eq]
      change mvfderiv I (fun z ↦ (vfDeriv X F z)⁻¹) y (Z i y) = lam y * f y
      rw [mvfderiv_inv_apply ((vfDeriv X F).contMDiff.mdifferentiableAt (by simp)) hy.2.2]
      have hZiXF' : mvfderiv I (vfDeriv X F) y (Z i y) = -(lam y * vfDeriv X F y) := by
        have hfun_eq : (⇑(vfDeriv X F) : M → ℝ) = fun z ↦ mvfderiv I F z (X z) :=
          funext fun z ↦ vfDeriv_apply X F z
        conv_lhs => rw [hfun_eq]
        exact hZiXF
      rw [hZiXF', hf_eq_inv y hy]
      have hne : vfDeriv X F y ≠ 0 := hy.2.2
      field_simp
    rw [mlieBracket_smul_left_apply, hbr y, hZif]
    have hzero : -(lam y * f y) • X y +
        f y • (lam y • X y + ∑ k : Fin r, c k y • Z k y) =
        ∑ k : Fin r, (f y * c k y) • Z k y := by
      rw [smul_add, Finset.smul_sum, neg_smul, mul_smul]
      simp only [mul_smul]
      module
    rw [hzero, mem_spanDistribution_iff]
    exact ⟨fun k ↦ f y * c k y, rfl⟩

/-- **Theorem 2.2**: if $X$ is a $\mathcal{C}^\infty$-symmetry of
an involutive distribution $\mathcal{Z}$ of corank 1 on a boundaryless Hausdorff smooth manifold
`M`, then around every point $x_0 \in M$ there exists a local symmetrizing factor $f$ of $X$
with respect to $\mathcal{Z}$. -/
theorem exists_local_symmetrizingFactor_corank_one [FiniteDimensional ℝ E] [T2Space M]
    [BoundarylessManifold I M] {r : ℕ} (hr : r + 1 = Module.finrank ℝ E)
    {Z : Fin r → SmoothVF I M}
    (hinv : TauCeti.IsInvolutiveDistribution I (spanDistribution Z))
    {X : SmoothVF I M} (hX : IsCInfSymmetry Z X) (x₀ : M) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ f : C^∞⟮I, M; ℝ⟯,
      (∀ y ∈ U, f y ≠ 0) ∧
      ∀ i : Fin r, ∀ y ∈ U, mlieBracket I (f • X) (Z i) y ∈ spanDistribution Z y := by
  have hZ : IsRankDistribution Z := by
    intro x
    simpa only [Function.comp_def, Fin.snoc_castSucc] using
      (hX.1 x).comp Fin.castSucc (Fin.castSucc_injective r)
  exact exists_local_symmetrizingFactor (by omega) hZ hinv hX x₀

/-- **Corollary 2.2 (1)**: if $X$ is a $\mathcal{C}^\infty$-symmetry of
an involutive distribution $\mathcal{Z}$ of rank $r < \dim M$, then around every point $x_0 \in M$
there exist an open neighborhood $U$, a smooth vector field $Y$ that is a symmetry of $\mathcal{Z}$
on $U$, and a smooth function $h$ nonvanishing on $U$ such that $X(y) = h(y) Y(y)$ for all
$y \in U$. -/
theorem exists_local_symmetry_factorization [FiniteDimensional ℝ E] [T2Space M]
    [BoundarylessManifold I M] {r : ℕ} (hr : r < Module.finrank ℝ E)
    {Z : Fin r → SmoothVF I M} (hZ : IsRankDistribution Z)
    (hinv : TauCeti.IsInvolutiveDistribution I (spanDistribution Z))
    {X : SmoothVF I M} (hX : IsCInfSymmetry Z X) (x₀ : M) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ (Y : SmoothVF I M) (h : C^∞⟮I, M; ℝ⟯),
        (∀ y ∈ U, h y ≠ 0) ∧
        (∀ i : Fin r, ∀ y ∈ U, mlieBracket I Y (Z i) y ∈ spanDistribution Z y) ∧
        (∀ y ∈ U, X y = h y • Y y) := by
  obtain ⟨V, hV_open, hx₀V, f, hf_ne, hsym⟩ :=
    exists_local_symmetrizingFactor hr hZ hinv hX x₀
  obtain ⟨ρ, -, hρ_supp⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.mp (hV_open.mem_nhds hx₀V)
  obtain ⟨W, hW_eq, hW_open, hx₀W⟩ := eventually_nhds_iff.mp ρ.eventuallyEq_one
  let U : Set M := W ∩ V
  have hU_open : IsOpen U := hW_open.inter hV_open
  have hx₀U : x₀ ∈ U := ⟨hx₀W, hx₀V⟩
  let h_fun : M → ℝ := fun y ↦ ρ y * (f y)⁻¹
  have hh_sm : ContMDiff I 𝓘(ℝ) ∞ h_fun := by
    intro y
    by_cases hy : y ∈ V
    · exact ρ.contMDiffAt.mul
        ((f.contMDiff.contMDiffOn.inv₀ hf_ne) y hy |>.contMDiffAt (hV_open.mem_nhds hy))
    · have hy_not : y ∉ tsupport ρ := fun hmem ↦ hy (hρ_supp hmem)
      have hev0 : h_fun =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy_not] with z hz
        simp [h_fun, hz]
      exact contMDiffAt_const.congr_of_eventuallyEq hev0
  let h : C^∞⟮I, M; ℝ⟯ := ⟨h_fun, hh_sm⟩
  refine ⟨U, hU_open, hx₀U, f • X, h, fun y hy ↦ ?_, fun i y hy ↦ hsym i y hy.2, fun y hy ↦ ?_⟩
  · have hhy : h y = (f y)⁻¹ := by
      simp only [h, h_fun, ContMDiffMap.coeFn_mk, hW_eq y hy.1, Pi.one_apply, one_mul]
    rw [hhy]
    exact inv_ne_zero (hf_ne y hy.2)
  · have hhy : h y = (f y)⁻¹ := by
      simp only [h, h_fun, ContMDiffMap.coeFn_mk, hW_eq y hy.1, Pi.one_apply, one_mul]
    rw [hhy, smul_vf_apply, smul_smul, inv_mul_cancel₀ (hf_ne y hy.2), one_smul]

/-- **Corollary 2.2 (2)**: if $X$ is a $\mathcal{C}^\infty$-symmetry of
an involutive distribution $\mathcal{Z}$ of rank $r < \dim M$ satisfying
$[X, Z_i] = \lambda_i X + \sum_k c_{ik} Z_k$, then around every point $x_0 \in M$ there exist an
open neighborhood $U$ and a smooth function $f \in C^\infty(M, \mathbb{R})$ nonvanishing on $U$
solving $Z_i(f)(y) = \lambda_i(y) f(y)$ for all $i$ and all $y \in U$. -/
theorem exists_local_symmetrizing_pde_solution [FiniteDimensional ℝ E] [T2Space M]
    [BoundarylessManifold I M] {r : ℕ} (hr : r < Module.finrank ℝ E)
    {Z : Fin r → SmoothVF I M} (hZ : IsRankDistribution Z)
    (hinv : TauCeti.IsInvolutiveDistribution I (spanDistribution Z))
    {X : SmoothVF I M}
    (hind : ∀ x : M, LinearIndependent ℝ (Fin.snoc (fun i : Fin r ↦ Z i x) (X x)))
    {lam : Fin r → C^∞⟮I, M; ℝ⟯} {c : Fin r → Fin r → C^∞⟮I, M; ℝ⟯}
    (hbr : ∀ i : Fin r, ∀ x : M,
      mlieBracket I X (Z i) x = lam i x • X x + ∑ k : Fin r, c i k x • Z k x)
    (x₀ : M) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ f : C^∞⟮I, M; ℝ⟯,
      (∀ y ∈ U, f y ≠ 0) ∧
      ∀ i : Fin r, ∀ y ∈ U, vfDeriv (Z i) f y = lam i y * f y := by
  have hX : IsCInfSymmetry Z X := ⟨hind, fun i ↦ ⟨lam i, c i, hbr i⟩⟩
  obtain ⟨U, hU_open, hx₀U, f, hf_ne, hsym⟩ :=
    exists_local_symmetrizingFactor hr hZ hinv hX x₀
  refine ⟨U, hU_open, hx₀U, f, hf_ne, fun i y hy ↦ ?_⟩
  have hmem := hsym i y hy
  rw [mem_spanDistribution_iff] at hmem
  obtain ⟨d, hd⟩ := hmem
  rw [mlieBracket_smul_left_apply, hbr i y] at hd
  have hcomb : (f y * lam i y - vfDeriv (Z i) f y) • X y +
      ∑ k : Fin r, (f y * c i k y - d k) • Z k y = 0 := by
    have h1 : -(vfDeriv (Z i) f y) • X y +
        f y • (lam i y • X y + ∑ k : Fin r, c i k y • Z k y) - ∑ k : Fin r, d k • Z k y = 0 := by
      rw [hd, sub_self]
    calc
      (f y * lam i y - vfDeriv (Z i) f y) • X y +
          ∑ k : Fin r, (f y * c i k y - d k) • Z k y
          = -(vfDeriv (Z i) f y) • X y +
              f y • (lam i y • X y + ∑ k : Fin r, c i k y • Z k y) -
              ∑ k : Fin r, d k • Z k y := by
            rw [smul_add, Finset.smul_sum, sub_smul, neg_smul, mul_smul]
            simp only [sub_smul, mul_smul, Finset.sum_sub_distrib]
            abel
      _ = 0 := h1
  have hli := hind y
  rw [Fintype.linearIndependent_iff] at hli
  let coeff : Fin (r + 1) → ℝ :=
    Fin.snoc (fun k : Fin r ↦ f y * c i k y - d k) (f y * lam i y - vfDeriv (Z i) f y)
  let vfam : Fin (r + 1) → TangentSpace I y :=
    Fin.snoc (fun k : Fin r ↦ Z k y) (X y)
  have hsum0 : ∑ j : Fin (r + 1), coeff j • vfam j = 0 := by
    rw [Fin.sum_univ_castSucc]
    simpa [coeff, vfam, add_comm] using hcomb
  have hlast : coeff (Fin.last r) = 0 := hli coeff hsum0 (Fin.last r)
  simp only [coeff, Fin.snoc_last, sub_eq_zero] at hlast
  linarith [hlast]

/-- **Corollary 2.2 (3)**: given a symmetrizing factor $f$ of a
$\mathcal{C}^\infty$-symmetry $X$ with respect to $\mathcal{Z} = \mathcal{S}(\{Z_1,\ldots,Z_r\})$,
a nowhere-vanishing smooth function $\widetilde{f}$ is a symmetrizing factor of $X$ with respect
to $\mathcal{Z}$ if and only if $\widetilde{f} = fg$ for some smooth first integral $g$ of
$\mathcal{Z}$ ($Z_i(g) = 0$ for all $i$). -/
theorem isSymmetrizingFactor_iff_mul_firstIntegral [FiniteDimensional ℝ E] {r : ℕ}
    {Z : Fin r → SmoothVF I M} {X : SmoothVF I M} (hX : IsCInfSymmetry Z X)
    {f : C^∞⟮I, M; ℝ⟯} (hf : IsSymmetrizingFactor Z X f)
    {f_tilde : C^∞⟮I, M; ℝ⟯} (hf_tilde : ∀ x : M, f_tilde x ≠ 0) :
    IsSymmetrizingFactor Z X f_tilde ↔
      ∃ g : C^∞⟮I, M; ℝ⟯, (∀ x : M, f_tilde x = f x * g x) ∧
        ∀ i : Fin r, ∀ x : M, vfDeriv (Z i) g x = 0 := by
  let lamAll : Fin r → C^∞⟮I, M; ℝ⟯ := fun j ↦ (hX.2 j).choose
  let cAll : Fin r → Fin r → C^∞⟮I, M; ℝ⟯ := fun j ↦ (hX.2 j).choose_spec.choose
  have hbrAll : ∀ j : Fin r, ∀ y : M,
      mlieBracket I X (Z j) y = lamAll j y • X y + ∑ k : Fin r, cAll j k y • Z k y :=
    fun j ↦ (hX.2 j).choose_spec.choose_spec
  have hpde_f : ∀ i : Fin r, ∀ x : M, vfDeriv (Z i) f x = lamAll i x * f x :=
    (isSymmetrizingFactor_iff hX.1 hbrAll hf.1).mp hf
  have hiff_ft := isSymmetrizingFactor_iff hX.1 hbrAll hf_tilde
  constructor
  · intro hft
    have hpde_ft : ∀ i : Fin r, ∀ x : M, vfDeriv (Z i) f_tilde x = lamAll i x * f_tilde x :=
      hiff_ft.mp hft
    let g : C^∞⟮I, M; ℝ⟯ :=
      ⟨fun x ↦ f_tilde x * (f x)⁻¹, f_tilde.contMDiff.mul (f.contMDiff.inv₀ hf.1)⟩
    refine ⟨g, fun x ↦ ?_, fun i x ↦ ?_⟩
    · simp only [g, ContMDiffMap.coeFn_mk]
      rw [← mul_assoc, mul_comm (f x) (f_tilde x), mul_assoc, mul_inv_cancel₀ (hf.1 x), mul_one]
    · have hg_eq : (g : M → ℝ) = fun y ↦ f_tilde y * (f y)⁻¹ := rfl
      rw [vfDeriv_apply]
      change (mfderiv I 𝓘(ℝ) g x) (Z i x) = 0
      rw [hg_eq]
      have hprod : mvfderiv I (fun y ↦ f_tilde y * (f y)⁻¹) x (Z i x) =
          (f_tilde x • mvfderiv I (fun y ↦ (f y)⁻¹) x +
            (f x)⁻¹ • mvfderiv I f_tilde x) (Z i x) :=
        congrArg (· (Z i x))
          (mvfderiv_mul (f_tilde.contMDiff.mdifferentiableAt (by simp))
            ((f.contMDiff.inv₀ hf.1).mdifferentiableAt (by simp)))
      change mvfderiv I (fun y ↦ f_tilde y * (f y)⁻¹) x (Z i x) = 0
      rw [hprod, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        mvfderiv_inv_apply (f.contMDiff.mdifferentiableAt (by simp)) (hf.1 x),
        ← vfDeriv_apply, ← vfDeriv_apply, hpde_f i x, hpde_ft i x]
      have hfx : f x ≠ 0 := hf.1 x
      field_simp
      ring
  · rintro ⟨g, hmul, hg0⟩
    refine hiff_ft.mpr fun j y ↦ ?_
    have hft_eq : (f_tilde : M → ℝ) = fun z ↦ f z * g z := funext hmul
    rw [vfDeriv_apply]
    change (mfderiv I 𝓘(ℝ) f_tilde y) (Z j y) = lamAll j y * f_tilde y
    rw [hft_eq]
    have hprod : mvfderiv I (fun z ↦ f z * g z) y (Z j y) =
        (f y • mvfderiv I g y + g y • mvfderiv I f y) (Z j y) :=
      congrArg (· (Z j y))
        (mvfderiv_mul (f.contMDiff.mdifferentiableAt (by simp))
          (g.contMDiff.mdifferentiableAt (by simp)))
    change mvfderiv I (fun z ↦ f z * g z) y (Z j y) = lamAll j y * (f y * g y)
    rw [hprod, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ← vfDeriv_apply, ← vfDeriv_apply, hpde_f j y, hg0 j y]
    ring

end ArbitraryRank

section GlobalCounterexample

/-- Smoothness of the explicit vector field `Z₀` on $\mathbb{R}^4$:
$Z_0(x_1, x_2, x_3, x_4) = -x_2 \partial_{x_1} + x_1 \partial_{x_2} +
((x_1^2 + x_2^2 - 1)^2 + x_3^2) \partial_{x_3} + x_4 \partial_{x_4}$. -/
theorem contDiff_counterexampleZ0 :
    ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦
      ![-x 1, x 0, ((x 0) ^ 2 + (x 1) ^ 2 - 1) ^ 2 + (x 2) ^ 2, x 3]) := by
  rw [contDiff_pi]
  intro i
  have hc : ∀ j : Fin 4, ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ x j) :=
    fun j ↦ contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) j
  fin_cases i
  · exact (hc 1).neg
  · exact hc 0
  · exact ((((hc 0).pow 2).add ((hc 1).pow 2)).sub contDiff_const).pow 2 |>.add ((hc 2).pow 2)
  · exact hc 3

/-- The nowhere-vanishing smooth vector field
$Z_0 = -x_2 \partial_{x_1} + x_1 \partial_{x_2} +
((x_1^2 + x_2^2 - 1)^2 + x_3^2) \partial_{x_3} + x_4 \partial_{x_4}$ on $\mathbb{R}^4$. -/
def counterexampleZ0 : SmoothVF 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) where
  toFun x := ![-x 1, x 0, ((x 0) ^ 2 + (x 1) ^ 2 - 1) ^ 2 + (x 2) ^ 2, x 3]
  contMDiff_toFun := contMDiff_vectorSpace_iff_contDiff.mpr contDiff_counterexampleZ0

/-- The constant smooth vector field $X = \partial_{x_4}$ on $\mathbb{R}^4$. -/
def counterexampleX : SmoothVF 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ) where
  toFun _ := ![0, 0, 0, 1]
  contMDiff_toFun := contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const

/-- Coordinate expression of `counterexampleZ0`. -/
theorem counterexampleZ0_val (x : Fin 4 → ℝ) :
    (counterexampleZ0 x : Fin 4 → ℝ) =
      ![-x 1, x 0, ((x 0) ^ 2 + (x 1) ^ 2 - 1) ^ 2 + (x 2) ^ 2, x 3] :=
  rfl

/-- `counterexampleZ0` is nowhere vanishing on $\mathbb{R}^4$. -/
theorem counterexampleZ0_ne_zero (x : Fin 4 → ℝ) : counterexampleZ0 x ≠ 0 := by
  intro h0
  change (counterexampleZ0 x : Fin 4 → ℝ) = 0 at h0
  rw [counterexampleZ0_val] at h0
  have h00 : (-x 1 : ℝ) = 0 := congrFun h0 0
  have h01 : (x 0 : ℝ) = 0 := congrFun h0 1
  have h02 : ((x 0) ^ 2 + (x 1) ^ 2 - 1) ^ 2 + (x 2) ^ 2 = 0 := congrFun h0 2
  have hx1 : x 1 = 0 := neg_eq_zero.mp h00
  rw [h01, hx1] at h02
  nlinarith [sq_nonneg (x 2)]

/-- `counterexampleZ0` spans a global rank-1 distribution on $\mathbb{R}^4$. -/
theorem isRankDistribution_counterexampleZ0 :
    IsRankDistribution (fun _ : Fin 1 ↦ counterexampleZ0) := by
  intro x
  rw [Fintype.linearIndependent_iff]
  intro a ha
  rw [Fin.sum_univ_one] at ha
  intro i
  fin_cases i
  exact (smul_eq_zero.mp ha).resolve_right (counterexampleZ0_ne_zero x)

/-- The rank-1 distribution spanned by `counterexampleZ0` is involutive on $\mathbb{R}^4$. -/
theorem isInvolutiveDistribution_counterexampleZ0 :
    TauCeti.IsInvolutiveDistribution 𝓘(ℝ, Fin 4 → ℝ)
      (spanDistribution (fun _ : Fin 1 ↦ counterexampleZ0)) := by
  rw [TauCeti.isInvolutiveDistribution_iff]
  have hframe := isRankDistribution_counterexampleZ0.isDistributionFrameOn
  intro U hU V W hV hW hVU hWU x hx
  obtain ⟨cV, hcV, hVcV⟩ := hframe.exists_mdifferentiableAt_coeff (by simp) Filter.univ_mem
    ((hV x hx).mdifferentiableAt (hU.mem_nhds hx)) (Filter.eventually_of_mem (hU.mem_nhds hx) hVU)
  obtain ⟨cW, hcW, hWcW⟩ := hframe.exists_mdifferentiableAt_coeff (by simp) Filter.univ_mem
    ((hW x hx).mdifferentiableAt (hU.mem_nhds hx)) (Filter.eventually_of_mem (hU.mem_nhds hx) hWU)
  have hZ_md : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ).tangent
      (fun y ↦ (counterexampleZ0 y : TangentBundle 𝓘(ℝ, Fin 4 → ℝ) (Fin 4 → ℝ))) x :=
    counterexampleZ0.contMDiff.mdifferentiableAt (by simp)
  have hV_ev : V =ᶠ[𝓝 x] cV 0 • ⇑counterexampleZ0 :=
    hVcV.mono fun y hy ↦ hy.trans (Fin.sum_univ_one _)
  have hW_ev : W =ᶠ[𝓝 x] cW 0 • ⇑counterexampleZ0 :=
    hWcW.mono fun y hy ↦ hy.trans (Fin.sum_univ_one _)
  rw [hV_ev.mlieBracket_vectorField_eq hW_ev,
    mlieBracket_smul_left (hcV 0) hZ_md, mlieBracket_smul_right (hcW 0) hZ_md,
    mlieBracket_self, Pi.zero_apply, smul_zero, add_zero]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (generator_mem_spanDistribution _ 0 x))
    (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (generator_mem_spanDistribution _ 0 x)))

/-- Pointwise Lie bracket `[counterexampleX, counterexampleZ0] = counterexampleX`. -/
theorem mlieBracket_counterexampleX_counterexampleZ0 (x : Fin 4 → ℝ) :
    mlieBracket 𝓘(ℝ, Fin 4 → ℝ) counterexampleX counterexampleZ0 x = counterexampleX x := by
  have hX_const : (⇑counterexampleX : (y : Fin 4 → ℝ) → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y) =
      fun _ ↦ (![0, 0, 0, 1] : Fin 4 → ℝ) := rfl
  rw [hX_const, VectorField.mlieBracket_const_left_model_space]
  let line : ℝ → Fin 4 → ℝ := fun t ↦ x + t • ![0, 0, 0, 1]
  have hline0 : line 0 = x := by
    dsimp only [line]
    rw [zero_smul, add_zero]
  have hdiff : DifferentiableAt ℝ (⇑counterexampleZ0) (line 0) := by
    rw [hline0]
    exact (contDiff_counterexampleZ0.differentiable (by simp)) x
  have hline : HasDerivAt line ![0, 0, 0, 1] 0 := by
    simpa [line] using ((hasDerivAt_id (0 : ℝ)).smul_const (![0, 0, 0, 1] : Fin 4 → ℝ)).const_add x
  have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt 0 hline
  rw [hline0] at hcomp
  have hcomp_eq :
      ((⇑counterexampleZ0) ∘ line) = fun t ↦ counterexampleZ0 x + t • ![0, 0, 0, 1] := by
    funext t
    change (counterexampleZ0 (line t) : Fin 4 → ℝ) =
      (counterexampleZ0 x : Fin 4 → ℝ) + t • ![0, 0, 0, 1]
    rw [counterexampleZ0_val, counterexampleZ0_val]
    funext j
    fin_cases j
    · change -(x 1 + t * 0) = -x 1 + t * 0; ring
    · change x 0 + t * 0 = x 0 + t * 0; ring
    · change ((x 0 + t * 0) ^ 2 + (x 1 + t * 0) ^ 2 - 1) ^ 2 + (x 2 + t * 0) ^ 2 =
        ((x 0) ^ 2 + (x 1) ^ 2 - 1) ^ 2 + (x 2) ^ 2 + t * 0; ring
    · change x 3 + t * 1 = x 3 + t * 1; ring
  rw [hcomp_eq] at hcomp
  let v0 : Fin 4 → ℝ := counterexampleZ0 x
  have hline2 : HasDerivAt (fun t : ℝ ↦ v0 + t • ![0, 0, 0, 1])
      ![0, 0, 0, 1] 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (![0, 0, 0, 1] : Fin 4 → ℝ)).const_add v0
  exact hcomp.unique hline2

/-- `counterexampleX` is a global $\mathcal{C}^\infty$-symmetry of `counterexampleZ0` with
$[X, Z_0] = 1 \cdot X + 0 \cdot Z_0$. -/
theorem isCInfSymmetry_counterexample :
    IsCInfSymmetry (fun _ : Fin 1 ↦ counterexampleZ0) counterexampleX := by
  refine ⟨fun x ↦ ?_, fun i ↦ ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro a ha
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_one] at ha
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at ha
    have ha0 : a 0 = 0 := by
      by_contra hne
      have h0 : a 0 * (-x 1) + a 1 * 0 = 0 := congrFun ha 0
      have h1 : a 0 * (x 0) + a 1 * 0 = 0 := congrFun ha 1
      have h2 : a 0 * (((x 0) ^ 2 + (x 1) ^ 2 - 1) ^ 2 + (x 2) ^ 2) + a 1 * 0 = 0 :=
        congrFun ha 2
      simp only [mul_zero, add_zero, mul_eq_zero, or_iff_right hne, neg_eq_zero] at h0 h1 h2
      rw [h1, h0] at h2
      nlinarith [sq_nonneg (x 2)]
    have ha1 : a 1 = 0 := by
      have h3 : a 0 * (x 3) + a 1 * 1 = 0 := congrFun ha 3
      rw [ha0, zero_mul, zero_add, mul_one] at h3
      exact h3
    intro j
    fin_cases j
    · exact ha0
    · exact ha1
  · fin_cases i
    refine ⟨1, fun _ ↦ 0, fun x ↦ ?_⟩
    rw [Fin.sum_univ_one, mlieBracket_counterexampleX_counterexampleZ0]
    simp

/-- **Erratum 1 (global PDE obstruction)**: there is no global nowhere-vanishing smooth
function $f \in C^\infty(\mathbb{R}^4, \mathbb{R})$ solving $Z_0(f) = f$, because along the
periodic integral curve $\gamma(t) = (\cos t, \sin t, 0, 0)$ any solution satisfies
$f(\gamma(2\pi)) = e^{2\pi} f(\gamma(0)) \neq f(\gamma(0))$. -/
theorem not_exists_global_symmetrizing_pde_solution :
    ¬ ∃ f : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), Fin 4 → ℝ; ℝ⟯,
      (∀ x : Fin 4 → ℝ, f x ≠ 0) ∧
      ∀ x : Fin 4 → ℝ, vfDeriv counterexampleZ0 f x = f x := by
  rintro ⟨f, hf_ne, hpde⟩
  let γ : ℝ → Fin 4 → ℝ := fun t ↦ ![Real.cos t, Real.sin t, 0, 0]
  let dγ : ℝ → Fin 4 → ℝ := fun t ↦ ![-Real.sin t, Real.cos t, 0, 0]
  have hdγ_eq : ∀ t : ℝ, (counterexampleZ0 (γ t) : Fin 4 → ℝ) = dγ t := by
    intro t
    rw [counterexampleZ0_val]
    funext j
    fin_cases j
    · rfl
    · rfl
    · have h0 : γ t 0 = Real.cos t := rfl
      have h1 : γ t 1 = Real.sin t := rfl
      have h2 : γ t 2 = 0 := rfl
      change ((γ t 0) ^ 2 + (γ t 1) ^ 2 - 1) ^ 2 + (γ t 2) ^ 2 = 0
      rw [h0, h1, h2, Real.cos_sq_add_sin_sq t]
      ring
    · rfl
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (dγ t) t := by
    intro t
    rw [hasDerivAt_pi]
    intro j
    fin_cases j
    · simpa [γ, dγ] using Real.hasDerivAt_cos t
    · simpa [γ, dγ] using Real.hasDerivAt_sin t
    · simpa [γ, dγ] using hasDerivAt_const t (0 : ℝ)
    · simpa [γ, dγ] using hasDerivAt_const t (0 : ℝ)
  have hf_cd : ContDiff ℝ ∞ (f : (Fin 4 → ℝ) → ℝ) :=
    contMDiff_iff_contDiff.mp f.contMDiff
  have hf_diff : Differentiable ℝ (f : (Fin 4 → ℝ) → ℝ) :=
    hf_cd.differentiable (by simp)
  have hfγ : ∀ t : ℝ, HasDerivAt (fun s ↦ f (γ s)) (f (γ t)) t := by
    intro t
    have hcomp := (hf_diff (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hval : fderiv ℝ (f : (Fin 4 → ℝ) → ℝ) (γ t) (dγ t) = f (γ t) := by
      rw [← hdγ_eq t]
      have hp := hpde (γ t)
      rw [vfDeriv_apply, mvfderiv_eq_fderiv_apply] at hp
      exact hp
    rwa [hval] at hcomp
  let g : ℝ → ℝ := fun t ↦ f (γ t) * Real.exp (-t)
  have hg0 : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have hmul := (hfγ t).mul hexp
    have hzero : f (γ t) * Real.exp (-t) + f (γ t) * -Real.exp (-t) = 0 := by ring
    rwa [hzero] at hmul
  have hg_const := is_const_of_deriv_eq_zero (fun t ↦ (hg0 t).differentiableAt)
    (fun t ↦ (hg0 t).deriv) (2 * Real.pi) 0
  have hγ_per : γ (2 * Real.pi) = γ 0 := by
    ext j
    fin_cases j <;> simp [γ, Real.cos_two_pi, Real.sin_two_pi]
  simp only [g, hγ_per, neg_zero, Real.exp_zero, mul_one] at hg_const
  have hexp1 : Real.exp (-(2 * Real.pi)) = 1 :=
    mul_left_cancel₀ (hf_ne (γ 0)) (hg_const.trans (mul_one (f (γ 0))).symm)
  have hpi0 : -(2 * Real.pi) = 0 := Real.exp_injective (hexp1.trans Real.exp_zero.symm)
  linarith [Real.pi_pos]

/-- **Erratum 1 (global symmetrizing-factor obstruction)**: there is no global symmetrizing
factor $f \in C^\infty(\mathbb{R}^4, \mathbb{R})$ for `counterexampleX` with respect to
`counterexampleZ0`. -/
theorem not_exists_global_symmetrizingFactor_counterexample :
    ¬ ∃ f : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), Fin 4 → ℝ; ℝ⟯,
      IsSymmetrizingFactor (fun _ : Fin 1 ↦ counterexampleZ0) counterexampleX f := by
  rintro ⟨f, hf⟩
  have hbr : ∀ i : Fin 1, ∀ x : Fin 4 → ℝ,
      mlieBracket 𝓘(ℝ, Fin 4 → ℝ) counterexampleX counterexampleZ0 x =
        (1 : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), Fin 4 → ℝ; ℝ⟯) x • counterexampleX x +
          ∑ k : Fin 1, (0 : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), Fin 4 → ℝ; ℝ⟯) x • counterexampleZ0 x := by
    intro i x
    fin_cases i
    rw [Fin.sum_univ_one, mlieBracket_counterexampleX_counterexampleZ0]
    simp
  have hiff := isSymmetrizingFactor_iff isCInfSymmetry_counterexample.1 hbr hf.1
  exact not_exists_global_symmetrizing_pde_solution ⟨f, hf.1, fun x ↦ by
    simpa using (hiff.mp hf) 0 x⟩

end GlobalCounterexample

end Papers.arxiv_2305_07509
