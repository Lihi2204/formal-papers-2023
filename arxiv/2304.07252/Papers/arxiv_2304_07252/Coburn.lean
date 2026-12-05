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

public import Papers.arxiv_2304_07252.Basic
public import TauCeti.Analysis.Fourier.Hardy.Coburn

import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Paired Operators and Paired Kernels: Coburn's Lemma

Formalizes the kernel symmetries, adjoint-kernel isomorphisms, and generalized Coburn alternative
for paired operators $S_{a,b} = M_a P^+ + M_b P^-$ on $L^2(\mathbb{T})$ in Lean with standard
axioms, following Section 6 of M. C. Câmara, A. Guimarães, and J. R. Partington,
*Paired operators and paired kernels* (`arXiv:2304.07252`).

## Main declarations

- `Papers.«arxiv-2304.07252».mem_pairedKernel_circleZBar_star_iff`,
  `Papers.«arxiv-2304.07252».image_star_pairedKernel`
- `Papers.«arxiv-2304.07252».pairedKernelConjEquiv`,
  `Papers.«arxiv-2304.07252».pairedKernelConjEquiv_bijective`
- `Papers.«arxiv-2304.07252».sub_star_mul_mem_pairedKernel_of_mem_pairedAdjointKernel`,
  `Papers.«arxiv-2304.07252».adjointToPairedKernelMap`,
  `Papers.«arxiv-2304.07252».adjointToPairedKernelMap_injective`,
  `Papers.«arxiv-2304.07252».adjointToPairedKernelMap_bijective`,
  `Papers.«arxiv-2304.07252».adjointToPairedKernelEquiv`
- `Papers.«arxiv-2304.07252».coe_adjointToPairedKernelEquiv_symm_of_isUnit_sub`,
  `Papers.«arxiv-2304.07252».coe_adjointToPairedKernelEquiv_symm_of_isUnit_left`,
  `Papers.«arxiv-2304.07252».coe_adjointToPairedKernelEquiv_symm_of_isUnit_right`
- `Papers.«arxiv-2304.07252».pairedAdjointKernel_eq_bot_of_pairedKernel_star_eq_bot`,
  `Papers.«arxiv-2304.07252».exists_counterexample_pairedAdjointKernel_without_nondegeneracy`,
  `not_pairedAdjointKernel_eq_bot_of_pairedKernel_star_eq_bot_unrestricted`,
  `not_pairedAdjointKernel_eq_bot_of_pairedKernel_star_eq_bot_of_ne_zero`,
  and `pairedAdjointKernel_eq_bot_of_pairedKernel_star_eq_bot_of_ae_or_ne_zero`
- `Papers.«arxiv-2304.07252».pairedKernel_swap_eq_bot_iff_pairedKernel_star_eq_bot`,
  `Papers.«arxiv-2304.07252».pairedKernel_star_eq_bot_iff_pairedAdjointKernel_eq_bot`,
  `Papers.«arxiv-2304.07252».pairedKernel_swap_eq_bot_iff_pairedAdjointKernel_eq_bot`,
  `Papers.«arxiv-2304.07252».pairedKernel_eq_bot_tfae_of_isUnit`
- `Papers.«arxiv-2304.07252».pairedKernel_eq_bot_or_pairedKernel_swap_eq_bot`,
  `Papers.«arxiv-2304.07252».pairedKernel_eq_bot_or_pairedKernel_star_eq_bot`,
  `Papers.«arxiv-2304.07252».pairedKernel_eq_bot_or_pairedAdjointKernel_eq_bot`,
  `Papers.«arxiv-2304.07252».pairedKernel_zero_left_ne_bot_and_swap_ne_bot`,
  `Papers.«arxiv-2304.07252».coburn_toeplitz_from_pairedKernel`,
  `Papers.«arxiv-2304.07252».exists_coburn_nontrivial_witness`

## Source correspondence

- Lemma 6.1 (`\label{lem:3.5}`, `main.tex` lines 719–726): `hardyProj_circleZBar_star` and
  `cohardyProj_circleZBar_star` in `Papers.«arxiv-2304.07252».Basic`.
- Lemma 6.2 (`main.tex` lines 728–740): `mem_pairedKernel_circleZBar_star_iff`,
  `image_star_pairedKernel`.
- Proposition 6.3 (`\label{prop:3.7}`, `main.tex` lines 745–751): `pairedKernelConjEquiv`,
  `coe_pairedKernelConjEquiv_apply`, `coe_pairedKernelConjEquiv_symm_apply`,
  `pairedKernelConjEquiv_bijective`.
- Proposition 6.4 (`\label{prop:apr5}`, `main.tex` lines 757–806):
  `sub_star_mul_mem_pairedKernel_of_mem_pairedAdjointKernel`, `adjointToPairedKernelMap`,
  `adjointToPairedKernelMap_injective`, `adjointToPairedKernelMap_bijective`,
  `adjointToPairedKernelEquiv`.
- Corollary 6.5 (`main.tex` lines 810–823):
  `coe_adjointToPairedKernelEquiv_symm_of_isUnit_sub`,
  `coe_adjointToPairedKernelEquiv_symm_of_isUnit_left`,
  `coe_adjointToPairedKernelEquiv_symm_of_isUnit_right`.
- Corollary 6.6 (`main.tex` lines 825–827):
  `pairedAdjointKernel_eq_bot_of_pairedKernel_star_eq_bot`,
  `pairedAdjointKernel_eq_bot_of_pairedKernel_star_eq_bot_of_ae_or_ne_zero`,
  `exists_counterexample_pairedAdjointKernel_without_nondegeneracy`,
  `not_pairedAdjointKernel_eq_bot_of_pairedKernel_star_eq_bot_unrestricted`,
  `not_pairedAdjointKernel_eq_bot_of_pairedKernel_star_eq_bot_of_ne_zero`.
- Corollary 6.7 (`\label{cor:3.11}`, `main.tex` lines 831–837):
  `pairedKernel_swap_eq_bot_iff_pairedKernel_star_eq_bot`,
  `pairedKernel_star_eq_bot_iff_pairedAdjointKernel_eq_bot`,
  `pairedKernel_swap_eq_bot_iff_pairedAdjointKernel_eq_bot`,
  `pairedKernel_eq_bot_tfae_of_isUnit`.
- Theorem 6.8 and concluding remarks (`main.tex` lines 841–877):
  `pairedKernel_eq_bot_or_pairedKernel_swap_eq_bot`,
  `pairedKernel_eq_bot_or_pairedKernel_star_eq_bot`,
  `pairedKernel_eq_bot_or_pairedAdjointKernel_eq_bot`,
  `pairedKernel_zero_left_ne_bot_and_swap_ne_bot`,
  `pairedKernel_one_eq_bot_or_star_one_eq_bot_of_ae_ne_zero`,
  `pairedKernel_one_eq_bot_or_star_one_eq_bot`,
  `coburn_toeplitz_from_pairedKernel`, `exists_coburn_nontrivial_witness`.
  (Corollary 6.6 omits the standing nondegeneracy assumption on $\{a, b\}$ from Proposition 6.4 and
  Corollary 6.5; both the repaired nondegenerate and sharp a.e.-nonvanishing statements and the
  counterexample without nondegeneracy are formalized, see `README.md#formalization-notes`.)
-/

public section
noncomputable section

open MeasureTheory Set Submodule
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2304_07252

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private lemma multiplicationOperator_sub' (a b : CircleLinf) :
    Lp.multiplicationOperator (E := ℂ) (a - b) =
      Lp.multiplicationOperator a - Lp.multiplicationOperator b := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ b, Lp.multiplicationOperator_add,
    Lp.multiplicationOperator_smul, neg_one_smul ℂ (Lp.multiplicationOperator (E := ℂ) b),
    ← sub_eq_add_neg]

private lemma multiplicationOperator_comm (x y : CircleLinf) (f : CircleL2) :
    Lp.multiplicationOperator x (Lp.multiplicationOperator y f) =
      Lp.multiplicationOperator y (Lp.multiplicationOperator x f) := by
  have h := DFunLike.congr_fun (Lp.commute_multiplicationOperator (E := ℂ) x y) f
  simpa only [mul_apply_eq_comp] using h

private lemma circleZBar_star_involutive (φ : CircleL2) :
    Lp.multiplicationOperator circleZBar (star (Lp.multiplicationOperator circleZBar (star φ))) =
      φ := by
  rw [star_multiplicationOperator, star_circleZBar, star_star,
    multiplicationOperator_circleZBar_circleZ]

private lemma ae_ne_zero_of_mem_hardySubmodule_orthogonal {g : CircleL2}
    (hg : g ∈ TauCeti.hardySubmoduleᗮ) (hg₀ : g ≠ 0) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), g t ≠ 0 := by
  set h : TauCeti.HardySpace :=
    ⟨Lp.multiplicationOperator circleZBar (star g),
      multiplicationOperator_circleZBar_star_mem_hardy hg⟩
  have hh₀ : h ≠ 0 := fun h0 ↦ hg₀ <| norm_eq_zero.mp <| by
    have hn : ‖(h : CircleL2)‖ = 0 := by rw [h0, Submodule.coe_zero, norm_zero]
    rwa [norm_multiplicationOperator_circleZBar, norm_star] at hn
  filter_upwards [TauCeti.HardySpace.ae_ne_zero hh₀,
    Lp.multiplicationOperator_ae circleZBar (star g), Lp.coeFn_star g] with t ht hmul hstar
  change (Lp.multiplicationOperator circleZBar (star g)) t ≠ 0 at ht
  rw [hmul, hstar, Pi.star_apply, smul_eq_mul] at ht
  exact star_ne_zero.mp (mul_ne_zero_iff.mp ht).2

private lemma measure_eq_zero_of_ae_notMem {s : Set UnitAddCircle} (hnot : ∀ᵐ t ∂μT, t ∉ s) :
    μT s = 0 := by
  simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hnot

private lemma measure_eq_zero_of_ae_eq_zero_on_of_ae_ne_zero {s : Set UnitAddCircle}
    {f : CircleL2} (hs : ∀ᵐ t ∂μT, t ∈ s → f t = 0) (hf : ∀ᵐ t ∂μT, f t ≠ 0) : μT s = 0 :=
  measure_eq_zero_of_ae_notMem <| by
    filter_upwards [hs, hf] with t hst hft hmem; exact hft (hst hmem)

/-! ### Antilinear symmetry between $\ker_{a,b}$ and $\ker_{\bar b, \bar a}$ -/

/-- Elementwise symmetry $\bar z \bar \phi \in \ker_{\bar b, \bar a} \iff \phi \in \ker_{a,b}$. -/
theorem mem_pairedKernel_circleZBar_star_iff (a b : CircleLinf) (φ : CircleL2) :
    Lp.multiplicationOperator circleZBar (star φ) ∈ pairedKernel (star b) (star a) ↔
      φ ∈ pairedKernel a b := by
  rw [mem_pairedKernel_iff_pairedOp, mem_pairedKernel_iff_pairedOp,
    ← star_eq_zero (x := pairedOp a b φ), star_pairedOp_apply]
  refine ⟨fun h ↦ by rw [h, map_zero], fun h ↦ ?_⟩
  rw [← multiplicationOperator_circleZBar_circleZ
    (pairedOp (star b) (star a) (Lp.multiplicationOperator circleZBar (star φ))), h, map_zero]

/-- Set-level conjugation identity $\overline{\ker_{a,b}} = z \ker_{\bar b, \bar a}$. -/
theorem image_star_pairedKernel (a b : CircleLinf) :
    star '' (pairedKernel a b : Set CircleL2) =
      Lp.multiplicationOperator circleZ '' (pairedKernel (star b) (star a) : Set CircleL2) := by
  ext ψ; constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨Lp.multiplicationOperator circleZBar (star φ),
      (mem_pairedKernel_circleZBar_star_iff a b φ).mpr hφ,
      multiplicationOperator_circleZ_circleZBar (star φ)⟩
  · rintro ⟨χ, hχ, rfl⟩
    refine ⟨Lp.multiplicationOperator circleZBar (star χ), ?_,
      by rw [star_multiplicationOperator, star_circleZBar, star_star]⟩
    have hmem := (mem_pairedKernel_circleZBar_star_iff (star b) (star a) χ).mpr hχ
    rwa [star_star, star_star] at hmem

/-- The antilinear isometric equivalence $J : \ker_{a,b} \simeq \ker_{\bar b, \bar a}$ given by
$J \phi = \bar z \bar \phi$. -/
def pairedKernelConjEquiv (a b : CircleLinf) :
    pairedKernel a b ≃ₗᵢ⋆[ℂ] pairedKernel (star b) (star a) where
  toFun φ := ⟨Lp.multiplicationOperator circleZBar (star (φ : CircleL2)),
    (mem_pairedKernel_circleZBar_star_iff a b φ.1).mpr φ.2⟩
  invFun ψ := ⟨Lp.multiplicationOperator circleZBar (star (ψ : CircleL2)), by
    have hmem := (mem_pairedKernel_circleZBar_star_iff (star b) (star a) ψ.1).mpr ψ.2
    rwa [star_star, star_star] at hmem⟩
  left_inv φ := Subtype.ext (circleZBar_star_involutive φ.1)
  right_inv ψ := Subtype.ext (circleZBar_star_involutive ψ.1)
  map_add' φ₁ φ₂ := Subtype.ext <| by
    change Lp.multiplicationOperator circleZBar (star ((φ₁ : CircleL2) + (φ₂ : CircleL2))) =
      Lp.multiplicationOperator circleZBar (star (φ₁ : CircleL2)) +
        Lp.multiplicationOperator circleZBar (star (φ₂ : CircleL2))
    rw [star_add, map_add]
  map_smul' c φ := Subtype.ext <| by
    change Lp.multiplicationOperator circleZBar (star (c • (φ : CircleL2))) =
      star c • Lp.multiplicationOperator circleZBar (star (φ : CircleL2))
    rw [star_smul, map_smul]
  norm_map' φ := by
    change ‖Lp.multiplicationOperator circleZBar (star (φ : CircleL2))‖ = ‖(φ : CircleL2)‖
    rw [norm_multiplicationOperator_circleZBar, norm_star]

/-- Explicit subtype formula for `pairedKernelConjEquiv`. -/
theorem pairedKernelConjEquiv_def (a b : CircleLinf) (φ : pairedKernel a b) :
    pairedKernelConjEquiv a b φ = ⟨Lp.multiplicationOperator circleZBar (star (φ : CircleL2)),
      (mem_pairedKernel_circleZBar_star_iff a b φ.1).mpr φ.2⟩ := by rfl
/-- Ambient $L^2(\mathbb{T})$ evaluation of `pairedKernelConjEquiv`:
$(J \phi) = \bar z \bar \phi$. -/
@[simp, grind =] theorem coe_pairedKernelConjEquiv_apply (a b : CircleLinf)
    (φ : pairedKernel a b) :
    (pairedKernelConjEquiv a b φ : CircleL2) =
      Lp.multiplicationOperator circleZBar (star (φ : CircleL2)) := by rfl
/-- Ambient $L^2(\mathbb{T})$ evaluation of the inverse of `pairedKernelConjEquiv`:
$(J^{-1} \psi) = \bar z \bar \psi$. -/
@[simp, grind =] theorem coe_pairedKernelConjEquiv_symm_apply (a b : CircleLinf)
    (ψ : pairedKernel (star b) (star a)) :
    ((pairedKernelConjEquiv a b).symm ψ : CircleL2) =
      Lp.multiplicationOperator circleZBar (star (ψ : CircleL2)) := by rfl
/-- The antilinear operator $J : \ker_{a,b} \to \ker_{\bar b, \bar a}$ is bijective. -/
theorem pairedKernelConjEquiv_bijective (a b : CircleLinf) :
    Function.Bijective (pairedKernelConjEquiv a b) :=
  (pairedKernelConjEquiv a b).bijective

/-! ### Bounded linear map and isomorphism from $\ker^*_{a,b}$ to $\ker_{\bar a, \bar b}$ -/

private lemma hardyProj_sub_star_mul_of_mem_pairedAdjointKernel {a b : CircleLinf}
    {ψ : CircleL2} (hψ : ψ ∈ pairedAdjointKernel a b) :
    hardyProj (Lp.multiplicationOperator (star a - star b) ψ) =
      -Lp.multiplicationOperator (star b) ψ := by
  obtain ⟨ha, hb⟩ := (mem_pairedAdjointKernel_iff_proj_eq_zero a b ψ).mp hψ
  rw [multiplicationOperator_sub', sub_apply, sub_eq_neg_add]
  exact hardyProj_add_eq_left
    (Submodule.neg_mem _ ((mem_hardySubmodule_iff_cohardyProj_eq_zero _).mpr hb))
    ((mem_hardySubmodule_orthogonal_iff_hardyProj_eq_zero _).mpr ha)

private lemma cohardyProj_sub_star_mul_of_mem_pairedAdjointKernel {a b : CircleLinf}
    {ψ : CircleL2} (hψ : ψ ∈ pairedAdjointKernel a b) :
    cohardyProj (Lp.multiplicationOperator (star a - star b) ψ) =
      Lp.multiplicationOperator (star a) ψ := by
  obtain ⟨ha, hb⟩ := (mem_pairedAdjointKernel_iff_proj_eq_zero a b ψ).mp hψ
  rw [multiplicationOperator_sub', sub_apply, sub_eq_neg_add]
  exact cohardyProj_add_eq_right
    (Submodule.neg_mem _ ((mem_hardySubmodule_iff_cohardyProj_eq_zero _).mpr hb))
    ((mem_hardySubmodule_orthogonal_iff_hardyProj_eq_zero _).mpr ha)

/-- Multiplication by $\bar a - \bar b$ maps $\ker^*_{a,b} = \ker(S_{a,b}^*)$ into
$\ker_{\bar a, \bar b} = \ker S_{\bar a, \bar b}$. -/
theorem sub_star_mul_mem_pairedKernel_of_mem_pairedAdjointKernel {a b : CircleLinf}
    {ψ : CircleL2} (hψ : ψ ∈ pairedAdjointKernel a b) :
    Lp.multiplicationOperator (star a - star b) ψ ∈ pairedKernel (star a) (star b) := by
  rw [mem_pairedKernel_iff, hardyProj_sub_star_mul_of_mem_pairedAdjointKernel hψ,
    cohardyProj_sub_star_mul_of_mem_pairedAdjointKernel hψ, map_neg,
    multiplicationOperator_comm (star a) (star b) ψ, neg_add_cancel]

/-- The bounded linear operator $\tilde J : \ker^*_{a,b} \to \ker_{\bar a, \bar b}$ defined by
$\tilde J \psi = (\bar a - \bar b) \psi$. -/
def adjointToPairedKernelMap (a b : CircleLinf) :
    pairedAdjointKernel a b →L[ℂ] pairedKernel (star a) (star b) :=
  (Lp.multiplicationOperator (star a - star b)).restrict
    fun _ hψ ↦ sub_star_mul_mem_pairedKernel_of_mem_pairedAdjointKernel hψ
/-- Explicit restriction definition of `adjointToPairedKernelMap`. -/
theorem adjointToPairedKernelMap_def (a b : CircleLinf) :
    adjointToPairedKernelMap a b =
      (Lp.multiplicationOperator (star a - star b)).restrict
        fun _ hψ ↦ sub_star_mul_mem_pairedKernel_of_mem_pairedAdjointKernel hψ := by rfl
/-- Ambient $L^2(\mathbb{T})$ evaluation of `adjointToPairedKernelMap`:
$(\tilde J \psi) = (\bar a - \bar b) \psi$. -/
@[simp, grind =] theorem coe_adjointToPairedKernelMap_apply (a b : CircleLinf)
    (ψ : pairedAdjointKernel a b) :
    (adjointToPairedKernelMap a b ψ : CircleL2) =
      Lp.multiplicationOperator (star a - star b) (ψ : CircleL2) := by rfl

/-- For a nondegenerate pair $\{a, b\}$, the operator
$\tilde J : \ker^*_{a,b} \to \ker_{\bar a, \bar b}$ is injective. -/
theorem adjointToPairedKernelMap_injective {a b : CircleLinf} (hab : IsNondegeneratePair a b) :
    Function.Injective (adjointToPairedKernelMap a b) := by
  have hstar : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), (star a - star b) t ≠ 0 := by
    filter_upwards [hab.ae_sub_ne_zero, Lp.coeFn_star (a - b)] with t ht hs
    rwa [← star_sub, hs, Pi.star_apply, star_ne_zero]
  intro ψ₁ ψ₂ h
  exact Subtype.ext (multiplicationOperator_injective_of_ae_ne_zero hstar (congrArg Subtype.val h))

private lemma mul_star_unit_inv {c : CircleLinf} (hc : IsUnit c) :
    star c * star (↑hc.unit⁻¹ : CircleLinf) = 1 := by
  rw [← star_mul (↑hc.unit⁻¹ : CircleLinf) c, Units.inv_mul_eq_one.mpr hc.unit_spec, star_one]
private lemma star_unit_inv_mul {c : CircleLinf} (hc : IsUnit c) :
    star (↑hc.unit⁻¹ : CircleLinf) * star c = 1 := by
  rw [mul_comm, mul_star_unit_inv hc]
private lemma multiplicationOperator_star_mul_inv {c : CircleLinf} (hc : IsUnit c)
    (f : CircleL2) :
    Lp.multiplicationOperator (star c)
      (Lp.multiplicationOperator (star (↑hc.unit⁻¹ : CircleLinf)) f) = f := by
  rw [← ContinuousLinearMap.comp_apply, Lp.multiplicationOperator_comp_multiplicationOperator,
    mul_star_unit_inv hc, ← map_one (algebraMap ℂ CircleLinf),
    Lp.multiplicationOperator_algebraMap, one_smul, ContinuousLinearMap.id_apply]
private lemma multiplicationOperator_inv_mul_star {c : CircleLinf} (hc : IsUnit c)
    (f : CircleL2) :
    Lp.multiplicationOperator (star (↑hc.unit⁻¹ : CircleLinf))
      (Lp.multiplicationOperator (star c) f) = f := by
  rw [← ContinuousLinearMap.comp_apply, Lp.multiplicationOperator_comp_multiplicationOperator,
    star_unit_inv_mul hc, ← map_one (algebraMap ℂ CircleLinf),
    Lp.multiplicationOperator_algebraMap, one_smul, ContinuousLinearMap.id_apply]

private lemma inv_sub_mem_pairedAdjointKernel {a b : CircleLinf} (hu : IsUnit (a - b))
    {φ : CircleL2} (hφ : φ ∈ pairedKernel (star a) (star b)) :
    Lp.multiplicationOperator (star (↑hu.unit⁻¹ : CircleLinf)) φ ∈ pairedAdjointKernel a b := by
  set w : CircleLinf := star (↑hu.unit⁻¹ : CircleLinf)
  have hsub_phi : Lp.multiplicationOperator (star (a - b))
      (Lp.multiplicationOperator w φ) = φ := multiplicationOperator_star_mul_inv hu φ
  have ha_eq : Lp.multiplicationOperator (star a) (Lp.multiplicationOperator w φ) =
      cohardyProj φ := by
    have hcalc : Lp.multiplicationOperator (star (a - b))
        (Lp.multiplicationOperator (star a) (Lp.multiplicationOperator w φ)) =
        Lp.multiplicationOperator (star (a - b)) (cohardyProj φ) := by
      calc Lp.multiplicationOperator (star (a - b))
            (Lp.multiplicationOperator (star a) (Lp.multiplicationOperator w φ))
          = Lp.multiplicationOperator (star a)
              (Lp.multiplicationOperator (star (a - b)) (Lp.multiplicationOperator w φ)) :=
            multiplicationOperator_comm _ _ _
        _ = Lp.multiplicationOperator (star a) (hardyProj φ + cohardyProj φ) := by
            rw [hsub_phi, hardyProj_apply_add_cohardyProj_apply]
        _ = Lp.multiplicationOperator (star a) (cohardyProj φ) -
              Lp.multiplicationOperator (star b) (cohardyProj φ) := by
            rw [map_add, eq_neg_of_add_eq_zero_left ((mem_pairedKernel_iff _ _ _).mp hφ),
              sub_eq_neg_add]
        _ = Lp.multiplicationOperator (star (a - b)) (cohardyProj φ) := by
            rw [star_sub, multiplicationOperator_sub', sub_apply]
    have h1 := congrArg (Lp.multiplicationOperator w) hcalc
    rwa [multiplicationOperator_inv_mul_star hu, multiplicationOperator_inv_mul_star hu] at h1
  have hb_eq : Lp.multiplicationOperator (star b) (Lp.multiplicationOperator w φ) =
      -hardyProj φ := by
    have hdiff : Lp.multiplicationOperator (star a) (Lp.multiplicationOperator w φ) -
        Lp.multiplicationOperator (star b) (Lp.multiplicationOperator w φ) = φ := by
      rwa [star_sub, multiplicationOperator_sub', sub_apply] at hsub_phi
    rw [ha_eq] at hdiff
    conv_rhs at hdiff => rw [← hardyProj_apply_add_cohardyProj_apply φ, add_comm]
    rw [sub_eq_add_neg] at hdiff
    exact neg_eq_iff_eq_neg.mp ((add_right_inj (cohardyProj φ)).mp hdiff)
  rw [mem_pairedAdjointKernel_iff_proj_eq_zero, ha_eq, hb_eq, hardyProj_cohardyProj, map_neg,
    cohardyProj_hardyProj, neg_zero]
  exact ⟨rfl, rfl⟩

private lemma inv_left_mem_pairedAdjointKernel {a b : CircleLinf} (hu : IsUnit a)
    {φ : CircleL2} (hφ : φ ∈ pairedKernel (star a) (star b)) :
    Lp.multiplicationOperator (star (↑hu.unit⁻¹ : CircleLinf)) (cohardyProj φ) ∈
      pairedAdjointKernel a b := by
  set w : CircleLinf := star (↑hu.unit⁻¹ : CircleLinf)
  have hb_eq : Lp.multiplicationOperator (star b)
      (Lp.multiplicationOperator w (cohardyProj φ)) = -hardyProj φ := by
    rw [multiplicationOperator_comm (star b) w,
      eq_neg_of_add_eq_zero_right ((mem_pairedKernel_iff _ _ _).mp hφ),
      map_neg, multiplicationOperator_inv_mul_star hu]
  rw [mem_pairedAdjointKernel_iff_proj_eq_zero, multiplicationOperator_star_mul_inv hu, hb_eq,
    hardyProj_cohardyProj, map_neg, cohardyProj_hardyProj, neg_zero]
  exact ⟨rfl, rfl⟩

private lemma inv_right_mem_pairedAdjointKernel {a b : CircleLinf} (hu : IsUnit b)
    {φ : CircleL2} (hφ : φ ∈ pairedKernel (star a) (star b)) :
    -Lp.multiplicationOperator (star (↑hu.unit⁻¹ : CircleLinf)) (hardyProj φ) ∈
      pairedAdjointKernel a b := by
  set w : CircleLinf := star (↑hu.unit⁻¹ : CircleLinf)
  have ha_eq : Lp.multiplicationOperator (star a)
      (-Lp.multiplicationOperator w (hardyProj φ)) = cohardyProj φ := by
    rw [map_neg, multiplicationOperator_comm (star a) w,
      eq_neg_of_add_eq_zero_left ((mem_pairedKernel_iff _ _ _).mp hφ),
      map_neg, neg_neg, multiplicationOperator_inv_mul_star hu]
  rw [mem_pairedAdjointKernel_iff_proj_eq_zero, ha_eq, map_neg,
    multiplicationOperator_star_mul_inv hu, hardyProj_cohardyProj, map_neg,
    cohardyProj_hardyProj, neg_zero]
  exact ⟨rfl, rfl⟩

private def invSubCLM {a b : CircleLinf} (hu : IsUnit (a - b)) :
    pairedKernel (star a) (star b) →L[ℂ] pairedAdjointKernel a b :=
  (Lp.multiplicationOperator (star (↑hu.unit⁻¹ : CircleLinf))).restrict
    fun _ hφ ↦ inv_sub_mem_pairedAdjointKernel hu hφ
private def invLeftCLM {a : CircleLinf} (b : CircleLinf) (hu : IsUnit a) :
    pairedKernel (star a) (star b) →L[ℂ] pairedAdjointKernel a b :=
  (Lp.multiplicationOperator (star (↑hu.unit⁻¹ : CircleLinf)) ∘L cohardyProj).restrict
    fun _ hφ ↦ inv_left_mem_pairedAdjointKernel hu hφ
private def invRightCLM (a : CircleLinf) {b : CircleLinf} (hu : IsUnit b) :
    pairedKernel (star a) (star b) →L[ℂ] pairedAdjointKernel a b :=
  (-(Lp.multiplicationOperator (star (↑hu.unit⁻¹ : CircleLinf)) ∘L hardyProj)).restrict
    fun _ hφ ↦ inv_right_mem_pairedAdjointKernel hu hφ

private lemma adjointToPairedKernelMap_invSubCLM {a b : CircleLinf} (hu : IsUnit (a - b))
    (φ : pairedKernel (star a) (star b)) :
    adjointToPairedKernelMap a b (invSubCLM hu φ) = φ := by
  apply Subtype.ext
  change Lp.multiplicationOperator (star a - star b)
    (Lp.multiplicationOperator (star (↑hu.unit⁻¹ : CircleLinf)) (φ : CircleL2)) = φ
  rw [← star_sub, multiplicationOperator_star_mul_inv hu]
private lemma adjointToPairedKernelMap_invLeftCLM {a b : CircleLinf} (hu : IsUnit a)
    (φ : pairedKernel (star a) (star b)) :
    adjointToPairedKernelMap a b (invLeftCLM b hu φ) = φ := by
  apply Subtype.ext
  change Lp.multiplicationOperator (star a - star b)
    (Lp.multiplicationOperator (star (↑hu.unit⁻¹ : CircleLinf)) (cohardyProj (φ : CircleL2))) = φ
  rw [multiplicationOperator_sub', sub_apply, multiplicationOperator_star_mul_inv hu,
    multiplicationOperator_comm (star b),
    eq_neg_of_add_eq_zero_right ((mem_pairedKernel_iff _ _ _).mp φ.2), map_neg,
    multiplicationOperator_inv_mul_star hu, sub_neg_eq_add, add_comm,
    hardyProj_apply_add_cohardyProj_apply]
private lemma adjointToPairedKernelMap_invRightCLM {a b : CircleLinf} (hu : IsUnit b)
    (φ : pairedKernel (star a) (star b)) :
    adjointToPairedKernelMap a b (invRightCLM a hu φ) = φ := by
  apply Subtype.ext
  change Lp.multiplicationOperator (star a - star b)
    (-Lp.multiplicationOperator (star (↑hu.unit⁻¹ : CircleLinf)) (hardyProj (φ : CircleL2))) = φ
  rw [multiplicationOperator_sub', sub_apply, map_neg, map_neg,
    multiplicationOperator_star_mul_inv hu, multiplicationOperator_comm (star a),
    eq_neg_of_add_eq_zero_left ((mem_pairedKernel_iff _ _ _).mp φ.2), map_neg, neg_neg,
    multiplicationOperator_inv_mul_star hu, sub_neg_eq_add, add_comm,
    hardyProj_apply_add_cohardyProj_apply]

private def adjointToPairedKernelRightInv {a b : CircleLinf}
    (hinv : IsUnit a ∨ IsUnit b ∨ IsUnit (a - b)) :
    pairedKernel (star a) (star b) →L[ℂ] pairedAdjointKernel a b := by
  classical
  exact if ha : IsUnit a then invLeftCLM b ha
    else if hb : IsUnit b then invRightCLM a hb
    else invSubCLM ((hinv.resolve_left ha).resolve_left hb)
private lemma adjointToPairedKernelMap_apply_rightInv {a b : CircleLinf}
    (hinv : IsUnit a ∨ IsUnit b ∨ IsUnit (a - b))
    (φ : pairedKernel (star a) (star b)) :
    adjointToPairedKernelMap a b (adjointToPairedKernelRightInv hinv φ) = φ := by
  classical
  dsimp only [adjointToPairedKernelRightInv]
  split_ifs with ha hb
  · exact adjointToPairedKernelMap_invLeftCLM ha φ
  · exact adjointToPairedKernelMap_invRightCLM hb φ
  · exact adjointToPairedKernelMap_invSubCLM ((hinv.resolve_left ha).resolve_left hb) φ
private lemma adjointToPairedKernelMap_surjective {a b : CircleLinf}
    (hinv : IsUnit a ∨ IsUnit b ∨ IsUnit (a - b)) :
    Function.Surjective (adjointToPairedKernelMap a b) :=
  fun φ ↦ ⟨adjointToPairedKernelRightInv hinv φ, adjointToPairedKernelMap_apply_rightInv hinv φ⟩

/-- For a nondegenerate pair $\{a, b\}$ such that at least one of $a$, $b$, or $a - b$ is
invertible in $L^\infty(\mathbb{T})$, the operator
$\tilde J : \ker^*_{a,b} \to \ker_{\bar a, \bar b}$ is bijective. -/
theorem adjointToPairedKernelMap_bijective {a b : CircleLinf} (hab : IsNondegeneratePair a b)
    (hinv : IsUnit a ∨ IsUnit b ∨ IsUnit (a - b)) :
    Function.Bijective (adjointToPairedKernelMap a b) :=
  ⟨adjointToPairedKernelMap_injective hab, adjointToPairedKernelMap_surjective hinv⟩

/-- Bundled continuous linear isomorphism $\tilde J : \ker^*_{a,b} \simeq \ker_{\bar a, \bar b}$
for a nondegenerate pair $\{a, b\}$ when at least one of $a$, $b$, or $a - b$ lies in
$GL^\infty(\mathbb{T})$. -/
def adjointToPairedKernelEquiv {a b : CircleLinf} (hab : IsNondegeneratePair a b)
    (hinv : IsUnit a ∨ IsUnit b ∨ IsUnit (a - b)) :
    pairedAdjointKernel a b ≃L[ℂ] pairedKernel (star a) (star b) :=
  ContinuousLinearEquiv.equivOfInverse
    (adjointToPairedKernelMap a b)
    (adjointToPairedKernelRightInv hinv)
    (fun ψ ↦ adjointToPairedKernelMap_injective hab
      (adjointToPairedKernelMap_apply_rightInv hinv (adjointToPairedKernelMap a b ψ)))
    (adjointToPairedKernelMap_apply_rightInv hinv)
/-- The underlying continuous linear map of `adjointToPairedKernelEquiv` is
`adjointToPairedKernelMap`. -/
theorem adjointToPairedKernelEquiv_def {a b : CircleLinf} (hab : IsNondegeneratePair a b)
    (hinv : IsUnit a ∨ IsUnit b ∨ IsUnit (a - b)) :
    (adjointToPairedKernelEquiv hab hinv :
      pairedAdjointKernel a b →L[ℂ] pairedKernel (star a) (star b)) =
      adjointToPairedKernelMap a b := by rfl
/-- Pointwise evaluation of `adjointToPairedKernelEquiv` agrees with `adjointToPairedKernelMap`. -/
@[simp, grind =] theorem adjointToPairedKernelEquiv_apply {a b : CircleLinf}
    (hab : IsNondegeneratePair a b) (hinv : IsUnit a ∨ IsUnit b ∨ IsUnit (a - b))
    (ψ : pairedAdjointKernel a b) :
    adjointToPairedKernelEquiv hab hinv ψ = adjointToPairedKernelMap a b ψ := by rfl

/-- Explicit inverse formula $\tilde J^{-1} \phi = (\bar a - \bar b)^{-1} \phi$ when
$a - b \in GL^\infty(\mathbb{T})$. -/
theorem coe_adjointToPairedKernelEquiv_symm_of_isUnit_sub {a b : CircleLinf}
    (hab : IsNondegeneratePair a b) (hu : IsUnit (a - b))
    (φ : pairedKernel (star a) (star b)) :
    ((adjointToPairedKernelEquiv hab (.inr (.inr hu))).symm φ : CircleL2) =
      Lp.multiplicationOperator (star (↑hu.unit⁻¹ : CircleLinf)) (φ : CircleL2) :=
  congrArg Subtype.val <| (adjointToPairedKernelEquiv hab (.inr (.inr hu))).symm_apply_eq.mpr
    (adjointToPairedKernelMap_invSubCLM hu φ).symm

/-- Explicit inverse formula $\tilde J^{-1} \phi = \bar a^{-1} P^- \phi$ when
$a \in GL^\infty(\mathbb{T})$. -/
theorem coe_adjointToPairedKernelEquiv_symm_of_isUnit_left {a b : CircleLinf}
    (hab : IsNondegeneratePair a b) (hu : IsUnit a)
    (φ : pairedKernel (star a) (star b)) :
    ((adjointToPairedKernelEquiv hab (.inl hu)).symm φ : CircleL2) =
      Lp.multiplicationOperator (star (↑hu.unit⁻¹ : CircleLinf)) (cohardyProj (φ : CircleL2)) :=
  congrArg Subtype.val <| (adjointToPairedKernelEquiv hab (.inl hu)).symm_apply_eq.mpr
    (adjointToPairedKernelMap_invLeftCLM hu φ).symm

/-- Explicit inverse formula $\tilde J^{-1} \phi = -\bar b^{-1} P^+ \phi$ when
$b \in GL^\infty(\mathbb{T})$. -/
theorem coe_adjointToPairedKernelEquiv_symm_of_isUnit_right {a b : CircleLinf}
    (hab : IsNondegeneratePair a b) (hu : IsUnit b)
    (φ : pairedKernel (star a) (star b)) :
    ((adjointToPairedKernelEquiv hab (.inr (.inl hu))).symm φ : CircleL2) =
      -Lp.multiplicationOperator (star (↑hu.unit⁻¹ : CircleLinf)) (hardyProj (φ : CircleL2)) :=
  congrArg Subtype.val <| (adjointToPairedKernelEquiv hab (.inr (.inl hu))).symm_apply_eq.mpr
    (adjointToPairedKernelMap_invRightCLM hu φ).symm

/-! ### Vanishing of $\ker^*_{a,b}$, equivalences of trivial kernels, and counterexample -/

/-- For a nondegenerate pair $\{a, b\}$, if $\ker_{\bar a, \bar b} = \{0\}$ then
$\ker^*_{a,b} = \{0\}$. -/
theorem pairedAdjointKernel_eq_bot_of_pairedKernel_star_eq_bot {a b : CircleLinf}
    (hab : IsNondegeneratePair a b) (h : pairedKernel (star a) (star b) = ⊥) :
    pairedAdjointKernel a b = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro ψ hψ
  have hmem : (adjointToPairedKernelMap a b ⟨ψ, hψ⟩).1 ∈ (⊥ : Submodule ℂ CircleL2) :=
    h ▸ (adjointToPairedKernelMap a b ⟨ψ, hψ⟩).2
  have hzero : adjointToPairedKernelMap a b ⟨ψ, hψ⟩ = adjointToPairedKernelMap a b 0 := by
    rw [map_zero]; exact Subtype.ext ((Submodule.mem_bot (R := ℂ)).mp hmem)
  exact congrArg Subtype.val (adjointToPairedKernelMap_injective hab hzero)

/-- Sharp form: if $a(t) \ne 0 \lor b(t) \ne 0$ almost everywhere on $\mathbb{T}$ and
$\ker_{\bar a, \bar b} = \{0\}$, then $\ker^*_{a,b} = \{0\}$. -/
theorem pairedAdjointKernel_eq_bot_of_pairedKernel_star_eq_bot_of_ae_or_ne_zero {a b : CircleLinf}
    (hnz : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0 ∨ b t ≠ 0)
    (h : pairedKernel (star a) (star b) = ⊥) : pairedAdjointKernel a b = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro ψ hψ
  have hprod : Lp.multiplicationOperator (star a - star b) ψ = 0 :=
    (Submodule.mem_bot (R := ℂ)).mp
      (h ▸ sub_star_mul_mem_pairedKernel_of_mem_pairedAdjointKernel hψ)
  have ha0 : Lp.multiplicationOperator (star a) ψ = 0 := by
    rw [← cohardyProj_sub_star_mul_of_mem_pairedAdjointKernel hψ, hprod, map_zero]
  have hb0 : Lp.multiplicationOperator (star b) ψ = 0 := neg_eq_zero.mp <| by
    rw [← hardyProj_sub_star_mul_of_mem_pairedAdjointKernel hψ, hprod, map_zero]
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [hnz, Lp.coeFn_star a, Lp.coeFn_star b,
    Lp.multiplicationOperator_ae (star a) ψ, Lp.multiplicationOperator_ae (star b) ψ,
    Lp.eq_zero_iff_ae_eq_zero.mp ha0, Lp.eq_zero_iff_ae_eq_zero.mp hb0]
    with t hor hsa hsb hma hmb hza hzb
  rcases hor with hat | hbt
  · rw [hma, hsa, Pi.star_apply, smul_eq_mul] at hza
    exact (mul_eq_zero.mp hza).resolve_left (star_ne_zero.mpr hat)
  · rw [hmb, hsb, Pi.star_apply, smul_eq_mul] at hzb
    exact (mul_eq_zero.mp hzb).resolve_left (star_ne_zero.mpr hbt)

private lemma μT_preimage_equivIco_Ico {α β : ℝ} (h0 : 0 ≤ α) (hab : α < β) (h1 : β ≤ 1) :
    μT ((fun θ : UnitAddCircle ↦ (AddCircle.equivIco 1 0 θ : ℝ)) ⁻¹' Ico α β) ≠ 0 := by
  have hm : Measurable fun θ : UnitAddCircle ↦ (AddCircle.equivIco 1 0 θ : ℝ) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
  have hvol : (volume : Measure UnitAddCircle) = μT := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have hsub : Ico α β ⊆ Ico (0 : ℝ) (0 + 1) := Ico_subset_Ico h0 (by linarith)
  have hmap := congrArg (fun ν : Measure ℝ ↦ ν (Ico α β))
    (AddCircle.map_coe_equivIco_volume (T := 1) 0)
  rw [Measure.map_apply hm measurableSet_Ico, Measure.restrict_apply measurableSet_Ico,
    inter_eq_self_of_subset_left hsub, Real.volume_Ico, hvol] at hmap
  exact hmap ▸ (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'

private lemma mul_star_indicator_eq_zero_of_disjoint {E A : Set UnitAddCircle}
    (hE : MeasurableSet E) (hA : MeasurableSet A) (hdisj : Disjoint E A) :
    Lp.multiplicationOperator
      (star (indicatorConstLp ∞ hA (measure_ne_top μT A) (1 : ℂ)))
      (indicatorConstLp 2 hE (measure_ne_top μT E) (1 : ℂ)) = 0 := by
  set c : CircleLinf := indicatorConstLp ∞ hA (measure_ne_top μT A) 1
  set ψ : CircleL2 := indicatorConstLp 2 hE (measure_ne_top μT E) 1
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [Lp.multiplicationOperator_ae (star c) ψ, Lp.coeFn_star c,
    indicatorConstLp_coeFn_notMem (p := ∞) (hs := hA) (hμs := measure_ne_top μT A) (c := (1 : ℂ)),
    indicatorConstLp_coeFn_notMem (p := 2) (hs := hE) (hμs := measure_ne_top μT E) (c := (1 : ℂ))]
    with t hm hsc hc0 hψ0
  rw [hm, hsc, Pi.star_apply, smul_eq_mul, Pi.zero_apply]
  by_cases ht : t ∈ E
  · rw [hc0 (Disjoint.notMem_of_mem_left hdisj ht), star_zero, zero_mul]
  · rw [hψ0 ht, mul_zero]

private lemma ae_eq_zero_on_of_indicator_sum_eq_zero {A B : Set UnitAddCircle}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hdisj : Disjoint A B) {f g : CircleL2}
    (hsum : Lp.multiplicationOperator (star (indicatorConstLp ∞ hA (measure_ne_top μT A) (1 : ℂ))) f
      + Lp.multiplicationOperator (star (indicatorConstLp ∞ hB (measure_ne_top μT B) (1 : ℂ))) g =
      0) : ∀ᵐ t ∂μT, t ∈ A → f t = 0 := by
  set a : CircleLinf := indicatorConstLp ∞ hA (measure_ne_top μT A) 1
  set b : CircleLinf := indicatorConstLp ∞ hB (measure_ne_top μT B) 1
  filter_upwards [Lp.eq_zero_iff_ae_eq_zero.mp hsum,
    Lp.coeFn_add (Lp.multiplicationOperator (star a) f) (Lp.multiplicationOperator (star b) g),
    Lp.multiplicationOperator_ae (star a) f, Lp.multiplicationOperator_ae (star b) g,
    Lp.coeFn_star a, Lp.coeFn_star b,
    indicatorConstLp_coeFn_mem (p := ∞) (hs := hA) (hμs := measure_ne_top μT A) (c := (1 : ℂ)),
    indicatorConstLp_coeFn_notMem (p := ∞) (hs := hB) (hμs := measure_ne_top μT B) (c := (1 : ℂ))]
    with t hz hadd hma hmb hsa hsb ha1 hb0 htA
  rwa [hadd, Pi.add_apply, hma, hmb, hsa, hsb, Pi.star_apply, Pi.star_apply, ha1 htA,
    hb0 (Disjoint.notMem_of_mem_left hdisj htA), star_one, star_zero, one_smul, zero_smul,
    add_zero, Pi.zero_apply] at hz

/-- Without nondegeneracy, there exist nonzero symbols $a, b \in L^\infty(\mathbb{T})$ with
$a - b \ne 0$ such that $\ker_{\bar a, \bar b} = \{0\}$ while $\ker^*_{a,b} \ne \{0\}$. -/
theorem exists_counterexample_pairedAdjointKernel_without_nondegeneracy :
    ∃ a b : CircleLinf, a ≠ 0 ∧ b ≠ 0 ∧ a - b ≠ 0 ∧
      pairedKernel (star a) (star b) = ⊥ ∧ pairedAdjointKernel a b ≠ ⊥ := by
  set ι : UnitAddCircle → ℝ := fun θ ↦ (AddCircle.equivIco 1 0 θ : ℝ)
  have hι : Measurable ι :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
  set E₀ : Set UnitAddCircle := ι ⁻¹' Ico 0 (1 / 2)
  set E₁ : Set UnitAddCircle := ι ⁻¹' Ico (1 / 2) (3 / 4)
  set E₂ : Set UnitAddCircle := ι ⁻¹' Ico (3 / 4) 1
  have hE₀ : MeasurableSet E₀ := hι measurableSet_Ico
  have hE₁ : MeasurableSet E₁ := hι measurableSet_Ico
  have hE₂ : MeasurableSet E₂ := hι measurableSet_Ico
  have hμ₀ : μT E₀ ≠ 0 := μT_preimage_equivIco_Ico le_rfl (by norm_num) (by norm_num)
  have hμ₁ : μT E₁ ≠ 0 := μT_preimage_equivIco_Ico (by norm_num) (by norm_num) (by norm_num)
  have hμ₂ : μT E₂ ≠ 0 := μT_preimage_equivIco_Ico (by norm_num) (by norm_num) le_rfl
  have hdisj₀₁ : Disjoint E₀ E₁ :=
    (disjoint_iff_forall_ne.mpr fun _ hx _ hy hxy ↦ by linarith [hx.2, hy.1]).preimage ι
  have hdisj₀₂ : Disjoint E₀ E₂ :=
    (disjoint_iff_forall_ne.mpr fun _ hx _ hy hxy ↦ by linarith [hx.2, hy.1]).preimage ι
  have hdisj₁₂ : Disjoint E₁ E₂ :=
    (disjoint_iff_forall_ne.mpr fun _ hx _ hy hxy ↦ by linarith [hx.2, hy.1]).preimage ι
  set a : CircleLinf := indicatorConstLp ∞ hE₁ (measure_ne_top μT E₁) 1
  set b : CircleLinf := indicatorConstLp ∞ hE₂ (measure_ne_top μT E₂) 1
  have ha_ne : a ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have hn : ‖a‖ = 1 := by rw [norm_indicatorConstLp_top hμ₁, norm_one]
    rwa [h0, norm_zero] at hn
  have hb_ne : b ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have hn : ‖b‖ = 1 := by rw [norm_indicatorConstLp_top hμ₂, norm_one]
    rwa [h0, norm_zero] at hn
  have hab_ne : a - b ≠ 0 := fun h0 ↦ by
    have ha_on : ∀ᵐ t ∂μT, t ∈ E₁ → b t = 1 :=
      sub_eq_zero.mp h0 ▸ indicatorConstLp_coeFn_mem (p := ∞) (hs := hE₁)
        (hμs := measure_ne_top μT E₁) (c := (1 : ℂ))
    refine hμ₁ (measure_eq_zero_of_ae_notMem ?_)
    filter_upwards [ha_on, indicatorConstLp_coeFn_notMem (p := ∞) (hs := hE₂)
      (hμs := measure_ne_top μT E₂) (c := (1 : ℂ))] with t hb1 hb0 ht₁
    exact one_ne_zero ((hb1 ht₁).symm.trans (hb0 (Disjoint.notMem_of_mem_left hdisj₁₂ ht₁)))
  have hker_bot : pairedKernel (star a) (star b) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro φ hφ
    have hsum := (mem_pairedKernel_iff _ _ _).mp hφ
    have hPpos : hardyProj φ = 0 := by
      by_contra hne
      have hnz := TauCeti.HardySpace.ae_ne_zero
        (x := ⟨hardyProj φ, hardyProj_mem φ⟩) (fun h0 ↦ hne (congrArg Subtype.val h0))
      exact hμ₁ (measure_eq_zero_of_ae_eq_zero_on_of_ae_ne_zero
        (ae_eq_zero_on_of_indicator_sum_eq_zero hE₁ hE₂ hdisj₁₂ hsum) hnz)
    have hPneg : cohardyProj φ = 0 := by
      by_contra hne
      exact hμ₂ (measure_eq_zero_of_ae_eq_zero_on_of_ae_ne_zero
        (ae_eq_zero_on_of_indicator_sum_eq_zero hE₂ hE₁ hdisj₁₂.symm (by rwa [add_comm] at hsum))
        (ae_ne_zero_of_mem_hardySubmodule_orthogonal (cohardyProj_mem φ) hne))
    rw [← hardyProj_apply_add_cohardyProj_apply φ, hPpos, hPneg, add_zero]
  have hadj_ne : pairedAdjointKernel a b ≠ ⊥ := by
    set ψ : CircleL2 := indicatorConstLp 2 hE₀ (measure_ne_top μT E₀) 1
    have hψ_ne : ψ ≠ 0 := fun h0 ↦ hμ₀ <| measure_eq_zero_of_ae_notMem <| by
      filter_upwards [Lp.eq_zero_iff_ae_eq_zero.mp h0,
        indicatorConstLp_coeFn_mem (p := 2) (hs := hE₀) (hμs := measure_ne_top μT E₀)
          (c := (1 : ℂ))] with t hz h1 ht₀
      exact one_ne_zero ((h1 ht₀).symm.trans hz)
    have hψ_mem : ψ ∈ pairedAdjointKernel a b := by
      rw [mem_pairedAdjointKernel_iff, mul_star_indicator_eq_zero_of_disjoint hE₀ hE₁ hdisj₀₁,
        mul_star_indicator_eq_zero_of_disjoint hE₀ hE₂ hdisj₀₂, map_zero, map_zero, add_zero]
    exact fun hbot ↦ hψ_ne ((Submodule.mem_bot (R := ℂ)).mp (hbot ▸ hψ_mem))
  exact ⟨a, b, ha_ne, hb_ne, hab_ne, hker_bot, hadj_ne⟩

/-- Unconditional equivalence $\ker_{b,a} = \{0\} \iff \ker_{\bar a, \bar b} = \{0\}$ for all
$a, b \in L^\infty(\mathbb{T})$. -/
theorem pairedKernel_swap_eq_bot_iff_pairedKernel_star_eq_bot (a b : CircleLinf) :
    pairedKernel b a = ⊥ ↔ pairedKernel (star a) (star b) = ⊥ := by
  simp only [Submodule.eq_bot_iff]
  refine ⟨fun h ψ hψ ↦ ?_, fun h φ hφ ↦ ?_⟩
  · have h0 := h _ ((pairedKernelConjEquiv b a).symm ⟨ψ, hψ⟩).2
    rw [coe_pairedKernelConjEquiv_symm_apply] at h0
    rw [← circleZBar_star_involutive ψ, h0, star_zero, map_zero]
  · have h0 := h _ (pairedKernelConjEquiv b a ⟨φ, hφ⟩).2
    rw [coe_pairedKernelConjEquiv_apply] at h0
    rw [← circleZBar_star_involutive φ, h0, star_zero, map_zero]

/-- When at least one of $a$, $b$, or $a - b$ lies in $GL^\infty(\mathbb{T})$,
$\ker_{\bar a, \bar b} = \{0\}$ is equivalent to $\ker^*_{a,b} = \{0\}$ without any further
hypothesis on $a$ and $b$. -/
theorem pairedKernel_star_eq_bot_iff_pairedAdjointKernel_eq_bot {a b : CircleLinf}
    (hinv : IsUnit a ∨ IsUnit b ∨ IsUnit (a - b)) :
    pairedKernel (star a) (star b) = ⊥ ↔ pairedAdjointKernel a b = ⊥ := by
  constructor
  · apply pairedAdjointKernel_eq_bot_of_pairedKernel_star_eq_bot_of_ae_or_ne_zero
    rcases hinv with ha | hb | hab
    · exact (ae_ne_zero_of_isUnit ha).mono fun _ ht ↦ .inl ht
    · exact (ae_ne_zero_of_isUnit hb).mono fun _ ht ↦ .inr ht
    · filter_upwards [ae_ne_zero_of_isUnit hab, Lp.coeFn_sub a b] with t ht hsub
      rw [hsub, Pi.sub_apply] at ht; by_contra! h0; exact ht (by rw [h0.1, h0.2, sub_self])
  · intro h; rw [Submodule.eq_bot_iff]; intro φ hφ
    obtain ⟨ψ, hψ⟩ := adjointToPairedKernelMap_surjective hinv ⟨φ, hφ⟩
    have hψ0 : ψ = 0 := Subtype.ext ((Submodule.mem_bot (R := ℂ)).mp (h ▸ ψ.2))
    rw [hψ0, map_zero] at hψ; exact congrArg Subtype.val hψ.symm

/-- When at least one of $a$, $b$, or $a - b$ lies in $GL^\infty(\mathbb{T})$,
$\ker_{b,a} = \{0\}$ is equivalent to $\ker^*_{a,b} = \{0\}$. -/
theorem pairedKernel_swap_eq_bot_iff_pairedAdjointKernel_eq_bot {a b : CircleLinf}
    (hinv : IsUnit a ∨ IsUnit b ∨ IsUnit (a - b)) :
    pairedKernel b a = ⊥ ↔ pairedAdjointKernel a b = ⊥ :=
  (pairedKernel_swap_eq_bot_iff_pairedKernel_star_eq_bot a b).trans
    (pairedKernel_star_eq_bot_iff_pairedAdjointKernel_eq_bot hinv)

/-- Equivalence of $\ker_{b,a} = \{0\}$, $\ker_{\bar a, \bar b} = \{0\}$, and
$\ker^*_{a,b} = \{0\}$ whenever at least one of $a$, $b$, or $a - b$ lies in
$GL^\infty(\mathbb{T})$. -/
theorem pairedKernel_eq_bot_tfae_of_isUnit {a b : CircleLinf}
    (hinv : IsUnit a ∨ IsUnit b ∨ IsUnit (a - b)) :
    List.TFAE [pairedKernel b a = ⊥, pairedKernel (star a) (star b) = ⊥,
      pairedAdjointKernel a b = ⊥] := by
  tfae_have 1 ↔ 2 := pairedKernel_swap_eq_bot_iff_pairedKernel_star_eq_bot a b
  tfae_have 2 ↔ 3 := pairedKernel_star_eq_bot_iff_pairedAdjointKernel_eq_bot hinv
  tfae_finish

/-! ### Generalized Coburn's lemma and recovery of classical Coburn's lemma -/

private lemma hardyProj_ne_zero_of_mem_pairedKernel {a b : CircleLinf}
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) {φ : CircleL2}
    (hφ : φ ∈ pairedKernel a b) (hφ₀ : φ ≠ 0) : hardyProj φ ≠ 0 := fun hpos ↦ by
  have hb_neg : Lp.multiplicationOperator b (cohardyProj φ) = 0 := by
    have hker := (mem_pairedKernel_iff a b φ).mp hφ; rwa [hpos, map_zero, zero_add] at hker
  have hneg := (multiplicationOperator_eq_zero_iff_of_ae_ne_zero hb (cohardyProj φ)).mp hb_neg
  exact hφ₀ (by rw [← hardyProj_apply_add_cohardyProj_apply φ, hpos, hneg, add_zero])

/-- **Generalized Coburn's lemma** (swapped-symbol form): if $a, b \in L^\infty(\mathbb{T})$ are
both nonzero almost everywhere on $\mathbb{T}$, then $\ker_{a,b} = \{0\}$ or
$\ker_{b,a} = \{0\}$. -/
theorem pairedKernel_eq_bot_or_pairedKernel_swap_eq_bot {a b : CircleLinf}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) :
    pairedKernel a b = ⊥ ∨ pairedKernel b a = ⊥ := by
  by_contra! h
  obtain ⟨φ, hφ, hφ₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.1
  obtain ⟨ψ, hψ, hψ₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.2
  set φ_pos : CircleL2 := hardyProj φ; set φ_neg : CircleL2 := cohardyProj φ
  set ψ_pos : CircleL2 := hardyProj ψ; set ψ_neg : CircleL2 := cohardyProj ψ
  have hφ_eq := eq_neg_of_add_eq_zero_left ((mem_pairedKernel_iff a b φ).mp hφ)
  have hψ_eq := eq_neg_of_add_eq_zero_left ((mem_pairedKernel_iff b a ψ).mp hψ)
  have hmaφ := Lp.multiplicationOperator_ae a φ_pos; rw [hφ_eq] at hmaφ
  have hmbψ := Lp.multiplicationOperator_ae b ψ_pos; rw [hψ_eq] at hmbψ
  have hprod_ae : (⇑φ_pos * ⇑ψ_pos : UnitAddCircle → ℂ) =ᵐ[AddCircle.haarAddCircle]
      ⇑φ_neg * ⇑ψ_neg := by
    filter_upwards [ha, hb, hmaφ, Lp.multiplicationOperator_ae b φ_neg,
      Lp.coeFn_neg (Lp.multiplicationOperator b φ_neg), hmbψ,
      Lp.multiplicationOperator_ae a ψ_neg, Lp.coeFn_neg (Lp.multiplicationOperator a ψ_neg)]
      with t hat hbt h1 hmbφ hnegφ h2 hmaψ hnegψ
    rw [hnegφ, Pi.neg_apply, hmbφ, smul_eq_mul, smul_eq_mul] at h1
    rw [hnegψ, Pi.neg_apply, hmaψ, smul_eq_mul, smul_eq_mul] at h2
    apply mul_left_cancel₀ (mul_ne_zero hat hbt)
    calc (a t * b t) * (⇑φ_pos * ⇑ψ_pos) t
        = (a t * φ_pos t) * (b t * ψ_pos t) := by simp only [Pi.mul_apply]; ring
      _ = (-(b t * φ_neg t)) * (-(a t * ψ_neg t)) := by rw [← h1, ← h2]
      _ = (a t * b t) * (⇑φ_neg * ⇑ψ_neg) t := by simp only [Pi.mul_apply]; ring
  have hint : Integrable (⇑φ_pos * ⇑ψ_pos) AddCircle.haarAddCircle :=
    (Lp.memLp φ_pos).integrable_mul (Lp.memLp ψ_pos)
  have hcoeff (n : ℤ) : fourierCoeff (⇑φ_pos * ⇑ψ_pos) n = 0 := by
    rcases lt_or_ge n 0 with hn | hn
    · exact (Lp.memLp φ_pos).fourierCoeff_mul_eq_zero_of_lt_add (Lp.memLp ψ_pos) (a := 0) (b := 0)
        (fun m hm ↦ (TauCeti.mem_hardySubmodule_iff φ_pos).mp (hardyProj_mem φ) m hm)
        (fun m hm ↦ (TauCeti.mem_hardySubmodule_iff ψ_pos).mp (hardyProj_mem ψ) m hm) (by omega)
    · rw [fourierCoeff_congr_ae hprod_ae]
      refine (Lp.memLp φ_neg).fourierCoeff_mul_eq_zero_of_add_lt (Lp.memLp ψ_neg)
        (a := -1) (b := -1) (fun m hm ↦ ?_) (fun m hm ↦ ?_) (by omega)
      · lift m to ℕ using (by omega)
        exact (TauCeti.mem_hardySubmodule_orthogonal_iff φ_neg).mp (cohardyProj_mem φ) m
      · lift m to ℕ using (by omega)
        exact (TauCeti.mem_hardySubmodule_orthogonal_iff ψ_neg).mp (cohardyProj_mem ψ) m
  have hzero_ae := hint.ae_eq_zero_of_forall_fourierCoeff_eq_zero hcoeff
  have hφ_pos_ne : (⟨φ_pos, hardyProj_mem φ⟩ : TauCeti.HardySpace) ≠ 0 :=
    fun h0 ↦ hardyProj_ne_zero_of_mem_pairedKernel hb hφ hφ₀ (congrArg Subtype.val h0)
  have hψ_pos_ne : (⟨ψ_pos, hardyProj_mem ψ⟩ : TauCeti.HardySpace) ≠ 0 :=
    fun h0 ↦ hardyProj_ne_zero_of_mem_pairedKernel ha hψ hψ₀ (congrArg Subtype.val h0)
  obtain ⟨t, ht0, htφ, htψ⟩ := (hzero_ae.and
    ((TauCeti.HardySpace.ae_ne_zero hφ_pos_ne).and
      (TauCeti.HardySpace.ae_ne_zero hψ_pos_ne))).exists
  exact mul_ne_zero htφ htψ ht0

/-- **Generalized Coburn's lemma** (conjugate-symbol form): if $a, b \in L^\infty(\mathbb{T})$ are
both nonzero almost everywhere on $\mathbb{T}$, then $\ker_{a,b} = \{0\}$ or
$\ker_{\bar a, \bar b} = \{0\}$. -/
theorem pairedKernel_eq_bot_or_pairedKernel_star_eq_bot {a b : CircleLinf}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0) :
    pairedKernel a b = ⊥ ∨ pairedKernel (star a) (star b) = ⊥ :=
  (pairedKernel_eq_bot_or_pairedKernel_swap_eq_bot ha hb).imp_right
    (pairedKernel_swap_eq_bot_iff_pairedKernel_star_eq_bot a b).mp

/-- **Generalized Coburn's lemma** (adjoint-kernel form): if $a, b \in L^\infty(\mathbb{T})$ are
both nonzero almost everywhere on $\mathbb{T}$ and at least one of $a$, $b$, or $a - b$ lies in
$GL^\infty(\mathbb{T})$, then $\ker_{a,b} = \{0\}$ or $\ker^*_{a,b} = \{0\}$. -/
theorem pairedKernel_eq_bot_or_pairedAdjointKernel_eq_bot {a b : CircleLinf}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0)
    (hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), b t ≠ 0)
    (hinv : IsUnit a ∨ IsUnit b ∨ IsUnit (a - b)) :
    pairedKernel a b = ⊥ ∨ pairedAdjointKernel a b = ⊥ :=
  (pairedKernel_eq_bot_or_pairedKernel_star_eq_bot ha hb).imp_right
    (pairedKernel_star_eq_bot_iff_pairedAdjointKernel_eq_bot hinv).mp

/-- Sharpness of the almost-everywhere nonvanishing hypothesis: for $a = 0$ and $b = 1$, both
$\ker_{0, 1}$ and $\ker_{1, 0}$ are nontrivial. -/
theorem pairedKernel_zero_left_ne_bot_and_swap_ne_bot :
    pairedKernel 0 1 ≠ ⊥ ∧ pairedKernel 1 0 ≠ ⊥ := by
  constructor
  · have he₀ : fourierBasis (T := 1) 0 ∈ TauCeti.hardySubmodule := by
      simpa using TauCeti.fourierBasis_mem_hardySubmodule 0
    have he₀_mem : fourierBasis (T := 1) 0 ∈ pairedKernel 0 1 := by
      rw [mem_pairedKernel_iff, Lp.multiplicationOperator_zero, zero_apply, zero_add,
        (mem_hardySubmodule_iff_cohardyProj_eq_zero _).mp he₀, map_zero]
    have he₀_ne : (fourierBasis (T := 1) 0 : CircleL2) ≠ 0 := fun h0 ↦ zero_ne_one <| by
      have hn := (fourierBasis (T := 1)).orthonormal.1 0; rwa [h0, norm_zero] at hn
    exact fun hbot ↦ he₀_ne ((Submodule.mem_bot (R := ℂ)).mp (hbot ▸ he₀_mem))
  · have he_orth : fourierBasis (T := 1) (-1) ∈ TauCeti.hardySubmoduleᗮ := by
      simpa using TauCeti.fourierBasis_mem_hardySubmodule_orthogonal 0
    have he_mem : fourierBasis (T := 1) (-1) ∈ pairedKernel 1 0 := by
      rw [mem_pairedKernel_iff, Lp.multiplicationOperator_zero, zero_apply, add_zero,
        (mem_hardySubmodule_orthogonal_iff_hardyProj_eq_zero _).mp he_orth, map_zero]
    have he_ne : (fourierBasis (T := 1) (-1) : CircleL2) ≠ 0 := fun h0 ↦ zero_ne_one <| by
      have hn := (fourierBasis (T := 1)).orthonormal.1 (-1); rwa [h0, norm_zero] at hn
    exact fun hbot ↦ he_ne ((Submodule.mem_bot (R := ℂ)).mp (hbot ▸ he_mem))

private lemma pairedKernel_one_eq_bot_iff_ker_toeplitz_eq_bot (a : CircleLinf) :
    pairedKernel a 1 = ⊥ ↔
      LinearMap.ker (TauCeti.toeplitz a : TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace) = ⊥ := by
  simp only [Submodule.eq_bot_iff]
  constructor
  · intro hbot f hf
    have horth : Lp.multiplicationOperator a (f : CircleL2) ∈ TauCeti.hardySubmoduleᗮ := by
      rw [Lp.multiplicationOperator_apply]
      exact (TauCeti.toeplitz_apply_eq_zero_iff a f).mp hf
    set φ : CircleL2 := (f : CircleL2) + (-Lp.multiplicationOperator a (f : CircleL2))
    have hPpos : hardyProj φ = (f : CircleL2) :=
      hardyProj_add_eq_left f.2 (Submodule.neg_mem _ horth)
    have hPneg : cohardyProj φ = -Lp.multiplicationOperator a (f : CircleL2) :=
      cohardyProj_add_eq_right f.2 (Submodule.neg_mem _ horth)
    have hφ_mem : φ ∈ pairedKernel a 1 := by
      rw [mem_pairedKernel_iff, hPpos, hPneg, ← map_one (algebraMap ℂ CircleLinf),
        Lp.multiplicationOperator_algebraMap, one_smul, ContinuousLinearMap.id_apply,
        add_neg_cancel]
    have hf0 : (f : CircleL2) = 0 := by rw [← hPpos, hbot φ hφ_mem, map_zero]
    exact Subtype.ext hf0
  · intro hbot φ hφ
    have hker := (mem_pairedKernel_iff a 1 φ).mp hφ
    rw [← map_one (algebraMap ℂ CircleLinf), Lp.multiplicationOperator_algebraMap, one_smul,
      ContinuousLinearMap.id_apply] at hker
    have ha_eq : Lp.multiplicationOperator a (hardyProj φ) = -cohardyProj φ :=
      eq_neg_of_add_eq_zero_left hker
    set f : TauCeti.HardySpace := ⟨hardyProj φ, hardyProj_mem φ⟩
    have hf_ker : f ∈ LinearMap.ker
        (TauCeti.toeplitz a : TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace) := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, TauCeti.toeplitz_apply_eq_zero_iff,
        ← Lp.multiplicationOperator_apply]
      change Lp.multiplicationOperator a (hardyProj φ) ∈ TauCeti.hardySubmoduleᗮ
      exact ha_eq ▸ Submodule.neg_mem _ (cohardyProj_mem φ)
    have hpos : hardyProj φ = 0 := congrArg Subtype.val (hbot f hf_ker)
    have hneg : cohardyProj φ = 0 := by rwa [hpos, map_zero, zero_add] at hker
    rw [← hardyProj_apply_add_cohardyProj_apply φ, hpos, hneg, add_zero]

/-- Specialization of the generalized Coburn alternative at $b = 1$ for an almost-everywhere
nonzero symbol $a \in L^\infty(\mathbb{T})$: $\ker(a P^+ + P^-) = \{0\}$ or
$\ker(\bar a P^+ + P^-) = \{0\}$. -/
theorem pairedKernel_one_eq_bot_or_star_one_eq_bot_of_ae_ne_zero {a : CircleLinf}
    (ha : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0) :
    pairedKernel a 1 = ⊥ ∨ pairedKernel (star a) 1 = ⊥ := by
  have hb : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), (1 : CircleLinf) t ≠ 0 := by
    filter_upwards [Lp.coeFn_one (E := ℂ) (μ := μT)] with t ht
    rw [ht, Pi.one_apply]; exact one_ne_zero
  simpa only [star_one] using pairedKernel_eq_bot_or_pairedKernel_star_eq_bot ha hb

/-- Paired-kernel Coburn alternative at $b = 1$ for every nonzero symbol
$a \in L^\infty(\mathbb{T}) \setminus \{0\}$: $\ker_{a, 1} = \{0\}$ or
$\ker_{\bar a, 1} = \{0\}$. -/
theorem pairedKernel_one_eq_bot_or_star_one_eq_bot {a : CircleLinf} (ha : a ≠ 0) :
    pairedKernel a 1 = ⊥ ∨ pairedKernel (star a) 1 = ⊥ := by
  by_cases ha_ae : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), a t ≠ 0
  · exact pairedKernel_one_eq_bot_or_star_one_eq_bot_of_ae_ne_zero ha_ae
  · left
    have hμZ : μT {t | a t = 0} ≠ 0 := by simpa only [ae_iff, not_not] using ha_ae
    rw [Submodule.eq_bot_iff]; intro φ hφ
    have hker := (mem_pairedKernel_iff a 1 φ).mp hφ
    rw [← map_one (algebraMap ℂ CircleLinf), Lp.multiplicationOperator_algebraMap, one_smul,
      ContinuousLinearMap.id_apply] at hker
    have hneg_Z : ∀ᵐ t ∂μT, t ∈ {t | a t = 0} → (cohardyProj φ) t = 0 := by
      filter_upwards [Lp.eq_zero_iff_ae_eq_zero.mp hker,
        Lp.coeFn_add (Lp.multiplicationOperator a (hardyProj φ)) (cohardyProj φ),
        Lp.multiplicationOperator_ae a (hardyProj φ)] with t hz hadd hma ht0
      rwa [hadd, Pi.add_apply, hma, ht0, zero_smul, zero_add, Pi.zero_apply] at hz
    have hPneg : cohardyProj φ = 0 := by
      by_contra hne
      exact hμZ (measure_eq_zero_of_ae_eq_zero_on_of_ae_ne_zero hneg_Z
        (ae_ne_zero_of_mem_hardySubmodule_orthogonal (cohardyProj_mem φ) hne))
    have ha_pos : Lp.multiplicationOperator a (hardyProj φ) = 0 := by rwa [hPneg, add_zero] at hker
    have hPpos : hardyProj φ = 0 := by
      by_contra hne
      have hnz := TauCeti.HardySpace.ae_ne_zero
        (x := ⟨hardyProj φ, hardyProj_mem φ⟩) (fun h0 ↦ hne (congrArg Subtype.val h0))
      refine ha (Lp.eq_zero_iff_ae_eq_zero.mpr ?_)
      filter_upwards [Lp.eq_zero_iff_ae_eq_zero.mp ha_pos,
        Lp.multiplicationOperator_ae a (hardyProj φ), hnz] with t hz hma hpt
      rw [hma, smul_eq_mul, Pi.zero_apply] at hz; exact (mul_eq_zero.mp hz).resolve_right hpt
    rw [← hardyProj_apply_add_cohardyProj_apply φ, hPpos, hPneg, add_zero]

/-- Recovery of classical Coburn's lemma for Toeplitz operators directly from the paired-kernel
alternative at $b = 1$ via $\ker T_a \simeq \ker_{a,1}$ and $\ker T_a^* \simeq \ker_{\bar a, 1}$:
for every $a \in L^\infty(\mathbb{T}) \setminus \{0\}$, either $\ker T_a = \{0\}$ or
$\ker T_a^* = \{0\}$. -/
theorem coburn_toeplitz_from_pairedKernel {a : CircleLinf} (ha : a ≠ 0) :
    LinearMap.ker (TauCeti.toeplitz a : TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace) = ⊥ ∨
      LinearMap.ker (ContinuousLinearMap.adjoint (TauCeti.toeplitz a) :
        TauCeti.HardySpace →ₗ[ℂ] TauCeti.HardySpace) = ⊥ := by
  rw [TauCeti.adjoint_toeplitz, ← pairedKernel_one_eq_bot_iff_ker_toeplitz_eq_bot a,
    ← pairedKernel_one_eq_bot_iff_ker_toeplitz_eq_bot (star a)]
  exact pairedKernel_one_eq_bot_or_star_one_eq_bot ha

/-- Non-vacuity witness on $(a, b) = (\bar z, 1)$ satisfying all hypotheses of the generalized
Coburn theorem: $\{a, b\}$ is nondegenerate, invertible, and has $\ker_{\bar z, 1} \ne \{0\}$ while
$\ker_{1, \bar z} = \{0\}$, $\ker_{z, 1} = \{0\}$, and $\ker^*_{\bar z, 1} = \{0\}$. -/
theorem exists_coburn_nontrivial_witness :
    ∃ a b : CircleLinf, IsNondegeneratePair a b ∧ (IsUnit a ∨ IsUnit b ∨ IsUnit (a - b)) ∧
      pairedKernel a b ≠ ⊥ ∧ pairedKernel b a = ⊥ ∧
      pairedKernel (star a) (star b) = ⊥ ∧ pairedAdjointKernel a b = ⊥ := by
  have hab : IsNondegeneratePair circleZBar 1 := by
    simpa only [star_one, star_circleZ] using isNondegeneratePair_one_circleZ.star.symm
  have hinv : IsUnit circleZBar ∨ IsUnit (1 : CircleLinf) ∨ IsUnit (circleZBar - 1) :=
    .inl isUnit_circleZBar
  have hne : pairedKernel circleZBar 1 ≠ ⊥ := by
    set φ : CircleL2 := fourierBasis (T := 1) 0 + (-fourierBasis (T := 1) (-1))
    have he0 : fourierBasis (T := 1) 0 ∈ TauCeti.hardySubmodule :=
      TauCeti.fourierBasis_mem_hardySubmodule 0
    have hem1 : -fourierBasis (T := 1) (-1) ∈ TauCeti.hardySubmoduleᗮ :=
      Submodule.neg_mem _ (by simpa using TauCeti.fourierBasis_mem_hardySubmodule_orthogonal 0)
    have hPpos : hardyProj φ = fourierBasis (T := 1) 0 := hardyProj_add_eq_left he0 hem1
    have hPneg : cohardyProj φ = -fourierBasis (T := 1) (-1) := cohardyProj_add_eq_right he0 hem1
    have hφ_mem : φ ∈ pairedKernel circleZBar 1 := by
      rw [mem_pairedKernel_iff, hPpos, hPneg, circleZBar_def, Lp.multiplicationOperator_apply,
        TauCeti.fourierLp_smul_fourierBasis, add_zero, ← map_one (algebraMap ℂ CircleLinf),
        Lp.multiplicationOperator_algebraMap, one_smul, ContinuousLinearMap.id_apply,
        add_neg_cancel]
    have hφ_ne : φ ≠ 0 := fun h0 ↦ zero_ne_one <| by
      have hn : ‖hardyProj φ‖ = 1 := hPpos ▸ (fourierBasis (T := 1)).orthonormal.1 0
      rwa [h0, map_zero, norm_zero] at hn
    exact fun hbot ↦ hφ_ne ((Submodule.mem_bot (R := ℂ)).mp (hbot ▸ hφ_mem))
  exact ⟨circleZBar, 1, hab, hinv, hne,
    (pairedKernel_eq_bot_or_pairedKernel_swap_eq_bot
      hab.ae_left_ne_zero hab.ae_right_ne_zero).resolve_left hne,
    (pairedKernel_eq_bot_or_pairedKernel_star_eq_bot
      hab.ae_left_ne_zero hab.ae_right_ne_zero).resolve_left hne,
    (pairedKernel_eq_bot_or_pairedAdjointKernel_eq_bot
      hab.ae_left_ne_zero hab.ae_right_ne_zero hinv).resolve_left hne⟩

/-- Disproof of the unrestricted implication $\ker_{\bar a, \bar b} = \{0\} \implies
\ker^*_{a,b} = \{0\}$ across all $a, b \in L^\infty(\mathbb{T})$ without a nondegeneracy
hypothesis. -/
theorem not_pairedAdjointKernel_eq_bot_of_pairedKernel_star_eq_bot_unrestricted :
    ¬ ∀ a b : CircleLinf,
      pairedKernel (star a) (star b) = ⊥ → pairedAdjointKernel a b = ⊥ := by
  intro h
  obtain ⟨a, b, _, _, _, hker, hadj⟩ :=
    exists_counterexample_pairedAdjointKernel_without_nondegeneracy
  exact hadj (h a b hker)

/-- Disproof of the implication $\ker_{\bar a, \bar b} = \{0\} \implies \ker^*_{a,b} = \{0\}$
even when $a \ne 0$, $b \ne 0$, and $a - b \ne 0$ in $L^\infty(\mathbb{T})$, showing that
nondegeneracy cannot be replaced by mere symbol nonvanishing. -/
theorem not_pairedAdjointKernel_eq_bot_of_pairedKernel_star_eq_bot_of_ne_zero :
    ¬ ∀ a b : CircleLinf, a ≠ 0 → b ≠ 0 → a - b ≠ 0 →
      pairedKernel (star a) (star b) = ⊥ → pairedAdjointKernel a b = ⊥ := by
  intro h
  obtain ⟨a, b, ha, hb, hab, hker, hadj⟩ :=
    exists_counterexample_pairedAdjointKernel_without_nondegeneracy
  exact hadj (h a b ha hb hab hker)

end Papers.arxiv_2304_07252
