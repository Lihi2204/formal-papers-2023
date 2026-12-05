module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bode, Eder L. Sanchez Quiceno,
   "Inner and Partial non-degeneracy of mixed functions", arXiv:2306.02905,
   https://arxiv.org/abs/2306.02905, DOI: https://doi.org/10.2996/kmj48301. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.02905/README.md.
-/

public import Papers.arxiv_2306_02905.NonDegeneracy

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4, Example 4.1: Counterexample Analysis and Repaired Semiholomorphic Witness

This module formalizes Example 4.1 of Bode–Sánchez Quiceno (`arXiv:2306.02905v1`, Section 4,
lines 1120–1153). Example 4.1 constructs a radially weighted homogeneous $u$-semiholomorphic base
polynomial $f_{\mathrm{base}}(u, v, \bar{v})$ that is `IND` and `PND` without being `SIND` or
`SPND`, and perturbs it above the Newton boundary to obtain a $u$-semiholomorphic polynomial with
the same Newton principal part that has an isolated singularity at the origin while remaining
neither `SIND` nor `SPND`.

## Main declarations

- `Papers.«arxiv-2306.02905».ex41BasePoly`: the base radially weighted homogeneous
  $u$-semiholomorphic mixed polynomial from lines 1134–1137.
- `Papers.«arxiv-2306.02905».ex41PrintedPoly`,
  `Papers.«arxiv-2306.02905».ex41PrintedPoly_not_isolatedSingularity`: the literal printed
  perturbation $f_{\mathrm{base}} - \frac{1}{2i}(v - \bar{v})^8$ (line 1142) and proof that its
  singular locus contains both real axes $\{(0, x) : x \in \mathbb{R}\}$ and
  $\{(0, iy) : y \in \mathbb{R}\}$, so $0$ is not an isolated singularity.
- `Papers.«arxiv-2306.02905».ex41RepairedPoly`,
  `Papers.«arxiv-2306.02905».ex41RepairedPoly_properties`: the repaired degree-$8$ perturbation
  $f_{\mathrm{base}} - \frac{1}{4}(v^2 - \bar{v}^2)(v\bar{v})^3$ sharing the same Newton principal
  part `ex41BasePoly`, proved to satisfy `IsUSemiholomorphic`, `IsIND`, `IsPND`, `¬ IsSIND`,
  `¬ IsSPND`, and `HasIsolatedSingularity`.

## Source correspondence

Corresponds to `NecessaryCond_withoutsemi.tex`
(`arXiv:2306.02905v1`), Section 4, Example 4.1 (lines 1120–1153).

## Formalization notes

In `arXiv:2306.02905v1`, Section 4, Example 4.1 (line 1142), the printed perturbation
$g(u, v, \bar{v}) = f(u, v, \bar{v}) - \frac{1}{2i}(v - \bar{v})^8$ satisfies
$s_{3,g}(0, x + iy) = 0$ along both real lines $y = 0$ and $x = 0$, so $(0, 0)$ is not an isolated
singularity (`ex41PrintedPoly_not_isolatedSingularity`). Replacing the perturbation term by
$-\frac{1}{4}(v^2 - \bar{v}^2)(v\bar{v})^3$ preserves the Newton principal part, `IND`, `PND`,
`¬ SIND`, and `¬ SPND` while making $s_{3}(0, v) < 0$ for all $0 < \|v\| \le 1$, yielding the
intended isolated singularity at the origin (`ex41RepairedPoly_properties`). See
`README.md#formalization-notes`.
-/

public section

open scoped Topology ComplexConjugate

namespace Papers.arxiv_2306_02905

/-! ### Pure radial homogeneity and Newton boundary invariance helpers -/

private def IsPureRadial (w : ℕ × ℕ) (f : MixedPolynomial) : Prop :=
  vertexPoly w f = f

private theorem isPureRadial_iff {w : ℕ × ℕ} {f : MixedPolynomial} :
    IsPureRadial w f ↔ ∀ m : Fin 4 →₀ ℕ, radialExp m ≠ w → f.coeff m = 0 := by
  rw [IsPureRadial, MvPolynomial.ext_iff]
  refine ⟨fun h m hm ↦ ?_, fun h m ↦ ?_⟩
  · have hm' := h m
    simp only [coeff_vertexPoly, hm, ↓reduceIte] at hm'
    exact hm'.symm
  · rw [coeff_vertexPoly]
    split_ifs with hm
    · rfl
    · exact (h m hm).symm

private theorem isPureRadial_C (c : ℂ) : IsPureRadial (0, 0) (MvPolynomial.C c) := by
  refine isPureRadial_iff.mpr fun m hm ↦ ?_
  have hm0 : m ≠ 0 := fun h0 ↦ hm (by subst h0; simp)
  simp [MvPolynomial.coeff_C, Ne.symm hm0]

private theorem isPureRadial_varU : IsPureRadial (1, 0) varU := by
  have hu : varU = MvPolynomial.monomial (Finsupp.single 0 1) (1 : ℂ) := by
    rw [varU_def, ← pow_one (MvPolynomial.X 0), MvPolynomial.X_pow_eq_monomial]
  refine isPureRadial_iff.mpr fun m hm ↦ ?_
  have hne : Finsupp.single (0 : Fin 4) 1 ≠ m := fun heq ↦ hm (by subst heq; ext <;> simp)
  simp [hu, MvPolynomial.coeff_monomial, hne]

private theorem isPureRadial_varUbar : IsPureRadial (1, 0) varUbar := by
  have hu : varUbar = MvPolynomial.monomial (Finsupp.single 1 1) (1 : ℂ) := by
    rw [varUbar_def, ← pow_one (MvPolynomial.X 1), MvPolynomial.X_pow_eq_monomial]
  refine isPureRadial_iff.mpr fun m hm ↦ ?_
  have hne : Finsupp.single (1 : Fin 4) 1 ≠ m := fun heq ↦ hm (by subst heq; ext <;> simp)
  simp [hu, MvPolynomial.coeff_monomial, hne]

private theorem isPureRadial_varV : IsPureRadial (0, 1) varV := by
  have hv : varV = MvPolynomial.monomial (Finsupp.single 2 1) (1 : ℂ) := by
    rw [varV_def, ← pow_one (MvPolynomial.X 2), MvPolynomial.X_pow_eq_monomial]
  refine isPureRadial_iff.mpr fun m hm ↦ ?_
  have hne : Finsupp.single (2 : Fin 4) 1 ≠ m := fun heq ↦ hm (by subst heq; ext <;> simp)
  simp [hv, MvPolynomial.coeff_monomial, hne]

private theorem isPureRadial_varVbar : IsPureRadial (0, 1) varVbar := by
  have hv : varVbar = MvPolynomial.monomial (Finsupp.single 3 1) (1 : ℂ) := by
    rw [varVbar_def, ← pow_one (MvPolynomial.X 3), MvPolynomial.X_pow_eq_monomial]
  refine isPureRadial_iff.mpr fun m hm ↦ ?_
  have hne : Finsupp.single (3 : Fin 4) 1 ≠ m := fun heq ↦ hm (by subst heq; ext <;> simp)
  simp [hv, MvPolynomial.coeff_monomial, hne]

private theorem IsPureRadial.add {w : ℕ × ℕ} {f g : MixedPolynomial}
    (hf : IsPureRadial w f) (hg : IsPureRadial w g) : IsPureRadial w (f + g) :=
  isPureRadial_iff.mpr fun m hm ↦ by
    change f.coeff m + g.coeff m = 0
    rw [isPureRadial_iff.mp hf m hm, isPureRadial_iff.mp hg m hm, add_zero]

private theorem IsPureRadial.neg {w : ℕ × ℕ} {f : MixedPolynomial}
    (hf : IsPureRadial w f) : IsPureRadial w (-f) :=
  isPureRadial_iff.mpr fun m hm ↦ by
    change -(f.coeff m) = 0
    rw [isPureRadial_iff.mp hf m hm, neg_zero]

private theorem IsPureRadial.sub {w : ℕ × ℕ} {f g : MixedPolynomial}
    (hf : IsPureRadial w f) (hg : IsPureRadial w g) : IsPureRadial w (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

private theorem IsPureRadial.C_mul {w : ℕ × ℕ} {f : MixedPolynomial} (c : ℂ)
    (hf : IsPureRadial w f) : IsPureRadial w (MvPolynomial.C c * f) :=
  isPureRadial_iff.mpr fun m hm ↦ by
    rw [MvPolynomial.coeff_C_mul, isPureRadial_iff.mp hf m hm, mul_zero]

private theorem IsPureRadial.mul {w₁ w₂ : ℕ × ℕ} {f g : MixedPolynomial}
    (hf : IsPureRadial w₁ f) (hg : IsPureRadial w₂ g) :
    IsPureRadial (w₁.1 + w₂.1, w₁.2 + w₂.2) (f * g) := by
  refine isPureRadial_iff.mpr fun m hm ↦ ?_
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hx_eq : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
  have hre : radialExp m =
      ((radialExp x.1).1 + (radialExp x.2).1, (radialExp x.1).2 + (radialExp x.2).2) := by
    rw [← hx_eq, radialExp_add]
  by_cases h1 : radialExp x.1 = w₁
  · have h2 : radialExp x.2 ≠ w₂ := fun h2 ↦ hm (by rw [hre, h1, h2])
    rw [isPureRadial_iff.mp hg x.2 h2, mul_zero]
  · rw [isPureRadial_iff.mp hf x.1 h1, zero_mul]

private theorem IsPureRadial.pow {w : ℕ × ℕ} {f : MixedPolynomial}
    (hf : IsPureRadial w f) (n : ℕ) : IsPureRadial (n * w.1, n * w.2) (f ^ n) := by
  induction n with
  | zero =>
    simpa using isPureRadial_C (1 : ℂ)
  | succ k ih =>
    rw [pow_succ]
    have hm := ih.mul hf
    convert hm using 1
    ext <;> simp [Nat.succ_mul]

private theorem IsPureRadial.pderivV {w : ℕ × ℕ} {f : MixedPolynomial}
    (hf : IsPureRadial w f) (hw : 1 ≤ w.2) :
    IsPureRadial (w.1, w.2 - 1) (Papers.arxiv_2306_02905.pderivV f) := by
  refine isPureRadial_iff.mpr fun m hm ↦ ?_
  rw [pderivV_def, MvPolynomial.coeff_pderiv]
  have hm' : radialExp (m + Finsupp.single 2 1) ≠ w := fun heq ↦ hm <| by
    ext
    · simpa [radialExp_fst] using congrArg Prod.fst heq
    · have h2 : m 2 + m 3 + 1 = w.2 := by simpa [radialExp_snd] using congrArg Prod.snd heq
      simp only [radialExp_snd]; omega
  rw [isPureRadial_iff.mp hf _ hm', zero_mul]

private theorem IsPureRadial.pderivVbar {w : ℕ × ℕ} {f : MixedPolynomial}
    (hf : IsPureRadial w f) (hw : 1 ≤ w.2) :
    IsPureRadial (w.1, w.2 - 1) (Papers.arxiv_2306_02905.pderivVbar f) := by
  refine isPureRadial_iff.mpr fun m hm ↦ ?_
  rw [pderivVbar_def, MvPolynomial.coeff_pderiv]
  have hm' : radialExp (m + Finsupp.single 3 1) ≠ w := fun heq ↦ hm <| by
    ext
    · simpa [radialExp_fst] using congrArg Prod.fst heq
    · have h2 : m 2 + m 3 + 1 = w.2 := by simpa [radialExp_snd] using congrArg Prod.snd heq
      simp only [radialExp_snd]; omega
  rw [isPureRadial_iff.mp hf _ hm', zero_mul]

private theorem IsPureRadial.homogPart_eq {w : ℕ × ℕ} {f : MixedPolynomial}
    (hf : IsPureRadial w f) (P : WeightVec) :
    homogPart P (radialWeight P w) f = f := by
  ext m
  rw [coeff_homogPart]
  split_ifs with hd
  · rfl
  · symm
    refine isPureRadial_iff.mp hf m fun heq ↦ hd ?_
    rw [monomialRadialDeg_def, heq]

private theorem IsPureRadial.conjMixed {w : ℕ × ℕ} {f : MixedPolynomial}
    (hf : IsPureRadial w f) :
    IsPureRadial w (Papers.arxiv_2306_02905.conjMixed f) := by
  let P₁ := mkWeightVec 1 1
  let P₂ := mkWeightVec 2 1
  have h1 : homogPart P₁ (radialWeight P₁ w) (Papers.arxiv_2306_02905.conjMixed f) =
      Papers.arxiv_2306_02905.conjMixed f := by
    rw [homogPart_conjMixed, hf.homogPart_eq P₁]
  have h2 : homogPart P₂ (radialWeight P₂ w) (Papers.arxiv_2306_02905.conjMixed f) =
      Papers.arxiv_2306_02905.conjMixed f := by
    rw [homogPart_conjMixed, hf.homogPart_eq P₂]
  refine isPureRadial_iff.mpr fun m hm ↦ ?_
  by_contra hc
  have hm1 : monomialRadialDeg P₁ m = radialWeight P₁ w := by
    have hc1 := congrArg (fun p : MixedPolynomial ↦ p.coeff m) h1
    rw [coeff_homogPart] at hc1
    split_ifs at hc1 with hd1
    · exact hd1
    · exact absurd hc1.symm hc
  have hm2 : monomialRadialDeg P₂ m = radialWeight P₂ w := by
    have hc2 := congrArg (fun p : MixedPolynomial ↦ p.coeff m) h2
    rw [coeff_homogPart] at hc2
    split_ifs at hc2 with hd2
    · exact hd2
    · exact absurd hc2.symm hc
  simp only [monomialRadialDeg_def, radialWeight_def, P₁, P₂, mkWeightVec_p1, mkWeightVec_p2]
    at hm1 hm2
  exact hm (Prod.ext (by omega) (by omega))

private theorem IsPureRadial.faceFunction_eq {w : ℕ × ℕ} {f : MixedPolynomial}
    (hf : IsPureRadial w f) (P : WeightVec) : faceFunction P f = f := by
  rw [← hf, faceFunction_vertexPoly, hf]

private theorem IsPureRadial.radialSupport_subset {w : ℕ × ℕ} {f : MixedPolynomial}
    (hf : IsPureRadial w f) : radialSupport f ⊆ {w} := by
  intro z hz
  obtain ⟨m, hm, rfl⟩ := mem_radialSupport_iff.mp hz
  rw [Finset.mem_singleton]
  by_contra hne
  exact (MvPolynomial.mem_support_iff.mp hm) (isPureRadial_iff.mp hf m hne)

private theorem IsPureRadial.le_minRadialDeg {w : ℕ × ℕ} {f : MixedPolynomial}
    (hf : IsPureRadial w f) (P : WeightVec) :
    ((radialWeight P w : ℕ) : WithTop ℕ) ≤ minRadialDeg P f := by
  rw [minRadialDeg_def]
  refine Finset.le_inf fun z hz ↦ ?_
  rw [Finset.mem_singleton.mp (hf.radialSupport_subset hz)]

private theorem IsPureRadial.radialSupport_eq {w : ℕ × ℕ} {f : MixedPolynomial}
    (hf : IsPureRadial w f) (hne : f ≠ 0) : radialSupport f = {w} := by
  obtain ⟨z, hz⟩ := radialSupport_nonempty_iff.mpr hne
  have hzw : z = w := Finset.mem_singleton.mp (hf.radialSupport_subset hz)
  subst hzw
  exact Finset.Subset.antisymm hf.radialSupport_subset (Finset.singleton_subset_iff.mpr hz)

private theorem IsPureRadial.minRadialDeg_eq {w : ℕ × ℕ} {f : MixedPolynomial}
    (hf : IsPureRadial w f) (hne : f ≠ 0) (P : WeightVec) :
    minRadialDeg P f = ((radialWeight P w : ℕ) : WithTop ℕ) := by
  rw [minRadialDeg_def, hf.radialSupport_eq hne, Finset.inf_singleton]

private theorem radialSupport_faceFunction_eq_faceSupport (P : WeightVec) (f : MixedPolynomial) :
    radialSupport (faceFunction P f) = faceSupport P f := by
  ext w
  rw [mem_radialSupport_iff, mem_faceSupport_iff]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [faceFunction_eq_homogPart, mem_support_homogPart_iff] at hm
    exact ⟨mem_radialSupport_iff.mpr ⟨m, hm.1, rfl⟩, by rw [← monomialRadialDeg_def]; exact hm.2⟩
  · rintro ⟨hw, hdeg⟩
    obtain ⟨m, hm, rfl⟩ := mem_radialSupport_iff.mp hw
    refine ⟨m, ?_, rfl⟩
    rw [faceFunction_eq_homogPart, mem_support_homogPart_iff]
    exact ⟨hm, by rwa [monomialRadialDeg_def]⟩

private theorem newtonPrincipalPart_eq_of_forall_faceFunction_eq {f g : MixedPolynomial}
    (hface : ∀ P : WeightVec, faceFunction P g = faceFunction P f) :
    newtonPrincipalPart g = newtonPrincipalPart f := by
  have hfs : ∀ P : WeightVec, faceSupport P g = faceSupport P f := fun P ↦ by
    rw [← radialSupport_faceFunction_eq_faceSupport, ← radialSupport_faceFunction_eq_faceSupport,
      hface P]
  have hnbs : newtonBoundarySupport g = newtonBoundarySupport f := by
    ext w; simp [hfs]
  ext m
  by_cases hm : radialExp m ∈ newtonBoundarySupport f
  · have hmg : radialExp m ∈ newtonBoundarySupport g := hnbs.symm ▸ hm
    rw [coeff_newtonPrincipalPart_of_mem hmg, coeff_newtonPrincipalPart_of_mem hm]
    obtain ⟨P, hP⟩ := mem_newtonBoundarySupport_iff.mp hm
    have hPg : radialExp m ∈ faceSupport P g := (hfs P).symm ▸ hP
    have hdeg_f : monomialRadialDeg P m = minRadialDegNat P f := by
      rw [monomialRadialDeg_def]; exact (mem_faceSupport_iff.mp hP).2
    have hdeg_g : monomialRadialDeg P m = minRadialDegNat P g := by
      rw [monomialRadialDeg_def]; exact (mem_faceSupport_iff.mp hPg).2
    have hce := congrArg (fun p : MixedPolynomial ↦ p.coeff m) (hface P)
    rw [coeff_faceFunction, coeff_faceFunction] at hce
    split_ifs at hce
    exact hce
  · have hmg : radialExp m ∉ newtonBoundarySupport g := fun h ↦ hm (hnbs ▸ h)
    rw [coeff_newtonPrincipalPart_of_notMem hmg, coeff_newtonPrincipalPart_of_notMem hm]

private theorem isIND_iff_of_forall_faceFunction_eq {f g : MixedPolynomial}
    (hface : ∀ P : WeightVec, faceFunction P g = faceFunction P f) :
    (IsIND g ↔ IsIND f) ∧ (IsSIND g ↔ IsSIND f) := by
  have hnpp : newtonPrincipalPart g = newtonPrincipalPart f :=
    newtonPrincipalPart_eq_of_forall_faceFunction_eq hface
  have hofw : oneFaceWeights g = oneFaceWeights f := by
    rw [← oneFaceWeights_newtonPrincipalPart g, hnpp, oneFaceWeights_newtonPrincipalPart]
  have hfirst : firstWeight g = firstWeight f := by
    by_cases h : oneFaceWeights f = []
    · rw [firstWeight_of_nil (hofw.trans h), firstWeight_of_nil h]
    · rw [firstWeight_eq_head (hofw ▸ h), firstWeight_eq_head h]; simp [hofw]
  have hlast : lastWeight g = lastWeight f := by
    by_cases h : oneFaceWeights f = []
    · rw [lastWeight_of_nil (hofw.trans h), lastWeight_of_nil h]
    · rw [lastWeight_eq_getLast (hofw ▸ h), lastWeight_eq_getLast h]; simp [hofw]
  constructor
  · rw [isIND_iff_effectiveWeights, isIND_iff_effectiveWeights, hfirst, hlast]
    simp_rw [hface]
  · rw [isSIND_iff_effectiveWeights, isSIND_iff_effectiveWeights, hfirst, hlast]
    simp_rw [hface]

/-! ### Base polynomial `ex41BasePoly` (lines 1134–1137) -/

/-- The base radially weighted homogeneous $u$-semiholomorphic mixed polynomial from Section 4,
Example 4.1 (`arXiv:2306.02905v1`, lines 1134–1137):
$$f(u, v, \bar{v}) = u^2 + (v\bar{v})^3 + \tfrac{1}{2}(v\bar{v})^2(v^2 + \bar{v}^2)
  - \tfrac{1}{2}(v\bar{v})(v^4 + \bar{v}^4) - \tfrac{1}{2}(v\bar{v})^2(v^2 - \bar{v}^2)
  + \tfrac{1}{6}(v^6 - \bar{v}^6).$$ -/
noncomputable def ex41BasePoly : MixedPolynomial :=
  varU ^ 2 + (varV * varVbar) ^ 3 +
    MvPolynomial.C (1 / 2 : ℂ) * (varV * varVbar) ^ 2 * (varV ^ 2 + varVbar ^ 2) -
    MvPolynomial.C (1 / 2 : ℂ) * (varV * varVbar) * (varV ^ 4 + varVbar ^ 4) -
    MvPolynomial.C (1 / 2 : ℂ) * (varV * varVbar) ^ 2 * (varV ^ 2 - varVbar ^ 2) +
    MvPolynomial.C (1 / 6 : ℂ) * (varV ^ 6 - varVbar ^ 6)

theorem ex41BasePoly_def :
    ex41BasePoly =
      varU ^ 2 + (varV * varVbar) ^ 3 +
        MvPolynomial.C (1 / 2 : ℂ) * (varV * varVbar) ^ 2 * (varV ^ 2 + varVbar ^ 2) -
        MvPolynomial.C (1 / 2 : ℂ) * (varV * varVbar) * (varV ^ 4 + varVbar ^ 4) -
        MvPolynomial.C (1 / 2 : ℂ) * (varV * varVbar) ^ 2 * (varV ^ 2 - varVbar ^ 2) +
        MvPolynomial.C (1 / 6 : ℂ) * (varV ^ 6 - varVbar ^ 6) := by rfl

private noncomputable def ex41V6Part : MixedPolynomial :=
  MvPolynomial.C (1 / 6 : ℂ) * varV ^ 6 - MvPolynomial.C (1 / 2 : ℂ) * (varV ^ 5 * varVbar) +
    varV ^ 3 * varVbar ^ 3 + varV ^ 2 * varVbar ^ 4 -
    MvPolynomial.C (1 / 2 : ℂ) * (varV * varVbar ^ 5) - MvPolynomial.C (1 / 6 : ℂ) * varVbar ^ 6

private theorem ex41BasePoly_eq : ex41BasePoly = varU ^ 2 + ex41V6Part :=
  evalMixed_eq_iff.mpr fun z ↦ by
    simp [ex41BasePoly, ex41V6Part]
    ring

private theorem isPureRadial_varU_sq : IsPureRadial (2, 0) (varU ^ 2) := by
  simpa using isPureRadial_varU.pow 2

private theorem varU_sq_ne_zero : (varU ^ 2 : MixedPolynomial) ≠ 0 := fun h ↦ by
  have hev : evalMixed (varU ^ 2) (mkC2 1 0) = 0 := by simp [h]
  norm_num at hev

private theorem isPureRadial_ex41V6Part : IsPureRadial (0, 6) ex41V6Part := by
  have hv6 : IsPureRadial (0, 6) (varV ^ 6) := by simpa using isPureRadial_varV.pow 6
  have hvb6 : IsPureRadial (0, 6) (varVbar ^ 6) := by simpa using isPureRadial_varVbar.pow 6
  have hv51 : IsPureRadial (0, 6) (varV ^ 5 * varVbar) := by
    simpa using (isPureRadial_varV.pow 5).mul isPureRadial_varVbar
  have hv33 : IsPureRadial (0, 6) (varV ^ 3 * varVbar ^ 3) := by
    simpa using (isPureRadial_varV.pow 3).mul (isPureRadial_varVbar.pow 3)
  have hv24 : IsPureRadial (0, 6) (varV ^ 2 * varVbar ^ 4) := by
    simpa using (isPureRadial_varV.pow 2).mul (isPureRadial_varVbar.pow 4)
  have hv15 : IsPureRadial (0, 6) (varV * varVbar ^ 5) := by
    simpa using isPureRadial_varV.mul (isPureRadial_varVbar.pow 5)
  exact (((((hv6.C_mul _).sub (hv51.C_mul _)).add hv33).add hv24).sub (hv15.C_mul _)).sub
    (hvb6.C_mul _)

private theorem evalMixed_ex41V6Part_mkC2_one (u : ℂ) :
    evalMixed ex41V6Part (mkC2 u 1) = 1 := by
  simp [ex41V6Part]
  norm_num

private theorem ex41V6Part_ne_zero : ex41V6Part ≠ 0 := fun h ↦ by
  have hev := evalMixed_ex41V6Part_mkC2_one 0
  rw [h, evalMixed_zero] at hev
  exact zero_ne_one hev

private theorem evalMixed_ex41V6Part_real (u : ℂ) (x : ℝ) :
    evalMixed ex41V6Part (mkC2 u (x : ℂ)) = (x : ℂ) ^ 6 := by
  simp [ex41V6Part]
  ring

private theorem evalMixed_ex41V6Part_imag (u : ℂ) (y : ℝ) :
    evalMixed ex41V6Part (mkC2 u ((y : ℂ) * Complex.I)) = -((y : ℂ) ^ 6) := by
  apply Complex.ext <;>
    simp [ex41V6Part, pow_succ, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im]
  ring

private theorem pderivU_ex41V6Part : pderivU ex41V6Part = 0 := by
  simp [ex41V6Part, pow_succ]

private theorem pderivUbar_ex41V6Part : pderivUbar ex41V6Part = 0 := by
  simp [ex41V6Part, pow_succ]

private theorem isUSemiholomorphic_ex41BasePoly : IsUSemiholomorphic ex41BasePoly := by
  rw [isUSemiholomorphic_def, ex41BasePoly_eq, pderivUbar_add, pderivUbar_ex41V6Part]
  simp [sq]

private theorem pderivU_ex41BasePoly : pderivU ex41BasePoly = MvPolynomial.C 2 * varU :=
  evalMixed_eq_iff.mpr fun z ↦ by
    rw [ex41BasePoly_eq, pderivU_add, pderivU_ex41V6Part]
    simp [sq]
    ring

private theorem pderivV_ex41BasePoly_eval_xy (u : ℂ) (x y : ℝ) :
    evalMixed (pderivV ex41BasePoly) (mkC2 u ((x : ℂ) + (y : ℂ) * Complex.I)) =
      (((3 * x ^ 5 + 2 * x ^ 3 * y ^ 2 + 7 * x * y ^ 4 : ℝ) : ℂ) +
        ((-9 * x ^ 4 * y - 30 * x ^ 2 * y ^ 3 + 3 * y ^ 5 : ℝ) : ℂ) * Complex.I) := by
  rw [ex41BasePoly_eq, pderivV_add]
  have hu : pderivV (varU ^ 2) = 0 := by simp [sq]
  rw [hu, zero_add]
  apply Complex.ext <;>
    simp [ex41V6Part, pow_succ, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im] <;>
    ring

private theorem pderivVbar_ex41BasePoly_eval_xy (u : ℂ) (x y : ℝ) :
    evalMixed (pderivVbar ex41BasePoly) (mkC2 u ((x : ℂ) + (y : ℂ) * Complex.I)) =
      (((3 * x ^ 5 + 34 * x ^ 3 * y ^ 2 + 7 * x * y ^ 4 : ℝ) : ℂ) +
        ((9 * x ^ 4 * y - 2 * x ^ 2 * y ^ 3 - 3 * y ^ 5 : ℝ) : ℂ) * Complex.I) := by
  rw [ex41BasePoly_eq, pderivVbar_add]
  have hu : pderivVbar (varU ^ 2) = 0 := by simp [sq]
  rw [hu, zero_add]
  apply Complex.ext <;>
    simp [ex41V6Part, pow_succ, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im] <;>
    ring

private theorem norm_sq_complex_of_re_im (a b : ℝ) :
    ‖((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

private theorem evalMixed_s3_ex41BasePoly_xy (u : ℂ) (x y : ℝ) :
    evalMixed (s3 ex41BasePoly) (mkC2 u ((x : ℂ) + (y : ℂ) * Complex.I)) =
      ((-64 * x ^ 2 * y ^ 2 *
          (3 * x ^ 6 + y ^ 2 * ((3 * x ^ 2 - (7 / 6) * y ^ 2) ^ 2 + (59 / 36) * y ^ 4)) : ℝ) :
        ℂ) := by
  rw [evalMixed_s3, pderivV_ex41BasePoly_eval_xy, pderivVbar_ex41BasePoly_eval_xy,
    norm_sq_complex_of_re_im, norm_sq_complex_of_re_im]
  congr 1
  ring

private theorem evalMixed_s3_ex41BasePoly_eq_zero_iff (u v : ℂ) :
    evalMixed (s3 ex41BasePoly) (mkC2 u v) = 0 ↔ v.re = 0 ∨ v.im = 0 := by
  have hv : v = (v.re : ℂ) + (v.im : ℂ) * Complex.I := (Complex.re_add_im v).symm
  conv_lhs => rw [hv]
  rw [evalMixed_s3_ex41BasePoly_xy, Complex.ofReal_eq_zero]
  set x := v.re
  set y := v.im
  constructor
  · intro h
    by_contra hxy
    push Not at hxy
    obtain ⟨hx, hy⟩ := hxy
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
    have hpos : 0 < 64 * x ^ 2 * y ^ 2 *
        (3 * x ^ 6 + y ^ 2 * ((3 * x ^ 2 - (7 / 6) * y ^ 2) ^ 2 + (59 / 36) * y ^ 4)) := by
      positivity
    linarith
  · rintro (hx | hy)
    · rw [hx]; ring
    · rw [hy]; ring

private theorem zeroSet_inter_singularSet_ex41BasePoly :
    zeroSet ex41BasePoly ∩ singularSet ex41BasePoly = {0} := by
  ext z
  simp only [Set.mem_inter_iff, mem_zeroSet_iff,
    mem_singularSet_of_isUSemiholomorphic isUSemiholomorphic_ex41BasePoly,
    pderivU_ex41BasePoly, evalMixed_mul, evalMixed_C, evalMixed_varU, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz0_eval, h2u, hs3⟩
    have hu0 : z 0 = 0 := (mul_eq_zero.mp h2u).resolve_left two_ne_zero
    have hz_mk : mkC2 0 (z 1) = z := by rw [← hu0, mkC2_eta]
    rw [← hz_mk] at hs3 hz0_eval
    have hv_re_im := (evalMixed_s3_ex41BasePoly_eq_zero_iff 0 (z 1)).mp hs3
    rw [ex41BasePoly_eq, evalMixed_add, evalMixed_pow, evalMixed_varU, mkC2_zero, zero_pow
      two_ne_zero, zero_add] at hz0_eval
    have hv_split : z 1 = ((z 1).re : ℂ) + ((z 1).im : ℂ) * Complex.I :=
      (Complex.re_add_im (z 1)).symm
    have hv0 : z 1 = 0 := by
      rcases hv_re_im with hre | him
      · rw [hv_split, hre, Complex.ofReal_zero, zero_add] at hz0_eval
        rw [evalMixed_ex41V6Part_imag, neg_eq_zero, pow_eq_zero_iff (by decide : 6 ≠ 0),
          Complex.ofReal_eq_zero] at hz0_eval
        exact Complex.ext hre hz0_eval
      · rw [hv_split, him, Complex.ofReal_zero, zero_mul, add_zero] at hz0_eval
        rw [evalMixed_ex41V6Part_real, pow_eq_zero_iff (by decide : 6 ≠ 0),
          Complex.ofReal_eq_zero] at hz0_eval
        exact Complex.ext hz0_eval him
    exact ext_C2 hu0 hv0
  · rintro rfl
    refine ⟨?_, by simp, ?_⟩
    · rw [ex41BasePoly_eq]
      simpa using evalMixed_ex41V6Part_real 0 0
    · rw [← mkC2_zero_zero]
      exact (evalMixed_s3_ex41BasePoly_eq_zero_iff 0 0).mpr (Or.inl Complex.zero_re)

/-! ### Newton boundary and face functions of `ex41BasePoly` -/

private theorem faceFunction_ex41BasePoly (P : WeightVec) :
    faceFunction P ex41BasePoly =
      if P.p1 < 3 * P.p2 then varU ^ 2
      else if 3 * P.p2 < P.p1 then ex41V6Part
      else ex41BasePoly := by
  have hdeg_u : minRadialDeg P (varU ^ 2) = ((P.p1 * 2 : ℕ) : WithTop ℕ) := by
    rw [isPureRadial_varU_sq.minRadialDeg_eq varU_sq_ne_zero P, radialWeight_def]
    simp
  have hdeg_v : minRadialDeg P ex41V6Part = ((P.p2 * 6 : ℕ) : WithTop ℕ) := by
    rw [isPureRadial_ex41V6Part.minRadialDeg_eq ex41V6Part_ne_zero P, radialWeight_def]
    simp
  have hff_u : faceFunction P (varU ^ 2) = varU ^ 2 := isPureRadial_varU_sq.faceFunction_eq P
  have hff_v : faceFunction P ex41V6Part = ex41V6Part := isPureRadial_ex41V6Part.faceFunction_eq P
  split_ifs with hlt hgt
  · rw [ex41BasePoly_eq, faceFunction_add_of_lt, hff_u]
    rw [hdeg_u, hdeg_v]; exact_mod_cast (by omega : P.p1 * 2 < P.p2 * 6)
  · rw [ex41BasePoly_eq, faceFunction_add_of_gt, hff_v]
    rw [hdeg_u, hdeg_v]; exact_mod_cast (by omega : P.p2 * 6 < P.p1 * 2)
  · have heq : P.p1 = 3 * P.p2 := by omega
    have hdeg_eq : minRadialDeg P (varU ^ 2) = minRadialDeg P ex41V6Part := by
      rw [hdeg_u, hdeg_v, heq]; ring_nf
    have hsum_ne : faceFunction P (varU ^ 2) + faceFunction P ex41V6Part ≠ 0 := by
      rw [hff_u, hff_v]; intro h0
      have hev : evalMixed (varU ^ 2 + ex41V6Part) (mkC2 0 1) = 0 := by simp [h0]
      rw [evalMixed_add, evalMixed_ex41V6Part_mkC2_one] at hev
      norm_num at hev
    rw [ex41BasePoly_eq, faceFunction_add_of_eq hdeg_eq hsum_ne, hff_u, hff_v]

private theorem ex41BasePoly_ne_zero : ex41BasePoly ≠ 0 := fun h ↦ by
  have hev : evalMixed ex41BasePoly (mkC2 0 1) = 0 := by simp [h]
  rw [ex41BasePoly_eq, evalMixed_add, evalMixed_ex41V6Part_mkC2_one] at hev
  norm_num at hev

private theorem faceSupport_ex41BasePoly_three_one :
    faceSupport (mkWeightVec 3 1) ex41BasePoly = {(2, 0), (0, 6)} := by
  rw [← radialSupport_faceFunction_eq_faceSupport, faceFunction_ex41BasePoly]
  simp only [mkWeightVec_p1, mkWeightVec_p2, mul_one, lt_self_iff_false, ↓reduceIte]
  ext w
  simp only [mem_radialSupport_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [ex41BasePoly_eq] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hmu | hmv
    · left
      exact Finset.mem_singleton.mp
        (isPureRadial_varU_sq.radialSupport_subset (mem_radialSupport_iff.mpr ⟨m, hmu, rfl⟩))
    · right
      exact Finset.mem_singleton.mp
        (isPureRadial_ex41V6Part.radialSupport_subset (mem_radialSupport_iff.mpr ⟨m, hmv, rfl⟩))
  · rintro (rfl | rfl)
    · obtain ⟨m, hm, hr⟩ := mem_radialSupport_iff.mp
        (by rw [isPureRadial_varU_sq.radialSupport_eq varU_sq_ne_zero]; simp :
          (2, 0) ∈ radialSupport (varU ^ 2))
      refine ⟨m, ?_, hr⟩
      rw [MvPolynomial.mem_support_iff, ex41BasePoly_eq]
      change (varU ^ 2).coeff m + ex41V6Part.coeff m ≠ 0
      rw [isPureRadial_iff.mp isPureRadial_ex41V6Part m (by rw [hr]; decide), add_zero]
      exact MvPolynomial.mem_support_iff.mp hm
    · obtain ⟨m, hm, hr⟩ := mem_radialSupport_iff.mp
        (by rw [isPureRadial_ex41V6Part.radialSupport_eq ex41V6Part_ne_zero]; simp :
          (0, 6) ∈ radialSupport ex41V6Part)
      refine ⟨m, ?_, hr⟩
      rw [MvPolynomial.mem_support_iff, ex41BasePoly_eq]
      change (varU ^ 2).coeff m + ex41V6Part.coeff m ≠ 0
      rw [isPureRadial_iff.mp isPureRadial_varU_sq m (by rw [hr]; decide), zero_add]
      exact MvPolynomial.mem_support_iff.mp hm

private theorem oneFaceWeights_ex41BasePoly :
    oneFaceWeights ex41BasePoly = [mkWeightVec 3 1] := by
  have hmem_iff (P : WeightVec) : P ∈ oneFaceWeights ex41BasePoly ↔ P = mkWeightVec 3 1 := by
    rw [mem_oneFaceWeights_iff, isOneFaceWeight_def, ← radialSupport_faceFunction_eq_faceSupport,
      faceFunction_ex41BasePoly]
    constructor
    · rintro ⟨hprim, hcard⟩
      split_ifs at hcard with hlt hgt
      · rw [isPureRadial_varU_sq.radialSupport_eq varU_sq_ne_zero] at hcard
        simp at hcard
      · rw [isPureRadial_ex41V6Part.radialSupport_eq ex41V6Part_ne_zero] at hcard
        simp at hcard
      · have heq : P.p1 = 3 * P.p2 := by omega
        have hcop : Nat.gcd P.p1 P.p2 = 1 := (WeightVec.isPrimitive_def P).mp hprim
        rw [heq, Nat.gcd_mul_left_left] at hcop
        ext <;> simp [heq, hcop]
    · rintro rfl
      refine ⟨(WeightVec.isPrimitive_def _).mpr (by simp), ?_⟩
      simp only [mkWeightVec_p1, mkWeightVec_p2, mul_one, lt_self_iff_false, ↓reduceIte]
      have hfs := faceSupport_ex41BasePoly_three_one
      rw [← radialSupport_faceFunction_eq_faceSupport, faceFunction_ex41BasePoly] at hfs
      simp only [mkWeightVec_p1, mkWeightVec_p2, mul_one, lt_self_iff_false, ↓reduceIte] at hfs
      rw [hfs]
      decide
  have hnodup := nodup_oneFaceWeights ex41BasePoly
  have hmem31 : mkWeightVec 3 1 ∈ oneFaceWeights ex41BasePoly := (hmem_iff _).mpr rfl
  rcases h : oneFaceWeights ex41BasePoly with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp [h] at hmem31
  · have ha : a = mkWeightVec 3 1 := (hmem_iff a).mp (by simp [h])
    rw [ha]
  · have ha : a = mkWeightVec 3 1 := (hmem_iff a).mp (by simp [h])
    have hb : b = mkWeightVec 3 1 := (hmem_iff b).mp (by simp [h])
    rw [h, ha, hb] at hnodup
    simp at hnodup

private theorem firstWeight_ex41BasePoly : firstWeight ex41BasePoly = mkWeightVec 3 1 := by
  rw [firstWeight_eq_head (by simp [oneFaceWeights_ex41BasePoly])]
  simp [oneFaceWeights_ex41BasePoly]

private theorem lastWeight_ex41BasePoly : lastWeight ex41BasePoly = mkWeightVec 3 1 := by
  rw [lastWeight_eq_getLast (by simp [oneFaceWeights_ex41BasePoly])]
  simp [oneFaceWeights_ex41BasePoly]

/-- The Newton principal part of `ex41BasePoly` is `ex41BasePoly` itself. -/
theorem newtonPrincipalPart_ex41BasePoly :
    newtonPrincipalPart ex41BasePoly = ex41BasePoly := by
  have hnb : ∀ m ∈ ex41BasePoly.support, radialExp m ∈ newtonBoundarySupport ex41BasePoly := by
    intro m hm
    refine mem_newtonBoundarySupport_iff.mpr ⟨mkWeightVec 3 1, ?_⟩
    rw [faceSupport_ex41BasePoly_three_one]
    rw [ex41BasePoly_eq] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hmu | hmv
    · have hw := Finset.mem_singleton.mp
        (isPureRadial_varU_sq.radialSupport_subset (mem_radialSupport_iff.mpr ⟨m, hmu, rfl⟩))
      simp [hw]
    · have hw := Finset.mem_singleton.mp
        (isPureRadial_ex41V6Part.radialSupport_subset (mem_radialSupport_iff.mpr ⟨m, hmv, rfl⟩))
      simp [hw]
  ext m
  by_cases hm : m ∈ ex41BasePoly.support
  · exact coeff_newtonPrincipalPart_of_mem (hnb m hm)
  · have hc0 : ex41BasePoly.coeff m = 0 := by rwa [MvPolynomial.mem_support_iff, not_not] at hm
    by_cases hmem : radialExp m ∈ newtonBoundarySupport ex41BasePoly
    · rw [coeff_newtonPrincipalPart_of_mem hmem, hc0]
    · rw [coeff_newtonPrincipalPart_of_notMem hmem, hc0]

/-- `ex41BasePoly` is inner Newton non-degenerate (`IND`). -/
theorem isIND_ex41BasePoly : IsIND ex41BasePoly := by
  rw [isIND_iff_effectiveWeights, firstWeight_ex41BasePoly, lastWeight_ex41BasePoly]
  have hff31 : faceFunction (mkWeightVec 3 1) ex41BasePoly = ex41BasePoly := by
    rw [faceFunction_ex41BasePoly]; simp
  rw [hff31, zeroSet_inter_singularSet_ex41BasePoly]
  refine ⟨?_, ?_, fun P hlo hhi ↦ ?_⟩
  · ext z; simp
  · ext z; simp
  · have hsl : P.slope = (mkWeightVec 3 1).slope := le_antisymm hhi hlo
    rw [faceFunction_eq_of_slope_eq hsl, hff31, isFaceND_def,
      zeroSet_inter_singularSet_ex41BasePoly]
    ext z; simp [mem_torusC2_iff]

/-- `ex41BasePoly` is not strongly inner Newton non-degenerate (`¬ SIND`), witnessed by
$(0, 1) \in \Sigma_{f_{\mathrm{base}}} \cap \{v \neq 0\}$. -/
theorem not_isSIND_ex41BasePoly : ¬ IsSIND ex41BasePoly := by
  rw [isSIND_iff_effectiveWeights, firstWeight_ex41BasePoly]
  rintro ⟨h1, _, _⟩
  have hff31 : faceFunction (mkWeightVec 3 1) ex41BasePoly = ex41BasePoly := by
    rw [faceFunction_ex41BasePoly]; simp
  rw [hff31] at h1
  have hmem : mkC2 0 1 ∈ singularSet ex41BasePoly ∩ {z : C2 | z 1 ≠ 0} := by
    refine ⟨?_, by simp⟩
    rw [mem_singularSet_of_isUSemiholomorphic isUSemiholomorphic_ex41BasePoly,
      pderivU_ex41BasePoly]
    refine ⟨by simp, ?_⟩
    rw [evalMixed_s3_ex41BasePoly_eq_zero_iff]
    exact Or.inr Complex.one_im
  exact Set.eq_empty_iff_forall_notMem.mp h1 (mkC2 0 1) hmem

/-! ### Disproof of the printed perturbation `ex41PrintedPoly` (line 1142, Erratum 2) -/

/-- The literal printed perturbation from Section 4, Example 4.1 (`arXiv:2306.02905v1`, line 1142):
$g_{\mathrm{printed}}(u, v, \bar{v}) = f_{\mathrm{base}}(u, v, \bar{v}) -
\frac{1}{2i}(v - \bar{v})^8$. -/
noncomputable def ex41PrintedPoly : MixedPolynomial :=
  ex41BasePoly - MvPolynomial.C (1 / (2 * Complex.I)) * (varV - varVbar) ^ 8

theorem ex41PrintedPoly_def :
    ex41PrintedPoly =
      ex41BasePoly - MvPolynomial.C (1 / (2 * Complex.I)) * (varV - varVbar) ^ 8 := by rfl

private theorem isUSemiholomorphic_ex41PrintedPoly : IsUSemiholomorphic ex41PrintedPoly := by
  rw [isUSemiholomorphic_def, ex41PrintedPoly_def, pderivUbar_sub,
    (isUSemiholomorphic_def _).mp isUSemiholomorphic_ex41BasePoly]
  simp [pow_succ]

private theorem pderivU_ex41PrintedPoly :
    pderivU ex41PrintedPoly = MvPolynomial.C 2 * varU := by
  rw [ex41PrintedPoly_def, pderivU_sub, pderivU_ex41BasePoly]
  have h0 : pderivU (MvPolynomial.C (1 / (2 * Complex.I)) * (varV - varVbar) ^ 8) = 0 := by
    simp [pow_succ]
  rw [h0, sub_zero]

private theorem evalMixed_s3_ex41PrintedPoly_xy (u : ℂ) (x y : ℝ) :
    evalMixed (s3 ex41PrintedPoly) (mkC2 u ((x : ℂ) + (y : ℂ) * Complex.I)) =
      (((x * y ^ 2 *
          (-192 * x ^ 7 - 576 * x ^ 5 * y ^ 2 + 448 * x ^ 3 * y ^ 4 - 192 * x * y ^ 6 +
            6144 * x ^ 4 * y ^ 5 + 36864 * x ^ 2 * y ^ 7 + 14336 * y ^ 9) : ℝ) : ℂ)) := by
  have h1_div : (1 : ℂ) / (2 * Complex.I) = -(1 / 2 : ℂ) * Complex.I := by
    have hne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    rw [div_eq_iff hne]
    linear_combination (1 : ℂ) * Complex.I_sq
  have hpv : evalMixed (pderivV (MvPolynomial.C (1 / (2 * Complex.I)) * (varV - varVbar) ^ 8))
      (mkC2 u ((x : ℂ) + (y : ℂ) * Complex.I)) =
      (((-512 * y ^ 7 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext <;>
      simp [h1_div, pow_succ, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im]
    ring
  have hpvb : evalMixed (pderivVbar (MvPolynomial.C (1 / (2 * Complex.I)) * (varV - varVbar) ^ 8))
      (mkC2 u ((x : ℂ) + (y : ℂ) * Complex.I)) =
      (((512 * y ^ 7 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext <;>
      simp [h1_div, pow_succ, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im]
    ring
  have hpv_tot : evalMixed (pderivV ex41PrintedPoly) (mkC2 u ((x : ℂ) + (y : ℂ) * Complex.I)) =
      (((3 * x ^ 5 + 2 * x ^ 3 * y ^ 2 + 7 * x * y ^ 4 + 512 * y ^ 7 : ℝ) : ℂ) +
        ((-9 * x ^ 4 * y - 30 * x ^ 2 * y ^ 3 + 3 * y ^ 5 : ℝ) : ℂ) * Complex.I) := by
    rw [ex41PrintedPoly_def, pderivV_sub, evalMixed_sub, pderivV_ex41BasePoly_eval_xy, hpv]
    push_cast
    ring
  have hpvb_tot :
      evalMixed (pderivVbar ex41PrintedPoly) (mkC2 u ((x : ℂ) + (y : ℂ) * Complex.I)) =
      (((3 * x ^ 5 + 34 * x ^ 3 * y ^ 2 + 7 * x * y ^ 4 - 512 * y ^ 7 : ℝ) : ℂ) +
        ((9 * x ^ 4 * y - 2 * x ^ 2 * y ^ 3 - 3 * y ^ 5 : ℝ) : ℂ) * Complex.I) := by
    rw [ex41PrintedPoly_def, pderivVbar_sub, evalMixed_sub, pderivVbar_ex41BasePoly_eval_xy, hpvb]
    push_cast
    ring
  rw [evalMixed_s3, hpv_tot, hpvb_tot, norm_sq_complex_of_re_im, norm_sq_complex_of_re_im]
  congr 1
  ring

/-- Counterexample theorem for the literal printed formula in Section 4, Example 4.1
(`arXiv:2306.02905v1`, line 1142): `ex41PrintedPoly` is $u$-semiholomorphic and vanishes with a
singularity at $0$, but every point of the real lines $\{(0, x) : x \in \mathbb{R}\}$ and
$\{(0, iy) : y \in \mathbb{R}\}$ lies in $\Sigma_{\mathrm{ex41PrintedPoly}}$, so $0$ is not an
isolated singularity. -/
theorem ex41PrintedPoly_not_isolatedSingularity :
    IsUSemiholomorphic ex41PrintedPoly ∧
      evalMixed ex41PrintedPoly 0 = 0 ∧
      (0 : C2) ∈ singularSet ex41PrintedPoly ∧
      (∀ x : ℝ, mkC2 0 (x : ℂ) ∈ singularSet ex41PrintedPoly) ∧
      (∀ y : ℝ, mkC2 0 ((y : ℂ) * Complex.I) ∈ singularSet ex41PrintedPoly) ∧
      ¬ IsPuncturedIsolatedSingularity ex41PrintedPoly ∧
      ¬ HasIsolatedSingularity ex41PrintedPoly := by
  have hx_mem : ∀ x : ℝ, mkC2 0 (x : ℂ) ∈ singularSet ex41PrintedPoly := fun x ↦ by
    rw [mem_singularSet_of_isUSemiholomorphic isUSemiholomorphic_ex41PrintedPoly,
      pderivU_ex41PrintedPoly]
    refine ⟨by simp, ?_⟩
    have hx_eq : (x : ℂ) = (x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I := by simp
    rw [hx_eq, evalMixed_s3_ex41PrintedPoly_xy]
    simp
  have hy_mem : ∀ y : ℝ, mkC2 0 ((y : ℂ) * Complex.I) ∈ singularSet ex41PrintedPoly := fun y ↦ by
    rw [mem_singularSet_of_isUSemiholomorphic isUSemiholomorphic_ex41PrintedPoly,
      pderivU_ex41PrintedPoly]
    refine ⟨by simp, ?_⟩
    have hy_eq : (y : ℂ) * Complex.I = ((0 : ℝ) : ℂ) + (y : ℂ) * Complex.I := by simp
    rw [hy_eq, evalMixed_s3_ex41PrintedPoly_xy]
    simp
  have h0_sing : (0 : C2) ∈ singularSet ex41PrintedPoly := by
    simpa using hx_mem 0
  have hnot_punc : ¬ IsPuncturedIsolatedSingularity ex41PrintedPoly := by
    rw [isPuncturedIsolatedSingularity_def]
    rintro ⟨U, hU, hsub⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    set x : ℝ := ε / 2
    have hx_pos : 0 < x := half_pos hε
    have hz_ball : mkC2 0 (x : ℂ) ∈ Metric.ball (0 : C2) ε := by
      rw [Metric.mem_ball, dist_zero_right]
      have hnorm : ‖mkC2 0 (x : ℂ)‖ = x := by
        have hsq : ‖mkC2 0 (x : ℂ)‖ ^ 2 = x ^ 2 := by
          rw [norm_mkC2_sq, norm_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
        exact (sq_eq_sq₀ (norm_nonneg _) hx_pos.le).mp hsq
      rw [hnorm]; dsimp only [x]; linarith
    have hz0 : mkC2 0 (x : ℂ) = 0 :=
      Set.mem_singleton_iff.mp (hsub ⟨hball hz_ball, hx_mem x⟩)
    have hx0 : x = 0 := Complex.ofReal_eq_zero.mp (mkC2_eq_zero_iff.mp hz0).2
    linarith
  have hnot_iso : ¬ HasIsolatedSingularity ex41PrintedPoly := fun hiso ↦ by
    obtain ⟨_, U, hU, heq⟩ := (hasIsolatedSingularity_def _).mp hiso
    exact hnot_punc ((isPuncturedIsolatedSingularity_def _).mpr ⟨U, hU, heq.subset⟩)
  refine ⟨isUSemiholomorphic_ex41PrintedPoly, ?_, h0_sing, hx_mem, hy_mem, hnot_punc, hnot_iso⟩
  rw [ex41PrintedPoly_def, evalMixed_sub, ex41BasePoly_eq]
  have h0 : (0 : C2) = mkC2 0 ((0 : ℝ) : ℂ) := by simp
  rw [h0, evalMixed_add, evalMixed_ex41V6Part_real]
  simp

/-! ### Repaired perturbation `ex41RepairedPoly` (Erratum 2 verified isolated singularity) -/

private noncomputable def ex41Perturb : MixedPolynomial :=
  MvPolynomial.C (1 / 4 : ℂ) * (varV ^ 2 - varVbar ^ 2) * (varV * varVbar) ^ 3

/-- Repaired perturbation of `ex41BasePoly` for Section 4, Example 4.1:
$g_{\mathrm{repaired}}(u, v, \bar{v}) = f_{\mathrm{base}}(u, v, \bar{v}) -
\frac{1}{4}(v^2 - \bar{v}^2)(v\bar{v})^3$. -/
noncomputable def ex41RepairedPoly : MixedPolynomial :=
  ex41BasePoly - ex41Perturb

theorem ex41RepairedPoly_def :
    ex41RepairedPoly =
      ex41BasePoly -
        MvPolynomial.C (1 / 4 : ℂ) * (varV ^ 2 - varVbar ^ 2) * (varV * varVbar) ^ 3 := by rfl

private theorem isPureRadial_ex41Perturb : IsPureRadial (0, 8) ex41Perturb := by
  have hv2 : IsPureRadial (0, 2) (varV ^ 2 - varVbar ^ 2) :=
    (by simpa using isPureRadial_varV.pow 2 : IsPureRadial (0, 2) (varV ^ 2)).sub
      (by simpa using isPureRadial_varVbar.pow 2)
  have hvv3 : IsPureRadial (0, 6) ((varV * varVbar) ^ 3) := by
    have hvv : IsPureRadial (0, 2) (varV * varVbar) :=
      by simpa using isPureRadial_varV.mul isPureRadial_varVbar
    simpa using hvv.pow 3
  rw [ex41Perturb]
  simpa using (hv2.C_mul _).mul hvv3

private theorem faceFunction_ex41RepairedPoly (P : WeightVec) :
    faceFunction P ex41RepairedPoly = faceFunction P ex41BasePoly := by
  rw [ex41RepairedPoly]
  refine faceFunction_sub_of_lt ?_
  have hdeg_base : minRadialDeg P ex41BasePoly ≤ ((P.p2 * 6 : ℕ) : WithTop ℕ) := by
    have hdeg_v : minRadialDeg P ex41V6Part = ((P.p2 * 6 : ℕ) : WithTop ℕ) := by
      rw [isPureRadial_ex41V6Part.minRadialDeg_eq ex41V6Part_ne_zero P, radialWeight_def]; simp
    have hdeg_u : minRadialDeg P (varU ^ 2) = ((P.p1 * 2 : ℕ) : WithTop ℕ) := by
      rw [isPureRadial_varU_sq.minRadialDeg_eq varU_sq_ne_zero P, radialWeight_def]; simp
    rcases lt_trichotomy (P.p1 * 2) (P.p2 * 6) with hlt | heq | hgt
    · rw [ex41BasePoly_eq, minRadialDeg_add_of_lt (by rw [hdeg_u, hdeg_v]; exact_mod_cast hlt),
        hdeg_u]
      exact_mod_cast hlt.le
    · rw [ex41BasePoly_eq, minRadialDeg_add_of_eq (by rw [hdeg_u, hdeg_v, heq]), hdeg_u, heq]
      rw [isPureRadial_varU_sq.faceFunction_eq P, isPureRadial_ex41V6Part.faceFunction_eq P,
        ← ex41BasePoly_eq]
      exact ex41BasePoly_ne_zero
    · rw [ex41BasePoly_eq, minRadialDeg_add_of_gt (by rw [hdeg_u, hdeg_v]; exact_mod_cast hgt),
        hdeg_v]
  have hdeg_pert : ((P.p2 * 8 : ℕ) : WithTop ℕ) ≤ minRadialDeg P ex41Perturb := by
    simpa [radialWeight_def] using isPureRadial_ex41Perturb.le_minRadialDeg P
  have hp2 := P.hp2
  exact lt_of_le_of_lt hdeg_base
    (lt_of_lt_of_le (by exact_mod_cast (by omega : P.p2 * 6 < P.p2 * 8)) hdeg_pert)

private theorem isUSemiholomorphic_ex41RepairedPoly : IsUSemiholomorphic ex41RepairedPoly := by
  rw [isUSemiholomorphic_def, ex41RepairedPoly_def, pderivUbar_sub,
    (isUSemiholomorphic_def _).mp isUSemiholomorphic_ex41BasePoly]
  simp [pow_succ]

private theorem pderivU_ex41RepairedPoly :
    pderivU ex41RepairedPoly = MvPolynomial.C 2 * varU := by
  rw [ex41RepairedPoly_def, pderivU_sub, pderivU_ex41BasePoly]
  have h0 : pderivU (MvPolynomial.C (1 / 4 : ℂ) * (varV ^ 2 - varVbar ^ 2) *
      (varV * varVbar) ^ 3) = 0 := by
    simp [pow_succ]
  rw [h0, sub_zero]

private theorem s2_ex41RepairedPoly :
    s2 ex41RepairedPoly = MvPolynomial.C 4 * (varU * varUbar) :=
  evalMixed_eq_iff.mpr fun z ↦ by
    have h2 : evalMixed 2 z = 2 := by rw [← map_ofNat MvPolynomial.C 2, evalMixed_C]
    have h4 : evalMixed 4 z = 4 := by rw [← map_ofNat MvPolynomial.C 4, evalMixed_C]
    rw [s2_def, pderivU_ex41RepairedPoly,
      (isUSemiholomorphic_def _).mp isUSemiholomorphic_ex41RepairedPoly]
    simp [h2, h4, map_ofNat]
    ring

private theorem restrictUZero_s1_ex41RepairedPoly :
    restrictUZero (s1 ex41RepairedPoly) = 0 :=
  evalMixed_eq_iff.mpr fun z ↦ by
    rw [evalMixed_restrictUZero, evalMixed_s1, pderivU_ex41RepairedPoly,
      (isUSemiholomorphic_def _).mp isUSemiholomorphic_ex41RepairedPoly]
    simp

private theorem restrictUZero_s2_ex41RepairedPoly :
    restrictUZero (s2 ex41RepairedPoly) = 0 :=
  evalMixed_eq_iff.mpr fun z ↦ by
    rw [evalMixed_restrictUZero, s2_ex41RepairedPoly]
    simp

private theorem restrictVZero_s2_ex41RepairedPoly :
    restrictVZero (s2 ex41RepairedPoly) = MvPolynomial.C 4 * (varU * varUbar) :=
  evalMixed_eq_iff.mpr fun z ↦ by
    rw [evalMixed_restrictVZero, s2_ex41RepairedPoly]
    simp

private theorem restrictUZero_ex41RepairedPoly :
    restrictUZero ex41RepairedPoly = ex41V6Part - ex41Perturb :=
  evalMixed_eq_iff.mpr fun z ↦ by
    rw [evalMixed_restrictUZero, ex41RepairedPoly, evalMixed_sub, ex41BasePoly_eq]
    simp [ex41V6Part, ex41Perturb]

private theorem faceFunction_restrictUZero_ex41RepairedPoly (P : WeightVec) :
    faceFunction P (restrictUZero ex41RepairedPoly) = ex41V6Part := by
  rw [restrictUZero_ex41RepairedPoly, faceFunction_sub_of_lt,
    isPureRadial_ex41V6Part.faceFunction_eq P]
  have hdeg_v : minRadialDeg P ex41V6Part = ((P.p2 * 6 : ℕ) : WithTop ℕ) := by
    rw [isPureRadial_ex41V6Part.minRadialDeg_eq ex41V6Part_ne_zero P, radialWeight_def]; simp
  have hdeg_pert : ((P.p2 * 8 : ℕ) : WithTop ℕ) ≤ minRadialDeg P ex41Perturb := by
    simpa [radialWeight_def] using isPureRadial_ex41Perturb.le_minRadialDeg P
  have hp2 := P.hp2
  rw [hdeg_v]
  exact lt_of_lt_of_le (by exact_mod_cast (by omega : P.p2 * 6 < P.p2 * 8)) hdeg_pert

private theorem isPureRadial_s3_ex41BasePoly : IsPureRadial (0, 10) (s3 ex41BasePoly) := by
  have hpv_eq : pderivV ex41BasePoly = pderivV ex41V6Part := by
    rw [ex41BasePoly_eq, pderivV_add]; simp [sq]
  have hpvb_eq : pderivVbar ex41BasePoly = pderivVbar ex41V6Part := by
    rw [ex41BasePoly_eq, pderivVbar_add]; simp [sq]
  have hpv : IsPureRadial (0, 5) (pderivV ex41V6Part) :=
    isPureRadial_ex41V6Part.pderivV (by decide)
  have hpvb : IsPureRadial (0, 5) (pderivVbar ex41V6Part) :=
    isPureRadial_ex41V6Part.pderivVbar (by decide)
  rw [s3_def, hpv_eq, hpvb_eq]
  exact (by simpa using hpv.mul hpv.conjMixed : IsPureRadial (0, 10) _).sub
    (by simpa using hpvb.mul hpvb.conjMixed)

private theorem s3_ex41BasePoly_ne_zero : s3 ex41BasePoly ≠ 0 := fun h ↦ by
  have hev : evalMixed (s3 ex41BasePoly) (mkC2 0 (1 + Complex.I)) = 0 := by simp [h]
  rw [evalMixed_s3_ex41BasePoly_eq_zero_iff] at hev
  rcases hev with hre | him
  · simp at hre
  · simp at him

private theorem conjMixed_ex41Perturb : conjMixed ex41Perturb = -ex41Perturb :=
  evalMixed_eq_iff.mpr fun z ↦ by
    simp [ex41Perturb, map_ofNat]
    ring

private theorem faceFunction_restrictUZero_s3_ex41RepairedPoly (P : WeightVec) :
    faceFunction P (restrictUZero (s3 ex41RepairedPoly)) = s3 ex41BasePoly := by
  have hru : restrictUZero (s3 ex41RepairedPoly) = s3 ex41RepairedPoly := by
    have hno_u : ∀ z : C2, evalMixed (s3 ex41RepairedPoly) (mkC2 0 (z 1)) =
        evalMixed (s3 ex41RepairedPoly) z := by
      intro z
      have hpv : ∀ w : C2, evalMixed (pderivV ex41RepairedPoly) (mkC2 0 (w 1)) =
          evalMixed (pderivV ex41RepairedPoly) w := fun w ↦ by
        simp [ex41RepairedPoly, ex41BasePoly_eq, ex41V6Part, ex41Perturb, pow_succ]
      have hpvb : ∀ w : C2, evalMixed (pderivVbar ex41RepairedPoly) (mkC2 0 (w 1)) =
          evalMixed (pderivVbar ex41RepairedPoly) w := fun w ↦ by
        simp [ex41RepairedPoly, ex41BasePoly_eq, ex41V6Part, ex41Perturb, pow_succ]
      rw [evalMixed_s3, evalMixed_s3, hpv, hpvb]
    exact evalMixed_eq_iff.mpr fun z ↦ by rw [evalMixed_restrictUZero, hno_u]
  rw [hru]
  let crossTerm : MixedPolynomial :=
    pderivV ex41BasePoly * conjMixed (pderivV ex41Perturb) +
      pderivV ex41Perturb * conjMixed (pderivV ex41BasePoly) -
      pderivVbar ex41BasePoly * conjMixed (pderivVbar ex41Perturb) -
      pderivVbar ex41Perturb * conjMixed (pderivVbar ex41BasePoly)
  have hpvb_pert : pderivVbar ex41Perturb = -conjMixed (pderivV ex41Perturb) := by
    have h := congrArg (fun p ↦ conjMixed (pderivV p)) conjMixed_ex41Perturb
    simpa using h
  have hs3_decomp : s3 ex41RepairedPoly = s3 ex41BasePoly - crossTerm :=
    evalMixed_eq_iff.mpr fun z ↦ by
      dsimp only [crossTerm]
      rw [s3_def, s3_def, ex41RepairedPoly, pderivV_sub, pderivVbar_sub, hpvb_pert]
      simp only [conjMixed_sub, conjMixed_neg, conjMixed_conjMixed, evalMixed_sub,
        evalMixed_add, evalMixed_mul, evalMixed_neg, evalMixed_conjMixed]
      ring
  have hpv_base : IsPureRadial (0, 5) (pderivV ex41BasePoly) := by
    have heq : pderivV ex41BasePoly = pderivV ex41V6Part := by
      rw [ex41BasePoly_eq, pderivV_add]; simp [sq]
    rw [heq]; exact isPureRadial_ex41V6Part.pderivV (by decide)
  have hpvb_base : IsPureRadial (0, 5) (pderivVbar ex41BasePoly) := by
    have heq : pderivVbar ex41BasePoly = pderivVbar ex41V6Part := by
      rw [ex41BasePoly_eq, pderivVbar_add]; simp [sq]
    rw [heq]; exact isPureRadial_ex41V6Part.pderivVbar (by decide)
  have hpv_pert : IsPureRadial (0, 7) (pderivV ex41Perturb) :=
    isPureRadial_ex41Perturb.pderivV (by decide)
  have hpvb_pert_rad : IsPureRadial (0, 7) (pderivVbar ex41Perturb) :=
    isPureRadial_ex41Perturb.pderivVbar (by decide)
  have hcross_rad : IsPureRadial (0, 12) crossTerm := by
    have t1 : IsPureRadial (0, 12) (pderivV ex41BasePoly * conjMixed (pderivV ex41Perturb)) := by
      simpa using hpv_base.mul hpv_pert.conjMixed
    have t2 : IsPureRadial (0, 12) (pderivV ex41Perturb * conjMixed (pderivV ex41BasePoly)) := by
      simpa using hpv_pert.mul hpv_base.conjMixed
    have t3 : IsPureRadial (0, 12)
        (pderivVbar ex41BasePoly * conjMixed (pderivVbar ex41Perturb)) := by
      simpa using hpvb_base.mul hpvb_pert_rad.conjMixed
    have t4 : IsPureRadial (0, 12)
        (pderivVbar ex41Perturb * conjMixed (pderivVbar ex41BasePoly)) := by
      simpa using hpvb_pert_rad.mul hpvb_base.conjMixed
    exact ((t1.add t2).sub t3).sub t4
  rw [hs3_decomp, faceFunction_sub_of_lt, isPureRadial_s3_ex41BasePoly.faceFunction_eq P]
  have hdeg_s3 : minRadialDeg P (s3 ex41BasePoly) = ((P.p2 * 10 : ℕ) : WithTop ℕ) := by
    rw [isPureRadial_s3_ex41BasePoly.minRadialDeg_eq s3_ex41BasePoly_ne_zero P, radialWeight_def]
    simp
  have hdeg_cross : ((P.p2 * 12 : ℕ) : WithTop ℕ) ≤ minRadialDeg P crossTerm := by
    simpa [radialWeight_def] using hcross_rad.le_minRadialDeg P
  have hp2 := P.hp2
  rw [hdeg_s3]
  exact lt_of_lt_of_le (by exact_mod_cast (by omega : P.p2 * 10 < P.p2 * 12)) hdeg_cross

private theorem isPND_ex41RepairedPoly : IsPND ex41RepairedPoly := by
  have hs2_rad : IsPureRadial (2, 0) (MvPolynomial.C 4 * (varU * varUbar)) := by
    simpa using (isPureRadial_varU.mul isPureRadial_varUbar).C_mul 4
  rw [isPND_def]
  intro P
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hzT, _, _, hs3, hf⟩
    rw [faceFunction_restrictUZero_s3_ex41RepairedPoly] at hs3
    rw [faceFunction_restrictUZero_ex41RepairedPoly] at hf
    have hz_mk : mkC2 (z 0) (z 1) = z := mkC2_eta z
    rw [← hz_mk] at hs3 hf
    have hv_re_im := (evalMixed_s3_ex41BasePoly_eq_zero_iff (z 0) (z 1)).mp hs3
    have hv_split : z 1 = ((z 1).re : ℂ) + ((z 1).im : ℂ) * Complex.I :=
      (Complex.re_add_im (z 1)).symm
    have hv0 : z 1 = 0 := by
      rcases hv_re_im with hre | him
      · rw [hv_split, hre, Complex.ofReal_zero, zero_add, evalMixed_ex41V6Part_imag, neg_eq_zero,
          pow_eq_zero_iff (by decide : 6 ≠ 0), Complex.ofReal_eq_zero] at hf
        exact Complex.ext hre hf
      · rw [hv_split, him, Complex.ofReal_zero, zero_mul, add_zero, evalMixed_ex41V6Part_real,
          pow_eq_zero_iff (by decide : 6 ≠ 0), Complex.ofReal_eq_zero] at hf
        exact Complex.ext hf him
    exact (mem_torusC2_iff.mp hzT).2 hv0
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hzT, _, hs2, _, _⟩
    rw [restrictVZero_s2_ex41RepairedPoly, hs2_rad.faceFunction_eq P] at hs2
    simp only [evalMixed_mul, evalMixed_C, evalMixed_varU, evalMixed_varUbar, mul_eq_zero] at hs2
    have hz0 := (mem_torusC2_iff.mp hzT).1
    rcases hs2 with h4 | hu0 | hub0
    · norm_num at h4
    · exact hz0 hu0
    · exact hz0 ((map_eq_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mp hub0)
  · rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hzT, _, hs2, _, _⟩
    rw [s2_ex41RepairedPoly, hs2_rad.faceFunction_eq P] at hs2
    simp only [evalMixed_mul, evalMixed_C, evalMixed_varU, evalMixed_varUbar, mul_eq_zero] at hs2
    have hz0 := (mem_torusC2_iff.mp hzT).1
    rcases hs2 with h4 | hu0 | hub0
    · norm_num at h4
    · exact hz0 hu0
    · exact hz0 ((map_eq_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mp hub0)

private theorem not_isSPND_ex41RepairedPoly : ¬ IsSPND ex41RepairedPoly := by
  rw [isSPND_def]
  intro hspnd
  have hu := (hspnd (mkWeightVec 3 1)).1.1
  have hmem : mkC2 1 1 ∈
      {z ∈ torusC2 |
        evalMixed (faceFunction (mkWeightVec 3 1) (restrictUZero (s1 ex41RepairedPoly))) z = 0 ∧
        evalMixed (faceFunction (mkWeightVec 3 1) (restrictUZero (s2 ex41RepairedPoly))) z = 0 ∧
        evalMixed (faceFunction (mkWeightVec 3 1) (restrictUZero (s3 ex41RepairedPoly))) z =
          0} := by
    refine ⟨mkC2_mem_torusC2_iff.mpr ⟨one_ne_zero, one_ne_zero⟩, ?_, ?_, ?_⟩
    · simp [restrictUZero_s1_ex41RepairedPoly]
    · simp [restrictUZero_s2_ex41RepairedPoly]
    · rw [faceFunction_restrictUZero_s3_ex41RepairedPoly, evalMixed_s3_ex41BasePoly_eq_zero_iff]
      exact Or.inr Complex.one_im
  exact Set.eq_empty_iff_forall_notMem.mp hu (mkC2 1 1) hmem

private theorem evalMixed_s3_ex41RepairedPoly_xy (u : ℂ) (x y : ℝ) :
    evalMixed (s3 ex41RepairedPoly) (mkC2 u ((x : ℂ) + (y : ℂ) * Complex.I)) =
      ((-64 * x ^ 2 * y ^ 2 *
            (3 * x ^ 6 + y ^ 2 * ((3 * x ^ 2 - (7 / 6) * y ^ 2) ^ 2 + (59 / 36) * y ^ 4)) +
          (-6 * x ^ 12 + 36 * x ^ 10 * y ^ 2 + 38 * x ^ 8 * y ^ 4 - 168 * x ^ 6 * y ^ 6 -
            282 * x ^ 4 * y ^ 8 - 124 * x ^ 2 * y ^ 10 - 6 * y ^ 12) : ℝ) : ℂ) := by
  have hpv_pert : evalMixed (pderivV ex41Perturb) (mkC2 u ((x : ℂ) + (y : ℂ) * Complex.I)) =
      ((((1 / 2) * x ^ 7 + (9 / 2) * x ^ 5 * y ^ 2 + (15 / 2) * x ^ 3 * y ^ 4 +
            (7 / 2) * x * y ^ 6 : ℝ) : ℂ) +
        (((7 / 2) * x ^ 6 * y + (15 / 2) * x ^ 4 * y ^ 3 + (9 / 2) * x ^ 2 * y ^ 5 +
            (1 / 2) * y ^ 7 : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext <;>
      simp [ex41Perturb, pow_succ, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im] <;>
      ring
  have hpvb_pert : evalMixed (pderivVbar ex41Perturb) (mkC2 u ((x : ℂ) + (y : ℂ) * Complex.I)) =
      (((-(1 / 2) * x ^ 7 - (9 / 2) * x ^ 5 * y ^ 2 - (15 / 2) * x ^ 3 * y ^ 4 -
            (7 / 2) * x * y ^ 6 : ℝ) : ℂ) +
        (((7 / 2) * x ^ 6 * y + (15 / 2) * x ^ 4 * y ^ 3 + (9 / 2) * x ^ 2 * y ^ 5 +
            (1 / 2) * y ^ 7 : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext <;>
      simp [ex41Perturb, pow_succ, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im] <;>
      ring
  have hpv_tot : evalMixed (pderivV ex41RepairedPoly) (mkC2 u ((x : ℂ) + (y : ℂ) * Complex.I)) =
      (((3 * x ^ 5 + 2 * x ^ 3 * y ^ 2 + 7 * x * y ^ 4 -
            ((1 / 2) * x ^ 7 + (9 / 2) * x ^ 5 * y ^ 2 + (15 / 2) * x ^ 3 * y ^ 4 +
              (7 / 2) * x * y ^ 6) : ℝ) : ℂ) +
        ((-9 * x ^ 4 * y - 30 * x ^ 2 * y ^ 3 + 3 * y ^ 5 -
            ((7 / 2) * x ^ 6 * y + (15 / 2) * x ^ 4 * y ^ 3 + (9 / 2) * x ^ 2 * y ^ 5 +
              (1 / 2) * y ^ 7) : ℝ) : ℂ) * Complex.I) := by
    rw [ex41RepairedPoly, pderivV_sub, evalMixed_sub, pderivV_ex41BasePoly_eval_xy, hpv_pert]
    push_cast
    ring
  have hpvb_tot :
      evalMixed (pderivVbar ex41RepairedPoly) (mkC2 u ((x : ℂ) + (y : ℂ) * Complex.I)) =
      (((3 * x ^ 5 + 34 * x ^ 3 * y ^ 2 + 7 * x * y ^ 4 -
            (-(1 / 2) * x ^ 7 - (9 / 2) * x ^ 5 * y ^ 2 - (15 / 2) * x ^ 3 * y ^ 4 -
              (7 / 2) * x * y ^ 6) : ℝ) : ℂ) +
        ((9 * x ^ 4 * y - 2 * x ^ 2 * y ^ 3 - 3 * y ^ 5 -
            ((7 / 2) * x ^ 6 * y + (15 / 2) * x ^ 4 * y ^ 3 + (9 / 2) * x ^ 2 * y ^ 5 +
              (1 / 2) * y ^ 7) : ℝ) : ℂ) * Complex.I) := by
    rw [ex41RepairedPoly, pderivVbar_sub, evalMixed_sub, pderivVbar_ex41BasePoly_eval_xy, hpvb_pert]
    push_cast
    ring
  rw [evalMixed_s3, hpv_tot, hpvb_tot, norm_sq_complex_of_re_im, norm_sq_complex_of_re_im]
  congr 1
  ring

/-- `ex41RepairedPoly` has an isolated singularity at $0 \in \mathbb{C}^2$: specifically,
$B_1(0) \cap \Sigma_{\mathrm{ex41RepairedPoly}} = \{0\}$. -/
theorem hasIsolatedSingularity_ex41RepairedPoly :
    HasIsolatedSingularity ex41RepairedPoly := by
  rw [hasIsolatedSingularity_def]
  have h0_sing : (0 : C2) ∈ singularSet ex41RepairedPoly := by
    rw [mem_singularSet_of_isUSemiholomorphic isUSemiholomorphic_ex41RepairedPoly,
      pderivU_ex41RepairedPoly]
    refine ⟨by simp, ?_⟩
    have h0 : (0 : C2) = mkC2 0 (((0 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) := by simp
    rw [h0, evalMixed_s3_ex41RepairedPoly_xy]
    simp
  refine ⟨h0_sing, Metric.ball (0 : C2) 1, Metric.ball_mem_nhds 0 zero_lt_one, ?_⟩
  ext z
  simp only [Set.mem_inter_iff, Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hnorm, hz_sing⟩
    rw [mem_singularSet_of_isUSemiholomorphic isUSemiholomorphic_ex41RepairedPoly,
      pderivU_ex41RepairedPoly, evalMixed_mul, evalMixed_C, evalMixed_varU] at hz_sing
    have hu0 : z 0 = 0 := (mul_eq_zero.mp hz_sing.1).resolve_left two_ne_zero
    set x : ℝ := (z 1).re
    set y : ℝ := (z 1).im
    have hz_eq : z = mkC2 0 ((x : ℂ) + (y : ℂ) * Complex.I) :=
      ext_C2 (by simp [hu0]) (by simp [x, y, Complex.re_add_im])
    have hxy_le : x ^ 2 + y ^ 2 ≤ 1 := by
      have hsq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
      rw [hz_eq, norm_mkC2_sq, norm_zero, norm_sq_complex_of_re_im] at hsq
      linarith
    have hs3 := hz_sing.2
    rw [hz_eq, evalMixed_s3_ex41RepairedPoly_xy, Complex.ofReal_eq_zero] at hs3
    by_contra hz_ne
    have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
      by_contra h00
      push Not at h00
      apply hz_ne
      rw [hz_eq, h00.1, h00.2]
      simp
    set X : ℝ := x ^ 2
    set Y : ℝ := y ^ 2
    have hX : 0 ≤ X := sq_nonneg x
    have hY : 0 ≤ Y := sq_nonneg y
    have h1_sub : 0 ≤ 1 - X - Y := by linarith
    have hX6Y6_pos : 0 < X ^ 6 + Y ^ 6 := by
      rcases hxy_ne with hx | hy
      · have hx2 : 0 < X := sq_pos_of_ne_zero hx
        have hx6 : 0 < X ^ 6 := pow_pos hx2 6
        linarith [pow_nonneg hY 6]
      · have hy2 : 0 < Y := sq_pos_of_ne_zero hy
        have hy6 : 0 < Y ^ 6 := pow_pos hy2 6
        linarith [pow_nonneg hX 6]
    have hident :
        -64 * x ^ 2 * y ^ 2 *
            (3 * x ^ 6 + y ^ 2 * ((3 * x ^ 2 - (7 / 6) * y ^ 2) ^ 2 + (59 / 36) * y ^ 4)) +
          (-6 * x ^ 12 + 36 * x ^ 10 * y ^ 2 + 38 * x ^ 8 * y ^ 4 - 168 * x ^ 6 * y ^ 6 -
            282 * x ^ 4 * y ^ 8 - 124 * x ^ 2 * y ^ 10 - 6 * y ^ 12) =
        -(6 * (X ^ 6 + Y ^ 6) +
          X ^ 4 * Y * (154 + 38 * (1 - X - Y) + 2 * X) +
          64 * X * Y ^ 2 * ((3 * X - (7 / 6) * Y) ^ 2 + (59 / 36) * Y ^ 2) +
          168 * X ^ 3 * Y ^ 3 + 282 * X ^ 2 * Y ^ 4 + 124 * X * Y ^ 5) := by
      dsimp only [X, Y]
      ring
    rw [hident] at hs3
    have term1 : 0 ≤ X ^ 4 * Y * (154 + 38 * (1 - X - Y) + 2 * X) := by positivity
    have term2 : 0 ≤ 64 * X * Y ^ 2 * ((3 * X - (7 / 6) * Y) ^ 2 + (59 / 36) * Y ^ 2) := by
      positivity
    have term3 : 0 ≤ 168 * X ^ 3 * Y ^ 3 + 282 * X ^ 2 * Y ^ 4 + 124 * X * Y ^ 5 := by
      positivity
    linarith
  · rintro rfl
    exact ⟨by simp, h0_sing⟩

/-- Complete verification of the repaired Section 4, Example 4.1 witness (`ex41RepairedPoly`):
`ex41RepairedPoly` is $u$-semiholomorphic, vanishes with a singularity at $0$, has Newton principal
part `ex41BasePoly`, satisfies `IsIND` and `IsPND`, fails both `IsSIND` and `IsSPND`, and has an
isolated singularity at the origin. -/
theorem ex41RepairedPoly_properties :
    IsUSemiholomorphic ex41RepairedPoly ∧
      evalMixed ex41RepairedPoly 0 = 0 ∧
      (0 : C2) ∈ singularSet ex41RepairedPoly ∧
      newtonPrincipalPart ex41RepairedPoly = ex41BasePoly ∧
      IsIND ex41RepairedPoly ∧
      IsPND ex41RepairedPoly ∧
      ¬ IsSIND ex41RepairedPoly ∧
      ¬ IsSPND ex41RepairedPoly ∧
      HasIsolatedSingularity ex41RepairedPoly := by
  have hnpp : newtonPrincipalPart ex41RepairedPoly = ex41BasePoly := by
    rw [newtonPrincipalPart_eq_of_forall_faceFunction_eq faceFunction_ex41RepairedPoly,
      newtonPrincipalPart_ex41BasePoly]
  obtain ⟨hind_iff, hsind_iff⟩ :=
    isIND_iff_of_forall_faceFunction_eq faceFunction_ex41RepairedPoly
  have hiso := hasIsolatedSingularity_ex41RepairedPoly
  have h0_sing := ((hasIsolatedSingularity_def _).mp hiso).1
  refine ⟨isUSemiholomorphic_ex41RepairedPoly, ?_, h0_sing, hnpp,
    hind_iff.mpr isIND_ex41BasePoly, isPND_ex41RepairedPoly,
    hsind_iff.not.mpr not_isSIND_ex41BasePoly, not_isSPND_ex41RepairedPoly, hiso⟩
  rw [ex41RepairedPoly, evalMixed_sub, ex41BasePoly_eq]
  have h0 : (0 : C2) = mkC2 0 ((0 : ℝ) : ℂ) := by simp
  rw [h0, evalMixed_add, evalMixed_ex41V6Part_real]
  simp [ex41Perturb]

end Papers.arxiv_2306_02905
