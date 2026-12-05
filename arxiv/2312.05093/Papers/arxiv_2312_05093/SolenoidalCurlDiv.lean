module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Homero G. Díaz-Marín, Elifalet
   López-González, Osvaldo Osuna, "Potentials for solenoidal fields using the three-dimensional
   ${\varphi}$-harmonic cyclic algebra", arXiv:2312.05093, https://arxiv.org/abs/2312.05093.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Authors: Homero G. Díaz-Marín, Elifalet López-González, Osvaldo Osuna.
Title: "Potentials for solenoidal fields using the three-dimensional φ-harmonic cyclic algebra",
arXiv:2312.05093 (v1), https://arxiv.org/abs/2312.05093.
Copyright © 2023 Homero G. Díaz-Marín, Elifalet López-González, Osvaldo Osuna.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties of any kind (see Section 5, Disclaimer of Warranties, of CC BY 4.0).
Adaptation notice: This Lean 4 formalization is an AI-generated mathematical adaptation of the
source preprint; changes were made to express definitions, statements, and proofs in Lean 4.
Non-endorsement notice: Nothing in this adaptation constitutes or implies endorsement by the
original authors or licensors.
-/

public import Papers.arxiv_2312_05093.PhiHarmonicAlgebra

/-!
# Solenoidal and Lamellar Vector Fields from the Cyclic Algebra

Formalization of Theorem 3.1, Remark 3.1, Example 3.1, and
the linear first integrals $H(x,y,z) = x + y + z$ and $H_1(x,y,z) = x - y + z$ from Section 3
(`\label{s4}`, lines 1473–1583) of *Potentials for solenoidal fields using the three-dimensional
$\varphi$-harmonic cyclic algebra* (`arXiv:2312.05093v1`) by Homero G. Díaz-Marín, Elifalet
López-González, and Osvaldo Osuna.

## Main declarations

- `Papers.arxiv_2312_05093.lamellarFieldOfCyclic`: the $V(\Pi)$-valued Euclidean vector field
  $\mathbf{V}(q) = V(\mathbf{F}(q))$.
- `Papers.arxiv_2312_05093.cyclicCR4_curl_relations`,
  `Papers.arxiv_2312_05093.curl3D_lamellarFieldOfCyclic_eq_zero`,
  `Papers.arxiv_2312_05093.divergence_lamellarFieldOfCyclic_eq_zero`,
  `Papers.arxiv_2312_05093.solenoidal_lamellar_and_harmonic_of_cyclicHarmonic`,
  `Papers.arxiv_2312_05093.isSolenoidalLamellarOn_lamellarFieldOfCyclic`: Theorem 3.1.
- `Papers.arxiv_2312_05093.exists_preTwistedDiff_not_preTwistedDiff_lamellarMap`,
  `Papers.arxiv_2312_05093.lamellarFieldOfCyclic_tangentialComp`,
  `Papers.arxiv_2312_05093.harmonicOnNhd_poincarePotential_lamellarFieldOfCyclic`,
  `Papers.arxiv_2312_05093.directionalDeriv_normalVPlane_poincarePotential_eq_zero`: Remark 3.1.
- `Papers.arxiv_2312_05093.cyclicQuadLamellarExample`,
  `Papers.arxiv_2312_05093.laplacian_cyclicQuadLamellarExample_eq_zero`,
  `Papers.arxiv_2312_05093.isSolenoidalLamellarOn_cyclicQuadLamellarExample`: Example 3.1.
- `Papers.arxiv_2312_05093.nodalFirstIntegral`,
  `Papers.arxiv_2312_05093.lamellarFirstIntegral`,
  `Papers.arxiv_2312_05093.directionalDeriv_nodalFirstIntegral_eq_zero`,
  `Papers.arxiv_2312_05093.directionalDeriv_lamellarFirstIntegral_eq_zero`.

## Source correspondence & errata

- `main.tex` (`arXiv:2312.05093v1`): Theorem 3.1,
  `\eqref{eq:VF}`, Remark 3.1, Example 3.1, and first integrals (lines
  1473–1583).
- **Erratum in Example 3.1 (`main.tex`, lines 1559 and 1561)**: line 1559 repeats $F^3 - F^2$ in
  the $e_2$-component of $\mathbf{V}$ instead of $F^3 - F^1 = [(x-z)^2 - 2(x+y)(y+z)] -
  [(x+y)^2 + 2(x-z)(y+z)]$, and line 1561 prints $(y-z)$ instead of $(y+z)$ in the $e_3$-component
  (`erratum_example31_V2_V3_counterexample`).
-/

public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory Module PaperLib Submodule Topology
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2312_05093

/-! ### 1. The Lamellar Image Field $\mathbf{V} = V(\mathbf{F})$ and Theorem 3.1 -/

/-- Euclidean vector field $\mathbf{V}(q) = V(\mathbf{F}(q)) = (F^3 - F^2) e_1 + (F^3 - F^1) e_2 +
(F^2 - F^1) e_3$ associated with $\mathbf{F} : \mathbb{R}^3 \to \mathbb{A}$ (Theorem 3.1). -/
def lamellarFieldOfCyclic (F : Euclid3 → CyclicAlg3D) (q : Euclid3) : Euclid3 :=
  (lamellarMap (F q)).toEuclid

theorem lamellarFieldOfCyclic_def (F : Euclid3 → CyclicAlg3D) (q : Euclid3) :
    lamellarFieldOfCyclic F q = (lamellarMap (F q)).toEuclid := by
  rw [lamellarFieldOfCyclic]

@[simp, grind =]
theorem lamellarFieldOfCyclic_apply_zero (F : Euclid3 → CyclicAlg3D) (q : Euclid3) :
    lamellarFieldOfCyclic F q 0 = coord 2 (F q) - coord 1 (F q) :=
  coord_zero_lamellarMap (F q)

@[simp, grind =]
theorem lamellarFieldOfCyclic_apply_one (F : Euclid3 → CyclicAlg3D) (q : Euclid3) :
    lamellarFieldOfCyclic F q 1 = coord 2 (F q) - coord 0 (F q) :=
  coord_one_lamellarMap (F q)

@[simp, grind =]
theorem lamellarFieldOfCyclic_apply_two (F : Euclid3 → CyclicAlg3D) (q : Euclid3) :
    lamellarFieldOfCyclic F q 2 = coord 1 (F q) - coord 0 (F q) :=
  coord_two_lamellarMap (F q)

theorem lamellarMap_mem_map_nodalPlane (F : Euclid3 → CyclicAlg3D) (q : Euclid3) :
    lamellarMap (F q) ∈ nodalPlane.map lamellarMap := by
  rw [map_nodalPlane_lamellarMap_eq_range]
  exact LinearMap.mem_range_self lamellarMap (F q)

private def lamellarCLM : CyclicAlg3D →L[ℝ] Euclid3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ (lamellarMap u).toEuclid
      map_add' := fun u v ↦ by simp [map_add]
      map_smul' := fun c u ↦ by simp [map_smul] }

private lemma lamellarFieldOfCyclic_eq_comp (F : Euclid3 → CyclicAlg3D) :
    lamellarFieldOfCyclic F = fun p ↦ lamellarCLM (F p) := rfl

theorem differentiableAt_lamellarFieldOfCyclic {F : Euclid3 → CyclicAlg3D} {q : Euclid3}
    (hF : DifferentiableAt ℝ F q) :
    DifferentiableAt ℝ (lamellarFieldOfCyclic F) q :=
  (lamellarCLM.hasFDerivAt.comp q hF.hasFDerivAt).differentiableAt

theorem contDiffAt_lamellarFieldOfCyclic {n : WithTop ℕ∞} {F : Euclid3 → CyclicAlg3D}
    {q : Euclid3} (hF : ContDiffAt ℝ n F q) :
    ContDiffAt ℝ n (lamellarFieldOfCyclic F) q :=
  lamellarCLM.contDiff.contDiffAt.comp q hF

private lemma partialDeriv_lamellarFieldOfCyclic_coords {F : Euclid3 → CyclicAlg3D} {q : Euclid3}
    (hF : DifferentiableAt ℝ F q) (j : Fin 3) :
    Curvilinear.partialDeriv j (fun p ↦ lamellarFieldOfCyclic F p 0) q =
      coord 2 (vecPartialDeriv j F q) - coord 1 (vecPartialDeriv j F q) ∧
    Curvilinear.partialDeriv j (fun p ↦ lamellarFieldOfCyclic F p 1) q =
      coord 2 (vecPartialDeriv j F q) - coord 0 (vecPartialDeriv j F q) ∧
    Curvilinear.partialDeriv j (fun p ↦ lamellarFieldOfCyclic F p 2) q =
      coord 1 (vecPartialDeriv j F q) - coord 0 (vecPartialDeriv j F q) := by
  have hV := differentiableAt_lamellarFieldOfCyclic hF
  have hp0 := vecPartialDeriv_euclid3_apply hV j 0
  have hp1 := vecPartialDeriv_euclid3_apply hV j 1
  have hp2 := vecPartialDeriv_euclid3_apply hV j 2
  have hcomp : vecPartialDeriv j (lamellarFieldOfCyclic F) q =
      lamellarCLM (vecPartialDeriv j F q) :=
    vecPartialDeriv_clm_comp lamellarCLM hF j
  rw [hcomp] at hp0 hp1 hp2
  refine ⟨?_, ?_, ?_⟩
  · exact hp0.symm.trans (coord_zero_lamellarMap (vecPartialDeriv j F q))
  · exact hp1.symm.trans (coord_one_lamellarMap (vecPartialDeriv j F q))
  · exact hp2.symm.trans (coord_two_lamellarMap (vecPartialDeriv j F q))

/-- Curl identities `\eqref{eq:VF}` (line 1493) deduced from the 4-equation cyclic CR relations
`\eqref{eq:system2}`: $F^2_x - F^1_x = F^3_z - F^2_z$, $F^2_y - F^1_y = F^3_z - F^1_z$, and
$F^3_x - F^1_x = F^3_y - F^2_y$. -/
theorem cyclicCR4_curl_relations {F : Euclid3 → CyclicAlg3D} {q : Euclid3}
    (hcr : SatisfiesCyclicCR4 F q) :
    coord 1 (vecPartialDeriv 0 F q) - coord 0 (vecPartialDeriv 0 F q) =
      coord 2 (vecPartialDeriv 2 F q) - coord 1 (vecPartialDeriv 2 F q) ∧
    coord 1 (vecPartialDeriv 1 F q) - coord 0 (vecPartialDeriv 1 F q) =
      coord 2 (vecPartialDeriv 2 F q) - coord 0 (vecPartialDeriv 2 F q) ∧
    coord 2 (vecPartialDeriv 0 F q) - coord 0 (vecPartialDeriv 0 F q) =
      coord 2 (vecPartialDeriv 1 F q) - coord 1 (vecPartialDeriv 1 F q) := by
  rw [satisfiesCyclicCR4_iff] at hcr
  rcases hcr with ⟨e1, e2, e3, e4⟩
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Irrotationality $\mathrm{curl}\,\mathbf{V}(q) = \mathbf{0}$ for $\mathbf{V} = V(\mathbf{F})$
whenever $\mathbf{F}$ satisfies `SatisfiesCyclicCR4 F q` (Theorem 3.1, lines 1506–1517). -/
theorem curl3D_lamellarFieldOfCyclic_eq_zero {F : Euclid3 → CyclicAlg3D} {q : Euclid3}
    (hF : DifferentiableAt ℝ F q) (hcr : SatisfiesCyclicCR4 F q) :
    curl3D (lamellarFieldOfCyclic F) q = 0 := by
  obtain ⟨hc1, hc2, hc3⟩ := cyclicCR4_curl_relations hcr
  obtain ⟨hp00, hp01, hp02⟩ := partialDeriv_lamellarFieldOfCyclic_coords hF 0
  obtain ⟨hp10, hp11, hp12⟩ := partialDeriv_lamellarFieldOfCyclic_coords hF 1
  obtain ⟨hp20, hp21, hp22⟩ := partialDeriv_lamellarFieldOfCyclic_coords hF 2
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.zero_apply, curl3D_apply_zero, hp12, hp21]
    linarith
  · simp only [Fin.mk_one, PiLp.zero_apply, curl3D_apply_one, hp20, hp02]
    linarith
  · simp only [Fin.reduceFinMk, PiLp.zero_apply, curl3D_apply_two, hp01, hp10]
    linarith

/-- Incompressibility $\mathrm{div}\,\mathbf{V}(q) = 0$ for $\mathbf{V} = V(\mathbf{F})$ whenever
$\mathbf{F}$ satisfies `SatisfiesCyclicCR4 F q`, following the paper's identity
$2\,\mathrm{div}\,\mathbf{V} = -\mathrm{div}\,\mathbf{V}$ (Theorem 3.1, lines 1517–1545). -/
theorem divergence_lamellarFieldOfCyclic_eq_zero {F : Euclid3 → CyclicAlg3D} {q : Euclid3}
    (hF : DifferentiableAt ℝ F q) (hcr : SatisfiesCyclicCR4 F q) :
    Curvilinear.divergence (fun i p ↦ lamellarFieldOfCyclic F p i) q = 0 := by
  rw [satisfiesCyclicCR4_iff] at hcr
  rcases hcr with ⟨e1, e2, e3, e4⟩
  obtain ⟨hp00, _, _⟩ := partialDeriv_lamellarFieldOfCyclic_coords hF 0
  obtain ⟨_, hp11, _⟩ := partialDeriv_lamellarFieldOfCyclic_coords hF 1
  obtain ⟨_, _, hp22⟩ := partialDeriv_lamellarFieldOfCyclic_coords hF 2
  rw [Curvilinear.divergence_def, Fin.sum_univ_three]
  dsimp only
  rw [hp00, hp11, hp22]
  linarith

/-- **Theorem 3.1 (`\label{teo:1}`, lines 1473–1545)**: under the hypotheses of Theorem 2.1, the
vector field $\mathbf{V} = V(\mathbf{F}) \in V(\Pi)$ satisfies
$\mathrm{div}\,\mathbf{V} = 0$, $\mathrm{curl}\,\mathbf{V} = \mathbf{0}$, and
$\Delta\mathbf{V} = \mathbf{0}$. -/
theorem solenoidal_lamellar_and_harmonic_of_cyclicHarmonic (k : CyclicAlg3D)
    {F F' : Euclid3 → CyclicAlg3D} {F'' : CyclicAlg3D} {U : Set Euclid3} {q : Euclid3}
    (hU : IsOpen U) (hq : q ∈ U) (hF2 : ContDiffAt ℝ 2 F q)
    (hF' : HasPreTwistedDerivOn (cyclicHarmonicMap k) F F' U)
    (hF'' : HasPreTwistedDerivAt (cyclicHarmonicMap k) F' F'' q) :
    lamellarMap (F q) ∈ nodalPlane.map lamellarMap ∧
      Curvilinear.divergence (fun i p ↦ lamellarFieldOfCyclic F p i) q = 0 ∧
      curl3D (lamellarFieldOfCyclic F) q = 0 ∧
      Laplacian.laplacian (lamellarFieldOfCyclic F) q = 0 := by
  have hFq := (hasPreTwistedDerivOn_iff _ _ _ _).mp hF' q hq
  have hFq_diff : DifferentiableAt ℝ F q := ((hasPreTwistedDerivAt_iff _ _ _ _).mp hFq).2.1
  have hcr : SatisfiesCyclicCR4 F q :=
    ((exists_hasPreTwistedDerivAt_cyclicHarmonic_iff k hFq_diff).mp ⟨F' q, hFq⟩).1
  have hlapF : Laplacian.laplacian F q = 0 :=
    (laplacian_eq_zero_of_cyclicHarmonic k hU hq hF2 hF' hF'').1
  refine ⟨lamellarMap_mem_map_nodalPlane F q,
    divergence_lamellarFieldOfCyclic_eq_zero hFq_diff hcr,
    curl3D_lamellarFieldOfCyclic_eq_zero hFq_diff hcr, ?_⟩
  rw [lamellarFieldOfCyclic_eq_comp]
  exact (hF2.laplacian_CLM_comp_left (l := lamellarCLM)).trans
    ((congrArg lamellarCLM hlapF).trans (map_zero lamellarCLM))

/-- Open-set formulation of Theorem 3.1: every twice $\varphi\mathbb{A}$-differentiable vector
field $\mathbf{F}$ on an open set $U$ yields a solenoidal and lamellar field
$\mathbf{V} = V(\mathbf{F})$ on $U$. -/
theorem isSolenoidalLamellarOn_lamellarFieldOfCyclic (k : CyclicAlg3D)
    {F F' : Euclid3 → CyclicAlg3D} {U : Set Euclid3}
    (hF' : HasPreTwistedDerivOn (cyclicHarmonicMap k) F F' U) :
    IsSolenoidalLamellarOn (lamellarFieldOfCyclic F) U := by
  rw [isSolenoidalLamellarOn_iff]
  refine ⟨fun q hq ↦ (differentiableAt_lamellarFieldOfCyclic
      ((hasPreTwistedDerivAt_iff _ _ _ _).mp
        ((hasPreTwistedDerivOn_iff _ _ _ _).mp hF' q hq)).2.1).differentiableWithinAt,
    fun q hq ↦ ?_⟩
  have hFq := (hasPreTwistedDerivOn_iff _ _ _ _).mp hF' q hq
  have hFq_diff : DifferentiableAt ℝ F q := ((hasPreTwistedDerivAt_iff _ _ _ _).mp hFq).2.1
  have hcr : SatisfiesCyclicCR4 F q :=
    ((exists_hasPreTwistedDerivAt_cyclicHarmonic_iff k hFq_diff).mp ⟨F' q, hFq⟩).1
  exact ⟨divergence_lamellarFieldOfCyclic_eq_zero hFq_diff hcr,
    curl3D_lamellarFieldOfCyclic_eq_zero hFq_diff hcr⟩

/-! ### 2. Remark 3.1 and Harmonic Scalar Potential on $V(\Pi)$ -/

private lemma hasPreTwistedDerivOn_cyclicQuadExample :
    HasPreTwistedDerivOn (cyclicHarmonicMap 0) cyclicQuadExample
      (fun p ↦ (2 : ℝ) • cyclicHarmonicMap 0 p) Set.univ := by
  rw [hasPreTwistedDerivOn_iff]
  intro p _
  have hpow : HasPreTwistedDerivAt (cyclicHarmonicMap 0)
      (fun r ↦ cyclicHarmonicMap 0 r ^ 2)
      (((2 : ℕ) : CyclicAlg3D) * cyclicHarmonicMap 0 p ^ (2 - 1)) p := by
    have hfun : cyclicHarmonicMap 0 = affineVecField cyclicHarmonicMat 0 :=
      funext (cyclicHarmonicMap_def 0)
    rw [hfun]
    exact hasPreTwistedDerivAt_pow_self
      (differentiableAt_affineVecField cyclicHarmonicMat 0 p) 2
  have h2 := (hasPreTwistedDerivAt_iff _ _ _ _).mp hpow
  refine (hasPreTwistedDerivAt_iff _ _ _ _).mpr ⟨h2.1, ?_, fun v ↦ ?_⟩
  · have hsq : cyclicQuadExample = fun r ↦ cyclicHarmonicMap 0 r ^ 2 :=
      funext cyclicQuadExample_def
    rw [hsq]
    exact h2.2.1
  · have hsq : cyclicQuadExample = fun r ↦ cyclicHarmonicMap 0 r ^ 2 :=
      funext cyclicQuadExample_def
    rw [hsq, h2.2.2 v]
    simp only [two_smul, add_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    rw [two_mul, add_mul]

/-- **Remark 3.1(1) (`\label{rmk:22}`, line 1548)**: $\mathbf{V} = V(\mathbf{F})$ is no longer
$\varphi\mathbb{A}$-differentiable in general; for the quadratic $\varphi\mathbb{A}$-polynomial
$\mathbf{F}(q) = \varphi(q)^2$ (`cyclicQuadExample`), $q \mapsto V(\mathbf{F}(q))$ is not
$\varphi\mathbb{A}$-differentiable on $\mathbb{R}^3$ (for instance at $q_0 = (0, 1, 0)$). -/
theorem exists_preTwistedDiff_not_preTwistedDiff_lamellarMap :
    ∃ (F F' : Euclid3 → CyclicAlg3D),
      HasPreTwistedDerivOn (cyclicHarmonicMap 0) F F' Set.univ ∧
      ¬∃ G' : Euclid3 → CyclicAlg3D,
        HasPreTwistedDerivOn (cyclicHarmonicMap 0) (fun q ↦ lamellarMap (F q)) G' Set.univ := by
  refine ⟨cyclicQuadExample, fun p ↦ (2 : ℝ) • cyclicHarmonicMap 0 p,
    hasPreTwistedDerivOn_cyclicQuadExample, ?_⟩
  let q₀ : Euclid3 := WithLp.toLp 2 ![0, 1, 0]
  rintro ⟨G', hG'on⟩
  have hG' := (hasPreTwistedDerivOn_iff _ _ _ _).mp hG'on q₀ (Set.mem_univ q₀)
  have hG'_diff : DifferentiableAt ℝ (fun q ↦ lamellarMap (cyclicQuadExample q)) q₀ :=
    ((hasPreTwistedDerivAt_iff _ _ _ _).mp hG').2.1
  have hmem := ((exists_hasPreTwistedDerivAt_cyclicHarmonic_iff 0 hG'_diff).mp ⟨G' q₀, hG'⟩).2.1
  have hsum_zero : coord 0 (vecPartialDeriv 0 (fun p ↦ lamellarMap (cyclicQuadExample p)) q₀) +
      coord 1 (vecPartialDeriv 0 (fun p ↦ lamellarMap (cyclicQuadExample p)) q₀) +
      coord 2 (vecPartialDeriv 0 (fun p ↦ lamellarMap (cyclicQuadExample p)) q₀) = 0 :=
    (mem_nodalPlane_iff _).mp hmem
  let sumCLM : CyclicAlg3D →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ coord 0 u + coord 1 u + coord 2 u
        map_add' := fun u v ↦ by simp; ring
        map_smul' := fun c u ↦ by simp; ring }
  have hp : ∀ j : Fin 3, HasFDerivAt (fun p : Euclid3 ↦ p j)
      (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ) q₀ :=
    fun j ↦ (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).hasFDerivAt
  have hsum_deriv := (((((hp 0).sub (hp 2)).mul ((hp 0).sub (hp 2))).sub
      ((((hp 0).add (hp 1)).mul ((hp 1).add (hp 2))).const_mul (2 : ℝ))).sub
    ((((hp 0).add (hp 1)).mul ((hp 0).add (hp 1))).add
      ((((hp 0).sub (hp 2)).mul ((hp 1).add (hp 2))).const_mul (2 : ℝ)))).const_mul (2 : ℝ)
  have hsum_deriv' := hsum_deriv.congr_of_eventuallyEq
    (f₁ := ⇑sumCLM ∘ fun p ↦ lamellarMap (cyclicQuadExample p))
    (Filter.Eventually.of_forall fun p ↦ by
      simp only [Function.comp_apply, sumCLM, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, coord_zero_lamellarMap, coord_one_lamellarMap,
        coord_two_lamellarMap, coord_zero_cyclicQuadExample, coord_one_cyclicQuadExample,
        coord_two_cyclicQuadExample, Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
      ring)
  have hd_clm := (sumCLM.hasFDerivAt.comp q₀ hG'_diff.hasFDerivAt).fderiv
  have h0_clm := congrArg (· (EuclideanSpace.single 0 (1 : ℝ))) hd_clm
  have h0_val := congrArg (· (EuclideanSpace.single 0 (1 : ℝ))) hsum_deriv'.fderiv
  have hval : coord 0 (vecPartialDeriv 0 (fun p ↦ lamellarMap (cyclicQuadExample p)) q₀) +
      coord 1 (vecPartialDeriv 0 (fun p ↦ lamellarMap (cyclicQuadExample p)) q₀) +
      coord 2 (vecPartialDeriv 0 (fun p ↦ lamellarMap (cyclicQuadExample p)) q₀) = -12 := by
    rw [vecPartialDeriv_eq_fderiv]
    change (sumCLM ∘SL fderiv ℝ (fun p ↦ lamellarMap (cyclicQuadExample p)) q₀)
      (EuclideanSpace.single 0 1) = -12
    rw [← h0_clm, h0_val]
    simp [q₀]
    norm_num
  linarith

/-- **Remark 3.1(2)**: $\mathbf{V} = V(\mathbf{F}) = V(\mathbf{F}^\top)$
depends solely on the $\Pi$-parallel tangential projection $\mathbf{F}^\top$. -/
theorem lamellarFieldOfCyclic_tangentialComp (F : Euclid3 → CyclicAlg3D) :
    lamellarFieldOfCyclic (fun p ↦ tangentialComp (F p)) = lamellarFieldOfCyclic F :=
  funext fun p ↦ by simp [lamellarFieldOfCyclic, lamellarMap_tangentialComp]

/-- **Remark 3.1(3)**: on a convex open domain $U \subseteq \mathbb{R}^3$
anchored at $q_0 \in U$, if $\mathbf{F}$ is $C^2$ and $\varphi\mathbb{A}$-differentiable on $U$,
then $\mathbf{V} = V(\mathbf{F})$ is the gradient of the harmonic scalar potential
$\Phi = \mathrm{poincarePotential}\;\mathbf{V}\;q_0$. -/
theorem harmonicOnNhd_poincarePotential_lamellarFieldOfCyclic (k : CyclicAlg3D)
    {F F' : Euclid3 → CyclicAlg3D} {U : Set Euclid3}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {q₀ : Euclid3} (hq₀ : q₀ ∈ U)
    (hF2 : ContDiffOn ℝ 2 F U) (hF' : HasPreTwistedDerivOn (cyclicHarmonicMap k) F F' U) :
    (∀ q ∈ U,
      grad3D (poincarePotential (lamellarFieldOfCyclic F) q₀) q = lamellarFieldOfCyclic F q) ∧
    InnerProductSpace.HarmonicOnNhd (poincarePotential (lamellarFieldOfCyclic F) q₀) U := by
  have hV2 : ContDiffOn ℝ 2 (lamellarFieldOfCyclic F) U := fun q hq ↦
    (contDiffAt_lamellarFieldOfCyclic
      ((hF2 q hq).contDiffAt (hU_open.mem_nhds hq))).contDiffWithinAt
  have hsol := (isSolenoidalLamellarOn_iff _ _).mp
    (isSolenoidalLamellarOn_lamellarFieldOfCyclic k hF')
  exact ⟨fun q hq ↦ grad3D_poincarePotential hU_open hU_conv hq₀ (hV2.of_le (by norm_num))
      (fun p hp ↦ (hsol.2 p hp).2) hq,
    harmonicOnNhd_poincarePotential hU_open hU_conv hq₀ hV2
      (fun p hp ↦ (hsol.2 p hp).1) (fun p hp ↦ (hsol.2 p hp).2)⟩

/-- **Remark 3.1(4)**: because $\mathbf{V} \in V(\Pi) =
(e_1 - e_2 + e_3)^\perp$, its scalar potential $\Phi$ has vanishing directional derivative along
the normal $e_1 - e_2 + e_3$ to $V(\Pi)$, i.e. $\Phi$ varies only along $V(\Pi)$ and is harmonic
along $V(\Pi)$. -/
theorem directionalDeriv_normalVPlane_poincarePotential_eq_zero (k : CyclicAlg3D)
    {F F' : Euclid3 → CyclicAlg3D} {U : Set Euclid3}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {q₀ : Euclid3} (hq₀ : q₀ ∈ U)
    (hF2 : ContDiffOn ℝ 2 F U) (hF' : HasPreTwistedDerivOn (cyclicHarmonicMap k) F F' U)
    {q : Euclid3} (hq : q ∈ U) :
    directionalDeriv (e1 - e2 + e3).toEuclid
      (poincarePotential (lamellarFieldOfCyclic F) q₀) q = 0 := by
  obtain ⟨hgrad, hharm⟩ := harmonicOnNhd_poincarePotential_lamellarFieldOfCyclic k hU_open
    hU_conv hq₀ hF2 hF'
  rw [directionalDeriv_def,
    ← inner_grad3D_eq_fderiv_of_contDiffAt ((hharm q hq).1.of_le (by norm_num))]
  rw [hgrad q hq, lamellarFieldOfCyclic_def, inner_toEuclid]
  have horth : lamellarMap (F q) ∈ (Submodule.span ℝ {e1 - e2 + e3})ᗮ := by
    rw [← map_nodalPlane_lamellarMap_eq_orthogonal]
    exact lamellarMap_mem_map_nodalPlane F q
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp horth
where
  inner_grad3D_eq_fderiv_of_contDiffAt {Φ : Euclid3 → ℝ} {q : Euclid3}
      (_ : ContDiffAt ℝ 1 Φ q) (v : Euclid3) :
      inner ℝ (grad3D Φ q) v = fderiv ℝ Φ q v := by
    rw [fderiv_apply_eq_sum_vecPartialDeriv, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_three]
    simp only [star_trivial, grad3D_apply, vecPartialDeriv_real_eq_partialDeriv, Fin.sum_univ_three]
    ring

/-! ### 3. Example 3.1 and Linear First Integrals (`main.tex`, lines 1552–1583) -/

/-- **Example 3.1 (lines 1552–1578)**: the lamellar vector field $\mathbf{V} = V(\varphi^2)$
associated with the quadratic $\varphi\mathbb{A}$-polynomial $\mathbf{F}(q) = \varphi(q)^2$. -/
def cyclicQuadLamellarExample (q : Euclid3) : CyclicAlg3D :=
  lamellarMap (cyclicQuadExample q)

theorem cyclicQuadLamellarExample_def (q : Euclid3) :
    cyclicQuadLamellarExample q = lamellarMap (cyclicQuadExample q) := by
  rw [cyclicQuadLamellarExample]

@[simp, grind =]
theorem coord_zero_cyclicQuadLamellarExample (q : Euclid3) :
    coord 0 (cyclicQuadLamellarExample q) =
      ((q 0 - q 2) ^ 2 - 2 * (q 0 + q 1) * (q 1 + q 2)) -
      ((q 1 + q 2) ^ 2 - 2 * (q 0 + q 1) * (q 0 - q 2)) := by
  simp [cyclicQuadLamellarExample]

@[simp, grind =]
theorem coord_one_cyclicQuadLamellarExample (q : Euclid3) :
    coord 1 (cyclicQuadLamellarExample q) =
      ((q 0 - q 2) ^ 2 - 2 * (q 0 + q 1) * (q 1 + q 2)) -
      ((q 0 + q 1) ^ 2 + 2 * (q 0 - q 2) * (q 1 + q 2)) := by
  simp [cyclicQuadLamellarExample]

@[simp, grind =]
theorem coord_two_cyclicQuadLamellarExample (q : Euclid3) :
    coord 2 (cyclicQuadLamellarExample q) =
      ((q 1 + q 2) ^ 2 - 2 * (q 0 + q 1) * (q 0 - q 2)) -
      ((q 0 + q 1) ^ 2 + 2 * (q 0 - q 2) * (q 1 + q 2)) := by
  simp [cyclicQuadLamellarExample]

theorem laplacian_cyclicQuadLamellarExample_eq_zero (q : Euclid3) :
    Laplacian.laplacian cyclicQuadLamellarExample q = 0 ∧
      ∀ i : Fin 3, Laplacian.laplacian (fun p ↦ coord i (cyclicQuadLamellarExample p)) q = 0 := by
  have hF'' : HasPreTwistedDerivAt (cyclicHarmonicMap 0)
      (fun p ↦ (2 : ℝ) • cyclicHarmonicMap 0 p) ((2 : ℝ) • (1 : CyclicAlg3D)) q := by
    have hfun : cyclicHarmonicMap 0 = affineVecField cyclicHarmonicMat 0 :=
      funext (cyclicHarmonicMap_def 0)
    rw [hfun]
    exact (hasPreTwistedDerivAt_self
      (differentiableAt_affineVecField cyclicHarmonicMat 0 q)).const_smul 2
  have hp : ∀ j : Fin 3, ContDiff ℝ 2 (fun p : Euclid3 ↦ p j) :=
    fun j ↦ (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).contDiff
  have hc0 : ContDiff ℝ 2 (fun p ↦ coord 0 (cyclicQuadExample p)) := by
    have heq : (fun p ↦ coord 0 (cyclicQuadExample p)) =
        fun p ↦ (p 0 + p 1) ^ 2 + (2 : ℝ) * ((p 0 - p 2) * (p 1 + p 2)) :=
      funext fun p ↦ by simp [mul_assoc]
    rw [heq]
    exact (((hp 0).add (hp 1)).pow 2).add
      ((((hp 0).sub (hp 2)).mul ((hp 1).add (hp 2))).const_smul (2 : ℝ))
  have hc1 : ContDiff ℝ 2 (fun p ↦ coord 1 (cyclicQuadExample p)) := by
    have heq : (fun p ↦ coord 1 (cyclicQuadExample p)) =
        fun p ↦ (p 1 + p 2) ^ 2 - (2 : ℝ) * ((p 0 + p 1) * (p 0 - p 2)) :=
      funext fun p ↦ by simp [mul_assoc]
    rw [heq]
    exact (((hp 1).add (hp 2)).pow 2).sub
      ((((hp 0).add (hp 1)).mul ((hp 0).sub (hp 2))).const_smul (2 : ℝ))
  have hc2 : ContDiff ℝ 2 (fun p ↦ coord 2 (cyclicQuadExample p)) := by
    have heq : (fun p ↦ coord 2 (cyclicQuadExample p)) =
        fun p ↦ (p 0 - p 2) ^ 2 - (2 : ℝ) * ((p 0 + p 1) * (p 1 + p 2)) :=
      funext fun p ↦ by simp [mul_assoc]
    rw [heq]
    exact (((hp 0).sub (hp 2)).pow 2).sub
      ((((hp 0).add (hp 1)).mul ((hp 1).add (hp 2))).const_smul (2 : ℝ))
  have hF2 : ContDiff ℝ 2 cyclicQuadExample := by
    have hdecomp : cyclicQuadExample = fun p ↦
        coord 0 (cyclicQuadExample p) • e1 + coord 1 (cyclicQuadExample p) • e2 +
          coord 2 (cyclicQuadExample p) • e3 := funext fun p ↦
      ext_coord fun i ↦ by fin_cases i <;> simp
    rw [hdecomp]
    exact ((hc0.smul contDiff_const).add (hc1.smul contDiff_const)).add (hc2.smul contDiff_const)
  have hVlap := (solenoidal_lamellar_and_harmonic_of_cyclicHarmonic 0 isOpen_univ
    (Set.mem_univ q) hF2.contDiffAt hasPreTwistedDerivOn_cyclicQuadExample hF'').2.2.2
  have hV2 : ContDiffAt ℝ 2 (lamellarFieldOfCyclic cyclicQuadExample) q :=
    contDiffAt_lamellarFieldOfCyclic hF2.contDiffAt
  let ofEuclidCLM : Euclid3 →L[ℝ] CyclicAlg3D :=
    LinearMap.toContinuousLinearMap
      { toFun := ThreeDimCommAlg.ofEuclid
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hV_eq : cyclicQuadLamellarExample =
      fun p ↦ ofEuclidCLM (lamellarFieldOfCyclic cyclicQuadExample p) :=
    funext fun p ↦ by
      rw [cyclicQuadLamellarExample_def, lamellarFieldOfCyclic_def]
      rfl
  refine ⟨?_, fun i ↦ ?_⟩
  · have hlap_ofEuclid : Laplacian.laplacian cyclicQuadLamellarExample q =
        ofEuclidCLM (Laplacian.laplacian (lamellarFieldOfCyclic cyclicQuadExample) q) := by
      rw [hV_eq]
      exact hV2.laplacian_CLM_comp_left (l := ofEuclidCLM)
    rw [hlap_ofEuclid, hVlap, map_zero]
  · change Laplacian.laplacian (fun p ↦ (lamellarFieldOfCyclic cyclicQuadExample p).ofLp i) q = 0
    exact (laplacian_euclid3_apply hV2 i).symm.trans
      ((congrArg (fun u : Euclid3 ↦ u i) hVlap).trans rfl)

theorem isSolenoidalLamellarOn_cyclicQuadLamellarExample :
    IsSolenoidalLamellarOn (fun p ↦ (cyclicQuadLamellarExample p).toEuclid) Set.univ :=
  isSolenoidalLamellarOn_lamellarFieldOfCyclic 0 hasPreTwistedDerivOn_cyclicQuadExample

/-- **Erratum 7 counterexample (Example 3.1, lines 1559 and 1561)**: evaluating the literal
misprinted $e_2$- and $e_3$-components in `main.tex` at $q = (0, 0, 1)$ yields $V^2_{\mathrm{lit}} =
0 \neq 3$ and $V^3_{\mathrm{lit}} = -1 \neq 3$, whereas the true $V(\varphi(q)^2)$ has
$V^2(0, 0, 1) = V^3(0, 0, 1) = 3$. -/
theorem erratum_example31_V2_V3_counterexample :
    let q : Euclid3 := WithLp.toLp 2 ![0, 0, 1]
    coord 1 (cyclicQuadLamellarExample q) = 3 ∧
      ((q 0 - q 2) ^ 2 - 2 * (q 0 + q 1) * (q 1 + q 2)) -
        ((q 1 + q 2) ^ 2 - 2 * (q 0 + q 1) * (q 0 - q 2)) = 0 ∧
      coord 2 (cyclicQuadLamellarExample q) = 3 ∧
      ((q 1 + q 2) ^ 2 - 2 * (q 0 + q 1) * (q 0 - q 2)) -
        ((q 0 + q 1) ^ 2 + 2 * (q 0 - q 2) * (q 1 - q 2)) = -1 := by
  intro q
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [q]; norm_num
  · simp [q]
  · simp [q]; norm_num
  · simp [q]; norm_num

/-- Linear first integral $H(x,y,z) = x + y + z$ of $\Pi$-parallel vector fields
(`main.tex`, line 1580). -/
def nodalFirstIntegral (q : Euclid3) : ℝ := q 0 + q 1 + q 2

/-- Linear first integral $H_1(x,y,z) = x - y + z$ of $V(\Pi)$-parallel vector fields
$\mathbf{V} = V(\mathbf{F})$ (`main.tex`, line 1581). -/
def lamellarFirstIntegral (q : Euclid3) : ℝ := q 0 - q 1 + q 2

/-- Every $\Pi$-parallel vector field $\mathbf{F}(q) \in \Pi$ is tangent to the level planes of
$H(x,y,z) = x + y + z$, i.e. $D_{\mathbf{F}(q)} H = 0$. -/
theorem directionalDeriv_nodalFirstIntegral_eq_zero {F : Euclid3 → CyclicAlg3D} {q : Euclid3}
    (hF : F q ∈ nodalPlane) :
    directionalDeriv (F q).toEuclid nodalFirstIntegral q = 0 := by
  let hCLM : Euclid3 →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := nodalFirstIntegral
        map_add' := fun p₁ p₂ ↦ by simp [nodalFirstIntegral]; ring
        map_smul' := fun r p ↦ by simp [nodalFirstIntegral]; ring }
  have heq : nodalFirstIntegral = ⇑hCLM := rfl
  rw [directionalDeriv_def, heq, hCLM.fderiv]
  change (F q).toEuclid 0 + (F q).toEuclid 1 + (F q).toEuclid 2 = 0
  exact (mem_nodalPlane_iff (F q)).mp hF

/-- Every lamellar image field $\mathbf{V}(q) = V(\mathbf{F}(q))$ is tangent to the level planes
of $H_1(x,y,z) = x - y + z$, i.e. $D_{\mathbf{V}(q)} H_1 = 0$. -/
theorem directionalDeriv_lamellarFirstIntegral_eq_zero (F : Euclid3 → CyclicAlg3D) (q : Euclid3) :
    directionalDeriv (lamellarFieldOfCyclic F q) lamellarFirstIntegral q = 0 := by
  let h1CLM : Euclid3 →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := lamellarFirstIntegral
        map_add' := fun p₁ p₂ ↦ by simp [lamellarFirstIntegral]; ring
        map_smul' := fun r p ↦ by simp [lamellarFirstIntegral]; ring }
  have heq : lamellarFirstIntegral = ⇑h1CLM := rfl
  rw [directionalDeriv_def, heq, h1CLM.fderiv]
  change lamellarFieldOfCyclic F q 0 - lamellarFieldOfCyclic F q 1 +
    lamellarFieldOfCyclic F q 2 = 0
  simp only [lamellarFieldOfCyclic_apply_zero, lamellarFieldOfCyclic_apply_one,
    lamellarFieldOfCyclic_apply_two]
  ring

end Papers.arxiv_2312_05093
