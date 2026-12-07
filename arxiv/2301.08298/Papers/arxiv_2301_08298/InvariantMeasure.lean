module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marta Llorente, María Eugenia Mera, and Manuel Morán, "On the Centred Hausdorff Measure of the
Sierpinski Gasket", arXiv:2301.08298, https://arxiv.org/abs/2301.08298 (2023). Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2301_08298.Geometry
public import PaperLib.MeasureTheory.Geometric.CenteredHausdorff.CenteredSelfSimilar
public import PaperLib.MeasureTheory.Geometric.CenteredHausdorff.SelfSimilarDensity
public import PaperLib.MeasureTheory.Geometric.CenteredHausdorff.SimilarityMeasure
public import PaperLib.MeasureTheory.Geometric.CenteredHausdorff.Centered
public import PaperLib.MeasureTheory.Geometric.CenteredHausdorff.Spherical

/-!
# Invariant Measure, Proportionality, Similarity Scaling, and Density Equivalence

This module formalizes Sections 1.1--1.2 and the scaling/equivalence foundations of Section 2.1
of Marta Llorente, María Eugenia Mera, and Manuel Morán, *"On the Centred Hausdorff Measure of
the Sierpinski Gasket"* (`arXiv:2301.08298`):

1. **Natural self-similar measure $\mu^*$ and Markov operator $\mathbf{M}$**:
   `sierpinskiBernoulliMeasure` ($\nu$), `sierpinskiMeasure` ($\mu^* = \pi_* \nu$),
   `sierpinskiMarkovOp` ($\mathbf{M}$), `sierpinskiMeasure_fixed_sierpinskiMarkovOp`,
   `sierpinskiMeasure_eq_map_codingMap`, and
   exact cylinder masses $\mu^*(S_w) = (1/3)^{|w|}$.
2. **Proportionality and metric density characterizations**:
   `restrict_sierpinskiGasket_eq_smul_sierpinskiMeasure`,
   `restrict_hausdorffMeasure_sierpinskiGasket`,
   `restrict_centeredHausdorffMeasure_sierpinskiGasket`,
   `restrict_sphericalHausdorffMeasure_sierpinskiGasket`,
   `centeredHausdorffMeasure_sierpinskiGasket_eq_iInf`, and
   `sphericalHausdorffMeasure_sierpinskiGasket_eq_iInf`.
3. **Similarity scaling of restricted measures and density equivalence**:
   `similarity_scaling_restricted_measure_part1`,
   `similarity_scaling_restricted_measure_part2` (Lemma 4, for general
   $E \subseteq \mathbb{R}^n$ via `OuterMeasure.restrict`),
   `sierpinskiMeasure_image_of_inter_eq`, `sierpinskiMeasure_closedBall_inter_image`,
   `ifsNaturalMeasure_image_of_inter_eq`, `ifsNaturalMeasure_closedBall_inter_image` (Remark 5),
   and `AreDensityEquivalent` (Definition 6).

## Main declarations

- `sierpinskiBernoulliMeasure`, `sierpinskiMeasure`, `sierpinskiMarkovOp`,
  `sierpinskiMeasure_fixed_sierpinskiMarkovOp`, `sierpinskiMeasure_sierpinskiCylinder`.
- `restrict_sierpinskiGasket_eq_smul_sierpinskiMeasure`,
  `centeredHausdorffMeasure_sierpinskiGasket_eq_iInf`,
  `sphericalHausdorffMeasure_sierpinskiGasket_eq_iInf`.
- `similarity_scaling_restricted_measure_part1`,
  `similarity_scaling_restricted_measure_part2`,
  `sierpinskiMeasure_image_of_inter_eq`, `ifsNaturalMeasure_image_of_inter_eq`,
  `AreDensityEquivalent`.

## Source correspondence

- Section 1.1: invariant
  probability measure $\mu^*$, Markov operator $\mathbf{M}$, and proportionality of metric
  $s$-measures on $S$.
- Section 1.2: closed-ball $s$-density
  $\theta_{\mu^*}^s(x, d)$ and density characterization of $C^s(S)$.
- Section 2.1: Lemma 4,
  Remark 5, and Definition 6.
- Section 3: Morán's density characterization of
  $\mathcal{H}_{\mathrm{sph}}^s(S)$.

## Formalization Notes

None in Sections 1.1--1.2 and the scaling/equivalence results of Section 2.1.
-/

public section

namespace Papers.arxiv_2301_08298

open Dynamics PaperLib.Dynamics MeasureTheory PaperLib.MeasureTheory
open Set Filter TopologicalSpace Metric PaperLib.Metric
open scoped ENNReal NNReal Topology

/-! ### Section 1.1--1.2: Natural Invariant Measure $\mu^*$, Proportionality, and Densities -/

section InvariantMeasureAndDensities

/-- Constant contraction-ratio vector $r_i = 1/2$ ($i \in \{0, 1, 2\}$) of the Sierpinski IFS. -/
noncomputable def sierpinskiContractions : Fin 3 → ℝ := fun _ ↦ 1 / 2

lemma sierpinskiContractions_pos (i : Fin 3) : 0 < sierpinskiContractions i := by
  dsimp [sierpinskiContractions]; norm_num

lemma sierpinskiContractions_lt_one (i : Fin 3) : sierpinskiContractions i < 1 := by
  dsimp [sierpinskiContractions]; norm_num

private lemma wordProd_sierpinskiContractions (w : Word (Fin 3)) :
    wordProd sierpinskiContractions w = (1 / 2 : ℝ) ^ w.length := by
  induction w with
  | nil => simp
  | cons i u ih =>
    rw [wordProd_cons, List.length_cons, pow_succ', ih]; dsimp [sierpinskiContractions]

/-- The similarity dimension of the constant-$1/2$ contraction vector equals $s = \log 3 / \log 2$.
-/
theorem similarityDim_sierpinskiContractions :
    similarityDim sierpinskiContractions = sierpinskiDim := by
  have hcard : 2 ≤ Fintype.card (Fin 3) := by decide
  have hsum := sum_rpow_similarityDim hcard sierpinskiContractions_pos sierpinskiContractions_lt_one
  simp only [sierpinskiContractions, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at hsum
  have hpow : (2 : ℝ) ^ similarityDim sierpinskiContractions = (2 : ℝ) ^ sierpinskiDim := by
    rw [two_rpow_sierpinskiDim]
    have hpos : 0 < (2 : ℝ) ^ similarityDim sierpinskiContractions :=
      Real.rpow_pos_of_pos (by norm_num) _
    rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)] at hsum
    field_simp at hsum
    linarith
  exact (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)).mp hpow

private lemma attractor_of_isContractingSimilarity_eq_sierpinskiGasket :
    ((isHyperbolicIFSWith_of_isContractingSimilarity
        isContractingSimilarity_sierpinskiSim).attractor :
      Set (EuclideanSpace ℝ (Fin 2))) = sierpinskiGasket := by
  rw [sierpinskiGasket_def]
  exact congr_arg SetLike.coe
    (IsHyperbolicIFSWith.attractor_eq_attractor _ isHyperbolicIFSWith_sierpinskiSim)

/-- The symmetric $(1/3, 1/3, 1/3)$ Bernoulli product measure $\nu$ on the code space
$\Sigma = \{0, 1, 2\}^{\mathbb{N}}$. -/
noncomputable def sierpinskiBernoulliMeasure : Measure (ℕ → Fin 3) :=
  simBernoulliMeasure (by decide : 2 ≤ Fintype.card (Fin 3))
    sierpinskiContractions_pos sierpinskiContractions_lt_one

/-- `sierpinskiBernoulliMeasure` is a probability measure on $\{0, 1, 2\}^{\mathbb{N}}$. -/
instance instIsProbabilityMeasureSierpinskiBernoulliMeasure :
    IsProbabilityMeasure sierpinskiBernoulliMeasure :=
  isProbabilityMeasure_simBernoulliMeasure (by decide : 2 ≤ Fintype.card (Fin 3))
    sierpinskiContractions_pos sierpinskiContractions_lt_one

/-- The natural self-similar probability measure $\mu^* = \pi_* \nu$ supported on the
Sierpinski gasket $S$. -/
noncomputable def sierpinskiMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  ifsNaturalMeasure (by decide : 2 ≤ Fintype.card (Fin 3)) isContractingSimilarity_sierpinskiSim

/-- `sierpinskiMeasure` is a Borel probability measure on $\mathbb{R}^2$. -/
instance instIsProbabilityMeasureSierpinskiMeasure :
    IsProbabilityMeasure sierpinskiMeasure :=
  isProbabilityMeasure_ifsNaturalMeasure (by decide : 2 ≤ Fintype.card (Fin 3))
    isContractingSimilarity_sierpinskiSim

/-- Projection characterization $\mu^* = \nu \circ \pi^{-1}$. -/
theorem sierpinskiMeasure_eq_map_codingMap :
    sierpinskiMeasure = sierpinskiBernoulliMeasure.map sierpinskiCodingMap := by
  have hcode : (existsUnique_codingMap
      (isHyperbolicIFSWith_of_isContractingSimilarity
        isContractingSimilarity_sierpinskiSim)).choose = sierpinskiCodingMap := by
    refine (existsUnique_codingMap _).unique (existsUnique_codingMap _).choose_spec.1 ?_
    rw [attractor_of_isContractingSimilarity_eq_sierpinskiGasket]
    exact isCodingMap_sierpinskiCodingMap
  dsimp [sierpinskiMeasure]
  rw [ifsNaturalMeasure_def, hcode]
  rfl

/-- The natural invariant measure gives full probability $\mu^*(S) = 1$ to the Sierpinski
gasket $S$. -/
@[simp] theorem sierpinskiMeasure_sierpinskiGasket : sierpinskiMeasure sierpinskiGasket = 1 := by
  rw [← attractor_of_isContractingSimilarity_eq_sierpinskiGasket]
  exact ifsNaturalMeasure_attractor (by decide : 2 ≤ Fintype.card (Fin 3))
    isContractingSimilarity_sierpinskiSim

/-- The complement of the Sierpinski gasket is $\mu^*$-null: $\mu^*(S^c) = 0$. -/
@[simp] theorem sierpinskiMeasure_sierpinskiGasket_compl :
    sierpinskiMeasure sierpinskiGasketᶜ = 0 := by
  rw [← attractor_of_isContractingSimilarity_eq_sierpinskiGasket]
  exact ifsNaturalMeasure_attractor_compl (by decide : 2 ≤ Fintype.card (Fin 3))
    isContractingSimilarity_sierpinskiSim

/-- Exact cylinder measure $\mu^*(S_w) = (1/3)^{|w|}$ for every finite word
$w \in \{0, 1, 2\}^*$. -/
@[simp] theorem sierpinskiMeasure_sierpinskiCylinder (w : Word (Fin 3)) :
    sierpinskiMeasure (sierpinskiCylinder w) = ENNReal.ofReal ((1 / 3 : ℝ) ^ w.length) := by
  rw [sierpinskiCylinder_def, ← attractor_of_isContractingSimilarity_eq_sierpinskiGasket]
  dsimp [sierpinskiMeasure]
  rw [ifsNaturalMeasure_ifsCell (by decide : 2 ≤ Fintype.card (Fin 3))
    isContractingSimilarity_sierpinskiSim satisfiesOSC_sierpinskiSim w]
  change ENNReal.ofReal (wordProd sierpinskiContractions w ^
      similarityDim sierpinskiContractions) = ENNReal.ofReal ((1 / 3 : ℝ) ^ w.length)
  rw [similarityDim_sierpinskiContractions, wordProd_sierpinskiContractions]
  congr 1
  calc ((1 / 2 : ℝ) ^ w.length) ^ sierpinskiDim
      = ((1 / 2 : ℝ) ^ sierpinskiDim) ^ w.length :=
        (Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1 / 2) w.length sierpinskiDim).symm.trans
          (by rw [mul_comm]
              exact Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 2) sierpinskiDim w.length)
    _ = (1 / 3 : ℝ) ^ w.length := by rw [half_rpow_sierpinskiDim]

/-- Markov operator $\mathbf{M}(\alpha) = \sum_{i = 0}^2 \frac{1}{3} (\alpha \circ f_i^{-1})$
on Borel measures on $\mathbb{R}^2$. -/
@[expose]
noncomputable def sierpinskiMarkovOp (α : Measure (EuclideanSpace ℝ (Fin 2))) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  ∑ i : Fin 3, ((1 / 3 : ℝ≥0∞) • α.map (sierpinskiSim i))

lemma sierpinskiMarkovOp_def (α : Measure (EuclideanSpace ℝ (Fin 2))) :
    sierpinskiMarkovOp α =
      ∑ i : Fin 3, ((1 / 3 : ℝ≥0∞) • α.map (sierpinskiSim i)) := rfl

/-- Fixed-point invariance $\mathbf{M}(\mu^*) = \mu^*$ of the natural self-similar measure
under the Markov operator. -/
theorem sierpinskiMeasure_fixed_sierpinskiMarkovOp :
    sierpinskiMarkovOp sierpinskiMeasure = sierpinskiMeasure := by
  have hfix := ifsNaturalMeasure_eq_sum_map (by decide : 2 ≤ Fintype.card (Fin 3))
    isContractingSimilarity_sierpinskiSim
  have hw : ENNReal.ofReal ((1 / 2 : ℝ) ^ similarityDim sierpinskiContractions) =
      (1 / 3 : ℝ≥0∞) := by
    rw [similarityDim_sierpinskiContractions, half_rpow_sierpinskiDim,
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one]
    norm_num
  dsimp [sierpinskiMarkovOp, sierpinskiMeasure]
  conv_rhs => rw [hfix]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (1 / 3 : ℝ≥0∞) • _ =
    ENNReal.ofReal ((1 / 2 : ℝ) ^ similarityDim sierpinskiContractions) • _
  rw [hw]

/-- Positivity and finiteness $0 < \mathcal{H}^s(S) < \infty$ of the $s$-dimensional Hausdorff
measure of the Sierpinski gasket. -/
theorem hausdorffMeasure_sierpinskiGasket_pos_and_lt_top :
    0 < μH[sierpinskiDim] sierpinskiGasket ∧ μH[sierpinskiDim] sierpinskiGasket < ⊤ := by
  have h := hausdorffMeasure_attractor_pos_and_lt_top (by decide : 2 ≤ Fintype.card (Fin 3))
    isContractingSimilarity_sierpinskiSim satisfiesOSC_sierpinskiSim
  change 0 < μH[similarityDim sierpinskiContractions] _ ∧
      μH[similarityDim sierpinskiContractions] _ < ⊤ at h
  rwa [similarityDim_sierpinskiContractions,
    attractor_of_isContractingSimilarity_eq_sierpinskiGasket] at h

/-- Proportionality $\alpha\lfloor_S = \alpha(S)\,\mu^*$: every Borel measure
$\alpha$ on $\mathbb{R}^2$ with $0 < \alpha(S) < \infty$ scaling by $1/3$ under each branch
$f_i$ satisfies $\alpha\lfloor_S = \alpha(S)\,\mu^*$. -/
theorem restrict_sierpinskiGasket_eq_smul_sierpinskiMeasure
    (α : Measure (EuclideanSpace ℝ (Fin 2)))
    (hα_pos : 0 < α sierpinskiGasket) (hα_lt : α sierpinskiGasket < ⊤)
    (hscale : ∀ (i : Fin 3) (A : Set (EuclideanSpace ℝ (Fin 2))),
      α (sierpinskiSim i '' A) = (1 / 3 : ℝ≥0∞) * α A) :
    α.restrict sierpinskiGasket = α sierpinskiGasket • sierpinskiMeasure := by
  have h := restrict_attractor_eq_smul_ifsNaturalMeasure (by decide : 2 ≤ Fintype.card (Fin 3))
    isContractingSimilarity_sierpinskiSim
    (by rwa [attractor_of_isContractingSimilarity_eq_sierpinskiGasket])
    (by rwa [attractor_of_isContractingSimilarity_eq_sierpinskiGasket])
    (fun i A _ ↦ by
      change α (sierpinskiSim i '' A) =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ similarityDim sierpinskiContractions) * α A
      rw [similarityDim_sierpinskiContractions, half_rpow_sierpinskiDim,
        ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one]
      simpa [one_div] using hscale i A)
  rwa [attractor_of_isContractingSimilarity_eq_sierpinskiGasket] at h

/-- Proportionality $\mathcal{H}^s\lfloor_S = \mathcal{H}^s(S)\,\mu^*$ for
the classical $s$-dimensional Hausdorff measure. -/
theorem restrict_hausdorffMeasure_sierpinskiGasket :
    (μH[sierpinskiDim]).restrict sierpinskiGasket =
      μH[sierpinskiDim] sierpinskiGasket • sierpinskiMeasure := by
  obtain ⟨hpos, hlt⟩ := hausdorffMeasure_sierpinskiGasket_pos_and_lt_top
  refine restrict_sierpinskiGasket_eq_smul_sierpinskiMeasure _ hpos hlt fun i A ↦ ?_
  have h := hausdorffMeasure_image_similarity_bijective
    (bijective_sierpinskiSim i) (by norm_num : (0 : ℝ) < 1 / 2)
    (dist_sierpinskiSim i) sierpinskiDim_pos.le A
  rw [ENNReal.ofReal_rpow_of_pos (by norm_num), half_rpow_sierpinskiDim,
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one] at h
  simpa [one_div] using h

/-- Density characterization of the centered Hausdorff measure $C^s(S)$:
$C^s(S) = \inf \{ (\theta_{\mu^*}^s(x, d))^{-1} : x \in S,\ d > 0 \}$. -/
theorem centeredHausdorffMeasure_sierpinskiGasket_eq_iInf :
    centeredHausdorffMeasure sierpinskiDim sierpinskiGasket =
      ⨅ (x : sierpinskiGasket) (d > (0 : ℝ)),
        (closedBallDensity sierpinskiMeasure sierpinskiDim x.1 d)⁻¹ := by
  have h := centeredHausdorffMeasure_attractor_eq_iSup_inv
    (n := 2) (by decide : 2 ≤ Fintype.card (Fin 3))
    isContractingSimilarity_sierpinskiSim satisfiesOSC_sierpinskiSim
  change (centeredHausdorffMeasure (similarityDim sierpinskiContractions))
      ((isHyperbolicIFSWith_of_isContractingSimilarity
          isContractingSimilarity_sierpinskiSim).attractor :
        Set (EuclideanSpace ℝ (Fin 2))) =
      (⨆ (x : ((isHyperbolicIFSWith_of_isContractingSimilarity
            isContractingSimilarity_sierpinskiSim).attractor :
          Set (EuclideanSpace ℝ (Fin 2)))) (d > (0 : ℝ)),
        closedBallDensity sierpinskiMeasure
          (similarityDim sierpinskiContractions) x.1 d)⁻¹ at h
  rw [similarityDim_sierpinskiContractions,
    attractor_of_isContractingSimilarity_eq_sierpinskiGasket] at h
  rw [h]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun x ↦ le_iInf fun d ↦ le_iInf fun hd ↦ ?_
    exact ENNReal.inv_le_inv.mpr ((le_iSup₂_of_le d hd le_rfl).trans
      (le_iSup (fun y : sierpinskiGasket ↦ ⨆ r > (0 : ℝ),
        closedBallDensity sierpinskiMeasure sierpinskiDim y.1 r) x))
  · rw [ENNReal.le_inv_iff_mul_le, ENNReal.mul_iSup]
    refine iSup_le fun x ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun d ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hd ↦ ?_
    have hle : (⨅ (y : sierpinskiGasket) (r > (0 : ℝ)),
          (closedBallDensity sierpinskiMeasure sierpinskiDim y.1 r)⁻¹) ≤
        (closedBallDensity sierpinskiMeasure sierpinskiDim x.1 d)⁻¹ :=
      (iInf₂_le d hd).trans' (iInf_le (fun y : sierpinskiGasket ↦ ⨅ r > (0 : ℝ),
        (closedBallDensity sierpinskiMeasure sierpinskiDim y.1 r)⁻¹) x)
    exact ENNReal.le_inv_iff_mul_le.mp hle

/-- Morán's density characterization of the spherical Hausdorff measure
$\mathcal{H}_{\mathrm{sph}}^s(S)$:
$\mathcal{H}_{\mathrm{sph}}^s(S) = \inf \{ (\theta_{\mu^*}^s(x, d))^{-1} : x \in \mathbb{R}^2,\
d > 0 \}$. -/
theorem sphericalHausdorffMeasure_sierpinskiGasket_eq_iInf :
    sphericalHausdorffMeasure sierpinskiDim sierpinskiGasket =
      ⨅ (x : EuclideanSpace ℝ (Fin 2)) (d > (0 : ℝ)),
        (closedBallDensity sierpinskiMeasure sierpinskiDim x d)⁻¹ := by
  have h := sphericalHausdorffMeasure_attractor_eq_iSup_inv
    (n := 2) (by decide : 2 ≤ Fintype.card (Fin 3))
    isContractingSimilarity_sierpinskiSim
  change (sphericalHausdorffMeasure (similarityDim sierpinskiContractions)) _ =
      (⨆ x, ⨆ d, ⨆ (_ : d > 0),
        closedBallDensity sierpinskiMeasure (similarityDim sierpinskiContractions) x d)⁻¹ at h
  rw [similarityDim_sierpinskiContractions,
    attractor_of_isContractingSimilarity_eq_sierpinskiGasket] at h
  rw [h]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun x ↦ le_iInf fun d ↦ le_iInf fun hd ↦ ?_
    exact ENNReal.inv_le_inv.mpr ((le_iSup₂_of_le d hd le_rfl).trans
      (le_iSup (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⨆ r > (0 : ℝ),
        closedBallDensity sierpinskiMeasure sierpinskiDim y r) x))
  · rw [ENNReal.le_inv_iff_mul_le, ENNReal.mul_iSup]
    refine iSup_le fun x ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun d ↦ ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hd ↦ ?_
    have hle : (⨅ (y : EuclideanSpace ℝ (Fin 2)) (r > (0 : ℝ)),
          (closedBallDensity sierpinskiMeasure sierpinskiDim y r)⁻¹) ≤
        (closedBallDensity sierpinskiMeasure sierpinskiDim x d)⁻¹ :=
      (iInf₂_le d hd).trans' (iInf_le (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⨅ r > (0 : ℝ),
        (closedBallDensity sierpinskiMeasure sierpinskiDim y r)⁻¹) x)
    exact ENNReal.le_inv_iff_mul_le.mp hle

/-- Positivity and finiteness $0 < C^s(S) < \infty$ of the centered Hausdorff measure of the
Sierpinski gasket. -/
theorem centeredHausdorffMeasure_sierpinskiGasket_pos_and_lt_top :
    0 < centeredHausdorffMeasure sierpinskiDim sierpinskiGasket ∧
      centeredHausdorffMeasure sierpinskiDim sierpinskiGasket < ⊤ := by
  obtain ⟨hH_pos, hH_lt⟩ := hausdorffMeasure_sierpinskiGasket_pos_and_lt_top
  refine ⟨lt_of_lt_of_le hH_pos
    (hausdorffMeasure_le_centeredHausdorffMeasure sierpinskiDim_pos.le sierpinskiGasket), ?_⟩
  calc centeredHausdorffMeasure sierpinskiDim sierpinskiGasket
        ≤ (2 : ℝ≥0∞) ^ sierpinskiDim * μH[sierpinskiDim] sierpinskiGasket :=
          centeredHausdorffMeasure_le_two_rpow_mul_hausdorffMeasure sierpinskiDim_pos.le _
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.rpow_lt_top_of_nonneg sierpinskiDim_pos.le (by simp)) hH_lt

/-- Proportionality $C^s\lfloor_S = C^s(S)\,\mu^*$ for the centered
Hausdorff measure. -/
theorem restrict_centeredHausdorffMeasure_sierpinskiGasket :
    (centeredHausdorffMeasure sierpinskiDim).restrict sierpinskiGasket =
      centeredHausdorffMeasure sierpinskiDim sierpinskiGasket • sierpinskiMeasure := by
  obtain ⟨hpos, hlt⟩ := centeredHausdorffMeasure_sierpinskiGasket_pos_and_lt_top
  refine restrict_sierpinskiGasket_eq_smul_sierpinskiMeasure _ hpos hlt fun i A ↦ ?_
  have h := centeredHausdorffMeasure_image_similarity_bijective
    (bijective_sierpinskiSim i) (by norm_num : (0 : ℝ) < 1 / 2)
    (dist_sierpinskiSim i) sierpinskiDim A
  rw [ENNReal.ofReal_rpow_of_pos (by norm_num), half_rpow_sierpinskiDim,
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one] at h
  simpa [one_div] using h

/-- Proportionality $\mathcal{H}_{\mathrm{sph}}^s\lfloor_S =
\mathcal{H}_{\mathrm{sph}}^s(S)\,\mu^*$ for the spherical Hausdorff
measure. -/
theorem restrict_sphericalHausdorffMeasure_sierpinskiGasket :
    (sphericalHausdorffMeasure sierpinskiDim).restrict sierpinskiGasket =
      sphericalHausdorffMeasure sierpinskiDim sierpinskiGasket • sierpinskiMeasure := by
  obtain ⟨hH_pos, _⟩ := hausdorffMeasure_sierpinskiGasket_pos_and_lt_top
  have hpos : 0 < sphericalHausdorffMeasure sierpinskiDim sierpinskiGasket :=
    lt_of_lt_of_le hH_pos (hausdorffMeasure_le_sphericalHausdorffMeasure sierpinskiDim_pos.le _)
  have hsub : sierpinskiGasket ⊆ Metric.closedBall (sierpinskiVertex 0) 1 := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_comm]
    exact dist_le_one_of_mem_sierpinskiTriangle
      (sierpinskiVertex_mem_sierpinskiTriangle 0)
      (sierpinskiGasket_subset_sierpinskiTriangle hy)
  have hball_ge_one : (1 : ℝ≥0∞) ≤
      ifsNaturalMeasure (by decide : 2 ≤ Fintype.card (Fin 3))
        isContractingSimilarity_sierpinskiSim (Metric.closedBall (sierpinskiVertex 0) 1) := by
    calc (1 : ℝ≥0∞) = sierpinskiMeasure sierpinskiGasket := sierpinskiMeasure_sierpinskiGasket.symm
      _ ≤ sierpinskiMeasure (Metric.closedBall (sierpinskiVertex 0) 1) := measure_mono hsub
  have hball_ne_zero :
      ifsNaturalMeasure (by decide : 2 ≤ Fintype.card (Fin 3))
        isContractingSimilarity_sierpinskiSim
        (Metric.closedBall (sierpinskiVertex 0) 1) ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one hball_ge_one).ne'
  have hlt : sphericalHausdorffMeasure sierpinskiDim sierpinskiGasket < ⊤ := by
    have hub := sphericalHausdorffMeasure_attractor_le_inv_closedBallDensity
      (n := 2) (by decide : 2 ≤ Fintype.card (Fin 3)) isContractingSimilarity_sierpinskiSim
      (sierpinskiVertex 0) zero_lt_one
    change (sphericalHausdorffMeasure (similarityDim sierpinskiContractions)) _ ≤ _ at hub
    rw [similarityDim_sierpinskiContractions,
      attractor_of_isContractingSimilarity_eq_sierpinskiGasket] at hub
    refine lt_of_le_of_lt hub (ENNReal.inv_lt_top.mpr ?_)
    rw [closedBallDensity_def]
    exact ENNReal.div_pos hball_ne_zero (ENNReal.rpow_ne_top_of_ne_zero
      (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top)
  refine restrict_sierpinskiGasket_eq_smul_sierpinskiMeasure _ hpos hlt fun i A ↦ ?_
  have h := sphericalHausdorffMeasure_image_similarity_bijective
    (bijective_sierpinskiSim i) (by norm_num : (0 : ℝ) < 1 / 2)
    (dist_sierpinskiSim i) sierpinskiDim_pos.le A
  rw [ENNReal.ofReal_rpow_of_pos (by norm_num), half_rpow_sierpinskiDim,
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one] at h
  simpa [one_div] using h

end InvariantMeasureAndDensities

/-! ### Section 2.1: Similarity Scaling (Lemma 4 / Remark 5) and Density Equivalence -/

section ScalingAndEquivalence

/-- Lemma 4(i): for any subset $E \subseteq \mathbb{R}^n$, any outer measure $\beta$ on
$\mathbb{R}^n$ scaling by $r_h^s$ under a similarity $h : \mathbb{R}^n \to \mathbb{R}^n$, and any
$A \subseteq \mathbb{R}^n$ satisfying $h(A \cap E) = h(A) \cap E$, the restricted outer measure
$\beta\lfloor_E$ satisfies $(\beta\lfloor_E)(h(A)) = r_h^s (\beta\lfloor_E)(A)$. -/
theorem similarity_scaling_restricted_measure_part1
    {n : ℕ} {E A : Set (EuclideanSpace ℝ (Fin n))}
    {β : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r_h s : ℝ} (hβ_scale : ∀ B : Set (EuclideanSpace ℝ (Fin n)),
      β (h '' B) = ENNReal.ofReal (r_h ^ s) * β B)
    (hAE : h '' (A ∩ E) = h '' A ∩ E) :
    (OuterMeasure.restrict E β) (h '' A) =
      ENNReal.ofReal (r_h ^ s) * (OuterMeasure.restrict E β) A := by
  simp only [OuterMeasure.restrict_apply, ← hAE, hβ_scale]

/-- Lemma 4(ii): for any subset $E \subseteq \mathbb{R}^n$ and $C \subseteq E$ satisfying
$h(C) \subseteq E$ under a similarity $h : \mathbb{R}^n \to \mathbb{R}^n$ of ratio $r_h > 0$,
$(\beta\lfloor_E)(B(h(x), r_h d) \cap h(C)) = r_h^s (\beta\lfloor_E)(B(x, d) \cap C)$ for every
$x \in \mathbb{R}^n$ and $d \in \mathbb{R}$. -/
theorem similarity_scaling_restricted_measure_part2
    {n : ℕ} {E C : Set (EuclideanSpace ℝ (Fin n))}
    {β : OuterMeasure (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r_h s : ℝ} (hr_pos : 0 < r_h)
    (hh_dist : ∀ u v, dist (h u) (h v) = r_h * dist u v)
    (hβ_scale : ∀ B : Set (EuclideanSpace ℝ (Fin n)),
      β (h '' B) = ENNReal.ofReal (r_h ^ s) * β B)
    (hCE : C ⊆ E) (hhCE : h '' C ⊆ E)
    (x : EuclideanSpace ℝ (Fin n)) (d : ℝ) :
    (OuterMeasure.restrict E β) (Metric.closedBall (h x) (r_h * d) ∩ (h '' C)) =
      ENNReal.ofReal (r_h ^ s) * (OuterMeasure.restrict E β) (Metric.closedBall x d ∩ C) := by
  have hh_bij : Function.Bijective h := bijective_of_dist_eq_mul hr_pos hh_dist
  have hball : h '' Metric.closedBall x d = Metric.closedBall (h x) (r_h * d) :=
    image_closedBall_of_bijective_similarity hh_bij hr_pos hh_dist x d
  rw [← hball, ← image_inter hh_bij.1]
  refine similarity_scaling_restricted_measure_part1 hβ_scale ?_
  rw [Set.inter_eq_left.mpr (inter_subset_right.trans hCE),
    Set.inter_eq_left.mpr ((image_mono inter_subset_right).trans hhCE)]

/-- Remark 5(i): if $h : \mathbb{R}^2 \to \mathbb{R}^2$ is a similarity with scaling factor
$r_h > 0$ and $A \subseteq \mathbb{R}^2$ satisfies $h(A \cap S) = h(A) \cap S$, then
$\mu^*(h(A)) = r_h^s \mu^*(A)$. -/
theorem sierpinskiMeasure_image_of_inter_eq
    {A : Set (EuclideanSpace ℝ (Fin 2))}
    {h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {r_h : ℝ} (hr_pos : 0 < r_h)
    (hh_dist : ∀ u v, dist (h u) (h v) = r_h * dist u v)
    (hAS : h '' (A ∩ sierpinskiGasket) = h '' A ∩ sierpinskiGasket) :
    sierpinskiMeasure (h '' A) = ENNReal.ofReal (r_h ^ sierpinskiDim) * sierpinskiMeasure A := by
  have hh_bij : Function.Bijective h := bijective_of_dist_eq_mul hr_pos hh_dist
  obtain ⟨hH_pos, hH_lt⟩ := hausdorffMeasure_sierpinskiGasket_pos_and_lt_top
  have hprop := restrict_hausdorffMeasure_sierpinskiGasket
  have hH_scale : ∀ B : Set (EuclideanSpace ℝ (Fin 2)),
      (μH[sierpinskiDim]).toOuterMeasure (h '' B) =
        ENNReal.ofReal (r_h ^ sierpinskiDim) * (μH[sierpinskiDim]).toOuterMeasure B := by
    intro B
    change μH[sierpinskiDim] (h '' B) =
      ENNReal.ofReal (r_h ^ sierpinskiDim) * μH[sierpinskiDim] B
    rw [← ENNReal.ofReal_rpow_of_pos hr_pos]
    exact hausdorffMeasure_image_similarity_bijective hh_bij hr_pos hh_dist
      sierpinskiDim_pos.le B
  have h1 := similarity_scaling_restricted_measure_part1 hH_scale hAS
  have hS_meas : MeasurableSet sierpinskiGasket := isClosed_sierpinskiGasket.measurableSet
  have hl : (OuterMeasure.restrict sierpinskiGasket (μH[sierpinskiDim]).toOuterMeasure) (h '' A) =
      sierpinskiMeasure (h '' A) * μH[sierpinskiDim] sierpinskiGasket := by
    rw [OuterMeasure.restrict_apply]
    change μH[sierpinskiDim] (h '' A ∩ sierpinskiGasket) = _
    rw [← Measure.restrict_apply' hS_meas]
    have := congr_arg (fun m : Measure (EuclideanSpace ℝ (Fin 2)) ↦ m (h '' A)) hprop
    simpa only [smul_apply, smul_eq_mul, mul_comm] using this
  have hr : (OuterMeasure.restrict sierpinskiGasket (μH[sierpinskiDim]).toOuterMeasure) A =
      sierpinskiMeasure A * μH[sierpinskiDim] sierpinskiGasket := by
    rw [OuterMeasure.restrict_apply]
    change μH[sierpinskiDim] (A ∩ sierpinskiGasket) = _
    rw [← Measure.restrict_apply' hS_meas]
    have := congr_arg (fun m : Measure (EuclideanSpace ℝ (Fin 2)) ↦ m A) hprop
    simpa only [smul_apply, smul_eq_mul, mul_comm] using this
  rw [hl, hr] at h1
  rw [← mul_assoc] at h1
  exact (ENNReal.mul_left_inj hH_pos.ne' hH_lt.ne).mp h1

/-- Remark 5(ii): if $C \subseteq S$ satisfies $h(C) \subseteq S$ for a
similarity $h$ of ratio $r_h > 0$, then
$\mu^*(B(h(x), r_h d) \cap h(C)) = r_h^s \mu^*(B(x, d) \cap C)$. -/
theorem sierpinskiMeasure_closedBall_inter_image
    {C : Set (EuclideanSpace ℝ (Fin 2))}
    {h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {r_h : ℝ} (hr_pos : 0 < r_h)
    (hh_dist : ∀ u v, dist (h u) (h v) = r_h * dist u v)
    (hCS : C ⊆ sierpinskiGasket) (hhCS : h '' C ⊆ sierpinskiGasket)
    (x : EuclideanSpace ℝ (Fin 2)) (d : ℝ) :
    sierpinskiMeasure (Metric.closedBall (h x) (r_h * d) ∩ (h '' C)) =
      ENNReal.ofReal (r_h ^ sierpinskiDim) * sierpinskiMeasure (Metric.closedBall x d ∩ C) := by
  have hh_bij : Function.Bijective h := bijective_of_dist_eq_mul hr_pos hh_dist
  have hball : h '' Metric.closedBall x d = Metric.closedBall (h x) (r_h * d) :=
    image_closedBall_of_bijective_similarity hh_bij hr_pos hh_dist x d
  rw [← hball, ← image_inter hh_bij.1]
  refine sierpinskiMeasure_image_of_inter_eq hr_pos hh_dist ?_
  rw [Set.inter_eq_left.mpr (inter_subset_right.trans hCS),
    Set.inter_eq_left.mpr ((image_mono inter_subset_right).trans hhCS)]

/-- Remark 5 (general OSC self-similar sets, part (i)): if $E \subseteq \mathbb{R}^n$ is the
attractor of a contracting-similarity IFS satisfying the OSC with similarity dimension
$s = \dim_{\mathrm{sim}}(r)$ and natural invariant probability measure $\mu^*$, and if
$h : \mathbb{R}^n \to \mathbb{R}^n$ is a similarity of ratio $r_h > 0$ satisfying
$h(A \cap E) = h(A) \cap E$, then $\mu^*(h(A)) = r_h^s \mu^*(A)$. -/
theorem ifsNaturalMeasure_image_of_inter_eq
    {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {n : ℕ} [NeZero n] (hcard : 2 ≤ Fintype.card ι)
    {r : ι → ℝ} {f : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsim : ∀ i, IsContractingSimilarity (r i) (f i)) (hosc : SatisfiesOSC f)
    {A : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r_h : ℝ} (hr_pos : 0 < r_h)
    (hh_dist : ∀ u v, dist (h u) (h v) = r_h * dist u v)
    (hAE : h '' (A ∩ ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
        Set (EuclideanSpace ℝ (Fin n)))) =
      h '' A ∩ ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
        Set (EuclideanSpace ℝ (Fin n)))) :
    ifsNaturalMeasure hcard hsim (h '' A) =
      ENNReal.ofReal (r_h ^ similarityDim r) * ifsNaturalMeasure hcard hsim A := by
  let hifs := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let E : Set (EuclideanSpace ℝ (Fin n)) := (hifs.attractor : Set (EuclideanSpace ℝ (Fin n)))
  let s : ℝ := similarityDim r
  have hs_nonneg : 0 ≤ s := by
    by_contra! hs_neg
    have hsum : ∑ i : ι, r i ^ s = 1 :=
      sum_rpow_similarityDim hcard (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
    have hgt : (Fintype.card ι : ℝ) < ∑ i : ι, r i ^ s := by
      calc
        (Fintype.card ι : ℝ) = ∑ _i : ι, (1 : ℝ) := by simp
        _ < ∑ i : ι, r i ^ s := by
          refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨Classical.arbitrary ι, Finset.mem_univ _, ?_⟩
          · exact (Real.one_lt_rpow_of_pos_of_lt_one_of_neg (hsim i).pos (hsim i).lt_one hs_neg).le
          · exact Real.one_lt_rpow_of_pos_of_lt_one_of_neg (hsim _).pos (hsim _).lt_one hs_neg
    have h2 : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
    linarith
  obtain ⟨hH_pos, hH_lt⟩ := hausdorffMeasure_attractor_pos_and_lt_top hcard hsim hosc
  have hprop : (μH[s]).restrict E = μH[s] E • ifsNaturalMeasure hcard hsim :=
    restrict_attractor_eq_smul_ifsNaturalMeasure hcard hsim hH_pos hH_lt fun i B _ ↦ by
      have hbi := bijective_of_dist_eq_mul (hsim i).pos (hsim i).dist_eq
      rw [← ENNReal.ofReal_rpow_of_pos (hsim i).pos]
      exact hausdorffMeasure_image_similarity_bijective hbi (hsim i).pos
        (hsim i).dist_eq hs_nonneg B
  have hh_bij : Function.Bijective h := bijective_of_dist_eq_mul hr_pos hh_dist
  have hH_scale : ∀ B : Set (EuclideanSpace ℝ (Fin n)),
      (μH[s]).toOuterMeasure (h '' B) =
        ENNReal.ofReal (r_h ^ s) * (μH[s]).toOuterMeasure B := by
    intro B
    change μH[s] (h '' B) = ENNReal.ofReal (r_h ^ s) * μH[s] B
    rw [← ENNReal.ofReal_rpow_of_pos hr_pos]
    exact hausdorffMeasure_image_similarity_bijective hh_bij hr_pos hh_dist hs_nonneg B
  have h1 := similarity_scaling_restricted_measure_part1 hH_scale hAE
  have hE_meas : MeasurableSet E := hifs.attractor.isCompact.isClosed.measurableSet
  have hl : (OuterMeasure.restrict E (μH[s]).toOuterMeasure) (h '' A) =
      ifsNaturalMeasure hcard hsim (h '' A) * μH[s] E := by
    rw [OuterMeasure.restrict_apply]
    change μH[s] (h '' A ∩ E) = _
    rw [← Measure.restrict_apply' hE_meas]
    have := congr_arg (fun m : Measure (EuclideanSpace ℝ (Fin n)) ↦ m (h '' A)) hprop
    simpa only [smul_apply, smul_eq_mul, mul_comm] using this
  have hr : (OuterMeasure.restrict E (μH[s]).toOuterMeasure) A =
      ifsNaturalMeasure hcard hsim A * μH[s] E := by
    rw [OuterMeasure.restrict_apply]
    change μH[s] (A ∩ E) = _
    rw [← Measure.restrict_apply' hE_meas]
    have := congr_arg (fun m : Measure (EuclideanSpace ℝ (Fin n)) ↦ m A) hprop
    simpa only [smul_apply, smul_eq_mul, mul_comm] using this
  rw [hl, hr, ← mul_assoc] at h1
  exact (ENNReal.mul_left_inj hH_pos.ne' hH_lt.ne).mp h1

/-- Remark 5 (general OSC self-similar sets, part (ii)): under the same hypotheses as
`ifsNaturalMeasure_image_of_inter_eq`, if $C \subseteq E$ and $h(C) \subseteq E$, then
$\mu^*(B(h(x), r_h d) \cap h(C)) = r_h^s \mu^*(B(x, d) \cap C)$. -/
theorem ifsNaturalMeasure_closedBall_inter_image
    {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {n : ℕ} [NeZero n] (hcard : 2 ≤ Fintype.card ι)
    {r : ι → ℝ} {f : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsim : ∀ i, IsContractingSimilarity (r i) (f i)) (hosc : SatisfiesOSC f)
    {C : Set (EuclideanSpace ℝ (Fin n))}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {r_h : ℝ} (hr_pos : 0 < r_h)
    (hh_dist : ∀ u v, dist (h u) (h v) = r_h * dist u v)
    (hCE : C ⊆ ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
      Set (EuclideanSpace ℝ (Fin n))))
    (hhCE : h '' C ⊆ ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
      Set (EuclideanSpace ℝ (Fin n))))
    (x : EuclideanSpace ℝ (Fin n)) (d : ℝ) :
    ifsNaturalMeasure hcard hsim (Metric.closedBall (h x) (r_h * d) ∩ (h '' C)) =
      ENNReal.ofReal (r_h ^ similarityDim r) *
        ifsNaturalMeasure hcard hsim (Metric.closedBall x d ∩ C) := by
  have hh_bij : Function.Bijective h := bijective_of_dist_eq_mul hr_pos hh_dist
  have hball : h '' Metric.closedBall x d = Metric.closedBall (h x) (r_h * d) :=
    image_closedBall_of_bijective_similarity hh_bij hr_pos hh_dist x d
  rw [← hball, ← image_inter hh_bij.1]
  refine ifsNaturalMeasure_image_of_inter_eq hcard hsim hosc hr_pos hh_dist ?_
  rw [Set.inter_eq_left.mpr (inter_subset_right.trans hCE),
    Set.inter_eq_left.mpr ((image_mono inter_subset_right).trans hhCE)]

/-- Helper: if $h : \mathbb{R}^2 \to \mathbb{R}^2$ is a similarity of ratio $r_h > 0$
such that $h(B(x, d) \cap S) = B(h(x), r_h d) \cap S$, then
$\theta_{\mu^*}^s(h(x), r_h d) = \theta_{\mu^*}^s(x, d)$. -/
theorem closedBallDensity_sierpinskiMeasure_eq_of_inter_eq
    {h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {r_h : ℝ} (hr_pos : 0 < r_h)
    (hh_dist : ∀ u v, dist (h u) (h v) = r_h * dist u v)
    {x : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    (hBS : h '' (Metric.closedBall x d ∩ sierpinskiGasket) =
      Metric.closedBall (h x) (r_h * d) ∩ sierpinskiGasket) :
    closedBallDensity sierpinskiMeasure sierpinskiDim (h x) (r_h * d) =
      closedBallDensity sierpinskiMeasure sierpinskiDim x d := by
  have hh_bij : Function.Bijective h := bijective_of_dist_eq_mul hr_pos hh_dist
  have hball : h '' Metric.closedBall x d = Metric.closedBall (h x) (r_h * d) :=
    image_closedBall_of_bijective_similarity hh_bij hr_pos hh_dist x d
  have hμ : sierpinskiMeasure (Metric.closedBall (h x) (r_h * d)) =
      ENNReal.ofReal (r_h ^ sierpinskiDim) * sierpinskiMeasure (Metric.closedBall x d) := by
    rw [← hball]
    refine sierpinskiMeasure_image_of_inter_eq hr_pos hh_dist ?_
    rw [hball]; exact hBS
  rw [closedBallDensity_def, closedBallDensity_def, hμ]
  have hpow_pos : ENNReal.ofReal (r_h ^ sierpinskiDim) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr_pos _)).ne'
  have hpow_top : ENNReal.ofReal (r_h ^ sierpinskiDim) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hden : ENNReal.ofReal (2 * (r_h * d)) ^ sierpinskiDim =
      ENNReal.ofReal (r_h ^ sierpinskiDim) * ENNReal.ofReal (2 * d) ^ sierpinskiDim := by
    have h2 : 2 * (r_h * d) = r_h * (2 * d) := by ring
    rw [h2, ENNReal.ofReal_mul hr_pos.le,
      ENNReal.mul_rpow_of_nonneg _ _ sierpinskiDim_pos.le,
      ENNReal.ofReal_rpow_of_pos hr_pos]
  rw [hden, ENNReal.mul_div_mul_left _ _ hpow_pos hpow_top]

/-- Definition 6: two closed balls $B(x, d)$ and $B(x', d')$ with centers
$x, x' \in S$ are *density equivalent* when $\theta_{\mu^*}^s(x, d) = \theta_{\mu^*}^s(x', d')$. -/
@[expose]
def AreDensityEquivalent (x : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (x' : EuclideanSpace ℝ (Fin 2)) (d' : ℝ) : Prop :=
  x ∈ sierpinskiGasket ∧ x' ∈ sierpinskiGasket ∧
    closedBallDensity sierpinskiMeasure sierpinskiDim x d =
      closedBallDensity sierpinskiMeasure sierpinskiDim x' d'

lemma areDensityEquivalent_def (x : EuclideanSpace ℝ (Fin 2)) (d : ℝ)
    (x' : EuclideanSpace ℝ (Fin 2)) (d' : ℝ) :
    AreDensityEquivalent x d x' d' = (x ∈ sierpinskiGasket ∧ x' ∈ sierpinskiGasket ∧
      closedBallDensity sierpinskiMeasure sierpinskiDim x d =
        closedBallDensity sierpinskiMeasure sierpinskiDim x' d') := rfl

@[simp, grind =] lemma areDensityEquivalent_iff {x : EuclideanSpace ℝ (Fin 2)} {d : ℝ}
    {x' : EuclideanSpace ℝ (Fin 2)} {d' : ℝ} :
    AreDensityEquivalent x d x' d' ↔ x ∈ sierpinskiGasket ∧ x' ∈ sierpinskiGasket ∧
      closedBallDensity sierpinskiMeasure sierpinskiDim x d =
        closedBallDensity sierpinskiMeasure sierpinskiDim x' d' := Iff.rfl

theorem AreDensityEquivalent.symm {x x' : EuclideanSpace ℝ (Fin 2)} {d d' : ℝ}
    (h : AreDensityEquivalent x d x' d') : AreDensityEquivalent x' d' x d :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem AreDensityEquivalent.trans {x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 2)} {d₁ d₂ d₃ : ℝ}
    (h₁₂ : AreDensityEquivalent x₁ d₁ x₂ d₂) (h₂₃ : AreDensityEquivalent x₂ d₂ x₃ d₃) :
    AreDensityEquivalent x₁ d₁ x₃ d₃ :=
  ⟨h₁₂.1, h₂₃.2.1, h₁₂.2.2.trans h₂₃.2.2⟩

end ScalingAndEquivalence

end Papers.arxiv_2301_08298
