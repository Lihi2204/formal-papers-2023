module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueyan Niu, Deniz Gündüz, Bo Bai, Wei Han,
   "Conditional Rate-Distortion-Perception Trade-Off", arXiv:2305.09318 (v1),
   https://arxiv.org/abs/2305.09318. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Papers.arxiv_2305_09318.TotalVariation

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Problem Setup, Stochastic Codes, Rate Regions, and Operational/Informational RDP Functions

Core definitions from Section II of Niu–Gündüz–Bai–Han
(`arXiv:2305.09318v1`):
- Bounded per-letter distortion `IsBoundedDistortion` and average block distortion `blockDistortion`
  (Definition 2).
- Stochastic block codes `CondRDPCode` with common randomness and common side information
  (Definition 1, Figure 1), induced joint/marginal distributions `codeJointPMF`,
  `codeSourcePMF`, `codeSourceOutputPMF`, `codeOutputSideInfoPMF`, `codeOutputPMF`, and expected
  distortion and empirical/strong perception losses `codeExpectedDistortion`,
  `codeEmpiricalPerception`, `codeStrongPerception`.
- Finite-$n$ `CondRDPCode` counterexample `exists_empirical_tv_gt_block_tv` showing that
  $\mathbb{E}[d_{\mathrm{TV}}(\hat{P}_{X^n}, \hat{P}_{Y^n})] \le \max_i d_{\mathrm{TV}}(P_{X_i},
  P_{Y_i})$ (line 247) can fail even when $P_{X^n} = P_{Y^n}$.
- Single-letter test channels, conditional mutual informations `singleLetterCondMutualInfo` and
  `auxOutputCondMutualInfo`, asymptotic product total variation `asympProductTV`, conditional
  rate-distortion function `condRateDistortion`, perception thresholds `perceptionThresholdAux` and
  `perceptionThreshold`, $\gamma$-regions and information regions (`strongMinusRegionGamma`,
  `strongPlusRegionGamma`, `strongRegionGamma`, `strongFullRegionGamma`, `empiricalRegionGamma`,
  `empiricalRegion`, `strongRegion`, `strongFullRegion`), operational achievability predicates
  (`IsAchievableEmpirical`, `IsAchievableStrong`, `IsAchievableStrongIID`), and operational and
  informational conditional rate-distortion-perception functions (`operationalEmpiricalRDP`,
  `operationalStrongRDP`, `operationalStrongIIDRDP`, `infoEmpiricalRDP`, `infoStrongRDP`).

## Main declarations

- `Papers.arxiv_2305_09318.IsBoundedDistortion`, `Papers.arxiv_2305_09318.blockDistortion`,
  `Papers.arxiv_2305_09318.CondRDPCode`,
  `Papers.arxiv_2305_09318.CondRDPCode.ofDeterministic`,
  `Papers.arxiv_2305_09318.codeJointPMF`, `Papers.arxiv_2305_09318.codeSourcePMF`,
  `Papers.arxiv_2305_09318.codeSourceOutputPMF`,
  `Papers.arxiv_2305_09318.codeOutputSideInfoPMF`, `Papers.arxiv_2305_09318.codeOutputPMF`,
  `Papers.arxiv_2305_09318.codeExpectedDistortion`,
  `Papers.arxiv_2305_09318.codeEmpiricalPerception`,
  `Papers.arxiv_2305_09318.codeStrongPerception`,
  `Papers.arxiv_2305_09318.pmfTVDist_timeMixedMarginal_codeOutputPMF_le_sup`,
  `Papers.arxiv_2305_09318.pmfTVDist_coord_codeOutputPMF_le_codeStrongPerception`,
  `Papers.arxiv_2305_09318.exists_empirical_tv_gt_block_tv`.
- `Papers.arxiv_2305_09318.singleLetterJointPMF`,
  `Papers.arxiv_2305_09318.singleLetterOutputPMF`,
  `Papers.arxiv_2305_09318.auxInducedChannel`,
  `Papers.arxiv_2305_09318.singleLetterDistortion`,
  `Papers.arxiv_2305_09318.singleLetterCondMutualInfo`,
  `Papers.arxiv_2305_09318.auxOutputCondMutualInfo`,
  `Papers.arxiv_2305_09318.asympProductTV`,
  `Papers.arxiv_2305_09318.condRateDistortion`,
  `Papers.arxiv_2305_09318.perceptionThresholdAux`,
  `Papers.arxiv_2305_09318.perceptionThreshold`,
  `Papers.arxiv_2305_09318.strongMinusRegionGamma`,
  `Papers.arxiv_2305_09318.strongPlusRegionGamma`,
  `Papers.arxiv_2305_09318.strongRegionGamma`,
  `Papers.arxiv_2305_09318.empiricalRegionGamma`,
  `Papers.arxiv_2305_09318.empiricalRegion`, `Papers.arxiv_2305_09318.strongRegion`,
  `Papers.arxiv_2305_09318.strongFullRegionGamma`,
  `Papers.arxiv_2305_09318.strongFullRegion`.
- `Papers.arxiv_2305_09318.IsAchievableEmpirical`,
  `Papers.arxiv_2305_09318.IsAchievableStrong`,
  `Papers.arxiv_2305_09318.IsAchievableStrongIID`,
  `Papers.arxiv_2305_09318.operationalEmpiricalRDP`,
  `Papers.arxiv_2305_09318.operationalStrongRDP`,
  `Papers.arxiv_2305_09318.operationalStrongIIDRDP`,
  `Papers.arxiv_2305_09318.infoEmpiricalRDP`,
  `Papers.arxiv_2305_09318.infoStrongRDP`.

## Source correspondence

In `main.tex` (Section II, lines 176–336):
- Definitions 1–2 (lines 198–218) & Figure 1 (lines 187–193): `IsBoundedDistortion` through
  `codeExpectedDistortion`.
- Definition 4 (lines 232–243) & display after Definition 4 (lines 245–249):
  `codeEmpiricalPerception`, `codeStrongPerception`, `IsAchievableEmpirical`,
  `IsAchievableStrong`, `IsAchievableStrongIID`, `exists_empirical_tv_gt_block_tv`.
- Definitions 5–6 (lines 251–286): `singleLetterJointPMF` through `strongFullRegion`.
- Theorems 2.3–2.4 (lines 320–335): `operationalEmpiricalRDP`,
  `operationalStrongRDP`, `operationalStrongIIDRDP`, `infoEmpiricalRDP`, `infoStrongRDP`.

## Formalization Notes

- In Section II, lines 246–249, the paper writes
  $\mathbb{E}_{\mathcal{C}}[d_{\mathrm{TV}}(\hat{P}_{X^n}, \hat{P}_{Y^n})] \le
  \max_i d_{\mathrm{TV}}(P_{X_i}, P_{Y_i}) \le d_{\mathrm{TV}}(P_{X^n}, P_{Y^n})$.
  For finite $n$, the first inequality fails even for a concrete $(1, 2, 1)$ code
  (`exists_empirical_tv_gt_block_tv`), whereas $d_{\mathrm{TV}}(P_{X_T}, P_{Y_T}) \le
  \mathbb{E}[d_{\mathrm{TV}}(\hat{P}_{X^n}, \hat{P}_{Y^n})]$
  (`pmfTVDist_timeMixedMarginal_codeOutputPMF_le_codeEmpiricalPerception`) and
  $d_{\mathrm{TV}}(P_{X_T}, P_{Y_T}) \le \max_i d_{\mathrm{TV}}(P_{X_i}, P_{Y_i}) \le
  d_{\mathrm{TV}}(P_{X^n}, P_{Y^n})$
  (`pmfTVDist_timeMixedMarginal_codeOutputPMF_le_sup`,
  `pmfTVDist_coord_codeOutputPMF_le_codeStrongPerception`, and
  `pmfTVDist_timeMixedMarginal_codeOutputPMF_le_codeStrongPerception`) hold unconditionally.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2305_09318

/-! ### Codes with common randomness and side information, distortion, and perception (Defs 1–4) -/

section CodesAndDistortion
variable {X Z Y U : Type*}

private lemma map_eval_pi_const' {n : ℕ} (P : PMF X) (i : Fin n) :
    (PMF.pi fun _ : Fin n ↦ P).map (fun x ↦ x i) = P := by
  classical
  ext a; rw [PMF.map_apply]
  let eqv : (X × (∀ j : {j : Fin n // j ≠ i}, X)) ≃ (Fin n → X) :=
    (Equiv.piSplitAt i (fun _ : Fin n ↦ X)).symm
  rw [← eqv.tsum_eq, _root_.tsum_prod']
  have hprod : ∀ (b : X) (g : ∀ j : {j : Fin n // j ≠ i}, X),
      PMF.pi (fun _ : Fin n ↦ P) (eqv (b, g)) =
        P b * PMF.pi (fun _ : {j : Fin n // j ≠ i} ↦ P) g := fun b g ↦ by
    rw [PMF.pi_apply, PMF.pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : eqv (b, g) i = b := by simp [eqv]
    rw [hi]; congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
    let esub : ↥(Finset.univ.erase i) ≃ {j : Fin n // j ≠ i} :=
      ⟨fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩,
        fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← esub.symm.prod_comp]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : eqv (b, g) j.1 = g j := by simp [eqv, j.2]
    simpa [esub] using congrArg P hj
  have hrow : ∀ b : X, (∑' g : ∀ j : {j : Fin n // j ≠ i}, X,
      if a = eqv (b, g) i then PMF.pi (fun _ : Fin n ↦ P) (eqv (b, g)) else 0) =
      if a = b then P b else 0 := fun b ↦ by
    have hi : ∀ g, eqv (b, g) i = b := fun g ↦ by simp [eqv]
    simp_rw [hi, hprod b]
    by_cases hab : a = b <;>
      [simp only [hab, ↓reduceIte, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]; simp [hab]]
  simp_rw [hrow]; rw [tsum_eq_single a] <;> [simp; (intro b hb; simp [hb.symm])]

/-- Per-letter distortion measure $D : X \times X \to [0, d_{\max}]$ (Definition 2). -/
@[expose, nolint defsWithUnderscore]
def IsBoundedDistortion (D : X → X → ℝ) (dMax : ℝ) : Prop :=
  (∀ x y, 0 ≤ D x y) ∧ (∀ x y, D x y ≤ dMax)

/-- Definitional unfolding of `IsBoundedDistortion`. -/
lemma isBoundedDistortion_def (D : X → X → ℝ) (dMax : ℝ) :
    IsBoundedDistortion D dMax ↔ (∀ x y, 0 ≤ D x y) ∧ (∀ x y, D x y ≤ dMax) := Iff.rfl

/-- Nonnegativity of a bounded distortion measure. -/
lemma IsBoundedDistortion.nonneg {D : X → X → ℝ} {dMax : ℝ} (hD : IsBoundedDistortion D dMax)
    (x y : X) : 0 ≤ D x y := hD.1 x y

/-- Pointwise upper bound `D x y ≤ dMax` for a bounded distortion measure. -/
lemma IsBoundedDistortion.le {D : X → X → ℝ} {dMax : ℝ} (hD : IsBoundedDistortion D dMax)
    (x y : X) : D x y ≤ dMax := hD.2 x y

/-- Average block distortion $D(x^n, y^n) = \frac{1}{n} \sum_{i=1}^n D(x_i, y_i)$ (Definition 2). -/
@[nolint defsWithUnderscore]
def blockDistortion {n : ℕ} (D : X → X → ℝ) (x y : Fin n → X) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, D (x i) (y i)

/-- Definitional unfolding of `blockDistortion`. -/
lemma blockDistortion_def {n : ℕ} (D : X → X → ℝ) (x y : Fin n → X) :
    blockDistortion D x y = (n : ℝ)⁻¹ * ∑ i : Fin n, D (x i) (y i) := by rfl

/-- Nonnegativity of `blockDistortion` under a nonnegative per-letter distortion measure. -/
theorem blockDistortion_nonneg {n : ℕ} {D : X → X → ℝ} (h0 : ∀ a b, 0 ≤ D a b)
    (x y : Fin n → X) : 0 ≤ blockDistortion D x y :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ h0 (x i) (y i))

/-- Upper bound `blockDistortion D x y ≤ dMax` for $n \ge 1$ when $D \le d_{\max}$. -/
theorem blockDistortion_le_of_le {n : ℕ} [NeZero n] {D : X → X → ℝ} {dMax : ℝ}
    (hd : ∀ a b, D a b ≤ dMax) (x y : Fin n → X) : blockDistortion D x y ≤ dMax := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [blockDistortion_def]
  calc (n : ℝ)⁻¹ * ∑ i : Fin n, D (x i) (y i)
      ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, dMax :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hd (x i) (y i))
          (inv_nonneg.mpr hn.le)
    _ = dMax := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]

/-- An $(n, M, M_0)$ possibly stochastic code with common randomness and side information
(Definition 1 & Figure 1). -/
structure CondRDPCode (X Z : Type*) (n M M₀ : ℕ) where
  /-- Stochastic encoding kernel $f_n : X^n \times Z^n \times [M_0] \to \mathrm{PMF}([M])$. -/
  enc : (Fin n → X) → (Fin n → Z) → Fin M₀ → PMF (Fin M)
  /-- Stochastic decoding kernel $g_n : [M] \times Z^n \times [M_0] \to \mathrm{PMF}(X^n)$. -/
  dec : Fin M → (Fin n → Z) → Fin M₀ → PMF (Fin n → X)

attribute [nolint defsWithUnderscore] CondRDPCode.enc CondRDPCode.dec

/-- Embedding a deterministic encoder-decoder pair $(f, g)$ as a `CondRDPCode`. -/
@[nolint defsWithUnderscore]
def CondRDPCode.ofDeterministic {n M M₀ : ℕ}
    (f : (Fin n → X) → (Fin n → Z) → Fin M₀ → Fin M)
    (g : Fin M → (Fin n → Z) → Fin M₀ → (Fin n → X)) : CondRDPCode X Z n M M₀ where
  enc x z k := PMF.pure (f x z k)
  dec m z k := PMF.pure (g m z k)

/-- Definitional unfolding of `CondRDPCode.ofDeterministic`. -/
lemma CondRDPCode.ofDeterministic_def {n M M₀ : ℕ}
    (f : (Fin n → X) → (Fin n → Z) → Fin M₀ → Fin M)
    (g : Fin M → (Fin n → Z) → Fin M₀ → (Fin n → X)) :
    CondRDPCode.ofDeterministic f g =
      ⟨fun x z k ↦ PMF.pure (f x z k), fun m z k ↦ PMF.pure (g m z k)⟩ := by rfl

/-- Induced joint distribution $P_{X^n, Z^n, K, M, Y^n}$ of source, side information, uniform
common randomness, message, and reconstruction (lines 196–207 & 415). -/
@[nolint defsWithUnderscore]
def codeJointPMF {n M M₀ : ℕ} [NeZero M₀] (P_XZ : PMF (X × Z)) (C : CondRDPCode X Z n M M₀) :
    PMF ((Fin n → X) × (Fin n → Z) × Fin M₀ × Fin M × (Fin n → X)) :=
  (PMF.pi fun _ : Fin n ↦ P_XZ).bind fun xz ↦
    let x : Fin n → X := fun i ↦ (xz i).1
    let z : Fin n → Z := fun i ↦ (xz i).2
    (PMF.uniformFintype (Fin M₀)).bind fun k ↦
      (C.enc x z k).bind fun m ↦ (C.dec m z k).map fun y ↦ (x, z, k, m, y)

/-- Definitional unfolding of `codeJointPMF`. -/
lemma codeJointPMF_def {n M M₀ : ℕ} [NeZero M₀] (P_XZ : PMF (X × Z))
    (C : CondRDPCode X Z n M M₀) :
    codeJointPMF P_XZ C =
      (PMF.pi fun _ : Fin n ↦ P_XZ).bind fun xz ↦
        let x : Fin n → X := fun i ↦ (xz i).1
        let z : Fin n → Z := fun i ↦ (xz i).2
        (PMF.uniformFintype (Fin M₀)).bind fun k ↦
          (C.enc x z k).bind fun m ↦ (C.dec m z k).map fun y ↦ (x, z, k, m, y) := by rfl

/-- Source marginal distribution $P_{X^n}$ of `n` i.i.d. draws from $P_{XZ}$. -/
@[nolint defsWithUnderscore]
def codeSourcePMF (n : ℕ) (P_XZ : PMF (X × Z)) : PMF (Fin n → X) :=
  (PMF.pi fun _ : Fin n ↦ P_XZ).map (fun xz i ↦ (xz i).1)

/-- Definitional unfolding of `codeSourcePMF`. -/
lemma codeSourcePMF_def (n : ℕ) (P_XZ : PMF (X × Z)) :
    codeSourcePMF n P_XZ = (PMF.pi fun _ : Fin n ↦ P_XZ).map (fun xz i ↦ (xz i).1) := by rfl

/-- Joint source-reconstruction distribution $P_{X^n, Y^n}$ induced by `C`. -/
@[nolint defsWithUnderscore]
def codeSourceOutputPMF {n M M₀ : ℕ} [NeZero M₀] (P_XZ : PMF (X × Z))
    (C : CondRDPCode X Z n M M₀) : PMF ((Fin n → X) × (Fin n → X)) :=
  (codeJointPMF P_XZ C).map (fun w ↦ (w.1, w.2.2.2.2))

/-- Definitional unfolding of `codeSourceOutputPMF`. -/
lemma codeSourceOutputPMF_def {n M M₀ : ℕ} [NeZero M₀] (P_XZ : PMF (X × Z))
    (C : CondRDPCode X Z n M M₀) :
    codeSourceOutputPMF P_XZ C = (codeJointPMF P_XZ C).map (fun w ↦ (w.1, w.2.2.2.2)) := by rfl

/-- Joint reconstruction and side-information distribution $P_{Y^n, Z^n}$ induced by `C`. -/
@[nolint defsWithUnderscore]
def codeOutputSideInfoPMF {n M M₀ : ℕ} [NeZero M₀] (P_XZ : PMF (X × Z))
    (C : CondRDPCode X Z n M M₀) : PMF ((Fin n → X) × (Fin n → Z)) :=
  (codeJointPMF P_XZ C).map (fun w ↦ (w.2.2.2.2, w.2.1))

/-- Definitional unfolding of `codeOutputSideInfoPMF`. -/
lemma codeOutputSideInfoPMF_def {n M M₀ : ℕ} [NeZero M₀] (P_XZ : PMF (X × Z))
    (C : CondRDPCode X Z n M M₀) :
    codeOutputSideInfoPMF P_XZ C = (codeJointPMF P_XZ C).map (fun w ↦ (w.2.2.2.2, w.2.1)) := by rfl

/-- Reconstruction block distribution $P_{Y^n}$ induced by `C`. -/
@[nolint defsWithUnderscore]
def codeOutputPMF {n M M₀ : ℕ} [NeZero M₀] (P_XZ : PMF (X × Z))
    (C : CondRDPCode X Z n M M₀) : PMF (Fin n → X) :=
  (codeJointPMF P_XZ C).map (fun w ↦ w.2.2.2.2)

/-- Definitional unfolding of `codeOutputPMF`. -/
lemma codeOutputPMF_def {n M M₀ : ℕ} [NeZero M₀] (P_XZ : PMF (X × Z))
    (C : CondRDPCode X Z n M M₀) :
    codeOutputPMF P_XZ C = (codeJointPMF P_XZ C).map (fun w ↦ w.2.2.2.2) := by rfl

/-- First marginal of `codeSourceOutputPMF P_XZ C` recovers `codeSourcePMF n P_XZ`. -/
@[simp, grind =]
theorem map_fst_codeSourceOutputPMF {n M M₀ : ℕ} [NeZero M₀] (P_XZ : PMF (X × Z))
    (C : CondRDPCode X Z n M M₀) :
    (codeSourceOutputPMF P_XZ C).map Prod.fst = codeSourcePMF n P_XZ := by
  rw [codeSourceOutputPMF_def P_XZ C, codeSourcePMF_def, PMF.map_comp,
    codeJointPMF_def P_XZ C, PMF.map_bind]
  change (PMF.pi fun _ : Fin n ↦ P_XZ).bind _ =
    (PMF.pi fun _ : Fin n ↦ P_XZ).bind (fun xz ↦ PMF.pure (fun i ↦ (xz i).1))
  congr 1; funext xz
  have hmc : ∀ p : PMF (Fin n → X), (p.map fun _ i ↦ (xz i).1) = PMF.pure (fun i ↦ (xz i).1) :=
    fun p ↦ p.map_const (fun i ↦ (xz i).1)
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, hmc, PMF.bind_const]

/-- Second marginal of `codeSourceOutputPMF P_XZ C` equals `codeOutputPMF P_XZ C`. -/
@[simp, grind =]
theorem map_snd_codeSourceOutputPMF {n M M₀ : ℕ} [NeZero M₀] (P_XZ : PMF (X × Z))
    (C : CondRDPCode X Z n M M₀) :
    (codeSourceOutputPMF P_XZ C).map Prod.snd = codeOutputPMF P_XZ C := by
  rw [codeSourceOutputPMF_def P_XZ C, codeOutputPMF_def P_XZ C, PMF.map_comp]; rfl

/-- First marginal of `codeOutputSideInfoPMF P_XZ C` equals `codeOutputPMF P_XZ C`. -/
@[simp, grind =]
theorem map_fst_codeOutputSideInfoPMF {n M M₀ : ℕ} [NeZero M₀] (P_XZ : PMF (X × Z))
    (C : CondRDPCode X Z n M M₀) :
    (codeOutputSideInfoPMF P_XZ C).map Prod.fst = codeOutputPMF P_XZ C := by
  rw [codeOutputSideInfoPMF_def P_XZ C, codeOutputPMF_def P_XZ C, PMF.map_comp]; rfl

/-- Coordinate marginal of `codeSourcePMF n P_XZ` at index `i` is `P_XZ.map Prod.fst`. -/
@[simp]
theorem map_eval_codeSourcePMF {n : ℕ} (P_XZ : PMF (X × Z)) (i : Fin n) :
    (codeSourcePMF n P_XZ).map (fun x ↦ x i) = P_XZ.map Prod.fst := by
  rw [codeSourcePMF_def, PMF.map_comp]
  have h : (fun x : Fin n → X ↦ x i) ∘ (fun (xz : Fin n → X × Z) (j : Fin n) ↦ (xz j).1) =
      Prod.fst ∘ (fun xz : Fin n → X × Z ↦ xz i) := by rfl
  rw [h, ← PMF.map_comp, map_eval_pi_const' P_XZ i]

/-- Time-mixed marginal of `codeSourcePMF n P_XZ` is `P_XZ.map Prod.fst`. -/
@[simp, grind =]
theorem timeMixedMarginal_codeSourcePMF {n : ℕ} [NeZero n] (P_XZ : PMF (X × Z)) :
    timeMixedMarginal (codeSourcePMF n P_XZ) = P_XZ.map Prod.fst := by
  rw [timeMixedMarginal_def]; simp_rw [map_eval_codeSourcePMF]; exact PMF.bind_const _ _

/-- Expected block distortion $\mathbb{E}_P[D(X^n, Y^n)]$ of code `C` (Definition 4, line 235). -/
@[nolint defsWithUnderscore]
def codeExpectedDistortion [Fintype X] {n M M₀ : ℕ} [NeZero M₀] (P_XZ : PMF (X × Z))
    (D : X → X → ℝ) (C : CondRDPCode X Z n M M₀) : ℝ :=
  ∑ xy : (Fin n → X) × (Fin n → X),
    (codeSourceOutputPMF P_XZ C xy).toReal * blockDistortion D xy.1 xy.2

/-- Definitional unfolding of `codeExpectedDistortion`. -/
lemma codeExpectedDistortion_def [Fintype X] {n M M₀ : ℕ} [NeZero M₀]
    (P_XZ : PMF (X × Z)) (D : X → X → ℝ) (C : CondRDPCode X Z n M M₀) :
    codeExpectedDistortion P_XZ D C =
      ∑ xy : (Fin n → X) × (Fin n → X),
        (codeSourceOutputPMF P_XZ C xy).toReal * blockDistortion D xy.1 xy.2 := by rfl

/-- Expected empirical perception loss $\mathbb{E}[d_{\mathrm{TV}}(\hat{P}_{X^n}, \hat{P}_{Y^n})]$
of code `C` (Definition 4, line 240). -/
@[nolint defsWithUnderscore]
def codeEmpiricalPerception [Fintype X] {n M M₀ : ℕ} [NeZero n] [NeZero M₀]
    (P_XZ : PMF (X × Z)) (C : CondRDPCode X Z n M M₀) : ℝ :=
  ∑ xy : (Fin n → X) × (Fin n → X),
    (codeSourceOutputPMF P_XZ C xy).toReal * pmfTVDist (empiricalPMF xy.1) (empiricalPMF xy.2)

/-- Definitional unfolding of `codeEmpiricalPerception`. -/
lemma codeEmpiricalPerception_def [Fintype X] {n M M₀ : ℕ} [NeZero n] [NeZero M₀]
    (P_XZ : PMF (X × Z)) (C : CondRDPCode X Z n M M₀) :
    codeEmpiricalPerception P_XZ C =
      ∑ xy : (Fin n → X) × (Fin n → X),
        (codeSourceOutputPMF P_XZ C xy).toReal *
          pmfTVDist (empiricalPMF xy.1) (empiricalPMF xy.2) := by rfl

/-- Strong block perception loss $d_{\mathrm{TV}}(P_{X^n}, P_{Y^n})$ of code `C` (Def. 4). -/
@[nolint defsWithUnderscore]
def codeStrongPerception [Fintype X] {n M M₀ : ℕ} [NeZero M₀]
    (P_XZ : PMF (X × Z)) (C : CondRDPCode X Z n M M₀) : ℝ :=
  pmfTVDist (codeSourcePMF n P_XZ) (codeOutputPMF P_XZ C)

/-- Definitional unfolding of `codeStrongPerception`. -/
lemma codeStrongPerception_def [Fintype X] {n M M₀ : ℕ} [NeZero M₀]
    (P_XZ : PMF (X × Z)) (C : CondRDPCode X Z n M M₀) :
    codeStrongPerception P_XZ C = pmfTVDist (codeSourcePMF n P_XZ) (codeOutputPMF P_XZ C) := by rfl

/-- Time-mixed marginal perception lower bound (Section V, lines 596–602). -/
theorem pmfTVDist_timeMixedMarginal_codeOutputPMF_le_codeEmpiricalPerception
    [Fintype X] {n M M₀ : ℕ} [NeZero n] [NeZero M₀]
    (P_XZ : PMF (X × Z)) (C : CondRDPCode X Z n M M₀) :
    pmfTVDist (P_XZ.map Prod.fst) (timeMixedMarginal (codeOutputPMF P_XZ C)) ≤
      codeEmpiricalPerception P_XZ C := by
  have h := pmfTVDist_timeMixedMarginal_le_expect_empirical (codeSourceOutputPMF P_XZ C)
  rwa [map_fst_codeSourceOutputPMF, timeMixedMarginal_codeSourcePMF,
    map_snd_codeSourceOutputPMF, ← codeEmpiricalPerception_def] at h

/-- Time-mixed marginal perception lower bound under strong perception. -/
theorem pmfTVDist_timeMixedMarginal_codeOutputPMF_le_codeStrongPerception
    [Fintype X] {n M M₀ : ℕ} [NeZero n] [NeZero M₀]
    (P_XZ : PMF (X × Z)) (C : CondRDPCode X Z n M M₀) :
    pmfTVDist (P_XZ.map Prod.fst) (timeMixedMarginal (codeOutputPMF P_XZ C)) ≤
      codeStrongPerception P_XZ C := by
  have h := pmfTVDist_timeMixedMarginal_le_block (codeSourcePMF n P_XZ) (codeOutputPMF P_XZ C)
  rwa [timeMixedMarginal_codeSourcePMF, ← codeStrongPerception_def] at h

private theorem pmfTVDist_timeMixedMarginal_le_sup [Fintype X] {n : ℕ} [NeZero n]
    (P Q : PMF (Fin n → X)) :
    pmfTVDist (timeMixedMarginal P) (timeMixedMarginal Q) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦
        pmfTVDist (P.map fun x ↦ x i) (Q.map fun y ↦ y i)) := by
  let g : Fin n → ℝ := fun i ↦ pmfTVDist (P.map fun x ↦ x i) (Q.map fun y ↦ y i)
  rw [timeMixedMarginal_def, timeMixedMarginal_def]
  calc pmfTVDist ((PMF.uniformFintype (Fin n)).bind fun t ↦ P.map fun x ↦ x t)
        ((PMF.uniformFintype (Fin n)).bind fun t ↦ Q.map fun y ↦ y t)
      ≤ ∑ t : Fin n, (PMF.uniformFintype (Fin n) t).toReal * g t := pmfTVDist_bind_le _ _ _
    _ ≤ ∑ t : Fin n, (PMF.uniformFintype (Fin n) t).toReal *
          Finset.univ.sup' Finset.univ_nonempty g :=
        Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
          (Finset.le_sup' g (Finset.mem_univ t)) ENNReal.toReal_nonneg
    _ = Finset.univ.sup' Finset.univ_nonempty g := by
        rw [← Finset.sum_mul, (PMF.uniformFintype (Fin n)).sum_toReal_eq_one, one_mul]

/-- Time-mixed marginal TV is bounded above by $\max_i d_{\mathrm{TV}}(P_{X_i}, P_{Y_i})$
(Section II, lines 246–249). -/
theorem pmfTVDist_timeMixedMarginal_codeOutputPMF_le_sup
    [Fintype X] {n M M₀ : ℕ} [NeZero n] [NeZero M₀]
    (P_XZ : PMF (X × Z)) (C : CondRDPCode X Z n M M₀) :
    pmfTVDist (P_XZ.map Prod.fst) (timeMixedMarginal (codeOutputPMF P_XZ C)) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦
        pmfTVDist ((codeSourcePMF n P_XZ).map (fun x ↦ x i))
          ((codeOutputPMF P_XZ C).map (fun y ↦ y i))) := by
  have h := pmfTVDist_timeMixedMarginal_le_sup (codeSourcePMF n P_XZ) (codeOutputPMF P_XZ C)
  rwa [timeMixedMarginal_codeSourcePMF] at h

/-- Coordinate-marginal TV bound $\max_i d_{\mathrm{TV}}(P_{X_i}, P_{Y_i}) \le
d_{\mathrm{TV}}(P_{X^n}, P_{Y^n})$ (Section II, lines 246–249). -/
theorem pmfTVDist_coord_codeOutputPMF_le_codeStrongPerception
    [Fintype X] {n M M₀ : ℕ} [NeZero M₀]
    (P_XZ : PMF (X × Z)) (C : CondRDPCode X Z n M M₀) (i : Fin n) :
    pmfTVDist ((codeSourcePMF n P_XZ).map (fun x ↦ x i))
      ((codeOutputPMF P_XZ C).map (fun y ↦ y i)) ≤ codeStrongPerception P_XZ C :=
  pmfTVDist_eval_le (codeSourcePMF n P_XZ) (codeOutputPMF P_XZ C) i

/-- **Finite-$n$ counterexample to the literal first inequality in line 247**: for $X \sim
\mathrm{Bern}(1/2)$ and a deterministic $(1, 2, 1)$ code `C` that flips $Y_1 = \neg X_1$, both
$P_{X^1} = P_{Y^1}$ (`codeStrongPerception P_XZ C = 0`) and $\max_i d_{\mathrm{TV}}(P_{X_i},
P_{Y_i}) = 0$, yet $\mathbb{E}[d_{\mathrm{TV}}(\hat{P}_{X^1}, \hat{P}_{Y^1})] = 1 > 0$. -/
theorem exists_empirical_tv_gt_block_tv :
    ∃ (P_XZ : PMF (Bool × Unit)) (C : CondRDPCode Bool Unit 1 2 1),
      codeStrongPerception P_XZ C = 0 ∧
      (∀ i : Fin 1,
        pmfTVDist ((codeSourcePMF 1 P_XZ).map fun x ↦ x i)
          ((codeOutputPMF P_XZ C).map fun y ↦ y i) = 0) ∧
      0 < codeEmpiricalPerception P_XZ C := by
  let P_XZ : PMF (Bool × Unit) := (PMF.uniformFintype Bool).map (fun b ↦ (b, ()))
  let C : CondRDPCode Bool Unit 1 2 1 :=
    CondRDPCode.ofDeterministic
      (fun x _ _ ↦ if x 0 then (1 : Fin 2) else (0 : Fin 2))
      (fun m _ _ _ ↦ if m = (1 : Fin 2) then false else true)
  have hnot : (PMF.uniformFintype Bool).map Bool.not = PMF.uniformFintype Bool := by
    ext b; rw [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply]
    cases b <;> simp [PMF.uniformFintype_apply]
  have hsrc : codeSourcePMF 1 P_XZ = (PMF.uniformFintype Bool).map (fun b (_ : Fin 1) ↦ b) := by
    ext x; rw [codeSourcePMF_def, PMF.map_apply, tsum_fintype, PMF.map_apply, tsum_fintype]
    let e : Bool ≃ (Fin 1 → Bool × Unit) :=
      { toFun := fun b _ ↦ (b, ())
        invFun := fun xz ↦ (xz 0).1
        left_inv := fun _ ↦ rfl
        right_inv := fun xz ↦ funext fun i ↦ by fin_cases i; rfl }
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp [e, P_XZ]
    rw [Fin.prod_univ_one, PMF.map_apply, tsum_eq_single b] <;>
      [simp; (intro b' hb'; simp [hb'.symm])]
  have hjoint : codeSourceOutputPMF P_XZ C =
      (PMF.uniformFintype Bool).map (fun b ↦ (fun _ : Fin 1 ↦ b, fun _ : Fin 1 ↦ !b)) := by
    ext xy
    rw [codeSourceOutputPMF_def, codeJointPMF_def, PMF.map_bind, PMF.map_apply, tsum_fintype]
    let e : Bool ≃ (Fin 1 → Bool × Unit) :=
      { toFun := fun b _ ↦ (b, ())
        invFun := fun xz ↦ (xz 0).1
        left_inv := fun _ ↦ rfl
        right_inv := fun xz ↦ funext fun i ↦ by fin_cases i; rfl }
    rw [PMF.bind_apply, tsum_fintype, ← e.sum_comp]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hpi : PMF.pi (fun _ : Fin 1 ↦ P_XZ) (e b) = PMF.uniformFintype Bool b := by
      rw [PMF.pi_apply, Fin.prod_univ_one]
      dsimp [e, P_XZ]
      rw [PMF.map_apply, tsum_eq_single b] <;> [simp; (intro b' hb'; simp [hb'.symm])]
    rw [hpi]
    have hbind :
        (((PMF.uniformFintype (Fin 1)).bind fun k ↦
          (C.enc (fun i ↦ (e b i).1) (fun i ↦ (e b i).2) k).bind fun m ↦
            (C.dec m (fun i ↦ (e b i).2) k).map fun y ↦
              ((fun i ↦ (e b i).1, fun i ↦ (e b i).2, k, m, y) :
                (Fin 1 → Bool) × (Fin 1 → Unit) × Fin 1 × Fin 2 × (Fin 1 → Bool))).map
            (fun w ↦ (w.1, w.2.2.2.2))) xy =
        if xy = (fun _ : Fin 1 ↦ b, fun _ : Fin 1 ↦ !b) then 1 else 0 := by
      dsimp [C, CondRDPCode.ofDeterministic, e]
      rw [PMF.map_bind, PMF.bind_apply, tsum_eq_single (0 : Fin 1)]
      · rw [PMF.uniformFintype_apply, Fintype.card_fin, Nat.cast_one, inv_one, one_mul,
          PMF.map_bind, PMF.pure_bind, PMF.pure_map, PMF.pure_map, PMF.pure_apply]
        have hflip :
            (fun _ : Fin 1 ↦ if (if b then (1 : Fin 2) else 0) = 1 then false else true) =
            fun _ : Fin 1 ↦ !b := funext fun _ ↦ by cases b <;> decide
        rw [hflip, eq_comm]; split_ifs <;> rfl
      · intro k hk; exact False.elim (hk (Finset.mem_univ k |> fun _ ↦ Subsingleton.elim k 0))
    rw [hbind]
    split_ifs with h <;> simp
  have hout : codeOutputPMF P_XZ C = codeSourcePMF 1 P_XZ := by
    rw [← map_snd_codeSourceOutputPMF, hjoint, PMF.map_comp,
      show (Prod.snd ∘ fun b : Bool ↦ (fun _ : Fin 1 ↦ b, fun _ : Fin 1 ↦ !b)) =
        (fun (b : Bool) (_ : Fin 1) ↦ b) ∘ Bool.not from rfl, ← PMF.map_comp, hnot, hsrc]
  refine ⟨P_XZ, C, ?_, fun i ↦ by rw [hout, pmfTVDist_self], ?_⟩
  · rw [codeStrongPerception_def, hout, pmfTVDist_self]
  · rw [codeEmpiricalPerception_def, hjoint]
    let xy₀ : (Fin 1 → Bool) × (Fin 1 → Bool) := (fun _ ↦ true, fun _ ↦ false)
    have hP_pos : 0 < (((PMF.uniformFintype Bool).map
        (fun b ↦ (fun _ : Fin 1 ↦ b, fun _ : Fin 1 ↦ !b))) xy₀).toReal := by
      have hmem : xy₀ ∈ ((PMF.uniformFintype Bool).map
          (fun b ↦ (fun _ : Fin 1 ↦ b, fun _ : Fin 1 ↦ !b))).support :=
        (PMF.mem_support_map_iff _ _ xy₀).mpr ⟨true, by simp, rfl⟩
      exact ENNReal.toReal_pos ((PMF.mem_support_iff _ xy₀).mp hmem) (PMF.apply_ne_top _ xy₀)
    have hemp_ne : empiricalPMF xy₀.1 ≠ empiricalPMF xy₀.2 := fun h ↦ by
      have h1 := congrArg (fun q : PMF Bool ↦ (q true).toReal) h
      rw [toReal_empiricalPMF_apply, toReal_empiricalPMF_apply] at h1
      dsimp [xy₀] at h1; norm_num at h1
    have htv_pos : 0 < pmfTVDist (empiricalPMF xy₀.1) (empiricalPMF xy₀.2) :=
      lt_of_le_of_ne (pmfTVDist_nonneg _ _) (Ne.symm (pmfTVDist_eq_zero_iff.not.mpr hemp_ne))
    exact lt_of_lt_of_le (mul_pos hP_pos htv_pos)
      (Finset.single_le_sum
        (f := fun xy : (Fin 1 → Bool) × (Fin 1 → Bool) ↦
          (((PMF.uniformFintype Bool).map
            (fun b ↦ (fun _ : Fin 1 ↦ b, fun _ : Fin 1 ↦ !b))) xy).toReal *
            pmfTVDist (empiricalPMF xy.1) (empiricalPMF xy.2))
        (fun xy _ ↦ mul_nonneg ENNReal.toReal_nonneg (pmfTVDist_nonneg _ _))
        (Finset.mem_univ xy₀))

end CodesAndDistortion

/-! ### Single-letter test channels, asymptotic product TV, and RDP rate regions (Defs 4–6) -/

section RateRegions
variable {X Z Y U : Type*}

/-- Single-letter joint distribution $P_{XZ, Y} = P_{XZ} \ltimes W_{Y|XZ}$. -/
@[nolint defsWithUnderscore]
def singleLetterJointPMF (P_XZ : PMF (X × Z)) (W_Y : X × Z → PMF Y) : PMF ((X × Z) × Y) :=
  channelJointPMF P_XZ W_Y

/-- Definitional unfolding of `singleLetterJointPMF`. -/
lemma singleLetterJointPMF_def (P_XZ : PMF (X × Z)) (W_Y : X × Z → PMF Y) :
    singleLetterJointPMF P_XZ W_Y = channelJointPMF P_XZ W_Y := by rfl

/-- Single-letter output marginal $P_Y(y) = \sum_{x, z} P_{XZ}(x, z) W_Y(y \mid x, z)$. -/
@[nolint defsWithUnderscore]
def singleLetterOutputPMF (P_XZ : PMF (X × Z)) (W_Y : X × Z → PMF Y) : PMF Y :=
  channelOutputPMF P_XZ W_Y

/-- Definitional unfolding of `singleLetterOutputPMF`. -/
lemma singleLetterOutputPMF_def (P_XZ : PMF (X × Z)) (W_Y : X × Z → PMF Y) :
    singleLetterOutputPMF P_XZ W_Y = channelOutputPMF P_XZ W_Y := by rfl

/-- Induced channel $W_{Y|XZ}$ under $X \perp Y \mid (U, Z)$ (Definition 5, line 255). -/
@[nolint defsWithUnderscore]
def auxInducedChannel (W_U : X × Z → PMF U) (W_Y : U × Z → PMF Y) : X × Z → PMF Y :=
  fun xz ↦ (W_U xz).bind (fun u ↦ W_Y (u, xz.2))

/-- Definitional unfolding of `auxInducedChannel`. -/
lemma auxInducedChannel_def (W_U : X × Z → PMF U) (W_Y : U × Z → PMF Y) :
    auxInducedChannel W_U W_Y = fun xz ↦ (W_U xz).bind (fun u ↦ W_Y (u, xz.2)) := by rfl

/-- Single-letter expected distortion $\mathbb{E}_{P_{XZ} W_{Y|XZ}}[D(X, Y)]$. -/
@[nolint defsWithUnderscore]
def singleLetterDistortion [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z)) (D : X → X → ℝ)
    (W_Y : X × Z → PMF X) : ℝ :=
  ∑ xz : X × Z, ∑ y : X, (P_XZ xz).toReal * (W_Y xz y).toReal * D xz.1 y

/-- Definitional unfolding of `singleLetterDistortion`. -/
lemma singleLetterDistortion_def [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z)) (D : X → X → ℝ)
    (W_Y : X × Z → PMF X) : singleLetterDistortion P_XZ D W_Y =
      ∑ xz : X × Z, ∑ y : X, (P_XZ xz).toReal * (W_Y xz y).toReal * D xz.1 y := by rfl

/-- Upper bound `singleLetterDistortion P_XZ D W_Y ≤ dMax` for a bounded distortion measure. -/
theorem IsBoundedDistortion.singleLetterDistortion_le [Fintype X] [Fintype Z]
    {D : X → X → ℝ} {dMax : ℝ} (hD : IsBoundedDistortion D dMax)
    (P_XZ : PMF (X × Z)) (W_Y : X × Z → PMF X) :
    singleLetterDistortion P_XZ D W_Y ≤ dMax := by
  rw [singleLetterDistortion_def]
  calc ∑ xz : X × Z, ∑ y : X, (P_XZ xz).toReal * (W_Y xz y).toReal * D xz.1 y
      ≤ ∑ xz : X × Z, ∑ y : X, (P_XZ xz).toReal * (W_Y xz y).toReal * dMax :=
        Finset.sum_le_sum fun xz _ ↦ Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (hD.le xz.1 y)
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    _ = dMax := by
        have hrow : ∀ xz : X × Z,
            (∑ y : X, (P_XZ xz).toReal * (W_Y xz y).toReal * dMax) =
              (P_XZ xz).toReal * dMax := fun xz ↦ by
          simp_rw [mul_assoc, ← Finset.mul_sum]
          rw [← Finset.sum_mul, (W_Y xz).sum_toReal_eq_one, one_mul]
        simp_rw [hrow, ← Finset.sum_mul]
        rw [P_XZ.sum_toReal_eq_one, one_mul]

/-- Base-$2$ single-letter conditional mutual information $I(X; Y \mid Z)$. -/
@[nolint defsWithUnderscore]
def singleLetterCondMutualInfo [Fintype X] [Fintype Z] [Fintype Y] (P_XZ : PMF (X × Z))
    (W_Y : X × Z → PMF Y) : ℝ :=
  pmfEntropyBase 2 P_XZ +
    pmfEntropyBase 2 ((channelJointPMF P_XZ W_Y).map (fun xzy ↦ (xzy.2, xzy.1.2))) -
    pmfEntropyBase 2 (P_XZ.map Prod.snd) - pmfEntropyBase 2 (channelJointPMF P_XZ W_Y)

/-- Definitional unfolding of `singleLetterCondMutualInfo`. -/
lemma singleLetterCondMutualInfo_def [Fintype X] [Fintype Z] [Fintype Y] (P_XZ : PMF (X × Z))
    (W_Y : X × Z → PMF Y) : singleLetterCondMutualInfo P_XZ W_Y = pmfEntropyBase 2 P_XZ +
      pmfEntropyBase 2 ((channelJointPMF P_XZ W_Y).map (fun xzy ↦ (xzy.2, xzy.1.2))) -
      pmfEntropyBase 2 (P_XZ.map Prod.snd) - pmfEntropyBase 2 (channelJointPMF P_XZ W_Y) := by rfl

/-- Bridge from `singleLetterCondMutualInfo` to `condMutualInfoRVReal / Real.log 2`. -/
theorem singleLetterCondMutualInfo_eq_condMutualInfoRVReal_div_log_two
    [Fintype X] [Fintype Z] [Fintype Y] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (P_XZ : PMF (X × Z)) (W_Y : X × Z → PMF Y) :
    singleLetterCondMutualInfo P_XZ W_Y =
      condMutualInfoRVReal (fun ω : (X × Z) × Y ↦ ω.1.1) (fun ω : (X × Z) × Y ↦ ω.2)
        (fun ω : (X × Z) × Y ↦ ω.1.2) (channelJointPMF P_XZ W_Y).toMeasure / Real.log 2 := by
  have hU : AEMeasurable (fun ω : (X × Z) × Y ↦ ω.1.1) (channelJointPMF P_XZ W_Y).toMeasure :=
    (measurable_fst.comp measurable_fst).aemeasurable
  have hV : AEMeasurable (fun ω : (X × Z) × Y ↦ ω.2) (channelJointPMF P_XZ W_Y).toMeasure :=
    measurable_snd.aemeasurable
  have hW : AEMeasurable (fun ω : (X × Z) × Y ↦ ω.1.2) (channelJointPMF P_XZ W_Y).toMeasure :=
    (measurable_snd.comp measurable_fst).aemeasurable
  rw [condMutualInfoRVReal_eq_joint hU hV hW]
  have hUW : shannonEntropyRVReal (fun ω : (X × Z) × Y ↦ (ω.1.1, ω.1.2))
      (channelJointPMF P_XZ W_Y).toMeasure = pmfShannonEntropyReal P_XZ := by
    rw [shannonEntropyRVReal_def, show (fun ω : (X × Z) × Y ↦ (ω.1.1, ω.1.2)) = Prod.fst from rfl,
      PMF.toMeasure_map Prod.fst (channelJointPMF P_XZ W_Y) measurable_fst,
      map_fst_channelJointPMF, shannonEntropyReal_toMeasure]
  have hVW : shannonEntropyRVReal (fun ω : (X × Z) × Y ↦ (ω.2, ω.1.2))
      (channelJointPMF P_XZ W_Y).toMeasure =
      pmfShannonEntropyReal ((channelJointPMF P_XZ W_Y).map fun xzy ↦ (xzy.2, xzy.1.2)) := by
    rw [shannonEntropyRVReal_def,
      PMF.toMeasure_map (fun xzy : (X × Z) × Y ↦ (xzy.2, xzy.1.2)) (channelJointPMF P_XZ W_Y)
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst)), shannonEntropyReal_toMeasure]
  have hW_ent : shannonEntropyRVReal (fun ω : (X × Z) × Y ↦ ω.1.2)
      (channelJointPMF P_XZ W_Y).toMeasure = pmfShannonEntropyReal (P_XZ.map Prod.snd) := by
    rw [shannonEntropyRVReal_def,
      PMF.toMeasure_map (fun ω : (X × Z) × Y ↦ ω.1.2) (channelJointPMF P_XZ W_Y)
        (measurable_snd.comp measurable_fst),
      show ((channelJointPMF P_XZ W_Y).map fun ω : (X × Z) × Y ↦ ω.1.2) =
        ((channelJointPMF P_XZ W_Y).map Prod.fst).map Prod.snd by rw [PMF.map_comp]; rfl,
      map_fst_channelJointPMF, shannonEntropyReal_toMeasure]
  let e : ((X × Z) × Y) ≃ᵐ ((X × Y) × Z) :=
    { toFun := fun ω ↦ ((ω.1.1, ω.2), ω.1.2), invFun := fun ω ↦ ((ω.1.1, ω.2), ω.1.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      measurable_toFun := ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst)
      measurable_invFun := ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst) }
  have hUVW : shannonEntropyRVReal (fun ω : (X × Z) × Y ↦ ((ω.1.1, ω.2), ω.1.2))
      (channelJointPMF P_XZ W_Y).toMeasure =
      pmfShannonEntropyReal (channelJointPMF P_XZ W_Y) := by
    rw [shannonEntropyRVReal_def, show (fun ω : (X × Z) × Y ↦ ((ω.1.1, ω.2), ω.1.2)) = e from rfl,
      shannonEntropyReal_map_equiv e _, shannonEntropyReal_toMeasure]
  rw [hUW, hVW, hW_ent, hUVW, singleLetterCondMutualInfo_def]
  simp only [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def]; ring

/-- Nonnegativity of `singleLetterCondMutualInfo`: $0 \le I(X; Y \mid Z)$. -/
theorem singleLetterCondMutualInfo_nonneg [Fintype X] [Fintype Z] [Fintype Y]
    (P_XZ : PMF (X × Z)) (W_Y : X × Z → PMF Y) : 0 ≤ singleLetterCondMutualInfo P_XZ W_Y := by
  let _ : MeasurableSpace X := ⊤; let _ : MeasurableSpace Z := ⊤; let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Z := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  rw [singleLetterCondMutualInfo_eq_condMutualInfoRVReal_div_log_two]
  exact div_nonneg
    (condMutualInfoRVReal_nonneg (measurable_fst.comp measurable_fst).aemeasurable
      measurable_snd.aemeasurable (measurable_snd.comp measurable_fst).aemeasurable)
    (Real.log_pos (by norm_num)).le

/-- Conditional mutual information $I(Y; U \mid Z)$ under $(W_{U|XZ}, W_{Y|UZ})$. -/
@[nolint defsWithUnderscore]
def auxOutputCondMutualInfo [Fintype Z] [Fintype U] [Fintype Y]
    (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U) (W_Y : U × Z → PMF Y) : ℝ :=
  singleLetterCondMutualInfo ((channelJointPMF P_XZ W_U).map (fun xzu ↦ (xzu.2, xzu.1.2))) W_Y

/-- Definitional unfolding of `auxOutputCondMutualInfo`. -/
lemma auxOutputCondMutualInfo_def [Fintype Z] [Fintype U] [Fintype Y]
    (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U) (W_Y : U × Z → PMF Y) :
    auxOutputCondMutualInfo P_XZ W_U W_Y = singleLetterCondMutualInfo
      ((channelJointPMF P_XZ W_U).map (fun xzu ↦ (xzu.2, xzu.1.2))) W_Y := by rfl

/-- Asymptotic product total variation $\limsup_{n \to \infty} d_{\mathrm{TV}}(P^{\otimes (n+1)},
Q^{\otimes (n+1)})$ (Definition 5, lines 259, 276). -/
@[nolint defsWithUnderscore]
def asympProductTV [Fintype X] (P Q : PMF X) : ℝ :=
  Filter.limsup
    (fun n : ℕ ↦ pmfTVDist (PMF.pi fun _ : Fin (n + 1) ↦ P) (PMF.pi fun _ : Fin (n + 1) ↦ Q))
    Filter.atTop

/-- Definitional unfolding of `asympProductTV`. -/
lemma asympProductTV_def [Fintype X] (P Q : PMF X) : asympProductTV P Q = Filter.limsup
    (fun n : ℕ ↦ pmfTVDist (PMF.pi fun _ : Fin (n + 1) ↦ P) (PMF.pi fun _ : Fin (n + 1) ↦ Q))
    Filter.atTop := by rfl

/-- Single-letter total variation is bounded above by asymptotic product total variation. -/
theorem pmfTVDist_le_asympProductTV [Fintype X] (P Q : PMF X) :
    pmfTVDist P Q ≤ asympProductTV P Q := by
  rw [asympProductTV_def]
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ pmfTVDist (PMF.pi fun _ : Fin (n + 1) ↦ P) (PMF.pi fun _ : Fin (n + 1) ↦ Q)) :=
    ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n ↦ pmfTVDist_le_one _ _)⟩
  exact Filter.le_limsup_of_frequently_le
    (Filter.Eventually.frequently (Filter.Eventually.of_forall fun n ↦ pmfTVDist_pi_ge_single P Q))
    hbdd

/-- Asymptotic product total variation is at most `1`. -/
theorem asympProductTV_le_one [Fintype X] (P Q : PMF X) : asympProductTV P Q ≤ 1 := by
  rw [asympProductTV_def]
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ pmfTVDist (PMF.pi fun _ : Fin (n + 1) ↦ P) (PMF.pi fun _ : Fin (n + 1) ↦ Q)) :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop
      (Filter.Eventually.of_forall fun n ↦ pmfTVDist_nonneg _ _)
  exact Filter.limsup_le_of_le hcobdd (Filter.Eventually.of_forall fun n ↦ pmfTVDist_le_one _ _)

/-- Asymptotic product total variation from `P` to itself is zero. -/
@[simp, grind =]
theorem asympProductTV_self [Fintype X] (P : PMF X) : asympProductTV P P = 0 := by
  simp [asympProductTV_def, Filter.limsup_const]

/-- Conditional rate-distortion function $R(\Delta)$ (Definition 5, line 277). -/
@[nolint defsWithUnderscore]
def condRateDistortion [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z)) (D : X → X → ℝ) (Δ : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ W_Y : X × Z → PMF X,
    singleLetterDistortion P_XZ D W_Y ≤ Δ ∧ singleLetterCondMutualInfo P_XZ W_Y = r}

/-- Definitional unfolding of `condRateDistortion`. -/
lemma condRateDistortion_def [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z)) (D : X → X → ℝ)
    (Δ : ℝ) : condRateDistortion P_XZ D Δ = sInf {r : ℝ | ∃ W_Y : X × Z → PMF X,
      singleLetterDistortion P_XZ D W_Y ≤ Δ ∧ singleLetterCondMutualInfo P_XZ W_Y = r} := by rfl

/-- Auxiliary perception threshold function $g(R, \Delta)$ (Definition 5, line 276). -/
@[nolint defsWithUnderscore]
def perceptionThresholdAux [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z)) (D : X → X → ℝ)
    (R Δ : ℝ) : ℝ :=
  sInf {p : ℝ | ∃ W_Y : X × Z → PMF X,
    singleLetterCondMutualInfo P_XZ W_Y ≤ R ∧ singleLetterDistortion P_XZ D W_Y ≤ Δ ∧
    asympProductTV (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_Y) = p}

/-- Definitional unfolding of `perceptionThresholdAux`. -/
lemma perceptionThresholdAux_def [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z)) (D : X → X → ℝ)
    (R Δ : ℝ) : perceptionThresholdAux P_XZ D R Δ = sInf {p : ℝ | ∃ W_Y : X × Z → PMF X,
      singleLetterCondMutualInfo P_XZ W_Y ≤ R ∧ singleLetterDistortion P_XZ D W_Y ≤ Δ ∧
      asympProductTV (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_Y) = p} := by rfl

/-- Perception threshold $f(\Delta) = g(R(\Delta), \Delta)$ (Definition 5, line 274). -/
@[nolint defsWithUnderscore]
def perceptionThreshold [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z)) (D : X → X → ℝ) (Δ : ℝ) : ℝ :=
  perceptionThresholdAux P_XZ D (condRateDistortion P_XZ D Δ) Δ

/-- Definitional unfolding of `perceptionThreshold`. -/
lemma perceptionThreshold_def [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z)) (D : X → X → ℝ)
    (Δ : ℝ) : perceptionThreshold P_XZ D Δ =
      perceptionThresholdAux P_XZ D (condRateDistortion P_XZ D Δ) Δ := by rfl

/-- Active strong-perception $\gamma$-region $\mathcal{R}_\gamma^{(s)-}$ (Def. 5, lines 253–259). -/
@[expose, nolint defsWithUnderscore]
def strongMinusRegionGamma [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z)) (D : X → X → ℝ) (γ : ℝ) :
    Set (ℝ × ℝ × ℝ × ℝ) :=
  {t | ∃ (k : ℕ) (W_U : X × Z → PMF (Fin (k + 1))) (W_Y : Fin (k + 1) × Z → PMF X),
    t.2.2.2 < perceptionThreshold P_XZ D t.2.2.1 ∧ 0 < t.2.1 ∧
    singleLetterCondMutualInfo P_XZ W_U + γ ≤ t.1 ∧
    auxOutputCondMutualInfo P_XZ W_U W_Y + γ ≤ t.1 + t.2.1 ∧
    singleLetterDistortion P_XZ D (auxInducedChannel W_U W_Y) ≤ t.2.2.1 ∧
    asympProductTV (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ (auxInducedChannel W_U W_Y)) ≤
      t.2.2.2}

/-- Definitional unfolding of `strongMinusRegionGamma`. -/
lemma strongMinusRegionGamma_def [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z)) (D : X → X → ℝ)
    (γ : ℝ) : strongMinusRegionGamma P_XZ D γ =
      {t | ∃ (k : ℕ) (W_U : X × Z → PMF (Fin (k + 1))) (W_Y : Fin (k + 1) × Z → PMF X),
        t.2.2.2 < perceptionThreshold P_XZ D t.2.2.1 ∧ 0 < t.2.1 ∧
        singleLetterCondMutualInfo P_XZ W_U + γ ≤ t.1 ∧
        auxOutputCondMutualInfo P_XZ W_U W_Y + γ ≤ t.1 + t.2.1 ∧
        singleLetterDistortion P_XZ D (auxInducedChannel W_U W_Y) ≤ t.2.2.1 ∧
        asympProductTV (P_XZ.map Prod.fst)
          (singleLetterOutputPMF P_XZ (auxInducedChannel W_U W_Y)) ≤ t.2.2.2} := by rfl

/-- Relaxed strong-perception $\gamma$-region $\mathcal{R}_\gamma^{(s)+}$
(Def. 5, lines 263–266). -/
@[expose, nolint defsWithUnderscore]
def strongPlusRegionGamma [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z)) (D : X → X → ℝ) (γ : ℝ) :
    Set (ℝ × ℝ × ℝ × ℝ) :=
  {t | ∃ W_Y : X × Z → PMF X,
    perceptionThreshold P_XZ D t.2.2.1 ≤ t.2.2.2 ∧ 0 ≤ t.2.1 ∧
    singleLetterCondMutualInfo P_XZ W_Y + γ ≤ t.1 ∧ singleLetterDistortion P_XZ D W_Y ≤ t.2.2.1}

/-- Definitional unfolding of `strongPlusRegionGamma`. -/
lemma strongPlusRegionGamma_def [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z)) (D : X → X → ℝ)
    (γ : ℝ) : strongPlusRegionGamma P_XZ D γ = {t | ∃ W_Y : X × Z → PMF X,
      perceptionThreshold P_XZ D t.2.2.1 ≤ t.2.2.2 ∧ 0 ≤ t.2.1 ∧
      singleLetterCondMutualInfo P_XZ W_Y + γ ≤ t.1 ∧
      singleLetterDistortion P_XZ D W_Y ≤ t.2.2.1} := by rfl

/-- Combined strong-perception $\gamma$-region $\mathcal{R}_\gamma^{(s)}$ (Defs 5–6 & Thm 2.1). -/
@[expose, nolint defsWithUnderscore]
def strongRegionGamma [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z)) (D : X → X → ℝ) (γ : ℝ) :
    Set (ℝ × ℝ × ℝ × ℝ) :=
  strongMinusRegionGamma P_XZ D γ ∪ strongPlusRegionGamma P_XZ D γ

/-- Definitional unfolding of `strongRegionGamma`. -/
lemma strongRegionGamma_def [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z)) (D : X → X → ℝ)
    (γ : ℝ) : strongRegionGamma P_XZ D γ =
      strongMinusRegionGamma P_XZ D γ ∪ strongPlusRegionGamma P_XZ D γ := by rfl

/-- Empirical-perception $\gamma$-region $\mathcal{R}_\gamma^{(e)}$ (Def. 5, lines 268–273). -/
@[expose, nolint defsWithUnderscore]
def empiricalRegionGamma [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z)) (D : X → X → ℝ) (γ : ℝ) :
    Set (ℝ × ℝ × ℝ × ℝ) :=
  {t | ∃ W_Y : X × Z → PMF X,
    0 ≤ t.2.1 ∧ singleLetterCondMutualInfo P_XZ W_Y + γ ≤ t.1 ∧
    singleLetterDistortion P_XZ D W_Y ≤ t.2.2.1 ∧
    pmfTVDist (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_Y) ≤ t.2.2.2}

/-- Definitional unfolding of `empiricalRegionGamma`. -/
lemma empiricalRegionGamma_def [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z)) (D : X → X → ℝ)
    (γ : ℝ) : empiricalRegionGamma P_XZ D γ = {t | ∃ W_Y : X × Z → PMF X,
      0 ≤ t.2.1 ∧ singleLetterCondMutualInfo P_XZ W_Y + γ ≤ t.1 ∧
      singleLetterDistortion P_XZ D W_Y ≤ t.2.2.1 ∧
      pmfTVDist (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_Y) ≤ t.2.2.2} := by rfl

/-- Information RDP region $\mathcal{R}^{(e)} = \bigcup_{\gamma > 0} \mathcal{R}_\gamma^{(e)}$. -/
@[nolint defsWithUnderscore]
def empiricalRegion [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z)) (D : X → X → ℝ) :
    Set (ℝ × ℝ × ℝ × ℝ) := ⋃ γ > (0 : ℝ), empiricalRegionGamma P_XZ D γ

/-- Definitional unfolding of `empiricalRegion`. -/
lemma empiricalRegion_def [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z)) (D : X → X → ℝ) :
    empiricalRegion P_XZ D = ⋃ γ > (0 : ℝ), empiricalRegionGamma P_XZ D γ := by rfl

/-- Information RDP region $\mathcal{R}^{(s)} = \bigcup_{\gamma > 0} \mathcal{R}_\gamma^{(s)}$. -/
@[nolint defsWithUnderscore]
def strongRegion [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z)) (D : X → X → ℝ) :
    Set (ℝ × ℝ × ℝ × ℝ) := ⋃ γ > (0 : ℝ), strongRegionGamma P_XZ D γ

/-- Definitional unfolding of `strongRegion`. -/
lemma strongRegion_def [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z)) (D : X → X → ℝ) :
    strongRegion P_XZ D = ⋃ γ > (0 : ℝ), strongRegionGamma P_XZ D γ := by rfl

/-- Unsplit auxiliary-variable strong-perception $\gamma$-region (lines 374–381 & Eqs. (3)–(4)). -/
@[expose, nolint defsWithUnderscore]
def strongFullRegionGamma [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z)) (D : X → X → ℝ) (γ : ℝ) :
    Set (ℝ × ℝ × ℝ × ℝ) :=
  {t | ∃ (k : ℕ) (W_U : X × Z → PMF (Fin (k + 1))) (W_Y : Fin (k + 1) × Z → PMF X),
    0 ≤ t.2.1 ∧ singleLetterCondMutualInfo P_XZ W_U + γ ≤ t.1 ∧
    auxOutputCondMutualInfo P_XZ W_U W_Y + γ ≤ t.1 + t.2.1 ∧
    singleLetterDistortion P_XZ D (auxInducedChannel W_U W_Y) ≤ t.2.2.1 ∧
    asympProductTV (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ (auxInducedChannel W_U W_Y)) ≤
      t.2.2.2}

/-- Definitional unfolding of `strongFullRegionGamma`. -/
lemma strongFullRegionGamma_def [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z)) (D : X → X → ℝ)
    (γ : ℝ) : strongFullRegionGamma P_XZ D γ =
      {t | ∃ (k : ℕ) (W_U : X × Z → PMF (Fin (k + 1))) (W_Y : Fin (k + 1) × Z → PMF X),
        0 ≤ t.2.1 ∧ singleLetterCondMutualInfo P_XZ W_U + γ ≤ t.1 ∧
        auxOutputCondMutualInfo P_XZ W_U W_Y + γ ≤ t.1 + t.2.1 ∧
        singleLetterDistortion P_XZ D (auxInducedChannel W_U W_Y) ≤ t.2.2.1 ∧
        asympProductTV (P_XZ.map Prod.fst)
          (singleLetterOutputPMF P_XZ (auxInducedChannel W_U W_Y)) ≤ t.2.2.2} := by rfl

/-- Unsplit auxiliary-variable strong-perception region. -/
@[nolint defsWithUnderscore]
def strongFullRegion [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z)) (D : X → X → ℝ) :
    Set (ℝ × ℝ × ℝ × ℝ) := ⋃ γ > (0 : ℝ), strongFullRegionGamma P_XZ D γ

/-- Definitional unfolding of `strongFullRegion`. -/
lemma strongFullRegion_def [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z)) (D : X → X → ℝ) :
    strongFullRegion P_XZ D = ⋃ γ > (0 : ℝ), strongFullRegionGamma P_XZ D γ := by rfl

/-- Operational achievability under empirical perception (Definition 4, lines 232–240). -/
@[expose, nolint defsWithUnderscore]
def IsAchievableEmpirical [Fintype X] (P_XZ : PMF (X × Z)) (D : X → X → ℝ)
    (R R₀ Δ «Π» : ℝ) : Prop :=
  0 ≤ R ∧ 0 ≤ R₀ ∧ ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
    ∃ (_ : NeZero n) (M M₀ : ℕ) (_ : NeZero M₀) (C : CondRDPCode X Z n M M₀),
      (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (R + ε)) ∧ (M₀ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (R₀ + ε)) ∧
      codeExpectedDistortion P_XZ D C ≤ Δ + ε ∧ codeEmpiricalPerception P_XZ C ≤ «Π» + ε

/-- Definitional unfolding of `IsAchievableEmpirical`. -/
lemma isAchievableEmpirical_def [Fintype X] (P_XZ : PMF (X × Z)) (D : X → X → ℝ)
    (R R₀ Δ «Π» : ℝ) : IsAchievableEmpirical P_XZ D R R₀ Δ «Π» ↔
      0 ≤ R ∧ 0 ≤ R₀ ∧ ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
        ∃ (_ : NeZero n) (M M₀ : ℕ) (_ : NeZero M₀) (C : CondRDPCode X Z n M M₀),
          (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (R + ε)) ∧
          (M₀ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (R₀ + ε)) ∧
          codeExpectedDistortion P_XZ D C ≤ Δ + ε ∧
          codeEmpiricalPerception P_XZ C ≤ «Π» + ε := by rfl

/-- Operational achievability under strong perception (Definition 4, lines 232–242). -/
@[expose, nolint defsWithUnderscore]
def IsAchievableStrong [Fintype X] (P_XZ : PMF (X × Z)) (D : X → X → ℝ)
    (R R₀ Δ «Π» : ℝ) : Prop :=
  0 ≤ R ∧ 0 ≤ R₀ ∧ ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
    ∃ (_ : NeZero n) (M M₀ : ℕ) (_ : NeZero M₀) (C : CondRDPCode X Z n M M₀),
      (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (R + ε)) ∧ (M₀ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (R₀ + ε)) ∧
      codeExpectedDistortion P_XZ D C ≤ Δ + ε ∧ codeStrongPerception P_XZ C ≤ «Π» + ε

/-- Definitional unfolding of `IsAchievableStrong`. -/
lemma isAchievableStrong_def [Fintype X] (P_XZ : PMF (X × Z)) (D : X → X → ℝ)
    (R R₀ Δ «Π» : ℝ) : IsAchievableStrong P_XZ D R R₀ Δ «Π» ↔
      0 ≤ R ∧ 0 ≤ R₀ ∧ ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
        ∃ (_ : NeZero n) (M M₀ : ℕ) (_ : NeZero M₀) (C : CondRDPCode X Z n M M₀),
          (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (R + ε)) ∧
          (M₀ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (R₀ + ε)) ∧
          codeExpectedDistortion P_XZ D C ≤ Δ + ε ∧
          codeStrongPerception P_XZ C ≤ «Π» + ε := by rfl

/-- Operational achievability under strong perception with i.i.d. $(Y^n, Z^n)$ (Thm. 2.2). -/
@[expose, nolint defsWithUnderscore]
def IsAchievableStrongIID [Fintype X] (P_XZ : PMF (X × Z)) (D : X → X → ℝ)
    (R R₀ Δ «Π» : ℝ) : Prop :=
  0 ≤ R ∧ 0 ≤ R₀ ∧ ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
    ∃ (_ : NeZero n) (M M₀ : ℕ) (_ : NeZero M₀) (C : CondRDPCode X Z n M M₀)
      (W_YZ : Z → PMF X),
      (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (R + ε)) ∧ (M₀ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (R₀ + ε)) ∧
      codeOutputSideInfoPMF P_XZ C =
        (PMF.pi fun _ : Fin n ↦ channelJointPMF (P_XZ.map Prod.snd) W_YZ).map
          (fun zy ↦ (fun i ↦ (zy i).2, fun i ↦ (zy i).1)) ∧
      codeExpectedDistortion P_XZ D C ≤ Δ + ε ∧ codeStrongPerception P_XZ C ≤ «Π» + ε

/-- Definitional unfolding of `IsAchievableStrongIID`. -/
lemma isAchievableStrongIID_def [Fintype X] (P_XZ : PMF (X × Z)) (D : X → X → ℝ)
    (R R₀ Δ «Π» : ℝ) : IsAchievableStrongIID P_XZ D R R₀ Δ «Π» ↔
      0 ≤ R ∧ 0 ≤ R₀ ∧ ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
        ∃ (_ : NeZero n) (M M₀ : ℕ) (_ : NeZero M₀) (C : CondRDPCode X Z n M M₀)
          (W_YZ : Z → PMF X),
          (M : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (R + ε)) ∧
          (M₀ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (R₀ + ε)) ∧
          codeOutputSideInfoPMF P_XZ C =
            (PMF.pi fun _ : Fin n ↦ channelJointPMF (P_XZ.map Prod.snd) W_YZ).map
              (fun zy ↦ (fun i ↦ (zy i).2, fun i ↦ (zy i).1)) ∧
          codeExpectedDistortion P_XZ D C ≤ Δ + ε ∧
          codeStrongPerception P_XZ C ≤ «Π» + ε := by rfl

/-- Every i.i.d.-output strong-achievable tuple is strong-achievable. -/
theorem IsAchievableStrongIID.isAchievableStrong [Fintype X] {P_XZ : PMF (X × Z)}
    {D : X → X → ℝ} {R R₀ Δ «Π» : ℝ}
    (h : IsAchievableStrongIID P_XZ D R R₀ Δ «Π») :
    IsAchievableStrong P_XZ D R R₀ Δ «Π» := by
  rcases h with ⟨hR, hR₀, hcode⟩
  refine ⟨hR, hR₀, fun ε hε ↦ (hcode ε hε).mono ?_⟩
  rintro n ⟨hn, M, M₀, hM₀, C, _, hM, hM₀_le, _, hΔ, hPi⟩
  exact ⟨hn, M, M₀, hM₀, C, hM, hM₀_le, hΔ, hPi⟩

/-- Operational rate-distortion-perception function $R_{\mathrm{op}}^{(e)}(\Delta, \Pi)$ under
empirical perception (Theorem 2.3, line 321). -/
@[nolint defsWithUnderscore]
def operationalEmpiricalRDP [Fintype X] (P_XZ : PMF (X × Z)) (D : X → X → ℝ)
    (Δ «Π» : ℝ) : ℝ :=
  sInf {R : ℝ | ∃ R₀ : ℝ, IsAchievableEmpirical P_XZ D R R₀ Δ «Π»}

/-- Definitional unfolding of `operationalEmpiricalRDP`. -/
lemma operationalEmpiricalRDP_def [Fintype X] (P_XZ : PMF (X × Z)) (D : X → X → ℝ)
    (Δ «Π» : ℝ) : operationalEmpiricalRDP P_XZ D Δ «Π» =
      sInf {R : ℝ | ∃ R₀ : ℝ, IsAchievableEmpirical P_XZ D R R₀ Δ «Π»} := by rfl

/-- Operational rate-distortion-perception function $R_{\mathrm{op}}^{(s)}(\Delta, \Pi)$ under
strong perception with unrestricted common randomness $R_0 < \infty$ (Theorem 2.4, line 330). -/
@[nolint defsWithUnderscore]
def operationalStrongRDP [Fintype X] (P_XZ : PMF (X × Z)) (D : X → X → ℝ)
    (Δ «Π» : ℝ) : ℝ :=
  sInf {R : ℝ | ∃ R₀ : ℝ, IsAchievableStrong P_XZ D R R₀ Δ «Π»}

/-- Definitional unfolding of `operationalStrongRDP`. -/
lemma operationalStrongRDP_def [Fintype X] (P_XZ : PMF (X × Z)) (D : X → X → ℝ)
    (Δ «Π» : ℝ) : operationalStrongRDP P_XZ D Δ «Π» =
      sInf {R : ℝ | ∃ R₀ : ℝ, IsAchievableStrong P_XZ D R R₀ Δ «Π»} := by rfl

/-- Operational rate-distortion-perception function under strong perception restricted to codes
whose output and side information $(Y^n, Z^n)$ are jointly i.i.d. (Theorem 2.4, line 334). -/
@[nolint defsWithUnderscore]
def operationalStrongIIDRDP [Fintype X] (P_XZ : PMF (X × Z)) (D : X → X → ℝ)
    (Δ «Π» : ℝ) : ℝ :=
  sInf {R : ℝ | ∃ R₀ : ℝ, IsAchievableStrongIID P_XZ D R R₀ Δ «Π»}

/-- Definitional unfolding of `operationalStrongIIDRDP`. -/
lemma operationalStrongIIDRDP_def [Fintype X] (P_XZ : PMF (X × Z)) (D : X → X → ℝ)
    (Δ «Π» : ℝ) : operationalStrongIIDRDP P_XZ D Δ «Π» =
      sInf {R : ℝ | ∃ R₀ : ℝ, IsAchievableStrongIID P_XZ D R R₀ Δ «Π»} := by rfl

/-- Informational conditional rate-distortion-perception function $R^{(e)}(\Delta, \Pi)$ for
empirical perception (Theorem 2.3, line 323). -/
@[nolint defsWithUnderscore]
def infoEmpiricalRDP [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z)) (D : X → X → ℝ)
    (Δ «Π» : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ W_Y : X × Z → PMF X,
    singleLetterDistortion P_XZ D W_Y ≤ Δ ∧
    pmfTVDist (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_Y) ≤ «Π» ∧
    singleLetterCondMutualInfo P_XZ W_Y = r}

/-- Definitional unfolding of `infoEmpiricalRDP`. -/
lemma infoEmpiricalRDP_def [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z)) (D : X → X → ℝ)
    (Δ «Π» : ℝ) : infoEmpiricalRDP P_XZ D Δ «Π» =
      sInf {r : ℝ | ∃ W_Y : X × Z → PMF X,
        singleLetterDistortion P_XZ D W_Y ≤ Δ ∧
        pmfTVDist (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_Y) ≤ «Π» ∧
        singleLetterCondMutualInfo P_XZ W_Y = r} := by rfl

/-- Informational conditional rate-distortion-perception function $R^{(s)}(\Delta, \Pi)$ for
strong perception with infinite common randomness (Theorem 2.4, lines 330–335). -/
@[nolint defsWithUnderscore]
def infoStrongRDP [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z)) (D : X → X → ℝ)
    (Δ «Π» : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ W_Y : X × Z → PMF X,
    singleLetterDistortion P_XZ D W_Y ≤ Δ ∧
    asympProductTV (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_Y) ≤ «Π» ∧
    singleLetterCondMutualInfo P_XZ W_Y = r}

/-- Definitional unfolding of `infoStrongRDP`. -/
lemma infoStrongRDP_def [Fintype X] [Fintype Z] (P_XZ : PMF (X × Z)) (D : X → X → ℝ)
    (Δ «Π» : ℝ) : infoStrongRDP P_XZ D Δ «Π» =
      sInf {r : ℝ | ∃ W_Y : X × Z → PMF X,
        singleLetterDistortion P_XZ D W_Y ≤ Δ ∧
        asympProductTV (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ W_Y) ≤ «Π» ∧
        singleLetterCondMutualInfo P_XZ W_Y = r} := by rfl

end RateRegions

end Papers.arxiv_2305_09318
end
