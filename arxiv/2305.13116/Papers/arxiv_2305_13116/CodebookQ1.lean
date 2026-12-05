module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Hamdi, Deniz Gündüz, "The
   Rate-Distortion-Perception Trade-off with Side Information", arXiv:2305.13116 (v1),
   https://arxiv.org/abs/2305.13116. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13116.SingleLetterKernels
public import PaperLib.InformationTheory.KullbackLeibler.SoftCovering

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Random Codebook and Joint Law $Q^{(1)}$

This module formalizes the random codebook distribution $\mathbb{Q}_{\mathcal{C}^{(n)}}$, the
fixed-codebook joint law $Q^{(1)}$ on $(M, M', J, X^n, Z^n, Y^n, \hat{M}')$, the
likelihood-encoder Markov chain $(M, M') - (X^n, J) - Z^n$, exact marginals, conditional
disintegration of $Y^n$, and the error probability expansion for $\hat{M}' \ne M'$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_13116

section CodebookAndQ1Law

/-- Random codebook indexed by $(m, m', j)$ with codewords in `Fin n → 𝒱`. -/
abbrev Codebook (n : ℕ) (𝒱 : Type*) (R Rc R' ε : ℝ) : Type _ :=
  Fin (msgCard n (R + ε)) → Fin (msgCard n R') → Fin (msgCard n Rc) → (Fin n → 𝒱)

/-- Random codebook distribution $\mathbb{Q}_{\mathcal{C}^{(n)}}$ drawing all codewords i.i.d.
from $p_V^{\otimes n}$. -/
def codebookLaw {𝒱 : Type*} [MeasurableSpace 𝒱] (pV : Measure 𝒱)
    (n : ℕ) (R Rc R' ε : ℝ) : Measure (Codebook n 𝒱 R Rc R' ε) :=
  Measure.pi fun _ ↦ Measure.pi fun _ ↦ Measure.pi fun _ ↦ Measure.pi fun _ : Fin n ↦ pV

theorem codebookLaw_def {𝒱 : Type*} [MeasurableSpace 𝒱] (pV : Measure 𝒱)
    (n : ℕ) (R Rc R' ε : ℝ) :
    codebookLaw pV n R Rc R' ε =
      Measure.pi fun _ ↦ Measure.pi fun _ ↦ Measure.pi fun _ ↦ Measure.pi fun _ : Fin n ↦ pV :=
  (rfl)

instance instIsProbabilityMeasure_codebookLaw {𝒱 : Type*} [MeasurableSpace 𝒱]
    (pV : Measure 𝒱) [IsProbabilityMeasure pV] (n : ℕ) (R Rc R' ε : ℝ) :
    IsProbabilityMeasure (codebookLaw pV n R Rc R' ε) := by
  rw [codebookLaw_def]; infer_instance

/-- Joint sample space $((M, M', J), (X^n, Z^n, Y^n), \hat{M}')$ for $Q^{(1)}$ given a fixed
codebook. -/
abbrev Q1Sample (𝓧 𝓩 : Type*) (n : ℕ) (R Rc R' ε : ℝ) : Type _ :=
  ((Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc)) ×
    ((Fin n → 𝓧) × (Fin n → 𝓩) × (Fin n → 𝓧))) × Fin (msgCard n R')

private abbrev Q1Idx (n : ℕ) (R Rc R' ε : ℝ) : Type :=
  Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc)

private abbrev Q1Pre (𝓧 𝓩 : Type*) (n : ℕ) (R Rc R' ε : ℝ) : Type _ :=
  Q1Idx n R Rc R' ε × ((Fin n → 𝓧) × (Fin n → 𝓩) × (Fin n → 𝓧))

section Q1Proj
variable {𝓧 𝓩 𝒱 : Type*} {n : ℕ} {R Rc R' ε : ℝ}

/-- Message $M$. -/ def q1M (ω : Q1Sample 𝓧 𝓩 n R Rc R' ε) : Fin (msgCard n (R + ε)) := ω.1.1.1
/-- Virtual message $M'$. -/
def q1M' (ω : Q1Sample 𝓧 𝓩 n R Rc R' ε) : Fin (msgCard n R') := ω.1.1.2.1
/-- Common randomness $J$. -/
def q1J (ω : Q1Sample 𝓧 𝓩 n R Rc R' ε) : Fin (msgCard n Rc) := ω.1.1.2.2
/-- Source $X^n$. -/ def q1X (ω : Q1Sample 𝓧 𝓩 n R Rc R' ε) : Fin n → 𝓧 := ω.1.2.1
/-- Side info $Z^n$. -/ def q1Z (ω : Q1Sample 𝓧 𝓩 n R Rc R' ε) : Fin n → 𝓩 := ω.1.2.2.1
/-- Output $Y^n$. -/ def q1Y (ω : Q1Sample 𝓧 𝓩 n R Rc R' ε) : Fin n → 𝓧 := ω.1.2.2.2
/-- Decoded virtual message $\hat{M}'$. -/
def q1M'Hat (ω : Q1Sample 𝓧 𝓩 n R Rc R' ε) : Fin (msgCard n R') := ω.2
/-- Deterministic codeword $V^n = c(M, M', J)$. -/
def q1V (cb : Codebook n 𝒱 R Rc R' ε) (ω : Q1Sample 𝓧 𝓩 n R Rc R' ε) : Fin n → 𝒱 :=
  cb (q1M ω) (q1M' ω) (q1J ω)

theorem q1M_def : (q1M : Q1Sample 𝓧 𝓩 n R Rc R' ε → _) = fun ω ↦ ω.1.1.1 := (rfl)
theorem q1M'_def : (q1M' : Q1Sample 𝓧 𝓩 n R Rc R' ε → _) = fun ω ↦ ω.1.1.2.1 := (rfl)
theorem q1J_def : (q1J : Q1Sample 𝓧 𝓩 n R Rc R' ε → _) = fun ω ↦ ω.1.1.2.2 := (rfl)
theorem q1X_def : (q1X : Q1Sample 𝓧 𝓩 n R Rc R' ε → _) = fun ω ↦ ω.1.2.1 := (rfl)
theorem q1Z_def : (q1Z : Q1Sample 𝓧 𝓩 n R Rc R' ε → _) = fun ω ↦ ω.1.2.2.1 := (rfl)
theorem q1Y_def : (q1Y : Q1Sample 𝓧 𝓩 n R Rc R' ε → _) = fun ω ↦ ω.1.2.2.2 := (rfl)
theorem q1M'Hat_def : (q1M'Hat : Q1Sample 𝓧 𝓩 n R Rc R' ε → _) = fun ω ↦ ω.2 := (rfl)
theorem q1V_def (cb : Codebook n 𝒱 R Rc R' ε) :
    (q1V cb : Q1Sample 𝓧 𝓩 n R Rc R' ε → _) = fun ω ↦ cb (q1M ω) (q1M' ω) (q1J ω) := (rfl)

@[simp] theorem q1M_apply (ω : Q1Sample 𝓧 𝓩 n R Rc R' ε) : q1M ω = ω.1.1.1 := (rfl)
@[simp] theorem q1M'_apply (ω : Q1Sample 𝓧 𝓩 n R Rc R' ε) : q1M' ω = ω.1.1.2.1 := (rfl)
@[simp] theorem q1J_apply (ω : Q1Sample 𝓧 𝓩 n R Rc R' ε) : q1J ω = ω.1.1.2.2 := (rfl)
@[simp] theorem q1X_apply (ω : Q1Sample 𝓧 𝓩 n R Rc R' ε) : q1X ω = ω.1.2.1 := (rfl)
@[simp] theorem q1Z_apply (ω : Q1Sample 𝓧 𝓩 n R Rc R' ε) : q1Z ω = ω.1.2.2.1 := (rfl)
@[simp] theorem q1Y_apply (ω : Q1Sample 𝓧 𝓩 n R Rc R' ε) : q1Y ω = ω.1.2.2.2 := (rfl)
@[simp] theorem q1M'Hat_apply (ω : Q1Sample 𝓧 𝓩 n R Rc R' ε) : q1M'Hat ω = ω.2 := (rfl)
@[simp] theorem q1V_apply (cb : Codebook n 𝒱 R Rc R' ε) (ω : Q1Sample 𝓧 𝓩 n R Rc R' ε) :
    q1V cb ω = cb (q1M ω) (q1M' ω) (q1J ω) := (rfl)

section Measurable
variable [MeasurableSpace 𝓧] [MeasurableSpace 𝓩] [MeasurableSpace 𝒱]
@[fun_prop] theorem measurable_q1M : Measurable (q1M : Q1Sample 𝓧 𝓩 n R Rc R' ε → _) := by
  rw [q1M_def]; fun_prop
@[fun_prop] theorem measurable_q1M' : Measurable (q1M' : Q1Sample 𝓧 𝓩 n R Rc R' ε → _) := by
  rw [q1M'_def]; fun_prop
@[fun_prop] theorem measurable_q1J : Measurable (q1J : Q1Sample 𝓧 𝓩 n R Rc R' ε → _) := by
  rw [q1J_def]; fun_prop
@[fun_prop] theorem measurable_q1X : Measurable (q1X : Q1Sample 𝓧 𝓩 n R Rc R' ε → _) := by
  rw [q1X_def]; fun_prop
@[fun_prop] theorem measurable_q1Z : Measurable (q1Z : Q1Sample 𝓧 𝓩 n R Rc R' ε → _) := by
  rw [q1Z_def]; fun_prop
@[fun_prop] theorem measurable_q1Y : Measurable (q1Y : Q1Sample 𝓧 𝓩 n R Rc R' ε → _) := by
  rw [q1Y_def]; fun_prop
@[fun_prop] theorem measurable_q1M'Hat :
    Measurable (q1M'Hat : Q1Sample 𝓧 𝓩 n R Rc R' ε → _) := by rw [q1M'Hat_def]; fun_prop
@[fun_prop] theorem measurable_q1V (cb : Codebook n 𝒱 R Rc R' ε) :
    Measurable (q1V cb : Q1Sample 𝓧 𝓩 n R Rc R' ε → _) := by
  rw [q1V_def]
  exact (Measurable.of_discrete : Measurable fun p : Q1Idx n R Rc R' ε ↦
    cb p.1 p.2.1 p.2.2).comp (measurable_q1M.prodMk (measurable_q1M'.prodMk measurable_q1J))
end Measurable
end Q1Proj

section Q1LawDefs
variable {𝓧 𝓩 𝒱 : Type*} [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [Nonempty 𝓧]
  [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] [Nonempty 𝓩] [MeasurableSpace 𝒱]

/-- Uniform distribution on $(M, M', J)$. -/
def q1MsgLaw (n : ℕ) (R Rc R' ε : ℝ) :
    Measure (Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc)) :=
  (uniformFinMeasure (msgCard n (R + ε))).prod
    ((uniformFinMeasure (msgCard n R')).prod (uniformFinMeasure (msgCard n Rc)))

theorem q1MsgLaw_def (n : ℕ) (R Rc R' ε : ℝ) :
    q1MsgLaw n R Rc R' ε = (uniformFinMeasure (msgCard n (R + ε))).prod
      ((uniformFinMeasure (msgCard n R')).prod (uniformFinMeasure (msgCard n Rc))) := (rfl)

instance instIsProbabilityMeasure_q1MsgLaw (n : ℕ) {R Rc R' ε : ℝ}
    [NeZero (msgCard n (R + ε))] [NeZero (msgCard n R')] [NeZero (msgCard n Rc)] :
    IsProbabilityMeasure (q1MsgLaw n R Rc R' ε) := by rw [q1MsgLaw_def]; infer_instance

/-- Channel sending $(m, m', j)$ to the product law of $(X^n, Z^n, Y^n)$ under `cb m m' j`. -/
def q1XYZKernel (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] (n : ℕ)
    {R Rc R' ε : ℝ} (cb : Codebook n 𝒱 R Rc R' ε) :
    Kernel (Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc))
      ((Fin n → 𝓧) × (Fin n → 𝓩) × (Fin n → 𝓧)) :=
  ((productKernel (slKernelXYZ_V p) n).comap
    (fun mm'j : Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc) ↦
      cb mm'j.1 mm'j.2.1 mm'j.2.2) Measurable.of_discrete).map
    fun w ↦ (fun t ↦ (w t).1, fun t ↦ (w t).2.1, fun t ↦ (w t).2.2)

theorem q1XYZKernel_def (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] (n : ℕ)
    {R Rc R' ε : ℝ} (cb : Codebook n 𝒱 R Rc R' ε) :
    q1XYZKernel p n cb = ((productKernel (slKernelXYZ_V p) n).comap
      (fun mm'j : Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc) ↦
        cb mm'j.1 mm'j.2.1 mm'j.2.2) Measurable.of_discrete).map
      fun w ↦ (fun t ↦ (w t).1, fun t ↦ (w t).2.1, fun t ↦ (w t).2.2) := (rfl)

instance instIsMarkovKernel_q1XYZKernel (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p]
    (n : ℕ) {R Rc R' ε : ℝ} (cb : Codebook n 𝒱 R Rc R' ε) :
    IsMarkovKernel (q1XYZKernel p n cb) := by
  rw [q1XYZKernel_def]; exact Kernel.IsMarkovKernel.map _ (by fun_prop)

@[simp] theorem q1XYZKernel_apply (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] (n : ℕ)
    {R Rc R' ε : ℝ} (cb : Codebook n 𝒱 R Rc R' ε)
    (mm'j : Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc)) :
    q1XYZKernel p n cb mm'j = (productKernel (slKernelXYZ_V p) n (cb mm'j.1 mm'j.2.1 mm'j.2.2)).map
      fun w ↦ (fun t ↦ (w t).1, fun t ↦ (w t).2.1, fun t ↦ (w t).2.2) := by
  rw [q1XYZKernel_def, Kernel.map_apply _ (by fun_prop), Kernel.comap_apply]

/-- Joint law $Q^{(1)}$ on $(M, M', J, X^n, Z^n, Y^n, \hat{M}')$ given fixed codebook `cb` and
decoder `decM'`. -/
def q1Law (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] (n : ℕ) {R Rc R' ε : ℝ}
    (cb : Codebook n 𝒱 R Rc R' ε)
    (decM' : (Fin n → 𝓩) → Fin (msgCard n Rc) → Fin (msgCard n (R + ε)) → Fin (msgCard n R')) :
    Measure (Q1Sample 𝓧 𝓩 n R Rc R' ε) :=
  (q1MsgLaw n R Rc R' ε ⊗ₘ q1XYZKernel p n cb).map fun q ↦ (q, decM' q.2.2.1 q.1.2.2 q.1.1)

theorem q1Law_def (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] (n : ℕ) {R Rc R' ε : ℝ}
    (cb : Codebook n 𝒱 R Rc R' ε)
    (decM' : (Fin n → 𝓩) → Fin (msgCard n Rc) → Fin (msgCard n (R + ε)) → Fin (msgCard n R')) :
    q1Law p n cb decM' = (q1MsgLaw n R Rc R' ε ⊗ₘ q1XYZKernel p n cb).map
      fun q ↦ (q, decM' q.2.2.1 q.1.2.2 q.1.1) := (rfl)

omit [StandardBorelSpace 𝓧] [Nonempty 𝓧] [StandardBorelSpace 𝓩] [Nonempty 𝓩] in
private lemma measurable_q1Enc {n : ℕ} {R Rc R' ε : ℝ}
    (decM' : (Fin n → 𝓩) → Fin (msgCard n Rc) → Fin (msgCard n (R + ε)) → Fin (msgCard n R'))
    (hdec : Measurable fun q : (Fin n → 𝓩) × Fin (msgCard n Rc) × Fin (msgCard n (R + ε)) ↦
      decM' q.1 q.2.1 q.2.2) :
    Measurable fun q : Q1Pre 𝓧 𝓩 n R Rc R' ε ↦ (q, decM' q.2.2.1 q.1.2.2 q.1.1) :=
  measurable_id.prodMk (hdec.comp (measurable_snd.snd.fst.prodMk
    (measurable_fst.snd.snd.prodMk measurable_fst.fst)))

theorem isProbabilityMeasure_q1Law (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p]
    (n : ℕ) {R Rc R' ε : ℝ}
    [NeZero (msgCard n (R + ε))] [NeZero (msgCard n R')] [NeZero (msgCard n Rc)]
    (cb : Codebook n 𝒱 R Rc R' ε)
    (decM' : (Fin n → 𝓩) → Fin (msgCard n Rc) → Fin (msgCard n (R + ε)) → Fin (msgCard n R'))
    (hdec : Measurable fun q : (Fin n → 𝓩) × Fin (msgCard n Rc) × Fin (msgCard n (R + ε)) ↦
      decM' q.1 q.2.1 q.2.2) :
    IsProbabilityMeasure (q1Law p n cb decM') := by
  rw [q1Law_def]
  exact ⟨by rw [Measure.map_apply (measurable_q1Enc decM' hdec) .univ, preimage_univ, measure_univ]⟩

/-- Channel sending $j$ to the $j$-th subcodebook mixture of $(X^n, Z^n)$ laws. -/
def q1JXZKernel (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] (n : ℕ)
    {R Rc R' ε : ℝ} (cb : Codebook n 𝒱 R Rc R' ε) :
    Kernel (Fin (msgCard n Rc)) ((Fin n → 𝓧) × (Fin n → 𝓩)) :=
  { toFun := fun j ↦ uniformMixture Finset.univ fun mm' :
      Fin (msgCard n (R + ε)) × Fin (msgCard n R') ↦
        (productKernel (slKernelXZ_V p) n (cb mm'.1 mm'.2 j)).map
          (MeasurableEquiv.arrowProdEquivProdArrow 𝓧 𝓩 (Fin n))
    measurable' := Measurable.of_discrete }

theorem q1JXZKernel_def (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] (n : ℕ)
    {R Rc R' ε : ℝ} (cb : Codebook n 𝒱 R Rc R' ε) :
    ⇑(q1JXZKernel p n cb) = fun j ↦ uniformMixture Finset.univ fun mm' :
      Fin (msgCard n (R + ε)) × Fin (msgCard n R') ↦
        (productKernel (slKernelXZ_V p) n (cb mm'.1 mm'.2 j)).map
          (MeasurableEquiv.arrowProdEquivProdArrow 𝓧 𝓩 (Fin n)) := (rfl)

@[simp] theorem q1JXZKernel_apply (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] (n : ℕ)
    {R Rc R' ε : ℝ} (cb : Codebook n 𝒱 R Rc R' ε) (j : Fin (msgCard n Rc)) :
    q1JXZKernel p n cb j = uniformMixture Finset.univ fun mm' :
      Fin (msgCard n (R + ε)) × Fin (msgCard n R') ↦
        (productKernel (slKernelXZ_V p) n (cb mm'.1 mm'.2 j)).map
          (MeasurableEquiv.arrowProdEquivProdArrow 𝓧 𝓩 (Fin n)) := (rfl)

instance instIsMarkovKernel_q1JXZKernel (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p]
    (n : ℕ) {R Rc R' ε : ℝ} [NeZero (msgCard n (R + ε))] [NeZero (msgCard n R')]
    (cb : Codebook n 𝒱 R Rc R' ε) : IsMarkovKernel (q1JXZKernel p n cb) := by
  refine ⟨fun j ↦ isProbabilityMeasure_uniformMixture Finset.univ_nonempty fun mm' _ ↦ ⟨?_⟩⟩
  rw [Measure.map_apply (MeasurableEquiv.arrowProdEquivProdArrow 𝓧 𝓩 (Fin n)).measurable .univ,
    preimage_univ, measure_univ]

end Q1LawDefs

section Q1StructuralProperties

private lemma map_pi_compProd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {n : ℕ} (μ : Fin n → Measure α) [∀ t, IsProbabilityMeasure (μ t)]
    (κ : Fin n → Kernel α β) [∀ t, IsMarkovKernel (κ t)]
    (η : Kernel (Fin n → α) (Fin n → β)) [IsMarkovKernel η]
    (hη : ∀ x, η x = Measure.pi fun t ↦ κ t (x t)) :
    (Measure.pi fun t ↦ μ t ⊗ₘ κ t).map (MeasurableEquiv.arrowProdEquivProdArrow α β (Fin n)) =
      (Measure.pi μ) ⊗ₘ η := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow α β (Fin n)
  let C := Set.image2 (· ×ˢ ·) {s : Set α | MeasurableSet s} {t : Set β | MeasurableSet t}
  have hfin : ∀ t : Fin n, (μ t ⊗ₘ κ t).FiniteSpanningSetsIn C := fun t ↦
    ⟨fun _ ↦ Set.univ, fun _ ↦ ⟨Set.univ, .univ, Set.univ, .univ, univ_prod_univ⟩,
      fun _ ↦ measure_lt_top _ _, iUnion_const Set.univ⟩
  have h_eq : Measure.pi (fun t ↦ μ t ⊗ₘ κ t) = (((Measure.pi μ) ⊗ₘ η).map e.symm) := by
    refine Measure.pi_eq_generateFrom (C := fun _ : Fin n ↦ C)
      (fun _ ↦ generateFrom_prod) (fun _ ↦ isPiSystem_prod) hfin fun R hR ↦ ?_
    choose A hA B hB hAB using fun t ↦ hR t
    have hpre : e.symm ⁻¹' (Set.univ.pi R) = (Set.univ.pi A) ×ˢ (Set.univ.pi B) := by
      ext ⟨x, y⟩
      simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, ← hAB, Set.mem_prod]
      exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun h i ↦ ⟨h.1 i, h.2 i⟩⟩
    rw [Measure.map_apply e.symm.measurable (.univ_pi fun t ↦ (hAB t) ▸ (hA t).prod (hB t)), hpre,
      Measure.compProd_apply_prod (.univ_pi hA) (.univ_pi hB)]
    simp_rw [hη, Measure.pi_pi, Measure.restrict_pi_pi]
    rw [TauCeti.lintegral_fintype_prod_eq_prod _ fun t ↦ (κ t).measurable_coe (hB t)]
    exact Finset.prod_congr rfl fun t _ ↦ by rw [← hAB t, Measure.compProd_apply_prod (hA t) (hB t)]
  rw [h_eq, Measure.map_map e.measurable e.symm.measurable]; simp [e]

private lemma condIndepFun_of_compProd_comap' {Ω α β γ : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace α] [StandardBorelSpace α]
    [Nonempty α] [MeasurableSpace β] [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → γ} (hf : Measurable f)
    {g : Ω → α} (hg : Measurable g) {k : Ω → β} (hk : Measurable k)
    (κ : Kernel β γ) [IsMarkovKernel κ]
    (hjoint : P.map (fun ω ↦ ((k ω, g ω), f ω)) = (P.map (fun ω ↦ (k ω, g ω))) ⊗ₘ κ.prodMkRight α) :
    g ⟂ᵢ[k, hk; P] f := by
  have hcond_kg := condDistrib_ae_eq_of_measure_eq_compProd
    (hk.prodMk hg).aemeasurable hf.aemeasurable hjoint
  have hjoint_kf : P.map (fun ω ↦ (k ω, f ω)) = (P.map k) ⊗ₘ κ := by
    have hlhs : P.map (fun ω ↦ (k ω, f ω)) =
        (P.map (fun ω ↦ ((k ω, g ω), f ω))).map (Prod.map Prod.fst id) := by
      rw [Measure.map_map (measurable_fst.prodMap measurable_id) (by fun_prop)]; rfl
    have hmap_k : (P.map (fun ω ↦ (k ω, g ω))).map Prod.fst = P.map k := by
      rw [Measure.map_map measurable_fst (hk.prodMk hg)]; rfl
    rw [hlhs, hjoint, Kernel.prodMkRight, map_prodMap_compProd_comap_id, hmap_k]
  have hcond_k := condDistrib_ae_eq_of_measure_eq_compProd hk.aemeasurable hf.aemeasurable hjoint_kf
  have hqmp : QuasiMeasurePreserving Prod.fst (P.map (fun ω ↦ (k ω, g ω))) (P.map k) :=
    ⟨measurable_fst.aemeasurable, Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ by
      rw [Measure.map_map measurable_fst (hk.prodMk hg)]; exact hs0⟩
  have hprodMk : (condDistrib f k P).prodMkRight α =ᵐ[P.map (fun ω ↦ (k ω, g ω))]
      κ.prodMkRight α := by
    filter_upwards [hqmp.ae hcond_k] with p hp; simp only [Kernel.prodMkRight_apply, hp]
  rw [condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hf hg hk]
  exact hcond_kg.trans hprodMk.symm

/-- Lebesgue integral under the uniform triple message/common-randomness product law. -/
theorem lintegral_q1MsgLaw {A B C : ℕ} [NeZero A] [NeZero B]
    (g : Fin A × Fin B × Fin C → ℝ≥0∞) :
    ∫⁻ x, g x ∂((uniformFinMeasure A).prod ((uniformFinMeasure B).prod (uniformFinMeasure C))) =
      ((Fintype.card (Fin A × Fin B × Fin C) : ℝ≥0∞)⁻¹ * ∑ x : Fin A × Fin B × Fin C, g x) := by
  have : Measurable g := Measurable.of_discrete
  rw [lintegral_fintype]
  have hcard : (Fintype.card (Fin A × Fin B × Fin C) : ℝ≥0∞)⁻¹ =
      (A : ℝ≥0∞)⁻¹ * ((B : ℝ≥0∞)⁻¹ * (C : ℝ≥0∞)⁻¹) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne A)))
        (Or.inl (ENNReal.natCast_ne_top A)),
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne B)))
        (Or.inl (ENNReal.natCast_ne_top B))]
  rw [hcard, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨a, b, c⟩ _ ↦ ?_
  have hset : ({(a, b, c)} : Set (Fin A × Fin B × Fin C)) = {a} ×ˢ ({b} ×ˢ {c}) := by
    ext ⟨x, y, z⟩; simp
  rw [hset, Measure.prod_prod, Measure.prod_prod, uniformFinMeasure_singleton,
    uniformFinMeasure_singleton, uniformFinMeasure_singleton]; ring

private lemma compProd_map_disintegrate_via {A B Γ Δ Ω₀ : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Γ] [MeasurableSpace Δ]
    [MeasurableSpace Ω₀] (μ : Measure A) [SFinite μ] (κ : Kernel A B) [IsSFiniteKernel κ]
    (η : Kernel Γ Δ) [IsMarkovKernel η]
    (φ₁ : A × B → Γ) (hφ₁ : Measurable φ₁) (φ₂ : A × B → Δ) (hφ₂ : Measurable φ₂)
    (α : A → B → Ω₀) (hα : ∀ a, Measurable (α a)) (μ₁ : A → Measure Ω₀) [∀ a, SFinite (μ₁ a)]
    (ψ₀ : A → Ω₀ → Γ) (hψ₀ : ∀ a, Measurable (ψ₀ a))
    (hcomp : ∀ a b, φ₁ (a, b) = ψ₀ a (α a b))
    (hfiber : ∀ a, (κ a).map (fun b ↦ (α a b, φ₂ (a, b))) =
      μ₁ a ⊗ₘ (η.comap (ψ₀ a) (hψ₀ a))) :
    (μ ⊗ₘ κ).map (fun q ↦ (φ₁ q, φ₂ q)) = ((μ ⊗ₘ κ).map φ₁) ⊗ₘ η := by
  ext s hs
  rw [Measure.map_apply (hφ₁.prodMk hφ₂) hs, Measure.compProd_apply hs,
    lintegral_map (η.measurable_kernel_prodMk_left hs) hφ₁,
    Measure.compProd_apply ((hφ₁.prodMk hφ₂) hs),
    Measure.lintegral_compProd (f := fun a ↦ η (φ₁ a) (Prod.mk (φ₁ a) ⁻¹' s))
      ((η.measurable_kernel_prodMk_left hs).comp hφ₁)]
  refine lintegral_congr fun a ↦ ?_
  have hm₁ : Measurable fun b ↦ φ₁ (a, b) := hφ₁.comp (measurable_const.prodMk measurable_id)
  have hm₂ : Measurable fun b ↦ φ₂ (a, b) := hφ₂.comp (measurable_const.prodMk measurable_id)
  have h1 : (κ a).map (fun b ↦ (φ₁ (a, b), φ₂ (a, b))) = ((κ a).map fun b ↦ φ₁ (a, b)) ⊗ₘ η := by
    have hL : (κ a).map (fun b ↦ (φ₁ (a, b), φ₂ (a, b))) =
        (μ₁ a ⊗ₘ (η.comap (ψ₀ a) (hψ₀ a))).map (Prod.map (ψ₀ a) id) := by
      rw [← hfiber a, Measure.map_map ((hψ₀ a).prodMap measurable_id) ((hα a).prodMk hm₂)]
      simp only [Function.comp_def, Prod.map_apply, id_eq, hcomp]
    have hfst : μ₁ a = ((κ a).map (fun b ↦ (α a b, φ₂ (a, b)))).map Prod.fst := by
      rw [hfiber a, ← Measure.fst, Measure.fst_compProd]
    have hX : (μ₁ a).map (ψ₀ a) = (κ a).map (fun b ↦ φ₁ (a, b)) := by
      rw [hfst, Measure.map_map (hψ₀ a) measurable_fst,
        Measure.map_map ((hψ₀ a).comp measurable_fst) ((hα a).prodMk hm₂)]
      simp only [Function.comp_def, hcomp]
    rw [hL, map_prodMap_compProd_comap_id, hX]
  have hL : κ a (Prod.mk a ⁻¹' ((fun q ↦ (φ₁ q, φ₂ q)) ⁻¹' s)) =
      ((κ a).map (fun b ↦ (φ₁ (a, b), φ₂ (a, b)))) s := by
    rw [Measure.map_apply (hm₁.prodMk hm₂) hs]; rfl
  have hR : ∫⁻ b, η (φ₁ (a, b)) (Prod.mk (φ₁ (a, b)) ⁻¹' s) ∂(κ a) =
      (((κ a).map (fun b ↦ φ₁ (a, b))) ⊗ₘ η) s := by
    rw [Measure.compProd_apply hs, lintegral_map (η.measurable_kernel_prodMk_left hs) hm₁]
  rw [hL, hR, h1]

variable {𝓧 𝓩 𝒱 : Type*} [MeasurableSpace 𝓧] [StandardBorelSpace 𝓧] [Nonempty 𝓧]
  [MeasurableSpace 𝓩] [StandardBorelSpace 𝓩] [Nonempty 𝓩] [MeasurableSpace 𝒱]

theorem productKernel_slKernelXYZ_V_map_XZ (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p]
    (n : ℕ) (v : Fin n → 𝒱) :
    (productKernel (slKernelXYZ_V p) n v).map
        (fun w ↦ (fun t ↦ (w t).1, fun t ↦ (w t).2.1)) =
      (productKernel (slKernelX_V p) n v) ⊗ₘ (productKernel (slKernelZ_X p) n) := by
  have hm_xz : Measurable fun xzy : 𝓧 × 𝓩 × 𝓧 ↦ (xzy.1, xzy.2.1) := by fun_prop
  have h1 : (productKernel (slKernelXYZ_V p) n v).map (fun w t ↦ ((w t).1, (w t).2.1)) =
      Measure.pi fun t ↦ (slKernelX_V p (v t)) ⊗ₘ (slKernelZ_X p) := by
    rw [productKernel_apply, Measure.pi_map_pi fun _ ↦ hm_xz.aemeasurable]
    congr 1; funext t; rw [← Kernel.map_apply _ hm_xz, slKernelXYZ_V_map_XZ p, slKernelXZ_V_apply]
  have h2 := map_pi_compProd (fun t ↦ slKernelX_V p (v t)) (fun _ ↦ slKernelZ_X p)
    (productKernel (slKernelZ_X p) n) (fun x ↦ productKernel_apply _ _ x)
  rw [← h1, Measure.map_map (MeasurableEquiv.arrowProdEquivProdArrow 𝓧 𝓩 (Fin n)).measurable
    (by fun_prop), ← productKernel_apply (slKernelX_V p) n v] at h2
  exact h2

theorem productKernel_slKernelXYZ_V_map_Y (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p]
    (n : ℕ) (v : Fin n → 𝒱) :
    (productKernel (slKernelXYZ_V p) n v).map (fun w t ↦ (w t).2.2) =
      productKernel (slKernelY_V p) n v := by
  rw [productKernel_apply, productKernel_apply,
    Measure.pi_map_pi fun _ ↦ (measurable_snd.snd).aemeasurable]
  congr 1; funext t; exact (slKernelY_V_apply p (v t)).symm

theorem productKernel_slKernelXYZ_V_map_Z (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p]
    (n : ℕ) (v : Fin n → 𝒱) :
    (productKernel (slKernelXYZ_V p) n v).map (fun w t ↦ (w t).2.1) =
      productKernel (slKernelZ_V p) n v := by
  rw [productKernel_apply, productKernel_apply,
    Measure.pi_map_pi fun _ ↦ (measurable_snd.fst).aemeasurable]
  congr 1; funext t; exact (slKernelZ_V_apply p (v t)).symm

theorem productKernel_slKernelXYZ_V_map_XZ_Y (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p]
    (n : ℕ) (v : Fin n → 𝒱) :
    (productKernel (slKernelXYZ_V p) n v).map
        (fun w ↦ ((fun t ↦ (w t).1, fun t ↦ (w t).2.1), fun t ↦ (w t).2.2)) =
      ((productKernel (slKernelXZ_V p) n v).map
        (MeasurableEquiv.arrowProdEquivProdArrow 𝓧 𝓩 (Fin n))) ⊗ₘ
        ((productKernel (slKernelY_ZV p) n).comap
          (fun xz : (Fin n → 𝓧) × (Fin n → 𝓩) ↦ fun t ↦ (xz.2 t, v t))
          (measurable_pi_iff.mpr fun t ↦
            ((measurable_pi_apply t).comp measurable_snd).prodMk measurable_const)) := by
  let κt : Fin n → Kernel (𝓧 × 𝓩) 𝓧 := fun t ↦
    (slKernelY_ZV p).comap (fun xz : 𝓧 × 𝓩 ↦ (xz.2, v t)) (by fun_prop)
  let η : Kernel (Fin n → 𝓧 × 𝓩) (Fin n → 𝓧) :=
    (productKernel (slKernelY_ZV p) n).comap (fun xz t ↦ ((xz t).2, v t))
      (measurable_pi_iff.mpr fun t ↦ (by fun_prop))
  have h2 : (productKernel (slKernelXYZ_V p) n v).map
      (fun w t ↦ (((w t).1, (w t).2.1), (w t).2.2)) =
      Measure.pi fun t ↦ slKernelXZ_V p (v t) ⊗ₘ κt t := by
    rw [productKernel_apply,
      show (fun (w : Fin n → 𝓧 × 𝓩 × 𝓧) (t : Fin n) ↦ (((w t).1, (w t).2.1), (w t).2.2)) =
        fun w t ↦ MeasurableEquiv.prodAssoc.symm (w t) from rfl,
      Measure.pi_map_pi fun _ ↦ MeasurableEquiv.prodAssoc.symm.measurable.aemeasurable]
    congr 1; funext t; rw [slKernelXYZ_V_apply, Measure.map_map
      MeasurableEquiv.prodAssoc.symm.measurable MeasurableEquiv.prodAssoc.measurable]; simp [κt]
  have h3 := map_pi_compProd (fun t ↦ slKernelXZ_V p (v t)) κt η fun x ↦ by
    rw [Kernel.comap_apply, productKernel_apply]; rfl
  rw [← h2, Measure.map_map (MeasurableEquiv.arrowProdEquivProdArrow (𝓧 × 𝓩) 𝓧 (Fin n)).measurable
    (by fun_prop)] at h3
  have h4 := congrArg
    (Measure.map (Prod.map (MeasurableEquiv.arrowProdEquivProdArrow 𝓧 𝓩 (Fin n)) id)) h3
  rw [Measure.map_map ((MeasurableEquiv.arrowProdEquivProdArrow 𝓧 𝓩 (Fin n)).measurable.prodMap
      measurable_id) (by fun_prop), ← productKernel_apply] at h4
  have hcomap : η = ((productKernel (slKernelY_ZV p) n).comap
      (fun xz : (Fin n → 𝓧) × (Fin n → 𝓩) ↦ fun t ↦ (xz.2 t, v t))
      (measurable_pi_iff.mpr fun t ↦
        ((measurable_pi_apply t).comp measurable_snd).prodMk measurable_const)).comap
      (MeasurableEquiv.arrowProdEquivProdArrow 𝓧 𝓩 (Fin n))
      (MeasurableEquiv.arrowProdEquivProdArrow 𝓧 𝓩 (Fin n)).measurable := by
    ext x s hs; rw [Kernel.comap_apply, Kernel.comap_apply, Kernel.comap_apply]; rfl
  rw [hcomap] at h4
  exact h4.trans (map_prodMap_compProd_comap_id (productKernel (slKernelXZ_V p) n v) _
    (MeasurableEquiv.arrowProdEquivProdArrow 𝓧 𝓩 (Fin n)).measurable)

section FixedCodebookLaws
variable (p : Measure (𝓧 × 𝓩 × 𝒱 × 𝓧)) [IsFiniteMeasure p] (n : ℕ)
  {R Rc R' ε : ℝ} [NeZero (msgCard n (R + ε))] [NeZero (msgCard n R')] [NeZero (msgCard n Rc)]
  (cb : Codebook n 𝒱 R Rc R' ε)
  (decM' : (Fin n → 𝓩) → Fin (msgCard n Rc) → Fin (msgCard n (R + ε)) → Fin (msgCard n R'))

omit [NeZero (msgCard n (R + ε))] [NeZero (msgCard n R')] [NeZero (msgCard n Rc)] in
/-- Pushforward of `q1Law` along a projection factoring through the pre-decoder tuple. -/
theorem q1Law_map_preLaw
    (hdec : Measurable fun q : (Fin n → 𝓩) × Fin (msgCard n Rc) × Fin (msgCard n (R + ε)) ↦
      decM' q.1 q.2.1 q.2.2)
    {α : Type*} [MeasurableSpace α]
    (φ : (Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc)) ×
      ((Fin n → 𝓧) × (Fin n → 𝓩) × (Fin n → 𝓧)) → α)
    (hφ : Measurable φ) :
    (q1Law p n cb decM').map (fun ω ↦ φ ω.1) =
      (q1MsgLaw n R Rc R' ε ⊗ₘ q1XYZKernel p n cb).map φ := by
  rw [q1Law_def, show (fun ω : Q1Sample 𝓧 𝓩 n R Rc R' ε ↦ φ ω.1) = φ ∘ Prod.fst from rfl,
    Measure.map_map (hφ.comp measurable_fst) (measurable_q1Enc decM' hdec)]
  rfl

omit [NeZero (msgCard n (R + ε))] [NeZero (msgCard n R')] [NeZero (msgCard n Rc)] in
/-- Deterministic decoder consistency under `q1Law`: $\hat{M}' = \mathrm{dec}(Z^n, J, M)$ a.s. -/
theorem q1Law_ae_mHat_eq
    (hdec : Measurable fun q : (Fin n → 𝓩) × Fin (msgCard n Rc) × Fin (msgCard n (R + ε)) ↦
      decM' q.1 q.2.1 q.2.2) :
    ∀ᵐ ω ∂(q1Law p n cb decM'), q1M'Hat ω = decM' (q1Z ω) (q1J ω) (q1M ω) := by
  have hset : MeasurableSet {ω : Q1Sample 𝓧 𝓩 n R Rc R' ε |
      q1M'Hat ω = decM' (q1Z ω) (q1J ω) (q1M ω)} :=
    measurableSet_eq_fun measurable_q1M'Hat
      (hdec.comp (measurable_q1Z.prodMk (measurable_q1J.prodMk measurable_q1M)))
  rw [q1Law_def, ae_map_iff (measurable_q1Enc decM' hdec).aemeasurable hset]
  exact .of_forall fun _ ↦ rfl

/-- **Likelihood-encoder Markov chain** \eqref{eq:likelihood_encoder}:
$(M, M') - (X^n, J) - Z^n$ under $Q^{(1)}$ for **every** fixed codebook `cb`. -/
theorem q1Law_condIndepFun_MM'_Z
    (hdec : Measurable fun q : (Fin n → 𝓩) × Fin (msgCard n Rc) × Fin (msgCard n (R + ε)) ↦
      decM' q.1 q.2.1 q.2.2) :
    have := isProbabilityMeasure_q1Law p n cb decM' hdec
    (fun ω : Q1Sample 𝓧 𝓩 n R Rc R' ε ↦ (q1M ω, q1M' ω)) ⟂ᵢ[
      (fun ω ↦ (q1X ω, q1J ω)), (measurable_q1X.prodMk measurable_q1J);
      q1Law p n cb decM'] q1Z := by
  have := isProbabilityMeasure_q1Law p n cb decM' hdec
  let κZ : Kernel ((Fin n → 𝓧) × Fin (msgCard n Rc)) (Fin n → 𝓩) :=
    (productKernel (slKernelZ_X p) n).comap Prod.fst measurable_fst
  let η := κZ.prodMkRight (Fin (msgCard n (R + ε)) × Fin (msgCard n R'))
  let φ₁ : Q1Pre 𝓧 𝓩 n R Rc R' ε → _ := fun q ↦ ((q.2.1, q.1.2.2), (q.1.1, q.1.2.1))
  let φ₂ : Q1Pre 𝓧 𝓩 n R Rc R' ε → Fin n → 𝓩 := fun q ↦ q.2.2.1
  have hjoint : (q1Law p n cb decM').map
      (fun ω ↦ (((q1X ω, q1J ω), (q1M ω, q1M' ω)), q1Z ω)) =
      ((q1Law p n cb decM').map (fun ω ↦ ((q1X ω, q1J ω), (q1M ω, q1M' ω)))) ⊗ₘ η := by
    simp only [q1X_apply, q1J_apply, q1M_apply, q1M'_apply, q1Z_apply]
    rw [q1Law_map_preLaw p n cb decM' hdec (fun q ↦ (φ₁ q, φ₂ q)) (by fun_prop),
      q1Law_map_preLaw p n cb decM' hdec φ₁ (by fun_prop)]
    refine compProd_map_disintegrate_via (q1MsgLaw n R Rc R' ε) (q1XYZKernel p n cb) η
      φ₁ (by fun_prop) φ₂ (by fun_prop) (fun _ xzy ↦ xzy.1) (fun _ ↦ by fun_prop)
      (fun mm'j ↦ productKernel (slKernelX_V p) n (cb mm'j.1 mm'j.2.1 mm'j.2.2))
      (fun mm'j x ↦ ((x, mm'j.2.2), (mm'j.1, mm'j.2.1))) (fun _ ↦ by fun_prop) (fun _ _ ↦ rfl)
      fun mm'j ↦ ?_
    have hcomap : η.comap (fun x ↦ ((x, mm'j.2.2), (mm'j.1, mm'j.2.1))) (by fun_prop) =
        productKernel (slKernelZ_X p) n := by
      ext x s hs; simp [η, κZ, Kernel.prodMkRight_apply, Kernel.comap_apply]
    rw [hcomap, q1XYZKernel_apply, Measure.map_map (by fun_prop) (by fun_prop)]
    exact productKernel_slKernelXYZ_V_map_XZ p n (cb mm'j.1 mm'j.2.1 mm'j.2.2)
  exact condIndepFun_of_compProd_comap' measurable_q1Z (measurable_q1M.prodMk measurable_q1M')
    (measurable_q1X.prodMk measurable_q1J) κZ hjoint

omit [NeZero (msgCard n Rc)] in
/-- Marginal distribution of $Y^n$ under $Q^{(1)}$ for a fixed codebook `cb`. -/
theorem q1Law_map_Y
    (hdec : Measurable fun q : (Fin n → 𝓩) × Fin (msgCard n Rc) × Fin (msgCard n (R + ε)) ↦
      decM' q.1 q.2.1 q.2.2) :
    (q1Law p n cb decM').map q1Y = uniformMixture Finset.univ fun
        (mm'j : Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc)) ↦
      productKernel (slKernelY_V p) n (cb mm'j.1 mm'j.2.1 mm'j.2.2) := by
  simp only [q1Y_def]
  rw [q1Law_map_preLaw p n cb decM' hdec (fun q ↦ q.2.2.2) (by fun_prop)]
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, Measure.compProd_apply (hs.preimage (by fun_prop)),
    uniformMixture_apply]
  have hrow : ∀ mm'j : Q1Idx n R Rc R' ε,
      q1XYZKernel p n cb mm'j (Prod.mk mm'j ⁻¹' ((fun q : Q1Pre 𝓧 𝓩 n R Rc R' ε ↦ q.2.2.2) ⁻¹' s)) =
        productKernel (slKernelY_V p) n (cb mm'j.1 mm'j.2.1 mm'j.2.2) s := fun mm'j ↦ by
    rw [q1XYZKernel_apply, Measure.map_apply (by fun_prop)
      (measurable_prodMk_left (hs.preimage (by fun_prop)))]
    exact (Measure.map_apply (by fun_prop) hs).symm.trans
      (congrArg (· s) (productKernel_slKernelXYZ_V_map_Y p n (cb mm'j.1 mm'j.2.1 mm'j.2.2)))
  simp_rw [hrow, q1MsgLaw_def, lintegral_q1MsgLaw]; simp

omit [NeZero (msgCard n Rc)] in
/-- Marginal distribution of $(J, X^n, Z^n)$ under $Q^{(1)}$ for a fixed codebook `cb`. -/
theorem q1Law_map_JXZ
    (hdec : Measurable fun q : (Fin n → 𝓩) × Fin (msgCard n Rc) × Fin (msgCard n (R + ε)) ↦
      decM' q.1 q.2.1 q.2.2) :
    (q1Law p n cb decM').map (fun ω ↦ (q1J ω, (q1X ω, q1Z ω))) =
      (uniformFinMeasure (msgCard n Rc)) ⊗ₘ q1JXZKernel p n cb := by
  simp only [q1J_apply, q1X_apply, q1Z_apply]
  rw [q1Law_map_preLaw p n cb decM' hdec (fun q ↦ (q.1.2.2, (q.2.1, q.2.2.1))) (by fun_prop)]
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs, Measure.compProd_apply (hs.preimage (by fun_prop)),
    Measure.compProd_apply hs]
  let eArrow := MeasurableEquiv.arrowProdEquivProdArrow 𝓧 𝓩 (Fin n)
  have hrow : ∀ mm'j : Q1Idx n R Rc R' ε, q1XYZKernel p n cb mm'j (Prod.mk mm'j ⁻¹'
      ((fun q : Q1Pre 𝓧 𝓩 n R Rc R' ε ↦ (q.1.2.2, (q.2.1, q.2.2.1))) ⁻¹' s)) =
      ((productKernel (slKernelXZ_V p) n (cb mm'j.1 mm'j.2.1 mm'j.2.2)).map eArrow)
        (Prod.mk mm'j.2.2 ⁻¹' s) := fun mm'j ↦ by
    have h1 : (productKernel (slKernelXYZ_V p) n (cb mm'j.1 mm'j.2.1 mm'j.2.2)).map
        (fun w t ↦ ((w t).1, (w t).2.1)) =
        productKernel (slKernelXZ_V p) n (cb mm'j.1 mm'j.2.1 mm'j.2.2) := by
      have hm_xz : Measurable fun xzy : 𝓧 × 𝓩 × 𝓧 ↦ (xzy.1, xzy.2.1) := by fun_prop
      rw [productKernel_apply, productKernel_apply, Measure.pi_map_pi fun _ ↦ hm_xz.aemeasurable]
      congr 1; funext t; rw [← Kernel.map_apply _ hm_xz, slKernelXYZ_V_map_XZ p]
    rw [← h1, Measure.map_map eArrow.measurable (by fun_prop), q1XYZKernel_apply,
      Measure.map_apply (by fun_prop) (measurable_prodMk_left (hs.preimage (by fun_prop))),
      Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]; rfl
  simp_rw [hrow, q1MsgLaw_def, lintegral_q1MsgLaw, lintegral_fintype]
  have hJ : ∀ j : Fin (msgCard n Rc),
      q1JXZKernel p n cb j (Prod.mk j ⁻¹' s) * uniformFinMeasure (msgCard n Rc) {j} =
      (msgCard n Rc : ℝ≥0∞)⁻¹ * ((Fintype.card (Fin (msgCard n (R + ε)) × Fin (msgCard n R')) :
        ℝ≥0∞)⁻¹ * ∑ mm' : Fin (msgCard n (R + ε)) × Fin (msgCard n R'),
          ((productKernel (slKernelXZ_V p) n (cb mm'.1 mm'.2 j)).map eArrow) (Prod.mk j ⁻¹' s)) :=
    fun j ↦ by rw [mul_comm, uniformFinMeasure_singleton, q1JXZKernel_apply, uniformMixture_apply,
      Finset.card_univ]
  simp_rw [hJ]
  have hsum : ∑ mm'j : Q1Idx n R Rc R' ε,
        ((productKernel (slKernelXZ_V p) n (cb mm'j.1 mm'j.2.1 mm'j.2.2)).map eArrow)
          (Prod.mk mm'j.2.2 ⁻¹' s) =
      ∑ j : Fin (msgCard n Rc), ∑ mm' : Fin (msgCard n (R + ε)) × Fin (msgCard n R'),
        ((productKernel (slKernelXZ_V p) n (cb mm'.1 mm'.2 j)).map eArrow) (Prod.mk j ⁻¹' s) :=
    (Fintype.sum_equiv ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodComm _ _)) _
      (fun jm ↦ ((productKernel (slKernelXZ_V p) n (cb jm.2.1 jm.2.2 jm.1)).map eArrow)
        (Prod.mk jm.1 ⁻¹' s)) fun ⟨_, _, _⟩ ↦ rfl).trans (Fintype.sum_prod_type _)
  rw [hsum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rw [ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne _)))
      (Or.inl (ENNReal.natCast_ne_top _)),
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne _)))
      (Or.inl (ENNReal.natCast_ne_top _)),
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne _)))
      (Or.inl (ENNReal.natCast_ne_top _))]
  ring

omit [NeZero (msgCard n (R + ε))] [NeZero (msgCard n R')] [NeZero (msgCard n Rc)] in
/-- Disintegration of $Q^{(1)}$ showing the conditional law of $Y^n$ given
$(M, M', J, X^n, Z^n, \hat{M}')$ equals `productKernel (slKernelY_ZV p) n (Z^n, V^n)`. -/
theorem q1Law_map_prod_Y_eq_compProd
    (hdec : Measurable fun q : (Fin n → 𝓩) × Fin (msgCard n Rc) × Fin (msgCard n (R + ε)) ↦
      decM' q.1 q.2.1 q.2.2) :
    (q1Law p n cb decM').map
        (fun ω ↦ (((q1M ω, q1M' ω, q1J ω), (q1X ω, q1Z ω), q1M'Hat ω), q1Y ω)) =
      ((q1Law p n cb decM').map
        (fun ω ↦ ((q1M ω, q1M' ω, q1J ω), (q1X ω, q1Z ω), q1M'Hat ω))) ⊗ₘ
        ((productKernel (slKernelY_ZV p) n).comap
          (fun q : (Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc)) ×
              ((Fin n → 𝓧) × (Fin n → 𝓩)) × Fin (msgCard n R') ↦
            fun t : Fin n ↦ (q.2.1.2 t, cb q.1.1 q.1.2.1 q.1.2.2 t))
          ((measurable_pi_iff.mpr fun t ↦
            ((measurable_pi_apply t).comp measurable_snd.fst.snd).prodMk
              ((Measurable.of_discrete : Measurable
                fun mm'j : Fin (msgCard n (R + ε)) × Fin (msgCard n R') × Fin (msgCard n Rc) ↦
                  cb mm'j.1 mm'j.2.1 mm'j.2.2 t).comp measurable_fst)))) := by
  let κY_full := (productKernel (slKernelY_ZV p) n).comap
    (fun q : Q1Idx n R Rc R' ε × ((Fin n → 𝓧) × (Fin n → 𝓩)) × Fin (msgCard n R') ↦
      fun t : Fin n ↦ (q.2.1.2 t, cb q.1.1 q.1.2.1 q.1.2.2 t))
    (measurable_pi_iff.mpr fun t ↦ ((measurable_pi_apply t).comp measurable_snd.fst.snd).prodMk
      ((Measurable.of_discrete : Measurable
        fun mm'j : Q1Idx n R Rc R' ε ↦ cb mm'j.1 mm'j.2.1 mm'j.2.2 t).comp measurable_fst))
  let φ₀ : Q1Pre 𝓧 𝓩 n R Rc R' ε → _ := fun q ↦ (q.1, (q.2.1, q.2.2.1), decM' q.2.2.1 q.1.2.2 q.1.1)
  have hφ₀ : Measurable φ₀ := measurable_fst.prodMk
    ((measurable_snd.fst.prodMk measurable_snd.snd.fst).prodMk
      (hdec.comp (measurable_snd.snd.fst.prodMk
        (measurable_fst.snd.snd.prodMk measurable_fst.fst))))
  have hmL : (q1Law p n cb decM').map
      (fun ω ↦ (((q1M ω, q1M' ω, q1J ω), (q1X ω, q1Z ω), q1M'Hat ω), q1Y ω)) =
      (q1MsgLaw n R Rc R' ε ⊗ₘ q1XYZKernel p n cb).map fun q ↦ (φ₀ q, q.2.2.2) := by
    rw [q1Law_def, Measure.map_map (by fun_prop) (measurable_q1Enc decM' hdec)]; rfl
  have hmR : (q1Law p n cb decM').map
      (fun ω ↦ ((q1M ω, q1M' ω, q1J ω), (q1X ω, q1Z ω), q1M'Hat ω)) =
      (q1MsgLaw n R Rc R' ε ⊗ₘ q1XYZKernel p n cb).map φ₀ := by
    rw [q1Law_def, Measure.map_map (by fun_prop) (measurable_q1Enc decM' hdec)]; rfl
  rw [hmL, hmR]
  have hxz_meas : ∀ mm'j : Q1Idx n R Rc R' ε,
      Measurable fun xz : (Fin n → 𝓧) × (Fin n → 𝓩) ↦ (mm'j, xz, decM' xz.2 mm'j.2.2 mm'j.1) :=
    fun mm'j ↦ measurable_const.prodMk (measurable_id.prodMk (hdec.comp
      (measurable_snd.prodMk (measurable_const : Measurable fun _ : (Fin n → 𝓧) × (Fin n → 𝓩) ↦
        (mm'j.2.2, mm'j.1)))))
  refine compProd_map_disintegrate_via (q1MsgLaw n R Rc R' ε) (q1XYZKernel p n cb) κY_full
    φ₀ hφ₀ (fun q ↦ q.2.2.2) (by fun_prop) (fun _ xzy ↦ (xzy.1, xzy.2.1))
    (fun _ ↦ by fun_prop)
    (fun mm'j ↦ (productKernel (slKernelXZ_V p) n (cb mm'j.1 mm'j.2.1 mm'j.2.2)).map
      (MeasurableEquiv.arrowProdEquivProdArrow 𝓧 𝓩 (Fin n)))
    (fun mm'j xz ↦ (mm'j, xz, decM' xz.2 mm'j.2.2 mm'j.1)) hxz_meas
    (fun _ _ ↦ rfl) fun mm'j ↦ ?_
  have hcomap : κY_full.comap (fun xz ↦ (mm'j, xz, decM' xz.2 mm'j.2.2 mm'j.1)) (hxz_meas mm'j) =
      (productKernel (slKernelY_ZV p) n).comap
        (fun xz : (Fin n → 𝓧) × (Fin n → 𝓩) ↦ fun t ↦ (xz.2 t, cb mm'j.1 mm'j.2.1 mm'j.2.2 t))
        (measurable_pi_iff.mpr fun t ↦
          ((measurable_pi_apply t).comp measurable_snd).prodMk measurable_const) := by
    ext xz s hs; rw [Kernel.comap_apply, Kernel.comap_apply]; rfl
  rw [hcomap, q1XYZKernel_apply, Measure.map_map (by fun_prop) (by fun_prop)]
  exact productKernel_slKernelXYZ_V_map_XZ_Y p n (cb mm'j.1 mm'j.2.1 mm'j.2.2)

omit [NeZero (msgCard n Rc)] in
theorem q1Law_real_mHat_ne_m'
    (hdec : Measurable fun q : (Fin n → 𝓩) × Fin (msgCard n Rc) × Fin (msgCard n (R + ε)) ↦
      decM' q.1 q.2.1 q.2.2) :
    (q1Law p n cb decM').real {ω | q1M'Hat ω ≠ q1M' ω} =
      (msgCard n (R + ε) : ℝ)⁻¹ * ∑ m : Fin (msgCard n (R + ε)),
        (msgCard n Rc : ℝ)⁻¹ * ∑ j : Fin (msgCard n Rc),
          (msgCard n R' : ℝ)⁻¹ * ∑ m' : Fin (msgCard n R'),
            (productKernel (slKernelZ_V p) n (cb m m' j)).real {z | decM' z j m ≠ m'} := by
  let E : Set (Q1Pre 𝓧 𝓩 n R Rc R' ε) := {q | decM' q.2.2.1 q.1.2.2 q.1.1 ≠ q.1.2.1}
  have hE : MeasurableSet E := measurableSet_diagonal.compl.preimage
    ((hdec.comp (measurable_snd.snd.fst.prodMk (measurable_fst.snd.snd.prodMk
      measurable_fst.fst))).prodMk measurable_fst.snd.fst)
  have hS : MeasurableSet {ω : Q1Sample 𝓧 𝓩 n R Rc R' ε | q1M'Hat ω ≠ q1M' ω} :=
    measurableSet_diagonal.compl.preimage (measurable_q1M'Hat.prodMk measurable_q1M')
  rw [measureReal_def, q1Law_def, Measure.map_apply (measurable_q1Enc decM' hdec) hS]
  change ((q1MsgLaw n R Rc R' ε ⊗ₘ q1XYZKernel p n cb) E).toReal = _
  rw [Measure.compProd_apply hE]
  have hrow : ∀ mm'j : Q1Idx n R Rc R' ε, q1XYZKernel p n cb mm'j (Prod.mk mm'j ⁻¹' E) =
      productKernel (slKernelZ_V p) n (cb mm'j.1 mm'j.2.1 mm'j.2.2)
        {z | decM' z mm'j.2.2 mm'j.1 ≠ mm'j.2.1} := fun mm'j ↦ by
    have hZ : MeasurableSet {z : Fin n → 𝓩 | decM' z mm'j.2.2 mm'j.1 ≠ mm'j.2.1} :=
      ((measurableSet_singleton _).compl).preimage (hdec.comp (measurable_id.prodMk
        (measurable_const : Measurable fun _ : Fin n → 𝓩 ↦ (mm'j.2.2, mm'j.1))))
    have hmp : Measurable fun w : Fin n → 𝓧 × 𝓩 × 𝓧 ↦ fun t ↦ (w t).2.1 :=
      measurable_pi_iff.mpr fun t ↦ measurable_snd.fst.comp (measurable_pi_apply t)
    rw [q1XYZKernel_apply, Measure.map_apply (by fun_prop) (measurable_prodMk_left hE),
      ← productKernel_slKernelXYZ_V_map_Z p n (cb mm'j.1 mm'j.2.1 mm'j.2.2),
      Measure.map_apply hmp hZ]
    rfl
  simp_rw [hrow, q1MsgLaw_def, lintegral_q1MsgLaw]
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  simp only [measureReal_def, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m' _ ↦ by ring

end FixedCodebookLaws

end Q1StructuralProperties

end CodebookAndQ1Law

end Papers.arxiv_2305_13116
