module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mads Stehr, Anders Rønn-Nielsen, "Extremes
   of regularly varying stochastic volatility fields", arXiv:2301.10113v1,
   https://arxiv.org/abs/2301.10113v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10113.ExtremalRepresentation
public import Papers.arxiv_2301_10113.SpectralLimit

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Extremal Functional Helpers and Truncation Machinery (Sections 3 and 5)

Formalizes the truncation functions `truncFun` (`f^K`), `tailTruncFun` (`\overline{f}^K`),
`tailMom`, the extremal functional definitions (`etaTruncField`, `etaLimit`, `etaTruncErgodicConst`,
`etaErgodicConst`, `extremalIndex`), and conditional-expectation / tail-moment / future-box helper
lemmas used by `Papers/arxiv_2301_10113/ExtremalFunctional.lean` (Lemmas 3–5, Theorem 1, and
Corollaries 1–4) from Mads Stehr and Anders Rønn-Nielsen, *Extremes of regularly varying
stochastic volatility fields* (`arXiv:2301.10113v1`).
-/

@[expose] public section

open Filter Function MeasureTheory PaperLib.MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2301_10113

/-! ### 1. Truncation Functions and Extremal Functional Definitions -/

section Definitions

/-- Truncation `f^K(y) = y · 1_{|y| ≤ K}` from Section 5. -/
noncomputable def truncFun (K y : ℝ) : ℝ := if |y| ≤ K then y else 0
/-- Tail truncation `\overline{f}^K(y) = y · 1_{|y| > K}` from Section 5. -/
noncomputable def tailTruncFun (K y : ℝ) : ℝ := if K < |y| then y else 0

lemma truncFun_def (K y : ℝ) : truncFun K y = if |y| ≤ K then y else 0 := by rfl
lemma tailTruncFun_def (K y : ℝ) : tailTruncFun K y = if K < |y| then y else 0 := by rfl
lemma truncFun_add_tailTruncFun (K y : ℝ) : truncFun K y + tailTruncFun K y = y := by
  dsimp [truncFun, tailTruncFun]; by_cases h : |y| ≤ K <;> simp [h, not_lt.mpr, not_le.mp]
lemma abs_truncFun_le_abs (K y : ℝ) : |truncFun K y| ≤ |y| := by
  dsimp [truncFun]; split_ifs <;> simp
lemma abs_tailTruncFun_le_abs (K y : ℝ) : |tailTruncFun K y| ≤ |y| := by
  dsimp [tailTruncFun]; split_ifs <;> simp
lemma abs_truncFun_le {K : ℝ} (hK : 0 ≤ K) (y : ℝ) : |truncFun K y| ≤ K := by
  dsimp [truncFun]; split_ifs with h <;> [exact h; simpa using hK]
lemma measurable_truncFun (K : ℝ) : Measurable (truncFun K) :=
  Measurable.ite (measurableSet_Iic.preimage continuous_abs.measurable) measurable_id
    measurable_const
lemma measurable_tailTruncFun (K : ℝ) : Measurable (tailTruncFun K) :=
  Measurable.ite (measurableSet_Ioi.preimage continuous_abs.measurable) measurable_id
    measurable_const

lemma fieldMaxLe_truncFun_anti {Ω : Type*} {d : ℕ} {R : (Fin d → ℤ) → Ω → ℝ}
    (y : (Fin d → ℤ) → ℝ) (A : Finset (Fin d → ℤ)) {K₁ K₂ r : ℝ} (hK : K₁ ≤ K₂) (hr : 0 ≤ r) :
    fieldMaxLe (fun v ω ↦ truncFun K₂ (y v) * R v ω) A r ⊆
      fieldMaxLe (fun v ω ↦ truncFun K₁ (y v) * R v ω) A r := fun _ hω ↦
  mem_fieldMaxLe_iff.mpr fun v hv ↦ by
    have hv₂ := mem_fieldMaxLe_iff.mp hω v hv
    by_cases h1 : |y v| ≤ K₁
    exacts [by simpa [truncFun, h1, h1.trans hK] using hv₂, by simpa [truncFun, h1] using hr]
lemma fieldMaxLe_subset_truncFun {Ω : Type*} {d : ℕ} {R : (Fin d → ℤ) → Ω → ℝ}
    (y : (Fin d → ℤ) → ℝ) (A : Finset (Fin d → ℤ)) (K : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    fieldMaxLe (fun v ω ↦ y v * R v ω) A r ⊆
      fieldMaxLe (fun v ω ↦ truncFun K (y v) * R v ω) A r := fun _ hω ↦
  mem_fieldMaxLe_iff.mpr fun v hv ↦ by
    dsimp [truncFun]; split_ifs; exacts [mem_fieldMaxLe_iff.mp hω v hv, by simpa using hr]
lemma fieldMaxLe_eq_inter_truncFun_tailTruncFun {Ω : Type*} {d : ℕ} {R : (Fin d → ℤ) → Ω → ℝ}
    (y : (Fin d → ℤ) → ℝ) (A : Finset (Fin d → ℤ)) (K : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    fieldMaxLe (fun v ω ↦ y v * R v ω) A r =
      fieldMaxLe (fun v ω ↦ truncFun K (y v) * R v ω) A r ∩
      fieldMaxLe (fun v ω ↦ tailTruncFun K (y v) * R v ω) A r := by
  ext ω; simp only [Set.mem_inter_iff, mem_fieldMaxLe_iff]
  refine ⟨fun h ↦ ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩, fun ⟨h1, h2⟩ v hv ↦ ?_⟩
  · dsimp [truncFun]; split_ifs; exacts [h v hv, by simpa using hr]
  · dsimp [tailTruncFun]; split_ifs; exacts [h v hv, by simpa using hr]
  · by_cases hle : |y v| ≤ K
    exacts [by simpa [truncFun, hle] using h1 v hv,
      by simpa [tailTruncFun, not_le.mp hle] using h2 v hv]

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

/-- Truncated volatility field `f^K(Y)` preserves `SatisfiesSVFieldAssumptions`. -/
theorem SatisfiesSVFieldAssumptions.trunc_Y {P : Measure Ω} {D : ℕ → Finset (Fin d → ℤ)}
    {t_seq : ℕ → Fin d → ℕ} {lo : LinearOrder (Fin d → ℤ)} {Y Z : (Fin d → ℤ) → Ω → ℝ}
    {Zt : ℕ → (Fin d → ℤ) → Ω → ℝ} {α p : ℝ} {Θt : ℕ → ∀ m : ℕ, Measure (CubeSphere d m)}
    {Cplus Cminus : ℕ → ℝ}
    (h : SatisfiesSVFieldAssumptions P D t_seq lo Y Z Zt α p Θt Cplus Cminus) (K : ℝ) :
    SatisfiesSVFieldAssumptions P D t_seq lo (fun v ω ↦ truncFun K (Y v ω)) Z Zt α p Θt
      Cplus Cminus :=
  h.comp_Y (measurable_truncFun K) zero_le_one fun r ↦ by simpa using abs_truncFun_le_abs K r

/-- Tail-truncated volatility field `\overline{f}^K(Y)` preserves `SatisfiesSVFieldAssumptions`. -/
theorem SatisfiesSVFieldAssumptions.tailTrunc_Y {P : Measure Ω} {D : ℕ → Finset (Fin d → ℤ)}
    {t_seq : ℕ → Fin d → ℕ} {lo : LinearOrder (Fin d → ℤ)} {Y Z : (Fin d → ℤ) → Ω → ℝ}
    {Zt : ℕ → (Fin d → ℤ) → Ω → ℝ} {α p : ℝ} {Θt : ℕ → ∀ m : ℕ, Measure (CubeSphere d m)}
    {Cplus Cminus : ℕ → ℝ}
    (h : SatisfiesSVFieldAssumptions P D t_seq lo Y Z Zt α p Θt Cplus Cminus) (K : ℝ) :
    SatisfiesSVFieldAssumptions P D t_seq lo (fun v ω ↦ tailTruncFun K (Y v ω)) Z Zt α p Θt
      Cplus Cminus :=
  h.comp_Y (measurable_tailTruncFun K) zero_le_one fun r ↦ by
    simpa using abs_tailTruncFun_le_abs K r

/-- Breiman marginal tail-scale factor `𝔼[(Y_0)_+^α] + ((1 - p) / p) 𝔼[(Y_0)_-^α]` from
Eq. `\label{eq:tailofY0Z0}`. -/
noncomputable def breimanMomentScale (P : Measure Ω) (Y : (Fin d → ℤ) → Ω → ℝ) (α p : ℝ) : ℝ :=
  (∫ ω, (max (Y 0 ω) 0) ^ α ∂P) + ((1 - p) / p) * (∫ ω, (max (-Y 0 ω) 0) ^ α ∂P)
lemma breimanMomentScale_def (P : Measure Ω) (Y : (Fin d → ℤ) → Ω → ℝ) (α p : ℝ) :
    breimanMomentScale P Y α p =
      (∫ ω, (max (Y 0 ω) 0) ^ α ∂P) + ((1 - p) / p) * (∫ ω, (max (-Y 0 ω) 0) ^ α ∂P) := by rfl

section EtaDefs
variable (P : Measure Ω) (Y : (Fin d → ℤ) → Ω → ℝ) (lo : LinearOrder (Fin d → ℤ))

/-- Truncated conditional extremal functional `\eta^{t,K,m}((y_v))` from Theorem 1. -/
noncomputable def etaTruncField (K m : ℕ) (α : ℝ) (Θm : Measure (CubeSphere d m))
    (y : (Fin d → ℤ) → ℝ) : ℝ :=
  ((fieldLaw P Y)[fun w ↦ spectralClusterMoment lo m α Θm (fun v ↦ truncFun (K : ℝ) (w v)) |
    strictFieldInvariantSigma d] y) /
    ∫ θ, (max (θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ α ∂Θm
lemma etaTruncField_def (K m : ℕ) (α : ℝ) (Θm : Measure (CubeSphere d m)) (y : (Fin d → ℤ) → ℝ) :
    etaTruncField P Y lo K m α Θm y =
      ((fieldLaw P Y)[fun w ↦ spectralClusterMoment lo m α Θm (fun v ↦ truncFun (K : ℝ) (w v)) |
        strictFieldInvariantSigma d] y) /
        ∫ θ, (max (θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ α ∂Θm := by rfl

/-- Inner `m`-limit `\lim_{m → ∞} \eta^{t,K,m}((y_v))` at fixed `t` and `K`. -/
noncomputable def etaTruncMLimit (K : ℕ) (α : ℝ) (Θ : ∀ m : ℕ, Measure (CubeSphere d m))
    (y : (Fin d → ℤ) → ℝ) : ℝ :=
  limUnder atTop fun m : ℕ ↦ etaTruncField P Y lo K m α (Θ m) y
lemma etaTruncMLimit_def (K : ℕ) (α : ℝ) (Θ : ∀ m : ℕ, Measure (CubeSphere d m))
    (y : (Fin d → ℤ) → ℝ) :
    etaTruncMLimit P Y lo K α Θ y =
      limUnder atTop fun m : ℕ ↦ etaTruncField P Y lo K m α (Θ m) y := by rfl

/-- Approximating-field extremal functional `\lim_{K → ∞} \lim_{m → ∞} \eta^{t,K,m}((y_v))`. -/
noncomputable def etaZtLimit (α : ℝ) (Θ : ∀ m : ℕ, Measure (CubeSphere d m))
    (y : (Fin d → ℤ) → ℝ) : ℝ :=
  limUnder atTop fun K : ℕ ↦ etaTruncMLimit P Y lo K α Θ y
lemma etaZtLimit_def (α : ℝ) (Θ : ∀ m : ℕ, Measure (CubeSphere d m)) (y : (Fin d → ℤ) → ℝ) :
    etaZtLimit P Y lo α Θ y = limUnder atTop fun K : ℕ ↦ etaTruncMLimit P Y lo K α Θ y := by rfl

/-- Conditional extremal functional `\eta((y_v)) = \lim_t \lim_K \lim_m \eta^{t,K,m}((y_v))`
from Theorem 1. -/
noncomputable def etaLimit (α : ℝ) (Θt : ℕ → ∀ m : ℕ, Measure (CubeSphere d m))
    (y : (Fin d → ℤ) → ℝ) : ℝ :=
  limUnder atTop fun t : ℕ ↦ etaZtLimit P Y lo α (Θt t) y
lemma etaLimit_def (α : ℝ) (Θt : ℕ → ∀ m : ℕ, Measure (CubeSphere d m)) (y : (Fin d → ℤ) → ℝ) :
    etaLimit P Y lo α Θt y = limUnder atTop fun t : ℕ ↦ etaZtLimit P Y lo α (Θt t) y := by rfl

/-- Ergodic constant `\eta^{t,K,m}` from Corollary 2. -/
noncomputable def etaTruncErgodicConst (K m : ℕ) (α : ℝ) (Θm : Measure (CubeSphere d m)) : ℝ :=
  (∫ y, spectralClusterMoment lo m α Θm (fun v ↦ truncFun (K : ℝ) (y v)) ∂(fieldLaw P Y)) /
    ∫ θ, (max (θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ α ∂Θm
lemma etaTruncErgodicConst_def (K m : ℕ) (α : ℝ) (Θm : Measure (CubeSphere d m)) :
    etaTruncErgodicConst P Y lo K m α Θm =
      (∫ y, spectralClusterMoment lo m α Θm (fun v ↦ truncFun (K : ℝ) (y v)) ∂(fieldLaw P Y)) /
        ∫ θ, (max (θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ α ∂Θm := by rfl

/-- Inner `m`-limit of the ergodic constant `\eta^{t,K,m}`. -/
noncomputable def etaTruncMErgodicConst (K : ℕ) (α : ℝ)
    (Θ : ∀ m : ℕ, Measure (CubeSphere d m)) : ℝ :=
  limUnder atTop fun m : ℕ ↦ etaTruncErgodicConst P Y lo K m α (Θ m)
lemma etaTruncMErgodicConst_def (K : ℕ) (α : ℝ) (Θ : ∀ m : ℕ, Measure (CubeSphere d m)) :
    etaTruncMErgodicConst P Y lo K α Θ =
      limUnder atTop fun m : ℕ ↦ etaTruncErgodicConst P Y lo K m α (Θ m) := by rfl

/-- Ergodic approximating constant `\lim_{K → ∞} \lim_{m → ∞} \eta^{t,K,m}`. -/
noncomputable def etaZtErgodicConst (α : ℝ) (Θ : ∀ m : ℕ, Measure (CubeSphere d m)) : ℝ :=
  limUnder atTop fun K : ℕ ↦ etaTruncMErgodicConst P Y lo K α Θ
lemma etaZtErgodicConst_def (α : ℝ) (Θ : ∀ m : ℕ, Measure (CubeSphere d m)) :
    etaZtErgodicConst P Y lo α Θ =
      limUnder atTop fun K : ℕ ↦ etaTruncMErgodicConst P Y lo K α Θ := by rfl

/-- Ergodic extremal constant `\eta = \lim_t \lim_K \lim_m \eta^{t,K,m}` from Corollary 2. -/
noncomputable def etaErgodicConst (α : ℝ) (Θt : ℕ → ∀ m : ℕ, Measure (CubeSphere d m)) : ℝ :=
  limUnder atTop fun t : ℕ ↦ etaZtErgodicConst P Y lo α (Θt t)
lemma etaErgodicConst_def (α : ℝ) (Θt : ℕ → ∀ m : ℕ, Measure (CubeSphere d m)) :
    etaErgodicConst P Y lo α Θt =
      limUnder atTop fun t : ℕ ↦ etaZtErgodicConst P Y lo α (Θt t) := by rfl

/-- Extremal index `\theta = \eta / (𝔼[(Y_0)_+^α] + ((1 - p) / p) 𝔼[(Y_0)_-^α])` from
Corollary 2. -/
noncomputable def extremalIndex (α p : ℝ) (Θt : ℕ → ∀ m : ℕ, Measure (CubeSphere d m)) : ℝ :=
  etaErgodicConst P Y lo α Θt / breimanMomentScale P Y α p
lemma extremalIndex_def (α p : ℝ) (Θt : ℕ → ∀ m : ℕ, Measure (CubeSphere d m)) :
    extremalIndex P Y lo α p Θt =
      etaErgodicConst P Y lo α Θt / breimanMomentScale P Y α p := by rfl

/-- Untruncated inner `m`-limit `\lim_{m → ∞} \eta^{t,m}((y_v))` for `m_t`-dependent
approximations (Corollary 3). -/
noncomputable def etaMDepMLimit (α : ℝ) (Θ : ∀ m : ℕ, Measure (CubeSphere d m))
    (y : (Fin d → ℤ) → ℝ) : ℝ :=
  limUnder atTop fun m : ℕ ↦ etaField P Y lo m α (Θ m) y
lemma etaMDepMLimit_def (α : ℝ) (Θ : ∀ m : ℕ, Measure (CubeSphere d m)) (y : (Fin d → ℤ) → ℝ) :
    etaMDepMLimit P Y lo α Θ y = limUnder atTop fun m : ℕ ↦ etaField P Y lo m α (Θ m) y := by rfl

/-- Two-step extremal functional `\lim_{t → ∞} \lim_{m → ∞} \eta^{t,m}((y_v))` from Corollary 3. -/
noncomputable def etaMDepLimit (α : ℝ) (Θt : ℕ → ∀ m : ℕ, Measure (CubeSphere d m))
    (y : (Fin d → ℤ) → ℝ) : ℝ :=
  limUnder atTop fun t : ℕ ↦ etaMDepMLimit P Y lo α (Θt t) y
lemma etaMDepLimit_def (α : ℝ) (Θt : ℕ → ∀ m : ℕ, Measure (CubeSphere d m)) (y : (Fin d → ℤ) → ℝ) :
    etaMDepLimit P Y lo α Θt y =
      limUnder atTop fun t : ℕ ↦ etaMDepMLimit P Y lo α (Θt t) y := by rfl

/-- Untruncated ergodic constant `\eta^{t,m}` for Corollary 3. -/
noncomputable def etaMDepErgodicConst (m : ℕ) (α : ℝ) (Θm : Measure (CubeSphere d m)) : ℝ :=
  (∫ y, spectralClusterMoment lo m α Θm y ∂(fieldLaw P Y)) /
    ∫ θ, (max (θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ α ∂Θm
lemma etaMDepErgodicConst_def (m : ℕ) (α : ℝ) (Θm : Measure (CubeSphere d m)) :
    etaMDepErgodicConst P Y lo m α Θm =
      (∫ y, spectralClusterMoment lo m α Θm y ∂(fieldLaw P Y)) /
        ∫ θ, (max (θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ α ∂Θm := by rfl

end EtaDefs
end Definitions

/-! ### 2. Measurability, Pullback, and Fixed-`m` Scaling Helpers -/

section Helpers
variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}

lemma measurable_truncMap (K : ℝ) :
    Measurable fun (y : (Fin d → ℤ) → ℝ) v ↦ truncFun K (y v) :=
  measurable_pi_iff.mpr fun v ↦ (measurable_truncFun K).comp (measurable_pi_apply v)
lemma fieldLaw_trunc_eq {P : Measure Ω} {Y : (Fin d → ℤ) → Ω → ℝ}
    (hY : IsStationaryField P Y) (K : ℝ) :
    fieldLaw P (fun v ω ↦ truncFun K (Y v ω)) =
      (fieldLaw P Y).map (fun (y : (Fin d → ℤ) → ℝ) v ↦ truncFun K (y v)) := by
  rw [fieldLaw_def, fieldLaw_def,
    AEMeasurable.map_map_of_aemeasurable (measurable_truncMap K).aemeasurable
      hY.aemeasurable_fieldMap]
  congr 1; ext ω v; simp [fieldMap_apply]

lemma measurable_spectralClusterMoment (lo : LinearOrder (Fin d → ℤ)) (m : ℕ) {α : ℝ} (hα : 0 < α)
    (Θm : Measure (CubeSphere d m)) [IsFiniteMeasure Θm] :
    Measurable (spectralClusterMoment lo m α Θm) :=
  (show spectralClusterMoment lo m α Θm =
      (fun y ↦ ∫ θ, (weightedSpectralTerm (insert 0 (futureLocalBox lo m 0)) y θ) ^ α ∂Θm) -
      (fun y ↦ ∫ θ, (weightedSpectralTerm (futureLocalBox lo m 0) y θ) ^ α ∂Θm) from
    funext fun y ↦ spectralClusterMoment_eq_sub hα y) ▸
    (measurable_weightedSpectralTerm_integral α Θm _).sub
      (measurable_weightedSpectralTerm_integral α Θm _)
lemma stronglyMeasurable_etaTruncField (P : Measure Ω) (Y : (Fin d → ℤ) → Ω → ℝ)
    (lo : LinearOrder (Fin d → ℤ)) (K m : ℕ) (α : ℝ) (Θm : Measure (CubeSphere d m)) :
    StronglyMeasurable (etaTruncField P Y lo K m α Θm) :=
  ((stronglyMeasurable_condExp (m := strictFieldInvariantSigma d)).mono
    (strictFieldInvariantSigma_le d)).div stronglyMeasurable_const
lemma etaTruncField_nonneg_ae {P : Measure Ω} [IsProbabilityMeasure P] {Y : (Fin d → ℤ) → Ω → ℝ}
    (hY : IsStationaryField P Y) (lo : LinearOrder (Fin d → ℤ)) (K m : ℕ) {α : ℝ}
    {Θm : Measure (CubeSphere d m)}
    (hΘ0 : 0 < ∫ θ, (max (θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ α ∂Θm) :
    0 ≤ᵐ[fieldLaw P Y] etaTruncField P Y lo K m α Θm :=
  let _ := hY.isProbabilityMeasure_fieldLaw
  (condExp_nonneg (μ := fieldLaw P Y) (m := strictFieldInvariantSigma d)
    (Eventually.of_forall fun _ ↦ spectralClusterMoment_nonneg lo m α Θm _)).mono
      fun _ hy ↦ div_nonneg hy hΘ0.le
lemma integrable_spectralClusterMoment_trunc {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : (Fin d → ℤ) → Ω → ℝ} (hY : IsStationaryField P Y) (lo : LinearOrder (Fin d → ℤ))
    (K : ℕ) {α γ : ℝ} (hα : 0 < α) (hαγ : α < γ) (hYγ : Integrable (fun ω ↦ |Y 0 ω| ^ γ) P)
    {m : ℕ} {Θm : Measure (CubeSphere d m)} [IsProbabilityMeasure Θm] :
    Integrable (fun y ↦ spectralClusterMoment lo m α Θm (fun v ↦ truncFun (K : ℝ) (y v)))
      (fieldLaw P Y) := by
  have hYKγ : Integrable (fun ω ↦ |truncFun (K : ℝ) (Y 0 ω)| ^ γ) P :=
    hYγ.mono' (((measurable_truncFun (K : ℝ)).comp_aemeasurable
        (hY.aemeasurable 0)).norm.pow_const γ).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact Real.rpow_le_rpow (abs_nonneg _) (abs_truncFun_le_abs _ _) (hα.trans hαγ).le)
  have hint := integrable_spectralClusterMoment (hY.comp_measurable (measurable_truncFun (K : ℝ)))
    lo hα hαγ hYKγ (Θm := Θm)
  rw [fieldLaw_trunc_eq hY (K : ℝ)] at hint
  exact (integrable_map_measure (measurable_spectralClusterMoment lo m hα Θm).aestronglyMeasurable
    (measurable_truncMap (K : ℝ)).aemeasurable).mp hint
lemma etaTruncErgodicConst_eq_integral_P {P : Measure Ω}
    {Y : (Fin d → ℤ) → Ω → ℝ} (hY : IsStationaryField P Y) (lo : LinearOrder (Fin d → ℤ))
    (K m : ℕ) {α : ℝ} (hα : 0 < α) (Θm : Measure (CubeSphere d m)) [IsFiniteMeasure Θm] :
    etaTruncErgodicConst P Y lo K m α Θm =
      (∫ ω, spectralClusterMoment lo m α Θm (fun v ↦ truncFun (K : ℝ) (Y v ω)) ∂P) /
        ∫ θ, (max (θ.1 ⟨0, zero_mem_latticeCube m⟩) 0) ^ α ∂Θm := by
  have hm : Measurable fun y : (Fin d → ℤ) → ℝ ↦
      spectralClusterMoment lo m α Θm (fun v ↦ truncFun (K : ℝ) (y v)) :=
    (measurable_spectralClusterMoment lo m hα Θm).comp (measurable_truncMap (K : ℝ))
  rw [etaTruncErgodicConst_def, fieldLaw_def, integral_map hY.aemeasurable_fieldMap
    hm.aestronglyMeasurable]; simp [fieldMap_apply]
lemma etaTruncField_ergodic_ae_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : (Fin d → ℤ) → Ω → ℝ} (hY : IsStationaryField P Y) (herg : IsErgodicField P Y)
    (lo : LinearOrder (Fin d → ℤ)) (K m : ℕ) {α γ : ℝ} (hα : 0 < α) (hαγ : α < γ)
    (hYγ : Integrable (fun ω ↦ |Y 0 ω| ^ γ) P)
    {Θm : Measure (CubeSphere d m)} [IsProbabilityMeasure Θm] :
    etaTruncField P Y lo K m α Θm =ᵐ[fieldLaw P Y]
      fun _ ↦ etaTruncErgodicConst P Y lo K m α Θm :=
  let _ := hY.isProbabilityMeasure_fieldLaw
  (condExp_strictFieldInvariantSigma_ae_eq_integral (fieldLaw P Y) (isErgodicField_iff.mp herg)
    (integrable_spectralClusterMoment_trunc hY lo K hα hαγ hYγ (Θm := Θm))).mono
      fun _ hy ↦ by simp [etaTruncField_def, etaTruncErgodicConst_def, hy]

/-- Under `IsBoxApproxGeometry`, `etaTruncField` agrees `fieldLaw P Y`-a.e. with `etaField`
applied to the truncated field `f^K(Y)` evaluated at `f^K(y)`. -/
lemma etaTruncField_ae_eq_etaField_trunc [NeZero d] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : ℕ → Finset (Fin d → ℤ)} {t_seq : ℕ → Fin d → ℕ} {x_seq : ℕ → Fin d → ℝ}
    (hgeom : IsBoxApproxGeometry D t_seq x_seq) {Y : (Fin d → ℤ) → Ω → ℝ}
    (hY : IsStationaryField P Y) (lo : LinearOrder (Fin d → ℤ)) (K m : ℕ) {α γ : ℝ} (hα : 0 < α)
    (hαγ : α < γ) (hYγ : Integrable (fun ω ↦ |Y 0 ω| ^ γ) P)
    {Θm : Measure (CubeSphere d m)} [IsProbabilityMeasure Θm] :
    etaTruncField P Y lo K m α Θm =ᵐ[fieldLaw P Y]
      fun y ↦ etaField P (fun v ω ↦ truncFun (K : ℝ) (Y v ω)) lo m α Θm
        (fun v ↦ truncFun (K : ℝ) (y v)) := by
  let TK : ((Fin d → ℤ) → ℝ) → ((Fin d → ℤ) → ℝ) := fun y v ↦ truncFun (K : ℝ) (y v)
  have hTK_meas : Measurable TK := measurable_truncMap (K : ℝ)
  have hF_meas := measurable_spectralClusterMoment lo m hα Θm
  let g : ((Fin d → ℤ) → ℝ) → ℝ := fun w ↦ spectralClusterMoment lo m α Θm (TK w)
  have hg_meas : Measurable g := hF_meas.comp hTK_meas
  have hg_int_law := integrable_spectralClusterMoment_trunc hY lo K hα hαγ hYγ (Θm := Θm)
  rw [fieldLaw_def] at hg_int_law
  have hg_int_P : Integrable (fun ω ↦ g (fieldMap Y ω)) P :=
    (integrable_map_measure hg_meas.aestronglyMeasurable hY.aemeasurable_fieldMap).mp hg_int_law
  have hF_int_P : Integrable (fun ω ↦
      spectralClusterMoment lo m α Θm (fieldMap (fun v ω ↦ truncFun (K : ℝ) (Y v ω)) ω)) P :=
    hg_int_P.congr (Eventually.of_forall fun ω ↦
      congrArg (spectralClusterMoment lo m α Θm) (funext fun v ↦ by simp [TK, fieldMap_apply]))
  have h2 := lem_ergodicTheorem hgeom (hY.comp_measurable (measurable_truncFun (K : ℝ)))
    hF_meas hF_int_P
  have hlaw := fieldLaw_trunc_eq hY (K : ℝ); rw [hlaw] at h2
  filter_upwards [lem_ergodicTheorem hgeom hY hg_meas hg_int_P,
    ae_of_ae_map hTK_meas.aemeasurable h2] with y hy1 hy2
  have hsh (v : Fin d → ℤ) : fieldShift d v (TK y) = TK (fieldShift d v y) := by
    ext u; simp [TK, fieldShift_apply]
  have hy2' : Tendsto (fun n ↦ ((D n).card : ℝ)⁻¹ * ∑ v ∈ D n, g (fieldShift d v y)) atTop
      (𝓝 ((fieldLaw P (fun v ω ↦ truncFun (K : ℝ) (Y v ω)))[spectralClusterMoment lo m α Θm |
        strictFieldInvariantSigma d] (TK y))) := by simpa only [g, hsh, ← hlaw] using hy2
  rw [etaTruncField_def, etaField_def]; exact congrArg (· / _) (tendsto_nhds_unique hy1 hy2')

lemma measureReal_le_one {P : Measure Ω} [IsProbabilityMeasure P] (s : Set Ω) :
    P.real s ≤ 1 := (measureReal_mono (Set.subset_univ s) (measure_ne_top P _)).trans_eq (by simp)
lemma measureReal_fieldMaxGt_insert_sub_eq {P : Measure Ω} [IsFiniteMeasure P]
    {R : (Fin d → ℤ) → Ω → ℝ} (hR : IsStationaryField P R) (y : (Fin d → ℤ) → ℝ)
    (v : Fin d → ℤ) (A : Finset (Fin d → ℤ)) (r : ℝ) :
    P.real (fieldMaxGt (fun u ω ↦ y u * R u ω) (insert v A) r) -
      P.real (fieldMaxGt (fun u ω ↦ y u * R u ω) A r) =
    P.real {ω | (∀ u ∈ A, y u * R u ω ≤ r) ∧ r < y v * R v ω} := by
  let E := fieldMaxGt (fun u ω ↦ y u * R u ω) A r
  let F := {ω | (∀ u ∈ A, y u * R u ω ≤ r) ∧ r < y v * R v ω}
  have hunion : fieldMaxGt (fun u ω ↦ y u * R u ω) (insert v A) r = E ∪ F := by
    ext ω; simp only [mem_fieldMaxGt_iff, Finset.mem_insert, Set.mem_union, E, F, Set.mem_ofPred_eq]
    refine ⟨fun ⟨u, hu, hgt⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases hu with rfl | huA
      · by_cases hE : ∃ w ∈ A, r < y w * R w ω
        · exact Or.inl hE
        · push Not at hE; exact Or.inr ⟨hE, hgt⟩
      · exact Or.inl ⟨u, huA, hgt⟩
    · rcases h with ⟨u, huA, hgt⟩ | ⟨_, hgt⟩; exacts [⟨u, Or.inr huA, hgt⟩, ⟨v, Or.inl rfl, hgt⟩]
  have hdisj : Disjoint E F := Set.disjoint_left.mpr fun _ hE hF ↦
    let ⟨u, huA, hgt⟩ := mem_fieldMaxGt_iff.mp hE; not_lt.mpr (hF.1 u huA) hgt
  have hF_meas : NullMeasurableSet F P :=
    ((show {ω | ∀ u ∈ A, y u * R u ω ≤ r} = ⋂ u ∈ A, {ω | y u * R u ω ≤ r} by ext; simp) ▸
      Finset.nullMeasurableSet_biInter A fun u _ ↦
        nullMeasurableSet_le (aemeasurable_const.mul (hR.aemeasurable u)) aemeasurable_const)
    |>.inter (nullMeasurableSet_lt aemeasurable_const (aemeasurable_const.mul (hR.aemeasurable v)))
  rw [hunion, measureReal_union₀ hF_meas hdisj.aedisjoint, add_sub_cancel_left]
lemma antitone_of_tendsto_futureLocalBox {P : Measure Ω} [IsFiniteMeasure P]
    {D : ℕ → Finset (Fin d → ℤ)} {lo : LinearOrder (Fin d → ℤ)} {R : (Fin d → ℤ) → Ω → ℝ}
    {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c) {f : ℕ → ℝ}
    (hlim : ∀ m : ℕ, Tendsto (fun n : ℕ ↦ ∑ v ∈ D n,
      P.real {ω | (∀ u ∈ futureLocalBox lo m v, R u ω ≤ a n * 1) ∧ a n * 1 < R v ω})
      atTop (𝓝 (c * f m))) : Antitone f := fun _ _ hm ↦
  le_of_mul_le_mul_left (le_of_tendsto_of_tendsto (hlim _) (hlim _) (Eventually.of_forall fun _ ↦
    Finset.sum_le_sum fun v _ ↦ measureReal_mono (fun _ ⟨hA, hgt⟩ ↦
      ⟨fun u hu ↦ hA u (futureLocalBox_mono hm v hu), hgt⟩) (measure_ne_top P _))) hc
lemma eventually_futureLocalBox_subset_futureBox {t_seq : ℕ → Fin d → ℕ}
    (ht_top : TendstoCoordAtTop (fun n l ↦ (t_seq n l : ℝ))) (lo : LinearOrder (Fin d → ℤ))
    (m : ℕ) :
    ∀ᶠ n in atTop, ∀ v : Fin d → ℤ, futureLocalBox lo m v ⊆ futureBox lo (t_seq n) v :=
  (eventually_all.mpr fun l ↦ ((tendstoCoordAtTop_iff.mp ht_top l).eventually_ge_atTop (m : ℝ)).mono
    fun _ hn ↦ Nat.cast_le.mp hn).mono fun _ hmt v ↦ futureLocalBox_subset_futureBox hmt v
lemma sum_futureLocal_sub_future_bounds {P : Measure Ω} [IsFiniteMeasure P]
    {R : (Fin d → ℤ) → Ω → ℝ} (lo : LinearOrder (Fin d → ℤ)) (t : Fin d → ℕ) (m : ℕ)
    (A : Finset (Fin d → ℤ)) (hsub : ∀ v, futureLocalBox lo m v ⊆ futureBox lo t v) (r : ℝ) :
    0 ≤ (∑ v ∈ A, P.real {ω | (∀ u ∈ futureLocalBox lo m v, R u ω ≤ r) ∧ r < R v ω}) -
        (∑ v ∈ A, P.real {ω | (∀ u ∈ futureBox lo t v, R u ω ≤ r) ∧ r < R v ω}) ∧
      (∑ v ∈ A, P.real {ω | (∀ u ∈ futureLocalBox lo m v, R u ω ≤ r) ∧ r < R v ω}) -
        (∑ v ∈ A, P.real {ω | (∀ u ∈ futureBox lo t v, R u ω ≤ r) ∧ r < R v ω}) ≤
      ∑ v ∈ A, P.real (fieldMaxGt R (futureBox lo t v \ futureLocalBox lo m v) r ∩
        {ω | r < R v ω}) := by
  rw [← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_nonneg fun v _ ↦ sub_nonneg.mpr (measureReal_mono (fun _ ⟨hA, hgt⟩ ↦
      ⟨fun u hu ↦ hA u (hsub v hu), hgt⟩) (measure_ne_top P _)), Finset.sum_le_sum fun v _ ↦ ?_⟩
  have hcov : {ω | (∀ u ∈ futureLocalBox lo m v, R u ω ≤ r) ∧ r < R v ω} ⊆
      {ω | (∀ u ∈ futureBox lo t v, R u ω ≤ r) ∧ r < R v ω} ∪
      (fieldMaxGt R (futureBox lo t v \ futureLocalBox lo m v) r ∩ {ω | r < R v ω}) := by
    intro ω ⟨hloc, hgt⟩; by_cases hall : ∀ u ∈ futureBox lo t v, R u ω ≤ r
    · exact Or.inl ⟨hall, hgt⟩
    · push Not at hall; obtain ⟨u, huA, hgtu⟩ := hall
      exact Or.inr ⟨mem_fieldMaxGt_iff.mpr ⟨u, Finset.mem_sdiff.mpr ⟨huA, fun huloc ↦
        not_lt.mpr (hloc u huloc) hgtu⟩, hgtu⟩, hgt⟩
  linarith [measureReal_mono hcov (measure_ne_top P _),
    measureReal_union_le (μ := P) (s₁ := {ω | (∀ u ∈ futureBox lo t v, R u ω ≤ r) ∧ r < R v ω})
      (s₂ := fieldMaxGt R (futureBox lo t v \ futureLocalBox lo m v) r ∩ {ω | r < R v ω})]

/-- Truncated `γ`-th absolute moment `|w 0| ^ γ · 1_{|w 0| > K}` for tail integrability. -/
noncomputable def tailMom (γ : ℝ) (K : ℕ) (w : (Fin d → ℤ) → ℝ) : ℝ :=
  if (K : ℝ) < |w 0| then |w 0| ^ γ else 0
lemma tailMom_def (γ : ℝ) (K : ℕ) (w : (Fin d → ℤ) → ℝ) :
    tailMom γ K w = if (K : ℝ) < |w 0| then |w 0| ^ γ else 0 := by rfl
lemma measurable_tailMom (γ : ℝ) (K : ℕ) : Measurable (tailMom (d := d) γ K) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply 0).norm)
    ((measurable_pi_apply 0).norm.pow_const γ) measurable_const
lemma tailMom_nonneg (γ : ℝ) (K : ℕ) (w : (Fin d → ℤ) → ℝ) : 0 ≤ tailMom γ K w := by
  dsimp [tailMom]; split_ifs; exacts [Real.rpow_nonneg (abs_nonneg _) _, le_rfl]
lemma integrable_tailMom_P {P : Measure Ω} {Y : (Fin d → ℤ) → Ω → ℝ} {γ : ℝ}
    (hY : IsStationaryField P Y) (hYγ : Integrable (fun ω ↦ |Y 0 ω| ^ γ) P) (K : ℕ) :
    Integrable (fun ω ↦ tailMom γ K (fieldMap Y ω)) P :=
  hYγ.mono'
    ((measurable_tailMom γ K).comp_aemeasurable hY.aemeasurable_fieldMap).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg (tailMom_nonneg γ K _), tailMom, fieldMap_apply]
      split_ifs; exacts [le_rfl, Real.rpow_nonneg (abs_nonneg _) _])
lemma integrable_tailMom_law {P : Measure Ω} {Y : (Fin d → ℤ) → Ω → ℝ} {γ : ℝ}
    (hY : IsStationaryField P Y) (hYγ : Integrable (fun ω ↦ |Y 0 ω| ^ γ) P) (K : ℕ) :
    Integrable (tailMom (d := d) γ K) (fieldLaw P Y) := by
  rw [fieldLaw_def]
  exact (integrable_map_measure (measurable_tailMom γ K).aestronglyMeasurable
    hY.aemeasurable_fieldMap).mpr (integrable_tailMom_P hY hYγ K)
lemma ae_condExp_tailMom_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : (Fin d → ℤ) → Ω → ℝ} {γ : ℝ} (hY : IsStationaryField P Y)
    (hYγ : Integrable (fun ω ↦ |Y 0 ω| ^ γ) P) :
    ∀ᵐ y ∂(fieldLaw P Y), Tendsto (fun K : ℕ ↦
      (fieldLaw P Y)[tailMom (d := d) γ K | strictFieldInvariantSigma d] y) atTop (𝓝 0) :=
  let _ := hY.isProbabilityMeasure_fieldLaw
  ae_tendsto_condExp_zero_of_antitone (f := tailMom γ) (strictFieldInvariantSigma_le d)
    (integrable_tailMom_law hY hYγ) (fun K ↦ Eventually.of_forall (tailMom_nonneg γ K))
    (fun K ↦ Eventually.of_forall fun _ ↦ by
      dsimp [tailMom]; split_ifs with h1 h2 h2
      exacts [le_rfl, (h2 (by push_cast at h1; linarith)).elim,
        Real.rpow_nonneg (abs_nonneg _) _, le_rfl])
    (Eventually.of_forall fun y ↦ let ⟨B, hB⟩ := exists_nat_gt |y 0|
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨B, fun K hK ↦ by
        simp [tailMom, not_lt.mpr (hB.le.trans (Nat.cast_le.mpr hK))]⟩))

lemma neg_log_tendsto_of_exp_sub {s p : ℕ → ℝ} {L : ℝ}
    (hp : Tendsto p atTop (𝓝 (Real.exp (-L))))
    (hdiff : Tendsto (fun n ↦ p n - Real.exp (-s n)) atTop (𝓝 0)) : Tendsto s atTop (𝓝 L) :=
  have hexp : Tendsto (fun n ↦ Real.exp (-s n)) atTop (𝓝 (Real.exp (-L))) := by
    simpa only [sub_zero, sub_sub_cancel] using hp.sub hdiff
  by simpa only [Function.comp_def, Real.log_exp, neg_neg] using
    ((Real.continuousAt_log (Real.exp_pos (-L)).ne').tendsto.comp hexp).neg
lemma eventually_pos_tail_of_tendsto {P : Measure Ω} {D : ℕ → Finset (Fin d → ℤ)}
    {s : ℕ → Set Ω} {L : ℝ} (hL : 0 < L)
    (ht : Tendsto (fun n ↦ ((D n).card : ℝ) * P.real (s n)) atTop (𝓝 L)) :
    ∀ᶠ n in atTop, 0 < P.real (s n) :=
  (ht.eventually (Ioi_mem_nhds hL)).mono fun _ hn ↦ by_contra fun hle ↦ by
    rw [le_antisymm (not_lt.mp hle) measureReal_nonneg, mul_zero] at hn; exact lt_irrefl 0 hn
lemma measurableSet_fieldMaxLeProd (A : Finset (Fin d → ℤ)) (r : ℝ) :
    MeasurableSet (⋂ v ∈ A, {q : ((Fin d → ℤ) → ℝ) × ((Fin d → ℤ) → ℝ) | q.1 v * q.2 v ≤ r}) :=
  Finset.measurableSet_biInter A fun v _ ↦ measurableSet_Iic.preimage
    (((measurable_pi_apply v).comp measurable_fst).mul
      ((measurable_pi_apply v).comp measurable_snd))

/-- Measurability of the conditional probability section `y ↦ P(M_{yZ}(A) ≤ r)`. -/
lemma measurable_measureReal_fieldMaxLe {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : (Fin d → ℤ) → Ω → ℝ} (hZ : IsStationaryField P Z) (A : Finset (Fin d → ℤ)) (r : ℝ) :
    Measurable fun y : (Fin d → ℤ) → ℝ ↦ P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) A r) := by
  let _ := hZ.isProbabilityMeasure_fieldLaw; have hS := measurableSet_fieldMaxLeProd A r
  have heq : (fun y : (Fin d → ℤ) → ℝ ↦ P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) A r)) =
      fun y ↦ ((fieldLaw P Z) (Prod.mk y ⁻¹' _)).toReal := funext fun y ↦ by
    rw [fieldLaw_def, Measure.map_apply_of_aemeasurable hZ.aemeasurable_fieldMap
      (hS.preimage measurable_prodMk_left), measureReal_def]; congr 2; ext ω; simp [fieldMaxLe_def]
  rw [heq]; exact (measurable_measure_prodMk_left hS).ennreal_toReal

/-- Fubini representation of `P(M_{YZ}(A) ≤ r)` by conditioning on `Y` via independence of
`fieldMap Y` and `fieldMap Z`. -/
theorem measureReal_fieldMaxLe_eq_integral {P : Measure Ω} [IsProbabilityMeasure P]
    {Y Z : (Fin d → ℤ) → Ω → ℝ} (hY : IsStationaryField P Y) (hZ : IsStationaryField P Z)
    (hYZ : IndepFun (fieldMap Y) (fieldMap Z) P) (A : Finset (Fin d → ℤ)) (r : ℝ) :
    P.real (fieldMaxLe (fun v ω ↦ Y v ω * Z v ω) A r) =
      ∫ y, P.real (fieldMaxLe (fun v ω ↦ y v * Z v ω) A r) ∂(fieldLaw P Y) := by
  let _ := hY.isProbabilityMeasure_fieldLaw; let _ := hZ.isProbabilityMeasure_fieldLaw
  let S := ⋂ v ∈ A, {q : ((Fin d → ℤ) → ℝ) × ((Fin d → ℤ) → ℝ) | q.1 v * q.2 v ≤ r}
  have hS : MeasurableSet S := measurableSet_fieldMaxLeProd A r
  have hprod : P (fieldMaxLe (fun v ω ↦ Y v ω * Z v ω) A r) =
      ∫⁻ y, (fieldLaw P Z) (Prod.mk y ⁻¹' S) ∂(fieldLaw P Y) := by
    rw [show fieldMaxLe (fun v ω ↦ Y v ω * Z v ω) A r =
        (fun ω ↦ (fieldMap Y ω, fieldMap Z ω)) ⁻¹' S by ext ω; simp [S, fieldMaxLe_def],
      ← Measure.map_apply_of_aemeasurable
        (hY.aemeasurable_fieldMap.prodMk hZ.aemeasurable_fieldMap) hS,
      hYZ.map_prod_eq_prod_map_map hY.aemeasurable_fieldMap hZ.aemeasurable_fieldMap,
      Measure.prod_apply hS, fieldLaw_def, fieldLaw_def]
  have hsec (y : (Fin d → ℤ) → ℝ) :
      (fieldLaw P Z) (Prod.mk y ⁻¹' S) = P (fieldMaxLe (fun v ω ↦ y v * Z v ω) A r) := by
    rw [fieldLaw_def, Measure.map_apply_of_aemeasurable hZ.aemeasurable_fieldMap
      (hS.preimage measurable_prodMk_left)]; congr 1; ext ω; simp [S, fieldMaxLe_def]
  rw [measureReal_def, hprod, lintegral_congr fun y ↦ by
      rw [hsec y, ← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def],
    ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (measurable_measureReal_fieldMaxLe hZ A r).aestronglyMeasurable]

end Helpers


end Papers.arxiv_2301_10113
