module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Muttenthaler, Robert A. Vandermeulen,
   Qiuyi Zhang, Thomas Unterthiner, Klaus-Robert Müller, "Set Learning for Accurate and
   Calibrated Models", arXiv:2307.02245 (v1), https://arxiv.org/abs/2307.02245v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02245.OkoLoss

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Matrix.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# OKO Memorized Matrix Risks and Population Derivation

Formalizes the memorized logit-matrix OKO risks from Appendix C and
their exact derivation in Muttenthaler et al., *Set Learning
for Accurate and Calibrated Models* (`arXiv:2307.02245v1`):

1. Odd-label set family `oddLabelSets` (`𝒴_i`) and aggregated set logits `okoMatrixSetLogits`.
2. Memorized soft and hard OKO matrix risks `okoMatrixSoftRisk` (`ℛ_soft(F)`, Equation `(6)`) and
   `okoMatrixHardRisk` (`ℛ_hard(F)`, Equation `(7)`).
3. Exact proportionality theorems deriving `okoMatrixSoftRisk` and `okoMatrixHardRisk` from
   `okoExpectedSoftRisk` and `okoExpectedHardRisk` under `okoPopSamplePMF` when `f(x) = F_c` on
   each class support.

## Main declarations

- `Papers.arxiv_2307_02245.oddLabelSets`: `𝒴_i = (Finset.univ.erase i).powersetCard k`.
- `Papers.arxiv_2307_02245.okoMatrixSetLogits`: `2 F_i + ∑ y ∈ S, F_y`.
- `Papers.arxiv_2307_02245.okoMatrixSoftRisk`: `ℛ_soft(F)` (Equation `(6)`).
- `Papers.arxiv_2307_02245.okoMatrixHardRisk`: `ℛ_hard(F)` (Equation `(7)`).
- `Papers.arxiv_2307_02245.okoExpectedSoftRisk_pop_memorized`,
  `Papers.arxiv_2307_02245.okoExpectedHardRisk_pop_memorized`: Appendix C derivation.

## Source correspondence

- Appendix C, Equations `(6)`–`(7)`, and derivation in
  `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Nat
open MeasureTheory ProbabilityTheory Finset

namespace Papers.arxiv_2307_02245

section MemorizedRisks

/-- Family `𝒴_i = {S ⊆ [C] \ {i} | |S| = k}` of odd-label sets when the pair class is `i`. -/
def oddLabelSets (C k : ℕ) (i : Fin C) : Finset (Finset (Fin C)) :=
  (Finset.univ.erase i).powersetCard k

/-- Definitional unfolding of `oddLabelSets`. -/
lemma oddLabelSets_def (C k : ℕ) (i : Fin C) :
    oddLabelSets C k i = (Finset.univ.erase i).powersetCard k := rfl

@[simp, grind =]
lemma mem_oddLabelSets_iff {C k : ℕ} {i : Fin C} {S : Finset (Fin C)} :
    S ∈ oddLabelSets C k i ↔ S.card = k ∧ i ∉ S := by
  rw [oddLabelSets_def, Finset.mem_powersetCard, Finset.subset_erase, and_comm]
  simp

lemma card_oddLabelSets (C k : ℕ) (i : Fin C) :
    (oddLabelSets C k i).card = (C - 1).choose k := by
  rw [oddLabelSets_def, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

lemma oddLabelSets_nonempty {C k : ℕ} (hkC : k + 1 ≤ C) (i : Fin C) :
    (oddLabelSets C k i).Nonempty := by
  rw [oddLabelSets_def, Finset.powersetCard_nonempty,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  omega

/-- Aggregated set logits `∑_{ℓ=1}^{k+2} F_{Y'_ℓ} = 2 F_i + ∑_{y ∈ S} F_y` in the memorized
regime where `f(x) = F_{y}`. -/
def okoMatrixSetLogits {C : ℕ} (F : Matrix (Fin C) (Fin C) ℝ)
    (i : Fin C) (S : Finset (Fin C)) : Fin C → ℝ :=
  fun c ↦ 2 * F i c + ∑ y ∈ S, F y c

/-- Definitional unfolding of `okoMatrixSetLogits`. -/
lemma okoMatrixSetLogits_def {C : ℕ} (F : Matrix (Fin C) (Fin C) ℝ)
    (i : Fin C) (S : Finset (Fin C)) :
    okoMatrixSetLogits F i S = fun c ↦ 2 * F i c + ∑ y ∈ S, F y c := rfl

@[simp, grind =]
lemma okoMatrixSetLogits_apply {C : ℕ} (F : Matrix (Fin C) (Fin C) ℝ)
    (i : Fin C) (S : Finset (Fin C)) (c : Fin C) :
    okoMatrixSetLogits F i S c = 2 * F i c + ∑ y ∈ S, F y c := rfl

/-- Memorized soft OKO risk `ℛ_soft(F)` (Equation `(6)`):
`-∑_i ∑_{S ∈ 𝒴_i} (2 log softmax(2 F_i + ∑_{y ∈ S} F_y)_i + ∑_{y ∈ S} log softmax(...)_y)`. -/
def okoMatrixSoftRisk (C k : ℕ) (F : Matrix (Fin C) (Fin C) ℝ) : ℝ :=
  -∑ i : Fin C, ∑ S ∈ oddLabelSets C k i,
    (2 * Real.log (Finset.univ.softmax (okoMatrixSetLogits F i S) i) +
      ∑ y ∈ S, Real.log (Finset.univ.softmax (okoMatrixSetLogits F i S) y))

/-- Definitional unfolding of `okoMatrixSoftRisk`. -/
lemma okoMatrixSoftRisk_def (C k : ℕ) (F : Matrix (Fin C) (Fin C) ℝ) :
    okoMatrixSoftRisk C k F =
      -∑ i : Fin C, ∑ S ∈ oddLabelSets C k i,
        (2 * Real.log (Finset.univ.softmax (okoMatrixSetLogits F i S) i) +
          ∑ y ∈ S, Real.log (Finset.univ.softmax (okoMatrixSetLogits F i S) y)) := rfl

/-- Memorized hard OKO risk `ℛ_hard(F)` (Equation `(7)`):
`-∑_i ∑_{S ∈ 𝒴_i} log softmax(2 F_i + ∑_{y ∈ S} F_y)_i`. -/
def okoMatrixHardRisk (C k : ℕ) (F : Matrix (Fin C) (Fin C) ℝ) : ℝ :=
  -∑ i : Fin C, ∑ S ∈ oddLabelSets C k i,
    Real.log (Finset.univ.softmax (okoMatrixSetLogits F i S) i)

/-- Definitional unfolding of `okoMatrixHardRisk`. -/
lemma okoMatrixHardRisk_def (C k : ℕ) (F : Matrix (Fin C) (Fin C) ℝ) :
    okoMatrixHardRisk C k F =
      -∑ i : Fin C, ∑ S ∈ oddLabelSets C k i,
        Real.log (Finset.univ.softmax (okoMatrixSetLogits F i S) i) := rfl

private lemma card_oddClassTuple_fiber (C k : ℕ) (y' : Fin C) {S : Finset (Fin C)}
    (hS : S ∈ oddLabelSets C k y') :
    (Finset.univ.filter
      (fun odd : OddClassTuple C k y' ↦ Finset.image odd.1 Finset.univ = S)).card = k ! := by
  classical
  have hSmem := mem_oddLabelSets_iff.mp hS
  let P := {odd : OddClassTuple C k y' // Finset.image odd.1 Finset.univ = S}
  have hcardP :
      (Finset.univ.filter
        (fun odd : OddClassTuple C k y' ↦ Finset.image odd.1 Finset.univ = S)).card =
      Fintype.card P := (Fintype.card_subtype _).symm
  let toEquiv : P → (Fin k ≃ S) := fun oddp ↦
    let f : Fin k → S := fun j ↦
      ⟨oddp.1.1 j, Eq.mp (congrArg (fun T : Finset (Fin C) ↦ oddp.1.1 j ∈ T) oddp.2)
        (Finset.mem_image_of_mem oddp.1.1 (Finset.mem_univ j))⟩
    have hinj : Function.Injective f := fun a b hab ↦
      oddp.1.2.1 (congrArg Subtype.val hab)
    have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, by simp [Fintype.card_coe, hSmem.1]⟩
    Equiv.ofBijective f hbij
  let ofEquiv : (Fin k ≃ S) → P := fun e ↦
    ⟨⟨fun j ↦ (e j).1,
      fun a b hab ↦ e.injective (Subtype.ext hab),
      fun j hj ↦ hSmem.2 (hj ▸ (e j).2)⟩,
      by
        ext c
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨?_, fun hc ↦ ⟨e.symm ⟨c, hc⟩, by simp⟩⟩
        rintro ⟨j, rfl⟩
        exact (e j).2⟩
  let eP : P ≃ (Fin k ≃ S) :=
    { toFun := toEquiv
      invFun := ofEquiv
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ Subtype.ext (OddClassTuple.ext rfl)
      right_inv := fun _ ↦ Equiv.ext fun _ ↦ Subtype.ext rfl }
  let eS : S ≃ Fin k := S.equivFinOfCardEq hSmem.1
  let ePerm : (Fin k ≃ S) ≃ Equiv.Perm (Fin k) := (Equiv.refl (Fin k)).equivCongr eS
  rw [hcardP, Fintype.card_congr (eP.trans ePerm), Fintype.card_perm, Fintype.card_fin]

private lemma sum_oddClassTuple_image (C k : ℕ) (y' : Fin C) (g : Finset (Fin C) → ℝ) :
    ∑ odd : OddClassTuple C k y', g (Finset.image odd.1 Finset.univ) =
      (k ! : ℝ) * ∑ S ∈ oddLabelSets C k y', g S := by
  have hmaps : ∀ odd : OddClassTuple C k y',
      Finset.image odd.1 Finset.univ ∈ oddLabelSets C k y' := fun odd ↦ by
    rw [mem_oddLabelSets_iff]
    refine ⟨?_, ?_⟩
    · rw [Finset.card_image_of_injective _ odd.2.1, Finset.card_univ, Fintype.card_fin]
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun j ↦ odd.2.2 j
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := oddLabelSets C k y') (fun odd _ ↦ hmaps odd)
    (fun odd ↦ g (Finset.image odd.1 Finset.univ))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hcon :
      ∑ _ ∈ Finset.univ.filter
        (fun odd : OddClassTuple C k y' ↦ Finset.image odd.1 Finset.univ = S),
        g S = (k ! : ℝ) * g S := by
    rw [Finset.sum_const, card_oddClassTuple_fiber C k y' hS, nsmul_eq_mul]
  calc
    ∑ odd ∈ Finset.univ.filter
        (fun odd : OddClassTuple C k y' ↦ Finset.image odd.1 Finset.univ = S),
        g (Finset.image odd.1 Finset.univ)
      = ∑ _ ∈ Finset.univ.filter
          (fun odd : OddClassTuple C k y' ↦ Finset.image odd.1 Finset.univ = S), g S :=
          Finset.sum_congr rfl fun odd ho ↦ by rw [(Finset.mem_filter.mp ho).2]
    _ = (k ! : ℝ) * g S := hcon

private lemma card_oddClassTuple_eq (C k : ℕ) (y' : Fin C) :
    Fintype.card (OddClassTuple C k y') = (C - 1).choose k * k ! := by
  have hreal : (Fintype.card (OddClassTuple C k y') : ℝ) = ((C - 1).choose k * k ! : ℝ) := by
    have hsum := sum_oddClassTuple_image C k y' (fun _ ↦ (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      card_oddLabelSets] at hsum
    rw [hsum]
    ring
  exact_mod_cast hreal

private lemma assembleOkoTuple_setLogits {C k : ℕ} (F : Matrix (Fin C) (Fin C) ℝ)
    (y' : Fin C) (odd : OddClassTuple C k y') :
    okoSetLogits (fun c ↦ F c) (assembleOkoTuple y' y' odd.1) =
      okoMatrixSetLogits F y' (Finset.image odd.1 Finset.univ) := by
  ext c
  rw [okoSetLogits_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, okoMatrixSetLogits_apply]
  have h0 : assembleOkoTuple y' y' odd.1 0 = y' := rfl
  have h1 : assembleOkoTuple y' y' odd.1 (Fin.succ 0) = y' := rfl
  have hs : ∀ j : Fin k, assembleOkoTuple y' y' odd.1 j.succ.succ = odd.1 j := fun _ ↦ rfl
  rw [h0, h1]
  simp_rw [hs]
  rw [← Finset.sum_image (f := fun y ↦ F y c) (g := odd.1) (fun _ _ _ _ h ↦ odd.2.1 h)]
  ring

private lemma okoSoftLoss_memorized_eval {C k : ℕ} (F : Matrix (Fin C) (Fin C) ℝ)
    (y' : Fin C) (odd : OddClassTuple C k y') :
    okoSoftLoss (fun c ↦ F c) (assembleOkoTuple y' y' odd.1) (assembleOkoTuple y' y' odd.1) =
      -(k + 2 : ℝ)⁻¹ *
        (2 * Real.log
            (Finset.univ.softmax
              (okoMatrixSetLogits F y' (Finset.image odd.1 Finset.univ)) y') +
          ∑ y ∈ Finset.image odd.1 Finset.univ,
            Real.log
              (Finset.univ.softmax
                (okoMatrixSetLogits F y' (Finset.image odd.1 Finset.univ)) y)) := by
  rw [okoSoftLoss_def, assembleOkoTuple_setLogits, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h0 : assembleOkoTuple y' y' odd.1 0 = y' := rfl
  have h1 : assembleOkoTuple y' y' odd.1 (Fin.succ 0) = y' := rfl
  have hs : ∀ j : Fin k, assembleOkoTuple y' y' odd.1 j.succ.succ = odd.1 j := fun _ ↦ rfl
  rw [h0, h1]
  simp_rw [hs]
  rw [← Finset.sum_image
    (f := fun y ↦ Real.log (Finset.univ.softmax
      (okoMatrixSetLogits F y' (Finset.image odd.1 Finset.univ)) y))
    (g := odd.1) (fun _ _ _ _ h ↦ odd.2.1 h)]
  congr 1
  ring

private lemma mem_support_okoPopSamplePMF {X : Type*} {C k : ℕ} (hkC : k + 1 ≤ C)
    (px : Fin C → PMF X) (s : (Fin (k + 2) → X) × (Fin (k + 2) → Fin C) × Fin C) :
    s ∈ (okoPopSamplePMF hkC px).support →
      ∃ odd : OddClassTuple C k s.2.2,
        s.2.1 = assembleOkoTuple s.2.2 s.2.2 odd.1 ∧
          ∀ m : Fin (k + 2), s.1 m ∈ (px (s.2.1 m)).support := by
  intro hs
  rw [PMF.mem_support_iff, okoPopSamplePMF_def, PMF.bind_apply] at hs
  obtain ⟨y', hy'⟩ := not_forall.mp (mt tsum_eq_zero_iff.mpr hs)
  have hbind : (let _ : Nonempty (OddClassTuple C k y') := oddClassTuple_nonempty hkC y'
      (PMF.uniformFintype (OddClassTuple C k y')).bind fun odd ↦
        let sy := assembleOkoTuple y' y' odd.1
        (PMF.pi fun m : Fin (k + 2) ↦ px (sy m)).map fun sx ↦ (sx, sy, y')) s ≠ 0 :=
    right_ne_zero_of_mul hy'
  rw [PMF.bind_apply] at hbind
  obtain ⟨odd, hodd⟩ := not_forall.mp (mt tsum_eq_zero_iff.mpr hbind)
  have hmap : ((PMF.pi fun m : Fin (k + 2) ↦ px (assembleOkoTuple y' y' odd.1 m)).map
      fun sx ↦ (sx, assembleOkoTuple y' y' odd.1, y')) s ≠ 0 :=
    right_ne_zero_of_mul hodd
  rw [PMF.map_apply] at hmap
  obtain ⟨sx, hsx⟩ := not_forall.mp (mt tsum_eq_zero_iff.mpr hmap)
  split_ifs at hsx with heq
  · rcases heq with rfl
    refine ⟨odd, rfl, fun m ↦ ?_⟩
    rw [PMF.pi_apply] at hsx
    exact (px _).mem_support_iff (sx m) |>.mpr
      (Finset.prod_ne_zero_iff.mp hsx m (Finset.mem_univ m))
  · exact absurd rfl hsx

private lemma map_snd_okoPopSamplePMF {X : Type*} {C k : ℕ} (hkC : k + 1 ≤ C)
    (px : Fin C → PMF X) :
    (okoPopSamplePMF hkC px).map Prod.snd =
      let _ : NeZero C := ⟨by omega⟩
      (PMF.uniformFintype (Fin C)).bind fun y' ↦
        let _ : Nonempty (OddClassTuple C k y') := oddClassTuple_nonempty hkC y'
        (PMF.uniformFintype (OddClassTuple C k y')).map fun odd ↦
          (assembleOkoTuple y' y' odd.1, y') := by
  dsimp only
  rw [okoPopSamplePMF_def]
  dsimp only
  rw [PMF.map_bind]
  refine congrArg _ (funext fun y' ↦ ?_)
  rw [PMF.map_bind]
  refine congrArg _ (funext fun odd ↦ ?_)
  rw [PMF.map_comp]
  exact PMF.map_const _ _

private lemma sum_map_snd_okoPopSamplePMF {X : Type*} {C k : ℕ} (hkC : k + 1 ≤ C)
    (px : Fin C → PMF X) (g : Fin C → Finset (Fin C) → ℝ) :
    (∑ q : (Fin (k + 2) → Fin C) × Fin C,
      ((okoPopSamplePMF hkC px).map Prod.snd q).toReal *
        g q.2 (Finset.image (fun j : Fin k ↦ q.1 j.succ.succ) Finset.univ)) =
      ((C : ℝ) * ((C - 1).choose k : ℝ))⁻¹ *
        ∑ i : Fin C, ∑ S ∈ oddLabelSets C k i, g i S := by
  classical
  let _ : NeZero C := ⟨by omega⟩
  rw [map_snd_okoPopSamplePMF hkC px]
  have heval : ∀ q : (Fin (k + 2) → Fin C) × Fin C,
      (((PMF.uniformFintype (Fin C)).bind fun y' ↦
        let _ : Nonempty (OddClassTuple C k y') := oddClassTuple_nonempty hkC y'
        (PMF.uniformFintype (OddClassTuple C k y')).map fun odd ↦
          (assembleOkoTuple y' y' odd.1, y')) q).toReal =
      ∑ y' : Fin C, ∑ odd : OddClassTuple C k y',
        if q = (assembleOkoTuple y' y' odd.1, y') then
          (C : ℝ)⁻¹ * (((C - 1).choose k * k ! : ℕ) : ℝ)⁻¹
        else 0 := fun q ↦ by
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun y' _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    let _ : Nonempty (OddClassTuple C k y') := oddClassTuple_nonempty hkC y'
    rw [ENNReal.toReal_mul, PMF.uniformFintype_apply, Fintype.card_fin,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun odd _ ↦ by
        split_ifs
        · exact PMF.apply_ne_top _ _
        · exact ENNReal.zero_ne_top),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun odd _ ↦ ?_
    split_ifs with heq
    · rw [PMF.uniformFintype_apply, card_oddClassTuple_eq,
        ENNReal.toReal_inv, ENNReal.toReal_natCast]
    · rw [ENNReal.toReal_zero, mul_zero]
  simp_rw [heval, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hswap2 :
      (∑ y' : Fin C, ∑ q : (Fin (k + 2) → Fin C) × Fin C, ∑ odd : OddClassTuple C k y',
        (if q = (assembleOkoTuple y' y' odd.1, y') then
            (C : ℝ)⁻¹ * (((C - 1).choose k * k ! : ℕ) : ℝ)⁻¹ else 0) *
          g q.2 (Finset.image (fun j : Fin k ↦ q.1 j.succ.succ) Finset.univ)) =
      ∑ y' : Fin C, ∑ odd : OddClassTuple C k y',
        ((C : ℝ)⁻¹ * (((C - 1).choose k * k ! : ℕ) : ℝ)⁻¹) *
          g y' (Finset.image odd.1 Finset.univ) := by
    refine Finset.sum_congr rfl fun y' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun odd _ ↦ ?_
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq_of_mem' Finset.univ (assembleOkoTuple y' y' odd.1, y')
      (fun q ↦ ((C : ℝ)⁻¹ * (((C - 1).choose k * k ! : ℕ) : ℝ)⁻¹) *
        g q.2 (Finset.image (fun j : Fin k ↦ q.1 j.succ.succ) Finset.univ))
      (Finset.mem_univ _)]
    rfl
  rw [hswap2]
  have hfac : ∀ y' : Fin C,
      (∑ odd : OddClassTuple C k y',
        ((C : ℝ)⁻¹ * (((C - 1).choose k * k ! : ℕ) : ℝ)⁻¹) *
          g y' (Finset.image odd.1 Finset.univ)) =
      ((C : ℝ) * ((C - 1).choose k : ℝ))⁻¹ * ∑ S ∈ oddLabelSets C k y', g y' S := fun y' ↦ by
    rw [← Finset.mul_sum, sum_oddClassTuple_image C k y' (g y')]
    have hfact_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    push_cast
    field_simp [hfact_ne]
  simp_rw [hfac, ← Finset.mul_sum]

/-- Appendix C derivation for `R_soft`: when `f(x) = F_c` on
the support of each class-conditional distribution `px c`, `okoExpectedSoftRisk` under
`okoPopSamplePMF` is proportional to `okoMatrixSoftRisk C k F` with positive constant
`(C * (k + 2) * Nat.choose (C - 1) k)⁻¹`. -/
theorem okoExpectedSoftRisk_pop_memorized {X : Type*} {C k : ℕ} (hkC : k + 1 ≤ C)
    (px : Fin C → PMF X) (f : X → Fin C → ℝ) (F : Matrix (Fin C) (Fin C) ℝ)
    (hf : ∀ c : Fin C, ∀ x : X, x ∈ (px c).support → f x = F c) :
    okoExpectedSoftRisk (okoPopSamplePMF hkC px) f =
      (((C : ℝ) * (k + 2 : ℝ) * ((C - 1).choose k : ℝ))⁻¹) * okoMatrixSoftRisk C k F := by
  let _ : MeasurableSpace ((Fin (k + 2) → X) × (Fin (k + 2) → Fin C) × Fin C) := ⊤
  let _ : MeasurableSpace ((Fin (k + 2) → Fin C) × Fin C) := ⊤
  let _ : MeasurableSingletonClass ((Fin (k + 2) → Fin C) × Fin C) := ⟨fun _ ↦ trivial⟩
  let gFun : Fin C → Finset (Fin C) → ℝ := fun i S ↦
    -(k + 2 : ℝ)⁻¹ *
      (2 * Real.log (Finset.univ.softmax (okoMatrixSetLogits F i S) i) +
        ∑ y ∈ S, Real.log (Finset.univ.softmax (okoMatrixSetLogits F i S) y))
  let g : (Fin (k + 2) → Fin C) × Fin C → ℝ := fun q ↦
    gFun q.2 (Finset.image (fun j : Fin k ↦ q.1 j.succ.succ) Finset.univ)
  have hae : (fun s ↦ okoSoftLoss f s.1 s.2.1) =ᵐ[(okoPopSamplePMF hkC px).toMeasure]
      fun s ↦ g s.2 := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {s | ¬ okoSoftLoss f s.1 s.2.1 = g s.2} ⊆ (okoPopSamplePMF hkC px).supportᶜ := by
      intro s hs hmem
      apply hs
      obtain ⟨odd, hsy, hsupp⟩ := mem_support_okoPopSamplePMF hkC px s hmem
      have hfx : ∀ m : Fin (k + 2), f (s.1 m) = F (s.2.1 m) := fun m ↦ hf _ _ (hsupp m)
      have hset : okoSetLogits f s.1 = okoSetLogits (fun c ↦ F c) s.2.1 := by
        ext c
        simp only [okoSetLogits_apply, hfx]
      have hsoft_eq : okoSoftLoss f s.1 s.2.1 = okoSoftLoss (fun c ↦ F c) s.2.1 s.2.1 := by
        simp only [okoSoftLoss_def, hset]
      rw [hsoft_eq, hsy, okoSoftLoss_memorized_eval]
      dsimp only [g]
      rw [hsy]
      rfl
    have hnull : (okoPopSamplePMF hkC px).toMeasure (okoPopSamplePMF hkC px).supportᶜ = 0 := by
      have hm : MeasurableSet (okoPopSamplePMF hkC px).support := trivial
      have h1 := congrArg (fun m ↦ m (okoPopSamplePMF hkC px).supportᶜ)
        (okoPopSamplePMF hkC px).restrict_toMeasure_support
      rw [Measure.restrict_apply hm.compl, Set.compl_inter_self, measure_empty] at h1
      exact h1.symm
    exact measure_mono_null hsub hnull
  rw [okoExpectedSoftRisk_def, integral_congr_ae hae]
  have hmap :
      (∫ s, g s.2 ∂(okoPopSamplePMF hkC px).toMeasure) =
        ∫ q, g q ∂((okoPopSamplePMF hkC px).map Prod.snd).toMeasure := by
    rw [← PMF.toMeasure_map Prod.snd (okoPopSamplePMF hkC px) measurable_from_top,
      integral_map measurable_from_top.aemeasurable
        StronglyMeasurable.of_discrete.aestronglyMeasurable]
  rw [hmap, PMF.integral_eq_sum]
  simp_rw [smul_eq_mul]
  rw [show (∑ q, ((okoPopSamplePMF hkC px).map Prod.snd q).toReal * g q) =
      ((C : ℝ) * ((C - 1).choose k : ℝ))⁻¹ *
        ∑ i : Fin C, ∑ S ∈ oddLabelSets C k i, gFun i S from
      sum_map_snd_okoPopSamplePMF hkC px gFun]
  rw [okoMatrixSoftRisk_def]
  dsimp only [gFun]
  simp_rw [← Finset.mul_sum, mul_neg, neg_mul]
  rw [mul_neg, mul_inv, mul_inv, mul_inv]
  congr 1
  ring

/-- Appendix C derivation for `R_hard`: when `f(x) = F_c` on
the support of each class-conditional distribution `px c`, `okoExpectedHardRisk` under
`okoPopSamplePMF` is proportional to `okoMatrixHardRisk C k F` with positive constant
`(C * Nat.choose (C - 1) k)⁻¹`. -/
theorem okoExpectedHardRisk_pop_memorized {X : Type*} {C k : ℕ} (hkC : k + 1 ≤ C)
    (px : Fin C → PMF X) (f : X → Fin C → ℝ) (F : Matrix (Fin C) (Fin C) ℝ)
    (hf : ∀ c : Fin C, ∀ x : X, x ∈ (px c).support → f x = F c) :
    okoExpectedHardRisk (okoPopSamplePMF hkC px) f =
      (((C : ℝ) * ((C - 1).choose k : ℝ))⁻¹) * okoMatrixHardRisk C k F := by
  let _ : MeasurableSpace ((Fin (k + 2) → X) × (Fin (k + 2) → Fin C) × Fin C) := ⊤
  let _ : MeasurableSpace ((Fin (k + 2) → Fin C) × Fin C) := ⊤
  let _ : MeasurableSingletonClass ((Fin (k + 2) → Fin C) × Fin C) := ⟨fun _ ↦ trivial⟩
  let gFun : Fin C → Finset (Fin C) → ℝ := fun i S ↦
    -Real.log (Finset.univ.softmax (okoMatrixSetLogits F i S) i)
  let g : (Fin (k + 2) → Fin C) × Fin C → ℝ := fun q ↦
    gFun q.2 (Finset.image (fun j : Fin k ↦ q.1 j.succ.succ) Finset.univ)
  have hae : (fun s ↦ okoHardLoss f s.2.2 s.1) =ᵐ[(okoPopSamplePMF hkC px).toMeasure]
      fun s ↦ g s.2 := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {s | ¬ okoHardLoss f s.2.2 s.1 = g s.2} ⊆ (okoPopSamplePMF hkC px).supportᶜ := by
      intro s hs hmem
      apply hs
      obtain ⟨odd, hsy, hsupp⟩ := mem_support_okoPopSamplePMF hkC px s hmem
      have hfx : ∀ m : Fin (k + 2), f (s.1 m) = F (s.2.1 m) := fun m ↦ hf _ _ (hsupp m)
      have hset : okoSetLogits f s.1 = okoSetLogits (fun c ↦ F c) s.2.1 := by
        ext c
        simp only [okoSetLogits_apply, hfx]
      rw [okoHardLoss_def, hset, hsy, assembleOkoTuple_setLogits]
      dsimp only [g]
      rw [hsy]
      rfl
    have hnull : (okoPopSamplePMF hkC px).toMeasure (okoPopSamplePMF hkC px).supportᶜ = 0 := by
      have hm : MeasurableSet (okoPopSamplePMF hkC px).support := trivial
      have h1 := congrArg (fun m ↦ m (okoPopSamplePMF hkC px).supportᶜ)
        (okoPopSamplePMF hkC px).restrict_toMeasure_support
      rw [Measure.restrict_apply hm.compl, Set.compl_inter_self, measure_empty] at h1
      exact h1.symm
    exact measure_mono_null hsub hnull
  rw [okoExpectedHardRisk_def, integral_congr_ae hae]
  have hmap :
      (∫ s, g s.2 ∂(okoPopSamplePMF hkC px).toMeasure) =
        ∫ q, g q ∂((okoPopSamplePMF hkC px).map Prod.snd).toMeasure := by
    rw [← PMF.toMeasure_map Prod.snd (okoPopSamplePMF hkC px) measurable_from_top,
      integral_map measurable_from_top.aemeasurable
        StronglyMeasurable.of_discrete.aestronglyMeasurable]
  rw [hmap, PMF.integral_eq_sum]
  simp_rw [smul_eq_mul]
  rw [show (∑ q, ((okoPopSamplePMF hkC px).map Prod.snd q).toReal * g q) =
      ((C : ℝ) * ((C - 1).choose k : ℝ))⁻¹ *
        ∑ i : Fin C, ∑ S ∈ oddLabelSets C k i, gFun i S from
      sum_map_snd_okoPopSamplePMF hkC px gFun]
  rw [okoMatrixHardRisk_def]
  dsimp only [gFun]
  simp_rw [Finset.sum_neg_distrib]

end MemorizedRisks

end Papers.arxiv_2307_02245
