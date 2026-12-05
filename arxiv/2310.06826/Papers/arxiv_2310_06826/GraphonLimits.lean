module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Endre Csóka, András Pongrácz, "Finding
   cliques and dense subgraphs using edge queries", arXiv:2310.06826,
   https://arxiv.org/abs/2310.06826, DOI: https://doi.org/10.1016/j.disc.2026.115226. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Combinatorics.DenseGraphLimits.Graphon.Basic
public import Papers.arxiv_2310_06826.Defs

import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.MeasureTheory.Constructions.UnitInterval
import Papers.arxiv_2310_06826.CriticalEdges

/-!
# Graphon Limit Formulation of Critical-Edge Ratios (`Remark 6`)

Formalization under standard Lean axioms of the graphon limit formulation (`Remark 6`, lines
367–381 of `ECs_AP_cliques.tex`) on canonical `TauCeti` graphon
and `unitInterval` carriers:

- `IsGraphonLabeling`, `IsMPBij`, `IsFixedFreeMPBij`, `IsMPInvolution`,
  `graphonCriticalMeasure`, `graphonMinCritInv`, `graphonMinCritFixedFreeBij`,
  `graphonMinCritBij`, `graphonGammaPrimeInv`, `graphonGammaPrimeFixedFreeBij`,
  `graphonGammaPrimeBij`.
- `liftMatchingInv` and `isMPInvolution_liftMatchingInv`: lifting finite perfect matchings on
  `Fin K` to exact fixed-point-free measure-preserving involutions on `unitInterval`.
- Universal upper bound `graphonGammaPrimeInv ℓ ≤ gammaPrime ℓ` for all `ℓ : ℕ∞` (`1 ≤ ℓ`).
-/

public section

namespace Papers.arxiv_2310_06826

open MeasureTheory Set Filter TauCeti.DenseGraphLimits TauCeti.unitInterval
open scoped unitInterval Topology

/-! ### Labelings, Matchings, and Critical-Edge Functionals on `unitInterval` -/

/-- A symmetric measurable `ℓ`-labeling of the complete graphon on `unitInterval`:
values lie in `[0, 1]` when `ℓ = ⊤`, and in `{0, ..., ℓ - 1}` (cast to `ℝ`) when `ℓ ≠ ⊤`. -/
def IsGraphonLabeling (ℓ : ℕ∞) (lam : I → I → ℝ) : Prop :=
  (∀ u v, lam u v = lam v u) ∧ Measurable (Function.uncurry lam) ∧
  ∀ u v, if ℓ = ⊤ then lam u v ∈ Set.Icc (0 : ℝ) 1
    else ∃ k : ℕ, (k : ℕ∞) < ℓ ∧ lam u v = (k : ℝ)

theorem isGraphonLabeling_iff (ℓ : ℕ∞) (lam : I → I → ℝ) :
    IsGraphonLabeling ℓ lam ↔ (∀ u v, lam u v = lam v u) ∧ Measurable (Function.uncurry lam) ∧
      ∀ u v, if ℓ = ⊤ then lam u v ∈ Set.Icc (0 : ℝ) 1
        else ∃ k : ℕ, (k : ℕ∞) < ℓ ∧ lam u v = (k : ℝ) := by rfl

theorem isGraphonLabeling_symm {ℓ : ℕ∞} {lam : I → I → ℝ}
    (h : IsGraphonLabeling ℓ lam) (u v : I) : lam u v = lam v u :=
  ((isGraphonLabeling_iff ℓ lam).mp h).1 u v

theorem isGraphonLabeling_measurable {ℓ : ℕ∞} {lam : I → I → ℝ}
    (h : IsGraphonLabeling ℓ lam) : Measurable (Function.uncurry lam) :=
  ((isGraphonLabeling_iff ℓ lam).mp h).2.1

theorem isGraphonLabeling_mem_Icc_of_top {lam : I → I → ℝ}
    (h : IsGraphonLabeling ⊤ lam) (u v : I) : lam u v ∈ Set.Icc (0 : ℝ) 1 := by
  simpa using ((isGraphonLabeling_iff ⊤ lam).mp h).2.2 u v

theorem isGraphonLabeling_exists_nat_of_ne_top {ℓ : ℕ∞} (hℓ : ℓ ≠ ⊤) {lam : I → I → ℝ}
    (h : IsGraphonLabeling ℓ lam) (u v : I) :
    ∃ k : ℕ, (k : ℕ∞) < ℓ ∧ lam u v = (k : ℝ) := by
  simpa [hℓ] using ((isGraphonLabeling_iff ℓ lam).mp h).2.2 u v

/-- Any `TauCeti` graphon on `(I, volume)` is an `∞`-labeling. -/
theorem isGraphonLabeling_top_of_graphon (W : Graphon I volume) : IsGraphonLabeling ⊤ ⇑W :=
  (isGraphonLabeling_iff ⊤ ⇑W).mpr
    ⟨W.symm, W.measurable, fun u v ↦ by simpa using W.mem_Icc u v⟩

/-- The constant zero function is an `ℓ`-labeling whenever `1 ≤ ℓ`. -/
theorem isGraphonLabeling_zero {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) :
    IsGraphonLabeling ℓ (fun _ _ ↦ (0 : ℝ)) := by
  rw [isGraphonLabeling_iff]
  refine ⟨fun _ _ ↦ rfl, measurable_const, fun _ _ ↦ ?_⟩
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨0, lt_of_lt_of_le (by simp) hℓ, Nat.cast_zero.symm⟩

/-- A measure-preserving bijection on `unitInterval`. -/
def IsMPBij (M : I → I) : Prop := Function.Bijective M ∧ MeasurePreserving M volume volume

theorem isMPBij_iff (M : I → I) :
    IsMPBij M ↔ Function.Bijective M ∧ MeasurePreserving M volume volume := by rfl

/-- A fixed-point-free measure-preserving bijection on `unitInterval`. -/
def IsFixedFreeMPBij (M : I → I) : Prop := IsMPBij M ∧ ∀ x : I, M x ≠ x

theorem isFixedFreeMPBij_iff (M : I → I) :
    IsFixedFreeMPBij M ↔ IsMPBij M ∧ ∀ x : I, M x ≠ x := by rfl

/-- A fixed-point-free measure-preserving involution on `unitInterval`, the continuous
analogue of a perfect matching. -/
def IsMPInvolution (M : I → I) : Prop := IsFixedFreeMPBij M ∧ ∀ x : I, M (M x) = x

theorem isMPInvolution_iff (M : I → I) :
    IsMPInvolution M ↔ IsFixedFreeMPBij M ∧ ∀ x : I, M (M x) = x := by rfl

/-- Measure of critical pairs `(u, v) ∈ I × I` satisfying
`lam u v < max (lam u (M u)) (lam v (M v))`. -/
noncomputable def graphonCriticalMeasure (lam : I → I → ℝ) (M : I → I) : ℝ :=
  (volume.prod volume).real {p : I × I | lam p.1 p.2 < max (lam p.1 (M p.1)) (lam p.2 (M p.2))}

theorem graphonCriticalMeasure_def (lam : I → I → ℝ) (M : I → I) :
    graphonCriticalMeasure lam M = (volume.prod volume).real
      {p : I × I | lam p.1 p.2 < max (lam p.1 (M p.1)) (lam p.2 (M p.2))} := by rfl

/-- Infimum of `graphonCriticalMeasure lam M` over fixed-free measure-preserving involutions. -/
noncomputable def graphonMinCritInv (lam : I → I → ℝ) : ℝ :=
  sInf (graphonCriticalMeasure lam '' {M : I → I | IsMPInvolution M})

theorem graphonMinCritInv_def (lam : I → I → ℝ) :
    graphonMinCritInv lam =
      sInf (graphonCriticalMeasure lam '' {M : I → I | IsMPInvolution M}) := by rfl

/-- Infimum of `graphonCriticalMeasure lam M` over fixed-free measure-preserving bijections. -/
noncomputable def graphonMinCritFixedFreeBij (lam : I → I → ℝ) : ℝ :=
  sInf (graphonCriticalMeasure lam '' {M : I → I | IsFixedFreeMPBij M})

theorem graphonMinCritFixedFreeBij_def (lam : I → I → ℝ) :
    graphonMinCritFixedFreeBij lam =
      sInf (graphonCriticalMeasure lam '' {M : I → I | IsFixedFreeMPBij M}) := by rfl

/-- Infimum of `graphonCriticalMeasure lam M` over all measure-preserving bijections. -/
noncomputable def graphonMinCritBij (lam : I → I → ℝ) : ℝ :=
  sInf (graphonCriticalMeasure lam '' {M : I → I | IsMPBij M})

theorem graphonMinCritBij_def (lam : I → I → ℝ) :
    graphonMinCritBij lam =
      sInf (graphonCriticalMeasure lam '' {M : I → I | IsMPBij M}) := by rfl

/-- Graphon minimax critical-edge ratio over fixed-free measure-preserving involutions. -/
noncomputable def graphonGammaPrimeInv (ℓ : ℕ∞) : ℝ :=
  if 1 ≤ ℓ then sSup (graphonMinCritInv '' {lam : I → I → ℝ | IsGraphonLabeling ℓ lam}) else 0

theorem graphonGammaPrimeInv_def (ℓ : ℕ∞) :
    graphonGammaPrimeInv ℓ = if 1 ≤ ℓ then
      sSup (graphonMinCritInv '' {lam : I → I → ℝ | IsGraphonLabeling ℓ lam}) else 0 := by rfl

@[simp]
theorem graphonGammaPrimeInv_of_one_le {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) :
    graphonGammaPrimeInv ℓ =
      sSup (graphonMinCritInv '' {lam : I → I → ℝ | IsGraphonLabeling ℓ lam}) := by
  rw [graphonGammaPrimeInv_def, ite_eq_left_iff.mpr fun h ↦ absurd hℓ h]

/-- Graphon minimax critical-edge ratio over fixed-free measure-preserving bijections. -/
noncomputable def graphonGammaPrimeFixedFreeBij (ℓ : ℕ∞) : ℝ :=
  if 1 ≤ ℓ then
    sSup (graphonMinCritFixedFreeBij '' {lam : I → I → ℝ | IsGraphonLabeling ℓ lam}) else 0

theorem graphonGammaPrimeFixedFreeBij_def (ℓ : ℕ∞) :
    graphonGammaPrimeFixedFreeBij ℓ = if 1 ≤ ℓ then
      sSup (graphonMinCritFixedFreeBij '' {lam : I → I → ℝ | IsGraphonLabeling ℓ lam})
      else 0 := by rfl

@[simp]
theorem graphonGammaPrimeFixedFreeBij_of_one_le {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) :
    graphonGammaPrimeFixedFreeBij ℓ =
      sSup (graphonMinCritFixedFreeBij '' {lam : I → I → ℝ | IsGraphonLabeling ℓ lam}) := by
  rw [graphonGammaPrimeFixedFreeBij_def, ite_eq_left_iff.mpr fun h ↦ absurd hℓ h]

/-- Graphon minimax critical-edge ratio over all measure-preserving bijections. -/
noncomputable def graphonGammaPrimeBij (ℓ : ℕ∞) : ℝ :=
  if 1 ≤ ℓ then sSup (graphonMinCritBij '' {lam : I → I → ℝ | IsGraphonLabeling ℓ lam}) else 0

theorem graphonGammaPrimeBij_def (ℓ : ℕ∞) :
    graphonGammaPrimeBij ℓ = if 1 ≤ ℓ then
      sSup (graphonMinCritBij '' {lam : I → I → ℝ | IsGraphonLabeling ℓ lam}) else 0 := by rfl

@[simp]
theorem graphonGammaPrimeBij_of_one_le {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) :
    graphonGammaPrimeBij ℓ =
      sSup (graphonMinCritBij '' {lam : I → I → ℝ | IsGraphonLabeling ℓ lam}) := by
  rw [graphonGammaPrimeBij_def, ite_eq_left_iff.mpr fun h ↦ absurd hℓ h]

theorem graphonCriticalMeasure_nonneg (lam : I → I → ℝ) (M : I → I) :
    0 ≤ graphonCriticalMeasure lam M := measureReal_nonneg

theorem graphonCriticalMeasure_le_one (lam : I → I → ℝ) (M : I → I) :
    graphonCriticalMeasure lam M ≤ 1 := measureReal_le_one

/-! ### Lifting Finite Matchings to Measure-Preserving Involutions and Fubini Averaging -/

private def ratShiftSet (c : ℝ) : Set I :=
  {x : I | ∃ a b : ℚ, (x : ℝ) = (a : ℝ) + (b : ℝ) * c}

private theorem ratShiftSet_countable (c : ℝ) : (ratShiftSet c).Countable := by
  refine ((Set.countable_range fun p : ℚ × ℚ ↦ (p.1 : ℝ) + (p.2 : ℝ) * c).preimage
    Subtype.val_injective).mono fun x hx ↦ ?_
  obtain ⟨a, b, h⟩ := hx; exact ⟨(a, b), h.symm⟩

private theorem ratShiftSet_infinite (c : ℝ) : (ratShiftSet c).Infinite := by
  let g : ℕ → I := fun n ↦
    ⟨1 / ((n : ℝ) + 1), by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have hgInj : Function.Injective g := fun m n h ↦ by
    have hv := congrArg Subtype.val h; simp only [g, one_div, inv_inj] at hv
    exact Nat.cast_injective (by linarith : (m : ℝ) = n)
  refine Set.infinite_of_injective_forall_mem hgInj fun n ↦ ⟨1 / ((n : ℚ) + 1), 0, ?_⟩
  push_cast [g]; ring

private noncomputable def ratShiftEquivInt (c : ℝ) : ratShiftSet c ≃ ℤ :=
  let _ : Denumerable (ratShiftSet c) :=
    Classical.choice (Set.countable_infinite_iff_nonempty_denumerable.mp
      ⟨ratShiftSet_countable c, ratShiftSet_infinite c⟩)
  (Denumerable.eqv (ratShiftSet c)).trans Equiv.intEquivNat.symm

private theorem volume_ratShiftSet (c : ℝ) : volume (ratShiftSet c) = 0 :=
  (ratShiftSet_countable c).measure_zero volume

private noncomputable def cellSwapRaw {K : ℕ} [NeZero K] (tau : Fin K → Fin K)
    (c : ℝ) (x : I) : ℝ :=
  let r := cellFin K x; let w : ℝ := 1 / (K : ℝ); let t : ℝ := (x : ℝ) - (r : ℝ) * w
  ((tau r : ℕ) : ℝ) * w + if t < c then c - t else w + c - t

private theorem cell_bounds {K : ℕ} [NeZero K] (x : I) :
    0 ≤ (x : ℝ) - ((cellFin K x : ℕ) : ℝ) * (1 / (K : ℝ)) ∧
      (x : ℝ) - ((cellFin K x : ℕ) : ℝ) * (1 / (K : ℝ)) ≤ 1 / (K : ℝ) := by
  have hxlo : ((cellFin K x : ℕ) : ℝ) * (1 / (K : ℝ)) ≤ (x : ℝ) := by
    simpa [div_eq_mul_inv] using cellIdx_div_le K x
  have hxhi : (x : ℝ) ≤ (((cellFin K x : ℕ) : ℝ) + 1) * (1 / (K : ℝ)) := by
    simpa [div_eq_mul_inv] using le_cellIdx_add_one_div (NeZero.pos K) x
  exact ⟨sub_nonneg.mpr hxlo, by linarith⟩

private theorem cell_rel_bounds {K : ℕ} [NeZero K] {c : ℝ} {x : I} (hx : x ∉ ratShiftSet c) :
    0 < (x : ℝ) - ((cellFin K x : ℕ) : ℝ) * (1 / (K : ℝ)) ∧
      (x : ℝ) - ((cellFin K x : ℕ) : ℝ) * (1 / (K : ℝ)) < 1 / (K : ℝ) ∧
      (x : ℝ) - ((cellFin K x : ℕ) : ℝ) * (1 / (K : ℝ)) ≠ c := by
  set r := cellFin K x; obtain ⟨ht0, htw⟩ := cell_bounds x (K := K)
  have hne0 : (x : ℝ) ≠ (r : ℝ) * (1 / (K : ℝ)) :=
    fun h ↦ hx ⟨(r : ℚ) / K, 0, by rw [h]; push_cast; ring⟩
  have hne1 : (x : ℝ) ≠ ((r : ℝ) + 1) * (1 / (K : ℝ)) :=
    fun h ↦ hx ⟨((r : ℚ) + 1) / K, 0, by rw [h]; push_cast; ring⟩
  have hnec : (x : ℝ) ≠ (r : ℝ) * (1 / (K : ℝ)) + c :=
    fun h ↦ hx ⟨(r : ℚ) / K, 1, by rw [h]; push_cast; ring⟩
  exact ⟨lt_of_le_of_ne ht0 (fun h ↦ hne0 (by linarith)),
    lt_of_le_of_ne htw (fun h ↦ hne1 (by linarith)), fun h ↦ hnec (by linarith)⟩

private theorem cellSwapRaw_mem_Icc {K : ℕ} [NeZero K] (tau : Fin K → Fin K)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / (K : ℝ)) (x : I) :
    cellSwapRaw tau c x ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [cellSwapRaw]; set r := cellFin K x; set w : ℝ := 1 / (K : ℝ)
  obtain ⟨ht0, htw⟩ := cell_bounds x (K := K)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hpiece : (if (x : ℝ) - (r : ℝ) * w < c then c - ((x : ℝ) - (r : ℝ) * w)
      else w + c - ((x : ℝ) - (r : ℝ) * w)) ∈ Set.Icc (0 : ℝ) w := by
    split_ifs <;> constructor <;> linarith
  have htaule : ((tau r : ℕ) : ℝ) + 1 ≤ K := by exact_mod_cast (tau r).isLt
  have htau1 : ((tau r : ℕ) : ℝ) * w + w ≤ 1 := by
    rw [show ((tau r : ℕ) : ℝ) * w + w = (((tau r : ℕ) : ℝ) + 1) * w by ring]
    exact (mul_le_mul_of_nonneg_right htaule (by positivity)).trans_eq (by dsimp [w]; field_simp)
  exact ⟨add_nonneg (by positivity) hpiece.1, by linarith [hpiece.2]⟩

private noncomputable def cellSwap {K : ℕ} [NeZero K] (tau : Fin K → Fin K)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / (K : ℝ)) (x : I) : I :=
  ⟨cellSwapRaw tau c x, cellSwapRaw_mem_Icc tau hc0 hc1 x⟩

@[fun_prop]
private theorem measurable_cellSwap {K : ℕ} [NeZero K] (tau : Fin K → Fin K)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / (K : ℝ)) : Measurable (cellSwap tau hc0 hc1) := by
  have ht : Measurable (fun x : I ↦ (x : ℝ) - ((cellFin K x : ℕ) : ℝ) * (1 / (K : ℝ))) :=
    measurable_subtype_coe.sub
      (((measurable_of_countable fun r : Fin K ↦ ((r : ℕ) : ℝ)).comp
        measurable_cellFin).mul_const _)
  exact (((measurable_of_countable fun r : Fin K ↦ ((tau r : ℕ) : ℝ)).comp
    measurable_cellFin).mul_const _).add (Measurable.ite (ht measurableSet_Iio)
    (measurable_const.sub ht) (measurable_const.sub ht)) |>.subtype_mk

private theorem cellFin_eq_of_Ioo {K : ℕ} [NeZero K] (i : Fin K) {y : I}
    (hlo : (i : ℝ) / K ≤ (y : ℝ)) (hhi : (y : ℝ) < ((i : ℝ) + 1) / K) : cellFin K y = i := by
  apply Fin.ext; rw [coe_cellFin]
  rcases (Nat.succ_le_of_lt i.isLt).lt_or_eq with hlt | heq
  · exact (cellIdx_eq_iff_of_succ_lt hlt y).mpr ⟨hlo, hhi⟩
  · have hi : (i : ℕ) = K - 1 := by omega
    rw [hi, (cellIdx_eq_sub_one_iff (NeZero.pos K) y).mpr]; rwa [← hi]

private theorem cellSwap_not_mem_ratShiftSet {K : ℕ} [NeZero K] (tau : Fin K → Fin K)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / (K : ℝ)) {x : I} (hx : x ∉ ratShiftSet c) :
    cellSwap tau hc0 hc1 x ∉ ratShiftSet c := by
  intro ⟨a, b, hab⟩; change cellSwapRaw tau c x = (a : ℝ) + (b : ℝ) * c at hab
  dsimp only [cellSwapRaw] at hab; set r := cellFin K x
  split_ifs at hab with ht
  · refine hx ⟨((r : ℚ) + (tau r : ℚ)) / K - a, 1 - b, ?_⟩
    push_cast; dsimp only [r] at *; ring_nf at hab ⊢; linarith
  · refine hx ⟨((r : ℚ) + (tau r : ℚ) + 1) / K - a, 1 - b, ?_⟩
    push_cast; dsimp only [r] at *; ring_nf at hab ⊢; linarith

private theorem cellFin_cellSwap_of_not_mem {K : ℕ} [NeZero K] (tau : Fin K → Fin K)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / (K : ℝ)) {x : I} (hx : x ∉ ratShiftSet c) :
    cellFin K (cellSwap tau hc0 hc1 x) = tau (cellFin K x) := by
  set r := cellFin K x; set w : ℝ := 1 / (K : ℝ)
  obtain ⟨ht0, htw, htc⟩ := cell_rel_bounds hx (K := K)
  refine cellFin_eq_of_Ioo (tau r) ?_ ?_ <;>
    dsimp only [cellSwap, cellSwapRaw] <;> split_ifs with hlt <;>
    (have h1 : (tau r : ℝ) / K = (tau r : ℝ) * w := by simp [w, div_eq_mul_inv]) <;>
    (have h2 : ((tau r : ℝ) + 1) / K = (tau r : ℝ) * w + w := by
      simp [w, add_mul, div_eq_mul_inv])
  all_goals try (have hgt : c < (x : ℝ) - (r : ℝ) * w :=
    lt_of_le_of_ne (not_lt.mp hlt) htc.symm; linarith)
  all_goals linarith

private theorem cellSwap_involutive_of_not_mem {K : ℕ} [NeZero K] (tau : Fin K → Fin K)
    (htau_inv : ∀ r, tau (tau r) = r) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / (K : ℝ))
    {x : I} (hx : x ∉ ratShiftSet c) :
    cellSwap tau hc0 hc1 (cellSwap tau hc0 hc1 x) = x := by
  apply Subtype.ext; set y := cellSwap tau hc0 hc1 x
  set r := cellFin K x; set w : ℝ := 1 / (K : ℝ); set t : ℝ := (x : ℝ) - (r : ℝ) * w
  obtain ⟨ht0, htw, htc⟩ := cell_rel_bounds hx (K := K)
  change cellSwapRaw tau c y = (x : ℝ)
  dsimp only [cellSwapRaw]; rw [cellFin_cellSwap_of_not_mem tau hc0 hc1 hx, htau_inv r]
  rw [show (y : ℝ) = ((tau r : ℕ) : ℝ) * w + if t < c then c - t else w + c - t from rfl]
  split_ifs with h1 h2 h2
  · linarith
  · exact (h2 (by linarith)).elim
  · exact (htc (by have := lt_of_le_of_ne (not_lt.mp h1) htc.symm; linarith)).elim
  · linarith

private theorem measurePreserving_cellSwap {K : ℕ} [NeZero K] (tau : Fin K → Fin K)
    (htau_inv : ∀ r, tau (tau r) = r) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / (K : ℝ)) :
    MeasurePreserving (cellSwap tau hc0 hc1) volume volume := by
  refine ⟨measurable_cellSwap tau hc0 hc1, Measure.ext fun S hS ↦ ?_⟩
  rw [Measure.map_apply (measurable_cellSwap tau hc0 hc1) hS]
  set f := cellSwap tau hc0 hc1; let w : ℝ := 1 / (K : ℝ)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  let Jlo : Fin K → Bool → ℝ := fun r b ↦ if b then (r : ℝ) * w else (r : ℝ) * w + c
  let Jhi : Fin K → Bool → ℝ := fun r b ↦ if b then (r : ℝ) * w + c else ((r : ℝ) + 1) * w
  let J : Fin K × Bool → Set I := fun p ↦ {x : I | Jlo p.1 p.2 < (x : ℝ) ∧ (x : ℝ) < Jhi p.1 p.2}
  have hJlo_ge : ∀ r : Fin K, ∀ b, (r : ℝ) * w ≤ Jlo r b := fun r b ↦ by
    cases b <;> dsimp [Jlo] <;> linarith
  have hJhi_le : ∀ r : Fin K, ∀ b, Jhi r b ≤ ((r : ℝ) + 1) * w := fun r b ↦ by
    cases b <;> dsimp [Jhi] <;> linarith [show ((r : ℝ) + 1) * w = (r : ℝ) * w + w by ring]
  let gridPts : Set I := {x : I | ∃ r : Fin K,
    (x : ℝ) = (r : ℝ) * w ∨ (x : ℝ) = (r : ℝ) * w + c ∨ (x : ℝ) = ((r : ℝ) + 1) * w}
  have hgridSub : gridPts ⊆
      ⋃ r : Fin K, Subtype.val ⁻¹' {(r : ℝ) * w, (r : ℝ) * w + c, ((r : ℝ) + 1) * w} := by
    rintro x ⟨r, h | h | h⟩ <;> exact Set.mem_iUnion.mpr ⟨r, by simp [h]⟩
  have hgridNull : volume gridPts = 0 := ((Set.countable_iUnion fun _ ↦
    (Set.toFinite _).countable.preimage Subtype.val_injective).mono hgridSub).measure_zero volume
  have hcover : (⋃ p : Fin K × Bool, J p) ∪ gridPts = Set.univ := by
    ext x; simp only [Set.mem_univ, iff_true, Set.mem_union, Set.mem_iUnion, Prod.exists]
    by_cases hg : x ∈ gridPts
    · exact .inr hg
    · left; set r := cellFin K x; obtain ⟨ht0, htw⟩ := cell_bounds x (K := K)
      have hne0 : (x : ℝ) ≠ (r : ℝ) * w := fun h ↦ hg ⟨r, .inl h⟩
      have hnec : (x : ℝ) ≠ (r : ℝ) * w + c := fun h ↦ hg ⟨r, .inr (.inl h)⟩
      have hne1 : (x : ℝ) ≠ ((r : ℝ) + 1) * w := fun h ↦ hg ⟨r, .inr (.inr h)⟩
      rcases lt_or_gt_of_ne hnec with hlt | hgt
      · refine ⟨r, true, ?_, hlt⟩; dsimp [Jlo]; exact lt_of_le_of_ne (by linarith) hne0.symm
      · refine ⟨r, false, hgt, ?_⟩; dsimp [Jhi]; exact lt_of_le_of_ne (by linarith) hne1
  have hJ_meas : ∀ p : Fin K × Bool, MeasurableSet (J p) := fun p ↦
    (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_lt measurable_subtype_coe measurable_const)
  have hJ_disj : Pairwise (Function.onFun Disjoint J) := fun ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ hne ↦
    Set.disjoint_left.mpr fun x h1 h2 ↦ by
      rcases lt_trichotomy r₁ r₂ with hlt | rfl | hlt
      · have : ((r₁ : ℝ) + 1) * w ≤ (r₂ : ℝ) * w :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) (by positivity)
        linarith [h1.2, h2.1, hJhi_le r₁ b₁, hJlo_ge r₂ b₂]
      · cases b₁ <;> cases b₂ <;> simp only [J, Jlo, Jhi, Bool.false_eq_true, ↓reduceIte,
          Set.mem_ofPred_eq] at h1 h2 <;> first | exact hne rfl | linarith
      · have : ((r₂ : ℝ) + 1) * w ≤ (r₁ : ℝ) * w :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) (by positivity)
        linarith [h2.2, h1.1, hJhi_le r₂ b₂, hJlo_ge r₁ b₁]
  have hsplit : ∀ T : Set I, MeasurableSet T →
      volume T = ∑ p : Fin K × Bool, volume (T ∩ J p) := fun T hT ↦ by
    have hTi : volume (T ∩ ⋃ p, J p) = ∑ p : Fin K × Bool, volume (T ∩ J p) := by
      rw [Set.inter_iUnion]
      exact (measure_iUnion (fun _ _ h ↦ (hJ_disj h).mono Set.inter_subset_right
        Set.inter_subset_right) (fun p ↦ hT.inter (hJ_meas p))).trans (tsum_fintype _)
    refine le_antisymm ?_ (hTi ▸ measure_mono Set.inter_subset_left)
    calc volume T ≤ volume ((T ∩ ⋃ p, J p) ∪ (T ∩ gridPts)) :=
          measure_mono fun x hx ↦ by
            simpa [← Set.mem_union, ← Set.inter_union_distrib_left, hcover] using hx
      _ ≤ volume (T ∩ ⋃ p, J p) + volume (T ∩ gridPts) := measure_union_le _ _
      _ = ∑ p : Fin K × Bool, volume (T ∩ J p) := by
          rw [hTi, measure_mono_null Set.inter_subset_right hgridNull, add_zero]
  have hf_J : ∀ p : Fin K × Bool,
      volume (f ⁻¹' S ∩ J p) = volume (S ∩ J (tau p.1, p.2)) := fun p ↦ by
    let d : ℝ := Jlo p.1 p.2 + Jhi (tau p.1) p.2
    have hd_eq : d = Jhi p.1 p.2 + Jlo (tau p.1) p.2 := by
      dsimp [d]; cases p.2 <;> simp only [Jlo, Jhi, Bool.false_eq_true, ↓reduceIte] <;> ring
    have hcell_p : ∀ {xI : I}, xI ∈ J p → cellFin K xI = p.1 := fun {xI} hxJ ↦
      cellFin_eq_of_Ioo p.1
        (by simpa [w, div_eq_mul_inv] using ((hJlo_ge p.1 p.2).trans_lt hxJ.1).le)
        (by simpa [w, div_eq_mul_inv] using hxJ.2.trans_le (hJhi_le p.1 p.2))
    have hfx_eq : ∀ {xI : I}, xI ∈ J p → (f xI : ℝ) = d - (xI : ℝ) := fun {xI} hxJ ↦ by
      change cellSwapRaw tau c xI = _; dsimp only [cellSwapRaw]; rw [hcell_p hxJ]
      cases hb : p.2 <;> simp only [J, Jlo, Jhi, hb, Bool.false_eq_true, ↓reduceIte,
          Set.mem_ofPred_eq] at hxJ <;>
        simp only [d, Jlo, Jhi, hb, Bool.false_eq_true, ↓reduceIte]
      · rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr (by linarith [hxJ.1]))]; ring
      · rw [ite_eq_left_iff.mpr fun hlt ↦ absurd (by linarith [hxJ.2]) hlt]; ring
    have himg : Subtype.val '' (f ⁻¹' S ∩ J p) =
        (fun x : ℝ ↦ d - x) ⁻¹' (Subtype.val '' (S ∩ J (tau p.1, p.2))) := by
      ext x; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]; constructor
      · rintro ⟨xI, ⟨hxS, hxJ⟩, rfl⟩
        exact ⟨f xI, ⟨hxS, by dsimp [J] at hxJ ⊢; linarith [hxJ.2, hd_eq, hfx_eq hxJ],
          by dsimp [J] at hxJ ⊢; linarith [hxJ.1, hd_eq, hfx_eq hxJ]⟩, hfx_eq hxJ⟩
      · rintro ⟨yI, ⟨hyS, hyJ⟩, hy⟩
        have hlo : Jlo p.1 p.2 < x := by dsimp [J] at hyJ; linarith [hyJ.2, hd_eq]
        have hhi : x < Jhi p.1 p.2 := by dsimp [J] at hyJ; linarith [hyJ.1, hd_eq]
        have hI : x ∈ Set.Icc (0 : ℝ) 1 := by
          have hle : ((p.1 : ℕ) : ℝ) + 1 ≤ K := by exact_mod_cast p.1.isLt
          have h1 : (0 : ℝ) ≤ (p.1 : ℝ) * w := by positivity
          have h2 : ((p.1 : ℝ) + 1) * w ≤ 1 :=
            (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq (by dsimp [w]; field_simp)
          exact ⟨by linarith [hJlo_ge p.1 p.2], by linarith [hJhi_le p.1 p.2]⟩
        let xI : I := ⟨x, hI⟩
        exact ⟨xI, ⟨(Subtype.ext ((hfx_eq (xI := xI) ⟨hlo, hhi⟩).trans hy.symm)) ▸ hyS,
          hlo, hhi⟩, rfl⟩
    rw [unitInterval.volume_apply, himg, (volume.measurePreserving_sub_left d).measure_preimage
      (_root_.unitInterval.measurableEmbedding_coe.measurableSet_image.mpr
        (hS.inter (hJ_meas (tau p.1, p.2)))).nullMeasurableSet, ← unitInterval.volume_apply]
  have hbij : Function.Bijective (fun p : Fin K × Bool ↦ (tau p.1, p.2)) :=
    Function.Involutive.bijective fun p ↦ Prod.ext (htau_inv p.1) rfl
  rw [hsplit (f ⁻¹' S) (hS.preimage (measurable_cellSwap tau hc0 hc1)), hsplit S hS]
  simp_rw [hf_J]
  exact Fintype.sum_bijective (fun p : Fin K × Bool ↦ (tau p.1, p.2)) hbij _ _ (fun _ ↦ rfl)

/-- Lift a fixed-point-free involution `tau` on `Fin K` with shift `c ∈ (0, 1 / K)` to an exact
fixed-point-free measure-preserving involution on `unitInterval`. -/
noncomputable def liftMatchingInv (K : ℕ) [NeZero K] (tau : Fin K → Fin K)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1 / (K : ℝ)) (x : I) : I := by
  classical exact
    if hx : x ∈ ratShiftSet c then (ratShiftEquivInt c).symm (-1 - ratShiftEquivInt c ⟨x, hx⟩)
    else cellSwap tau hc0 hc1 x

private theorem liftMatchingInv_of_mem {K : ℕ} [NeZero K] (tau : Fin K → Fin K)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / (K : ℝ)) {x : I} (hx : x ∈ ratShiftSet c) :
    liftMatchingInv K tau c hc0 hc1 x =
      ((ratShiftEquivInt c).symm (-1 - ratShiftEquivInt c ⟨x, hx⟩) : I) := by
  classical simp [liftMatchingInv, hx]

private theorem liftMatchingInv_eq_cellSwap_of_not_mem {K : ℕ} [NeZero K] (tau : Fin K → Fin K)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / (K : ℝ)) {x : I} (hx : x ∉ ratShiftSet c) :
    liftMatchingInv K tau c hc0 hc1 x = cellSwap tau hc0 hc1 x := by
  classical simp [liftMatchingInv, hx]

private theorem liftMatchingInv_ae_cellFin {K : ℕ} [NeZero K] (tau : Fin K → Fin K)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / (K : ℝ)) :
    ∀ᵐ x ∂volume, cellFin K (liftMatchingInv K tau c hc0 hc1 x) = tau (cellFin K x) := by
  filter_upwards [compl_mem_ae_iff.mpr (volume_ratShiftSet c)] with x hx
  rw [liftMatchingInv_eq_cellSwap_of_not_mem tau hc0 hc1 hx]
  exact cellFin_cellSwap_of_not_mem tau hc0 hc1 hx

theorem isMPInvolution_liftMatchingInv {K : ℕ} [NeZero K] (tau : Fin K → Fin K)
    (htau_inv : ∀ r, tau (tau r) = r) (htau_ff : ∀ r, tau r ≠ r)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / (K : ℝ)) :
    IsMPInvolution (liftMatchingInv K tau c hc0 hc1) := by
  classical
  have hinv : ∀ x : I, liftMatchingInv K tau c hc0 hc1
      (liftMatchingInv K tau c hc0 hc1 x) = x := fun x ↦ by
    by_cases hx : x ∈ ratShiftSet c
    · set y := liftMatchingInv K tau c hc0 hc1 x
      have hy_eq : y = ((ratShiftEquivInt c).symm (-1 - ratShiftEquivInt c ⟨x, hx⟩) : I) :=
        liftMatchingInv_of_mem tau hc0 hc1 hx
      have hy : y ∈ ratShiftSet c := hy_eq ▸ Subtype.prop _
      rw [liftMatchingInv_of_mem tau hc0 hc1 hy,
        show (⟨y, hy⟩ : ratShiftSet c) =
          (ratShiftEquivInt c).symm (-1 - ratShiftEquivInt c ⟨x, hx⟩) from
          Subtype.ext <| Subtype.ext <| congrArg Subtype.val hy_eq,
        Equiv.apply_symm_apply, show -1 - (-1 - ratShiftEquivInt c ⟨x, hx⟩) =
          ratShiftEquivInt c ⟨x, hx⟩ by ring, Equiv.symm_apply_apply]
    · have hy : liftMatchingInv K tau c hc0 hc1 x ∉ ratShiftSet c := by
        rw [liftMatchingInv_eq_cellSwap_of_not_mem tau hc0 hc1 hx]
        exact cellSwap_not_mem_ratShiftSet tau hc0 hc1 hx
      rw [liftMatchingInv_eq_cellSwap_of_not_mem tau hc0 hc1 hy,
        liftMatchingInv_eq_cellSwap_of_not_mem tau hc0 hc1 hx]
      exact cellSwap_involutive_of_not_mem tau htau_inv hc0 hc1 hx
  have hff : ∀ x : I, liftMatchingInv K tau c hc0 hc1 x ≠ x := fun x heq ↦ by
    by_cases hx : x ∈ ratShiftSet c
    · have h2 := congrArg (ratShiftEquivInt c) (Subtype.ext
        (by simpa [liftMatchingInv_of_mem tau hc0 hc1 hx] using heq) :
        (ratShiftEquivInt c).symm (-1 - ratShiftEquivInt c ⟨x, hx⟩) = ⟨x, hx⟩)
      rw [Equiv.apply_symm_apply] at h2; omega
    · have hc := congrArg (cellFin K) heq
      rw [liftMatchingInv_eq_cellSwap_of_not_mem tau hc0 hc1 hx,
        cellFin_cellSwap_of_not_mem tau hc0 hc1 hx] at hc
      exact htau_ff _ hc
  have hmeas : Measurable (liftMatchingInv K tau c hc0 hc1) := fun S hS ↦ by
    have hpre : liftMatchingInv K tau c hc0 hc1 ⁻¹' S =
        (ratShiftSet c ∩ liftMatchingInv K tau c hc0 hc1 ⁻¹' S) ∪
        ((ratShiftSet c)ᶜ ∩ cellSwap tau hc0 hc1 ⁻¹' S) := by
      ext x; by_cases hx : x ∈ ratShiftSet c
      · simp [hx]
      · simp [hx, liftMatchingInv_eq_cellSwap_of_not_mem tau hc0 hc1 hx]
    rw [hpre]
    exact ((ratShiftSet_countable c).mono Set.inter_subset_left).measurableSet.union
      ((ratShiftSet_countable c).measurableSet.compl.inter
        (hS.preimage (measurable_cellSwap tau hc0 hc1)))
  have hae : liftMatchingInv K tau c hc0 hc1 =ᵐ[volume] cellSwap tau hc0 hc1 := by
    filter_upwards [compl_mem_ae_iff.mpr (volume_ratShiftSet c)] with x hx
    exact liftMatchingInv_eq_cellSwap_of_not_mem tau hc0 hc1 hx
  exact ⟨⟨⟨Function.Involutive.bijective hinv,
    ⟨hmeas, (Measure.map_congr hae).trans
      (measurePreserving_cellSwap tau htau_inv hc0 hc1).map_eq⟩⟩, hff⟩, hinv⟩

/-- There exists at least one fixed-point-free measure-preserving involution on `unitInterval`. -/
theorem exists_isMPInvolution : ∃ M : I → I, IsMPInvolution M :=
  ⟨liftMatchingInv 2 (fun r : Fin 2 ↦ 1 - r) (1 / 4) (by norm_num) (by norm_num),
    isMPInvolution_liftMatchingInv (fun r : Fin 2 ↦ 1 - r)
      (fun r ↦ by fin_cases r <;> rfl) (fun r ↦ by fin_cases r <;> decide)
      (by norm_num) (by norm_num)⟩

private theorem bddBelow_crit (lam : I → I → ℝ) (P : (I → I) → Prop) :
    BddBelow (graphonCriticalMeasure lam '' {M : I → I | P M}) :=
  ⟨0, by rintro _ ⟨_, _, rfl⟩; exact graphonCriticalMeasure_nonneg _ _⟩

theorem graphonMinCritBij_le_fixedFree (lam : I → I → ℝ) :
    graphonMinCritBij lam ≤ graphonMinCritFixedFreeBij lam := by
  rw [graphonMinCritBij_def, graphonMinCritFixedFreeBij_def]
  obtain ⟨M₀, hM₀⟩ := exists_isMPInvolution
  refine le_csInf ⟨_, M₀, hM₀.1, rfl⟩ ?_
  rintro _ ⟨M, hM, rfl⟩; exact csInf_le (bddBelow_crit lam IsMPBij) ⟨M, hM.1, rfl⟩

theorem graphonMinCritFixedFree_le_inv (lam : I → I → ℝ) :
    graphonMinCritFixedFreeBij lam ≤ graphonMinCritInv lam := by
  rw [graphonMinCritFixedFreeBij_def, graphonMinCritInv_def]
  obtain ⟨M₀, hM₀⟩ := exists_isMPInvolution
  refine le_csInf ⟨_, M₀, hM₀, rfl⟩ ?_
  rintro _ ⟨M, hM, rfl⟩; exact csInf_le (bddBelow_crit lam IsFixedFreeMPBij) ⟨M, hM.1, rfl⟩

theorem graphonMinCritInv_nonneg (lam : I → I → ℝ) : 0 ≤ graphonMinCritInv lam := by
  rw [graphonMinCritInv_def]; obtain ⟨M₀, hM₀⟩ := exists_isMPInvolution
  refine le_csInf ⟨_, M₀, hM₀, rfl⟩ ?_
  rintro _ ⟨_, _, rfl⟩; exact graphonCriticalMeasure_nonneg _ _

theorem graphonMinCritInv_le_one (lam : I → I → ℝ) : graphonMinCritInv lam ≤ 1 := by
  rw [graphonMinCritInv_def]; obtain ⟨M₀, hM₀⟩ := exists_isMPInvolution
  exact csInf_le_of_le (bddBelow_crit lam IsMPInvolution) ⟨M₀, hM₀, rfl⟩
    (graphonCriticalMeasure_le_one _ _)

theorem graphonGammaPrimeBij_le_fixedFree (ℓ : ℕ∞) :
    graphonGammaPrimeBij ℓ ≤ graphonGammaPrimeFixedFreeBij ℓ := by
  rw [graphonGammaPrimeBij_def, graphonGammaPrimeFixedFreeBij_def]; split_ifs with hℓ
  · refine csSup_le ⟨_, _, isGraphonLabeling_zero hℓ, rfl⟩ ?_; rintro _ ⟨lam, hlam, rfl⟩
    refine (graphonMinCritBij_le_fixedFree lam).trans (le_csSup ⟨1, ?_⟩ ⟨lam, hlam, rfl⟩)
    rintro _ ⟨lam', _, rfl⟩
    exact (graphonMinCritFixedFree_le_inv lam').trans (graphonMinCritInv_le_one lam')
  · exact le_rfl

theorem graphonGammaPrimeFixedFree_le_inv (ℓ : ℕ∞) :
    graphonGammaPrimeFixedFreeBij ℓ ≤ graphonGammaPrimeInv ℓ := by
  rw [graphonGammaPrimeFixedFreeBij_def, graphonGammaPrimeInv_def]; split_ifs with hℓ
  · refine csSup_le ⟨_, _, isGraphonLabeling_zero hℓ, rfl⟩ ?_; rintro _ ⟨lam, hlam, rfl⟩
    refine (graphonMinCritFixedFree_le_inv lam).trans (le_csSup ⟨1, ?_⟩ ⟨lam, hlam, rfl⟩)
    rintro _ ⟨lam', _, rfl⟩; exact graphonMinCritInv_le_one lam'
  · exact le_rfl

theorem graphonGammaPrimeBij_nonneg (ℓ : ℕ∞) : 0 ≤ graphonGammaPrimeBij ℓ := by
  rw [graphonGammaPrimeBij_def]; split_ifs with hℓ
  · obtain ⟨M₀, hM₀⟩ := exists_isMPInvolution
    have hnn : 0 ≤ graphonMinCritBij (fun _ _ ↦ (0 : ℝ)) := by
      rw [graphonMinCritBij_def]
      refine le_csInf ⟨_, M₀, hM₀.1.1, rfl⟩ ?_
      rintro _ ⟨_, _, rfl⟩; exact graphonCriticalMeasure_nonneg _ _
    refine hnn.trans (le_csSup ⟨1, ?_⟩ ⟨_, isGraphonLabeling_zero hℓ, rfl⟩)
    rintro _ ⟨lam', _, rfl⟩
    exact (graphonMinCritBij_le_fixedFree lam').trans
      ((graphonMinCritFixedFree_le_inv lam').trans (graphonMinCritInv_le_one lam'))
  · exact le_rfl

/-! ### Block Regularization and Upper Bound `graphonGammaPrimeInv ℓ ≤ gammaPrime ℓ` -/

private theorem measureReal_cellProd {K : ℕ} [NeZero K] (r s : Fin K) :
    (volume.prod volume).real ((cellFin K ⁻¹' {r}) ×ˢ (cellFin K ⁻¹' {s})) = 1 / (K : ℝ) ^ 2 := by
  rw [measureReal_def, Measure.prod_prod, preimage_cellFin_singleton, preimage_cellFin_singleton,
    volume_preimage_cellIdx r.isLt, volume_preimage_cellIdx s.isLt,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  ring

private theorem prod_measureReal_mono {s t : Set (I × I)} (h : s ⊆ t) :
    (volume.prod volume).real s ≤ (volume.prod volume).real t :=
  measureReal_mono h (measure_ne_top _ _)

private theorem measureReal_prod_fst (S : Set I) :
    (volume.prod volume).real {p : I × I | p.1 ∈ S} = volume.real S := by
  rw [show {p : I × I | p.1 ∈ S} = S ×ˢ (Set.univ : Set I) by ext ⟨u, v⟩; simp,
    measureReal_def, Measure.prod_prod, measure_univ, mul_one, measureReal_def]

private theorem measureReal_prod_snd (S : Set I) :
    (volume.prod volume).real {p : I × I | p.2 ∈ S} = volume.real S := by
  rw [show {p : I × I | p.2 ∈ S} = (Set.univ : Set I) ×ˢ S by ext ⟨u, v⟩; simp,
    measureReal_def, Measure.prod_prod, measure_univ, one_mul, measureReal_def]

private theorem exists_shift_badEdge_measure_le {K : ℕ} [NeZero K] (tau : Fin K → Fin K)
    (Bad : Set (I × I)) (hBad : MeasurableSet Bad) :
    ∃ (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1 / (K : ℝ)),
      volume.real {u : I | (u, liftMatchingInv K tau c hc0 hc1 u) ∈ Bad} ≤
        (K : ℝ) * (volume.prod volume).real
          {p : I × I | p ∈ Bad ∧ cellFin K p.2 = tau (cellFin K p.1)} := by
  classical
  let w : ℝ := 1 / (K : ℝ)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hwPos : 0 < w := one_div_pos.mpr hKpos
  let eII := _root_.unitInterval.measurableEmbedding_coe.prodMap
    _root_.unitInterval.measurableEmbedding_coe
  let BadR : Set (ℝ × ℝ) := (Prod.map Subtype.val Subtype.val) '' Bad
  have hBadR : MeasurableSet BadR := eII.measurableSet_image.mpr hBad
  have hBadR_iff : ∀ u v : I, ((u : ℝ), (v : ℝ)) ∈ BadR ↔ (u, v) ∈ Bad := fun u v ↦
    eII.injective.mem_set_image (a := (u, v)) (s := Bad)
  let G : ℝ → I → ℝ := fun c u ↦ if ((u : ℝ), cellSwapRaw tau c u) ∈ BadR then 1 else 0
  have hRawMeas : Measurable (fun p : ℝ × I ↦ cellSwapRaw tau p.1 p.2) := by
    have hc : Measurable (fun p : ℝ × I ↦ cellFin K p.2) := measurable_cellFin.comp measurable_snd
    have ht : Measurable (fun p : ℝ × I ↦ (p.2 : ℝ) - ((cellFin K p.2 : ℕ) : ℝ) * w) :=
      (measurable_subtype_coe.comp measurable_snd).sub
        (((measurable_of_countable fun r : Fin K ↦ ((r : ℕ) : ℝ)).comp hc).mul_const _)
    exact (((measurable_of_countable fun r : Fin K ↦ ((tau r : ℕ) : ℝ)).comp hc).mul_const
      _).add (Measurable.ite (measurableSet_lt ht measurable_fst) (measurable_fst.sub ht)
        ((measurable_const.add measurable_fst).sub ht))
  have hGMeas : Measurable (Function.uncurry G) :=
    Measurable.ite (hBadR.preimage ((measurable_subtype_coe.comp measurable_snd).prodMk hRawMeas))
      measurable_const measurable_const
  have : Fact (volume (Set.uIoc 0 w) < ⊤) :=
    ⟨by rw [Set.uIoc_of_le hwPos.le]; exact measure_Ioc_lt_top⟩
  have hGInt : Integrable (Function.uncurry G)
      ((volume.restrict (Set.uIoc 0 w)).prod (volume : Measure I)) :=
    Integrable.of_bound hGMeas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ by dsimp [Function.uncurry, G]; split_ifs <;> norm_num)
  have hGc_eq : ∀ (c : ℝ) (hc0 : 0 < c) (hc1 : c < w),
      (∫ u : I, G c u) = volume.real {u : I | (u, liftMatchingInv K tau c hc0 hc1 u) ∈ Bad} := by
    intro c hc0 hc1
    let S : Set I := {u : I | (u, cellSwap tau hc0 hc1 u) ∈ Bad}
    have hS : MeasurableSet S := (measurable_id.prodMk (measurable_cellSwap tau hc0 hc1)) hBad
    have hGeq : G c = S.indicator (fun _ ↦ (1 : ℝ)) := by
      ext u; dsimp [G, S, Set.indicator_apply]
      change (if ((u : ℝ), (cellSwap tau hc0 hc1 u : ℝ)) ∈ BadR then (1 : ℝ) else 0) = _
      rw [hBadR_iff]; split_ifs with h <;> simp [h]
    have hae : S =ᵐ[volume] {u : I | (u, liftMatchingInv K tau c hc0 hc1 u) ∈ Bad} := by
      filter_upwards [compl_mem_ae_iff.mpr (volume_ratShiftSet c)] with u hu
      simp only [S, Set.mem_ofPred_eq, liftMatchingInv_eq_cellSwap_of_not_mem tau hc0 hc1 hu]
    rw [hGeq, integral_indicator_const _ hS, smul_eq_mul, mul_one, measureReal_congr hae]
  have hGu_eq : ∀ u : I, (∫ c in (0 : ℝ)..w, G c u) =
      ∫ v : I, (if (u, v) ∈ Bad ∧ cellFin K v = tau (cellFin K u) then (1 : ℝ) else 0) := by
    intro u; set r := cellFin K u; set t : ℝ := (u : ℝ) - (r : ℝ) * w; set s := tau r
    obtain ⟨ht0, htw⟩ := cell_bounds u (K := K)
    let F : ℝ → ℝ := fun y ↦ if ((u : ℝ), y) ∈ BadR then 1 else 0
    have hInt1 : ∀ {φ : ℝ → ℝ}, Measurable φ → (∀ x, |φ x| ≤ 1) →
        ∀ a b : ℝ, IntervalIntegrable φ volume a b := fun hφ hb a b ↦
      (IntegrableOn.of_bound measure_Icc_lt_top hφ.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x ↦ by
          simpa [Real.norm_eq_abs] using hb x)).intervalIntegrable
    have hF_int : ∀ a b : ℝ, IntervalIntegrable F volume a b :=
      hInt1 (Measurable.ite (hBadR.preimage (measurable_const.prodMk measurable_id))
        measurable_const measurable_const) fun x ↦ by dsimp [F]; split_ifs <;> norm_num
    have hGu_int : ∀ a b : ℝ, IntervalIntegrable (fun c ↦ G c u) volume a b :=
      hInt1 (hGMeas.comp (measurable_id.prodMk measurable_const)) fun x ↦ by
        dsimp [G]; split_ifs <;> norm_num
    have hpiece1 : (∫ c in (0 : ℝ)..t, G c u) =
        ∫ y in ((s : ℝ) * w + w - t)..((s : ℝ) * w + w), F y := by
      have hcongr : (Set.Ioo (0 : ℝ) t).EqOn (fun c ↦ G c u)
          (fun c ↦ F (c + ((s : ℝ) * w + w - t))) := fun c hc ↦ by
        simp only [G, F, show cellSwapRaw tau c u = c + ((s : ℝ) * w + w - t) by
          dsimp [cellSwapRaw]
          rw [ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hc.2.le)]
          dsimp [r, t, s, w]; ring]
      rw [intervalIntegral.integral_congr_Ioo_of_le ht0 hcongr,
        intervalIntegral.integral_comp_add_right, zero_add,
        show t + ((s : ℝ) * w + w - t) = (s : ℝ) * w + w by ring]
    have hpiece2 : (∫ c in t..w, G c u) =
        ∫ y in ((s : ℝ) * w)..((s : ℝ) * w + w - t), F y := by
      have hcongr : (Set.Ioo t w).EqOn (fun c ↦ G c u)
          (fun c ↦ F (c + ((s : ℝ) * w - t))) := fun c hc ↦ by
        simp only [G, F, show cellSwapRaw tau c u = c + ((s : ℝ) * w - t) by
          dsimp [cellSwapRaw]
          rw [ite_eq_left_iff.mpr fun hlt ↦ absurd hc.1 hlt]; dsimp [r, t, s, w]; ring]
      rw [intervalIntegral.integral_congr_Ioo_of_le htw hcongr,
        intervalIntegral.integral_comp_add_right,
        show t + ((s : ℝ) * w - t) = (s : ℝ) * w by ring,
        show w + ((s : ℝ) * w - t) = (s : ℝ) * w + w - t by ring]
    have hsum : (∫ c in (0 : ℝ)..w, G c u) = ∫ y in ((s : ℝ) * w)..((s : ℝ) * w + w), F y := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hGu_int 0 t) (hGu_int t w),
        hpiece1, hpiece2, add_comm,
        intervalIntegral.integral_add_adjacent_intervals (hF_int _ _) (hF_int _ _)]
    let H : ℝ → ℝ := fun y ↦ if y ∈ Set.Ioo ((s : ℝ) * w) ((s : ℝ) * w + w) then F y else 0
    have hH_eq : (∫ y in ((s : ℝ) * w)..((s : ℝ) * w + w), F y) = ∫ y in (0 : ℝ)..1, H y := by
      have hs0 : 0 ≤ (s : ℝ) * w := by positivity
      have hs1 : (s : ℝ) * w + w ≤ 1 := by
        have hle : ((s : ℕ) : ℝ) + 1 ≤ K := by exact_mod_cast s.isLt
        rw [show (s : ℝ) * w + w = ((s : ℝ) + 1) * w by ring]
        exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq (by dsimp [w]; field_simp)
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le zero_le_one]
      change (∫ y in Set.Ioc ((s : ℝ) * w) ((s : ℝ) * w + w), F y) = ∫ y in Set.Ioc 0 1, H y
      rw [← restrict_Ioo_eq_restrict_Ioc, ← restrict_Ioo_eq_restrict_Ioc,
        ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      congr 1; ext y; simp only [Set.indicator_apply, H]
      by_cases h2 : y ∈ Set.Ioo ((s : ℝ) * w) ((s : ℝ) * w + w)
      · simp [h2, Set.Ioo_subset_Ioo hs0 hs1 h2]
      · simp [h2]
    rw [hsum, hH_eq, TauCeti.intervalIntegral_eq_integral_unitInterval]
    refine integral_congr_ae ?_
    have hnull : ∀ a : ℝ, volume {v : I | (v : ℝ) = a} = 0 := fun a ↦
      ((Set.finite_singleton a).preimage Subtype.val_injective.injOn).measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr (hnull ((s : ℝ) * w)),
      compl_mem_ae_iff.mpr (hnull ((s : ℝ) * w + w))] with v hv0 hv1
    have hcell_iff : cellFin K v = s ↔ (v : ℝ) ∈ Set.Ioo ((s : ℝ) * w) ((s : ℝ) * w + w) := by
      refine ⟨fun hv ↦ ?_, fun hv ↦ cellFin_eq_of_Ioo s
        (by simpa [w, div_eq_mul_inv] using hv.1.le)
        (by simpa [w, div_eq_mul_inv] using (by linarith [hv.2] : (v : ℝ) < ((s : ℝ) + 1) * w))⟩
      obtain ⟨h0, h1⟩ := cell_bounds v (K := K); rw [hv] at h0 h1
      exact ⟨lt_of_le_of_ne (by linarith) (Ne.symm hv0), lt_of_le_of_ne (by linarith) hv1⟩
    simp only [H, F, hBadR_iff]
    by_cases h1 : (u, v) ∈ Bad <;> by_cases h2 : cellFin K v = s <;>
      simp [h1, h2, hcell_iff.mp, mt hcell_iff.mpr, s, r]
  let T : Set (I × I) := {p : I × I | p ∈ Bad ∧ cellFin K p.2 = tau (cellFin K p.1)}
  have hTmeas : MeasurableSet T := hBad.inter (measurableSet_eq_fun
    (measurable_cellFin.comp measurable_snd)
    ((measurable_of_countable tau).comp (measurable_cellFin.comp measurable_fst)))
  have hRHS_eq : ∫ c in (0 : ℝ)..w, (∫ u : I, G c u) = (volume.prod volume).real T := by
    rw [intervalIntegral_integral_swap hGInt]; simp_rw [hGu_eq]
    rw [show (fun u : I ↦ ∫ v : I,
        (if (u, v) ∈ Bad ∧ cellFin K v = tau (cellFin K u) then (1 : ℝ) else 0)) =
        (fun u : I ↦ ∫ v : I, T.indicator (fun _ ↦ (1 : ℝ)) (u, v)) by
      ext u; congr 1; ext v
      by_cases h : (u, v) ∈ Bad ∧ cellFin K v = tau (cellFin K u) <;> simp [T, h],
      ← integral_prod _ ((integrable_const (1 : ℝ)).indicator hTmeas),
      integral_indicator_const _ hTmeas, smul_eq_mul, mul_one]
  let g : ℝ → ℝ := fun c ↦ ∫ u : I, G c u
  by_contra hnot; push Not at hnot
  have hgInt : IntegrableOn g (Set.Ioc 0 w) volume := by
    change Integrable (fun c ↦ ∫ u : I, Function.uncurry G (c, u)) (volume.restrict (Set.Ioc 0 w))
    rw [← Set.uIoc_of_le hwPos.le]; exact hGInt.integral_prod_left
  let C : ℝ := (K : ℝ) * (volume.prod volume).real T; let d : ℝ → ℝ := fun c ↦ g c - C
  have hdNN : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 w)] d := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with c hc
    have hlt := hnot c hc.1 hc.2; rw [← hGc_eq c hc.1 hc.2] at hlt; exact sub_nonneg.mpr hlt.le
  have hdInt0 : ∫ c in Set.Ioc 0 w, d c = 0 := by
    rw [integral_sub hgInt (integrableOn_const (hs := measure_Ioc_lt_top.ne)), setIntegral_const,
      smul_eq_mul, Real.volume_real_Ioc_of_le hwPos.le, sub_zero,
      ← intervalIntegral.integral_of_le hwPos.le, hRHS_eq]
    have hKw : w * C = (volume.prod volume).real T := by dsimp [w, C]; field_simp
    linarith
  have hdZero : d =ᵐ[volume.restrict (Set.Ioo 0 w)] 0 := by
    rw [restrict_Ioo_eq_restrict_Ioc]
    exact (setIntegral_eq_zero_iff_of_nonneg_ae hdNN
      (hgInt.sub (integrableOn_const (hs := measure_Ioc_lt_top.ne)))).mp hdInt0
  have : NeZero (volume.restrict (Set.Ioo 0 w)) := ⟨fun h0 ↦ by
    have h1 := congrArg (fun m : Measure ℝ ↦ m (Set.Ioo 0 w)) h0
    rw [Measure.restrict_apply_self, Real.volume_Ioo, FunLike.coe_zero, Pi.zero_apply] at h1
    simp only [sub_zero, ENNReal.ofReal_eq_zero] at h1; linarith⟩
  obtain ⟨c, hcd0, hcIoo⟩ := (hdZero.and (ae_restrict_mem measurableSet_Ioo)).exists
  have hlt := hnot c hcIoo.1 hcIoo.2; rw [← hGc_eq c hcIoo.1 hcIoo.2] at hlt
  change g c - C = 0 at hcd0; linarith

private theorem exists_block_reg_symm (m : ℕ) [NeZero m] (P : I → I → Fin m)
    (hP_symm : ∀ u v, P u v = P v u) (hP_meas : Measurable (Function.uncurry P))
    (η : ℝ) (hη : 0 < η) :
    ∃ M₀ : ℕ, ∀ K : ℕ, [NeZero K] → M₀ ≤ K →
      ∃ (pure : Fin K → Fin K → Bool) (c : Fin K → Fin K → Fin m),
        (∀ r s, pure r s = pure s r) ∧ (∀ r s, c r s = c s r) ∧
        ((Finset.univ.filter fun rs : Fin K × Fin K ↦ pure rs.1 rs.2 = false).card : ℝ) ≤
          η * (K : ℝ) ^ 2 ∧
        ∀ r s, pure r s = true →
          (volume.prod volume).real
            (((cellFin K ⁻¹' {r}) ×ˢ (cellFin K ⁻¹' {s})) ∩
              {p : I × I | P p.1 p.2 ≠ c r s}) ≤ η / (K : ℝ) ^ 2 := by
  classical
  let μ : Measure (I × I) := volume.prod volume
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  let δb : ℝ := min (1 / 6) (η / 4); have hδbPos : 0 < δb := lt_min (by norm_num) (by positivity)
  let εL1 : ℝ := (η / 2) * δb / (m : ℝ); have hεL1Pos : 0 < εL1 := by positivity
  let f : Fin m → I × I → ℝ := fun k p ↦ if P p.1 p.2 = k then 1 else 0
  have hfInt : ∀ k : Fin m, Integrable (f k) μ := fun k ↦
    Integrable.of_bound (Measurable.ite (hP_meas (measurableSet_singleton k))
      measurable_const measurable_const).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p ↦ by dsimp [f]; split_ifs <;> norm_num)
  choose g hgL1 hgInt using
    fun k : Fin m ↦ (hfInt k).exists_boundedContinuous_integral_sub_le hεL1Pos
  choose d hdPos hdSpec using fun k : Fin m ↦
    Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (g k).continuous) (1 / 4) (by norm_num)
  have : Nonempty (Fin m) := ⟨⟨0, NeZero.pos m⟩⟩
  let d₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty d
  have hd₀Pos : 0 < d₀ := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hdPos k
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / d₀)
  refine ⟨M₀, fun K _ hMK ↦ ?_⟩
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hinvK : 1 / (K : ℝ) < d₀ := (div_lt_iff₀ hKpos).mpr <| by
    have h1 : 1 / d₀ < (K : ℝ) := lt_of_lt_of_le hM₀ (by exact_mod_cast hMK)
    rw [div_lt_iff₀ hd₀Pos] at h1; linarith
  let e : I × I → ℝ := fun p ↦ ∑ k : Fin m, |f k p - g k p|
  have heCompInt : ∀ k, Integrable (fun p ↦ |f k p - g k p|) μ := fun k ↦
    ((hfInt k).sub (hgInt k)).abs
  have heInt : Integrable e μ := integrable_finsetSum _ fun k _ ↦ heCompInt k
  have heNN : ∀ p, 0 ≤ e p := fun p ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have heSum : ∫ p : I × I, e p ∂μ ≤ (η / 2) * δb := by
    change ∫ p : I × I, ∑ k : Fin m, |f k p - g k p| ∂μ ≤ (η / 2) * δb
    rw [integral_finsetSum _ fun k _ ↦ heCompInt k]
    exact (Finset.sum_le_sum fun k _ ↦ by
      simpa only [Real.norm_eq_abs] using hgL1 k).trans_eq (by simp [εL1]; field_simp)
  let B : Fin K × Fin K → Set (I × I) := fun rs ↦ (cellFin K ⁻¹' {rs.1}) ×ˢ (cellFin K ⁻¹' {rs.2})
  have hBmeas : ∀ rs, MeasurableSet (B rs) := fun rs ↦
    (measurable_cellFin (measurableSet_singleton rs.1)).prod
      (measurable_cellFin (measurableSet_singleton rs.2))
  have hBdisj : Set.PairwiseDisjoint ↑(Finset.univ : Finset (Fin K × Fin K)) B := by
    rintro rs₁ _ rs₂ _ hne; rw [Function.onFun, Set.disjoint_left]
    rintro ⟨u, v⟩ ⟨hu₁, hv₁⟩ ⟨hu₂, hv₂⟩
    exact hne (Prod.ext (hu₁.symm.trans hu₂) (hv₁.symm.trans hv₂))
  have hBuniv : (⋃ rs ∈ (Finset.univ : Finset (Fin K × Fin K)), B rs) = Set.univ := by
    ext ⟨u, v⟩; simp only [Set.mem_univ, iff_true]
    exact Set.mem_iUnion₂.mpr ⟨(cellFin K u, cellFin K v), Finset.mem_univ _, rfl, rfl⟩
  have hSumB : ∑ rs : Fin K × Fin K, ∫ p in B rs, e p ∂μ = ∫ p : I × I, e p ∂μ := by
    rw [← integral_biUnion_finset Finset.univ (fun rs _ ↦ hBmeas rs) hBdisj
      (fun rs _ ↦ heInt.integrableOn), hBuniv, setIntegral_univ]
  let good₀ : Fin K → Fin K → Bool :=
    fun r s ↦ decide (∫ p in B (r, s), e p ∂μ ≤ δb / (K : ℝ) ^ 2)
  let bad₀ : Finset (Fin K × Fin K) := Finset.univ.filter fun rs ↦ good₀ rs.1 rs.2 = false
  have hbad₀Card : (bad₀.card : ℝ) ≤ (η / 2) * (K : ℝ) ^ 2 := by
    have h1 : (bad₀.card : ℝ) * (δb / (K : ℝ) ^ 2) ≤ ∑ rs ∈ bad₀, ∫ p in B rs, e p ∂μ := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun rs hrs ↦
        (lt_of_not_ge (by simpa [bad₀, good₀] using (Finset.mem_filter.mp hrs).2)).le
    have h2 : ∑ rs ∈ bad₀, ∫ p in B rs, e p ∂μ ≤ ∑ rs : Fin K × Fin K, ∫ p in B rs, e p ∂μ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun rs _ _ ↦
        setIntegral_nonneg (hBmeas rs) fun p _ ↦ heNN p
    have hK2pos : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
    refine le_of_mul_le_mul_right ((h1.trans (h2.trans (hSumB.symm ▸ heSum))).trans_eq ?_)
      (by positivity : 0 < δb / (K : ℝ) ^ 2)
    field_simp
  have hc₀Ex : ∀ r s : Fin K, ∃ k : Fin m, good₀ r s = true →
      μ.real (B (r, s) ∩ {p : I × I | P p.1 p.2 ≠ k}) ≤ η / (K : ℝ) ^ 2 := by
    intro r s; by_cases hg : good₀ r s = true
    · have herr : ∫ p in B (r, s), e p ∂μ ≤ δb / (K : ℝ) ^ 2 := by simpa [good₀] using hg
      have hqEx : ∃ q ∈ B (r, s), e q ≤ (3 / 2) * δb := by
        by_contra hnot; push Not at hnot
        have hlo : (3 / 2 * δb) / (K : ℝ) ^ 2 ≤ ∫ p in B (r, s), e p ∂μ :=
          (by rw [setIntegral_const, smul_eq_mul, measureReal_cellProd r s]; ring :
            (3 / 2 * δb) / (K : ℝ) ^ 2 = ∫ _ in B (r, s), (3 / 2 * δb) ∂μ).trans_le
          (setIntegral_mono_on (integrable_const _).integrableOn heInt.integrableOn
            (hBmeas (r, s)) fun p hp ↦ (hnot p hp).le)
        have hK2pos : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
        have : 0 < δb / (K : ℝ) ^ 2 := by positivity
        linarith [show (3 / 2 * δb) / (K : ℝ) ^ 2 = 3 / 2 * (δb / (K : ℝ) ^ 2) by ring]
      obtain ⟨q₀, hq₀B, hq₀e⟩ := hqEx
      let k₀ : Fin m := P q₀.1 q₀.2; refine ⟨k₀, fun _ ↦ ?_⟩
      let S : Set (I × I) := B (r, s) ∩ {p : I × I | P p.1 p.2 ≠ k₀}
      have hSmeas : MeasurableSet S :=
        (hBmeas (r, s)).inter (hP_meas (measurableSet_singleton k₀)).compl
      have hdist_cell : ∀ {i : Fin K} {x y : I}, x ∈ cellFin K ⁻¹' {i} →
          y ∈ cellFin K ⁻¹' {i} → |(x : ℝ) - (y : ℝ)| ≤ 1 / (K : ℝ) := fun {i x y} hx hy ↦ by
        obtain ⟨hx0, hx1⟩ := cell_bounds x (K := K); obtain ⟨hy0, hy1⟩ := cell_bounds y (K := K)
        rw [Set.mem_preimage, Set.mem_singleton_iff] at hx hy
        rw [hx] at hx0 hx1; rw [hy] at hy0 hy1; rw [abs_le]; constructor <;> linarith
      have he_lower : ∀ p ∈ S, (1 / 2 : ℝ) ≤ e p := fun p ⟨hpB, hpNe⟩ ↦ by
        have hdist : dist p q₀ < d k₀ := by
          rw [Prod.dist_eq, max_lt_iff]
          have hdk : 1 / (K : ℝ) < d k₀ :=
            lt_of_lt_of_le hinvK (Finset.inf'_le d (Finset.mem_univ k₀))
          exact ⟨lt_of_le_of_lt (by
              rw [Subtype.dist_eq, Real.dist_eq]; exact hdist_cell hpB.1 hq₀B.1) hdk,
            lt_of_le_of_lt (by
              rw [Subtype.dist_eq, Real.dist_eq]; exact hdist_cell hpB.2 hq₀B.2) hdk⟩
        have hgd : |g k₀ p - g k₀ q₀| < 1 / 4 := by simpa [Real.dist_eq] using hdSpec k₀ hdist
        have hf0 : f k₀ p = 0 := by dsimp [f]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hpNe
        have hf1 : f k₀ q₀ = 1 := by dsimp [f]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
        have hc1 : |f k₀ q₀ - g k₀ q₀| ≤ e q₀ :=
          Finset.single_le_sum (fun k _ ↦ abs_nonneg (f k q₀ - g k q₀)) (Finset.mem_univ k₀)
        have hc2 : |f k₀ p - g k₀ p| ≤ e p :=
          Finset.single_le_sum (fun k _ ↦ abs_nonneg (f k p - g k p)) (Finset.mem_univ k₀)
        have htri : (1 : ℝ) ≤ |f k₀ q₀ - g k₀ q₀| + |g k₀ p - g k₀ q₀| + |f k₀ p - g k₀ p| := by
          have h12 : |f k₀ q₀ - g k₀ p| ≤ |f k₀ q₀ - g k₀ q₀| + |g k₀ p - g k₀ q₀| := by
            simpa only [abs_sub_comm (g k₀ p) (g k₀ q₀)] using
              abs_sub_le (f k₀ q₀) (g k₀ q₀) (g k₀ p)
          have h123 : |f k₀ q₀ - f k₀ p| ≤ |f k₀ q₀ - g k₀ p| + |f k₀ p - g k₀ p| := by
            simpa only [abs_sub_comm (f k₀ p) (g k₀ p)] using
              abs_sub_le (f k₀ q₀) (g k₀ p) (f k₀ p)
          have h01 : |f k₀ q₀ - f k₀ p| = 1 := by rw [hf0, hf1, sub_zero, abs_one]
          linarith
        have hδb6 : δb ≤ 1 / 6 := min_le_left _ _
        linarith
      have hintS : (1 / 2 : ℝ) * μ.real S ≤ ∫ p in B (r, s), e p ∂μ :=
        (by rw [setIntegral_const, smul_eq_mul, mul_comm] :
          (1 / 2 : ℝ) * μ.real S = ∫ _ in S, (1 / 2 : ℝ) ∂μ).trans_le <|
        (setIntegral_mono_ae_restrict (integrable_const _).integrableOn heInt.integrableOn
          ((ae_restrict_mem hSmeas).mono fun p hp ↦ he_lower p hp)).trans
          (setIntegral_mono_set heInt.integrableOn (Filter.Eventually.of_forall heNN)
            Set.inter_subset_left.eventuallySubset)
      have : 2 * δb ≤ η := by linarith [(min_le_right (1 / 6) (η / 4) : δb ≤ η / 4)]
      have hdiv : (2 * δb) / (K : ℝ) ^ 2 = 2 * (δb / (K : ℝ) ^ 2) := by ring
      exact (by linarith : μ.real S ≤ (2 * δb) / (K : ℝ) ^ 2).trans
        (div_le_div_of_nonneg_right this (by positivity))
    · exact ⟨⟨0, NeZero.pos m⟩, fun h ↦ absurd h hg⟩
  choose c₀ hc₀ using hc₀Ex
  let pure : Fin K → Fin K → Bool := fun r s ↦ good₀ r s && good₀ s r
  let c : Fin K → Fin K → Fin m := fun r s ↦ if r ≤ s then c₀ r s else c₀ s r
  refine ⟨pure, c, fun r s ↦ Bool.and_comm _ _, fun r s ↦ ?_, ?_, fun r s hpure ↦ ?_⟩
  · rcases lt_trichotomy r s with h | rfl | h <;> first | rfl | simp [c, h.le, not_le.mpr h]
  · have hsub : Finset.univ.filter (fun rs : Fin K × Fin K ↦ pure rs.1 rs.2 = false) ⊆
        bad₀ ∪ bad₀.image Prod.swap := fun rs hrs ↦ by
      have hfalse : good₀ rs.1 rs.2 = false ∨ good₀ rs.2 rs.1 = false := by
        have h := (Finset.mem_filter.mp hrs).2
        cases h1 : good₀ rs.1 rs.2 <;> cases h2 : good₀ rs.2 rs.1 <;> simp_all [pure]
      exact Finset.mem_union.mpr <| hfalse.elim
        (fun h ↦ .inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        fun h ↦ .inr (Finset.mem_image.mpr
          ⟨rs.swap, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, Prod.swap_swap rs⟩)
    have hcard : (Finset.univ.filter (fun rs : Fin K × Fin K ↦ pure rs.1 rs.2 = false)).card ≤
        2 * bad₀.card := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by
      have := Finset.card_image_le (s := bad₀) (f := Prod.swap); omega))
    have hcast :
        ((Finset.univ.filter (fun rs : Fin K × Fin K ↦ pure rs.1 rs.2 = false)).card : ℝ) ≤
        2 * (bad₀.card : ℝ) := by exact_mod_cast hcard
    linarith [hbad₀Card]
  · have hgs : good₀ r s = true ∧ good₀ s r = true := by
      simpa [pure, Bool.and_eq_true] using hpure
    by_cases hrs : r ≤ s
    · simpa [c, hrs, B] using hc₀ r s hgs.1
    · rw [show c r s = c₀ s r by simp [c, hrs]]
      have hswap_pre : Prod.swap ⁻¹'
          (((cellFin K ⁻¹' {s}) ×ˢ (cellFin K ⁻¹' {r})) ∩ {p : I × I | P p.1 p.2 ≠ c₀ s r}) =
          ((cellFin K ⁻¹' {r}) ×ˢ (cellFin K ⁻¹' {s})) ∩ {p : I × I | P p.1 p.2 ≠ c₀ s r} := by
        ext ⟨u, v⟩; simp [hP_symm u v, and_comm]
      have hmeasSwap : MeasurableSet
          (((cellFin K ⁻¹' {s}) ×ˢ (cellFin K ⁻¹' {r})) ∩ {p : I × I | P p.1 p.2 ≠ c₀ s r}) :=
        (hBmeas (s, r)).inter (hP_meas (measurableSet_singleton (c₀ s r))).compl
      rw [← hswap_pre,
        (Measure.measurePreserving_swap (μ := volume) (ν := volume)).measureReal_preimage
          hmeasSwap.nullMeasurableSet]
      exact hc₀ s r hgs.2

private theorem measureReal_criticalBlock_le {M : ℕ} (hM : 1 ≤ M)
    (lamDisc : VertexPair (2 * M) → ℕ) {μ : (⊤ : SimpleGraph (Fin (2 * M))).Subgraph} :
    have : NeZero (2 * M) := ⟨by omega⟩
    (volume.prod volume).real
      {p : I × I | ∃ hne : cellFin (2 * M) p.1 ≠ cellFin (2 * M) p.2,
        IsCriticalEdge lamDisc μ (mkVertexPair _ _ hne)} ≤
      criticalRatioPrime (2 * M) lamDisc μ := by
  classical
  have : NeZero (2 * M) := ⟨by omega⟩
  let K := 2 * M; have h2K : 2 ≤ K := by omega
  let S : Set (I × I) := {p : I × I | ∃ hne : cellFin K p.1 ≠ cellFin K p.2,
    IsCriticalEdge lamDisc μ (mkVertexPair _ _ hne)}
  let Pairs : Finset (Fin K × Fin K) := Finset.univ.filter fun rs ↦
    ∃ hne : rs.1 ≠ rs.2, IsCriticalEdge lamDisc μ (mkVertexPair _ _ hne)
  let Crit : Finset (VertexPair K) := Finset.univ.filter fun e ↦ IsCriticalEdge lamDisc μ e
  have hS_sub : S ⊆ ⋃ rs ∈ Pairs, (cellFin K ⁻¹' {rs.1}) ×ˢ (cellFin K ⁻¹' {rs.2}) := by
    intro ⟨u, v⟩ ⟨hne, hcrit⟩
    exact Set.mem_iUnion₂.mpr ⟨(cellFin K u, cellFin K v),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hne, hcrit⟩⟩, rfl, rfl⟩
  have hmeas_le : (volume.prod volume).real S ≤ (Pairs.card : ℝ) / (K : ℝ) ^ 2 := by
    refine (prod_measureReal_mono hS_sub).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
    simp_rw [measureReal_cellProd, Finset.sum_const, nsmul_eq_mul, mul_one_div, le_refl]
  have hPairs_card : Pairs.card ≤ 2 * Crit.card := by
    let PairsLt := Pairs.filter fun rs : Fin K × Fin K ↦ rs.1 < rs.2
    let PairsGt := Pairs.filter fun rs : Fin K × Fin K ↦ rs.2 < rs.1
    have hsplit : Pairs ⊆ PairsLt ∪ PairsGt := fun rs hrs ↦ by
      obtain ⟨hne, _⟩ := (Finset.mem_filter.mp hrs).2
      rcases lt_or_gt_of_ne hne with h | h <;> simp [PairsLt, PairsGt, hrs, h]
    have hLt : PairsLt.card ≤ Crit.card := Finset.card_le_card_of_injOn
      (fun rs ↦ if h : rs.1 < rs.2 then mkVertexPair rs.1 rs.2 h.ne else
        mkVertexPair ⟨0, NeZero.pos K⟩ ⟨1, by omega⟩ (Fin.ne_of_val_ne Nat.zero_ne_one))
      (fun rs hrs ↦ by
        obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hrs
        obtain ⟨_, hcrit⟩ := (Finset.mem_filter.mp hmem).2; simpa [hlt, Crit] using hcrit)
      (fun rs₁ hrs₁ rs₂ hrs₂ heq ↦ by
        obtain ⟨_, h1⟩ := Finset.mem_filter.mp hrs₁; obtain ⟨_, h2⟩ := Finset.mem_filter.mp hrs₂
        simp only [h1, ↓reduceDIte, h2] at heq
        have hv : s(rs₁.1, rs₁.2) = s(rs₂.1, rs₂.2) := (coe_mkVertexPair _ _ _).symm.trans
          ((congrArg Subtype.val heq).trans (coe_mkVertexPair _ _ _))
        rcases Sym2.eq_iff.mp hv with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Prod.ext ha hb
        · exact absurd (ha ▸ h1) (not_lt.mpr (hb ▸ h2.le)))
    have hGt : PairsGt.card ≤ PairsLt.card := by
      refine (Finset.card_le_card (s := PairsGt) (t := PairsLt.image Prod.swap)
        fun rs hrs ↦ ?_).trans Finset.card_image_le
      obtain ⟨hmem, hgt⟩ := Finset.mem_filter.mp hrs
      obtain ⟨hne, hcrit⟩ := (Finset.mem_filter.mp hmem).2
      exact Finset.mem_image.mpr ⟨rs.swap, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hne.symm, by rwa [mkVertexPair_symm]⟩, hgt⟩, Prod.swap_swap rs⟩
    exact (Finset.card_le_card hsplit).trans ((Finset.card_union_le _ _).trans (by omega))
  have hCrit_eq : Crit.card = {e : VertexPair K | IsCriticalEdge lamDisc μ e}.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext e; simp [Crit]
  have hchoose_le : (K.choose 2 : ℝ) ≤ (K : ℝ) ^ 2 / 2 := by
    have h2 : 2 * K.choose 2 ≤ K * K := by
      rw [Nat.choose_two_right]
      exact (Nat.mul_div_le (K * (K - 1)) 2).trans (Nat.mul_le_mul_left K (Nat.sub_le K 1))
    have h2r : (2 : ℝ) * (K.choose 2 : ℝ) ≤ (K : ℝ) ^ 2 := by rw [sq]; exact_mod_cast h2
    linarith
  have hchoose_pos : (0 : ℝ) < (K.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos h2K
  have hK2pos : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  rw [criticalRatioPrime_apply, ← hCrit_eq]
  calc (volume.prod volume).real S ≤ (Pairs.card : ℝ) / (K : ℝ) ^ 2 := hmeas_le
    _ ≤ (2 * (Crit.card : ℝ)) / (K : ℝ) ^ 2 := by gcongr; exact_mod_cast hPairs_card
    _ = (Crit.card : ℝ) / ((K : ℝ) ^ 2 / 2) := by ring
    _ ≤ (Crit.card : ℝ) / (K.choose 2 : ℝ) := by gcongr

private theorem measureReal_diagOrMatched_le {K : ℕ} [NeZero K] (tau : Fin K → Fin K) :
    (volume.prod volume).real
      {p : I × I | cellFin K p.1 = cellFin K p.2 ∨ cellFin K p.2 = tau (cellFin K p.1)} ≤
      2 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hgraph : ∀ f : Fin K → Fin K,
      (volume.prod volume).real {p : I × I | cellFin K p.2 = f (cellFin K p.1)} ≤ 1 / (K : ℝ) :=
    fun f ↦ by
      have hsub : {p : I × I | cellFin K p.2 = f (cellFin K p.1)} ⊆
          ⋃ r : Fin K, (cellFin K ⁻¹' {r}) ×ˢ (cellFin K ⁻¹' {f r}) :=
        fun ⟨u, v⟩ h ↦ Set.mem_iUnion.mpr ⟨cellFin K u, rfl, h⟩
      refine (prod_measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le _).trans ?_)
      simp_rw [measureReal_cellProd, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [show (K : ℝ) * (1 / (K : ℝ) ^ 2) = 1 / (K : ℝ) by field_simp]
  have hD := hgraph id; simp only [id_eq, eq_comm] at hD
  exact (measureReal_union_le {p : I × I | cellFin K p.1 = cellFin K p.2}
    {p : I × I | cellFin K p.2 = tau (cellFin K p.1)}).trans
    (by linarith [hD, hgraph tau, show (2 : ℝ) / (K : ℝ) = 1 / K + 1 / K by ring])

private theorem exists_perfectMatching_criticalRatioPrime_le_half {M : ℕ} (hM : 1 ≤ M)
    (lam : VertexPair (2 * M) → ℕ) :
    ∃ μ : (⊤ : SimpleGraph (Fin (2 * M))).Subgraph,
      μ.IsPerfectMatching ∧ criticalRatioPrime (2 * M) lam μ ≤ 1 / 2 := by
  obtain ⟨μ, hμ, hcard, _, _, hcrit⟩ :=
    exists_matching_no_outward_critical_card_le (le_rfl : 2 * M ≤ 2 * M) lam
  refine ⟨μ, (isPerfectMatching_iff_isMatching_card μ).mpr ⟨hμ, hcard⟩, ?_⟩
  rw [criticalRatioPrime_apply]
  have hchoose_pos : (0 : ℝ) < (((2 * M).choose 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ 2 * M)
  rw [div_le_div_iff₀ hchoose_pos (by norm_num)]
  have hle : (2 : ℝ) * ({e : VertexPair (2 * M) | IsCriticalEdge lam μ e}.ncard : ℝ) ≤
      (((2 * M).choose 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * _ ≤ (2 * M).choose 2)
  linarith

private theorem exists_lift_of_block_reg {m K : ℕ} [NeZero K]
    (P : I → I → Fin m) (hP_meas : Measurable (Function.uncurry P))
    (pure : Fin K → Fin K → Bool) (c : Fin K → Fin K → Fin m) (η : ℝ) (hη : 0 ≤ η)
    (hcard : ((Finset.univ.filter fun rs : Fin K × Fin K ↦ pure rs.1 rs.2 = false).card : ℝ) ≤
      η * (K : ℝ) ^ 2)
    (hpure : ∀ r s, pure r s = true →
      (volume.prod volume).real
        (((cellFin K ⁻¹' {r}) ×ˢ (cellFin K ⁻¹' {s})) ∩
          {p : I × I | P p.1 p.2 ≠ c r s}) ≤ η / (K : ℝ) ^ 2)
    (tau : Fin K → Fin K) (htau_inv : ∀ r, tau (tau r) = r) (htau_ff : ∀ r, tau r ≠ r) :
    ∃ (M_c : I → I) (BadBase : Set (I × I)),
      IsMPInvolution M_c ∧ (volume.prod volume).real BadBase ≤ 2 / (K : ℝ) + 4 * η ∧
      ∀ {u v : I}, (u, v) ∉ BadBase →
        cellFin K (M_c u) = tau (cellFin K u) ∧ cellFin K (M_c v) = tau (cellFin K v) ∧
        cellFin K u ≠ cellFin K v ∧ pure (cellFin K u) (cellFin K v) = true ∧
        P u v = c (cellFin K u) (cellFin K v) ∧
        (pure (cellFin K u) (tau (cellFin K u)) = true →
          P u (M_c u) = c (cellFin K u) (tau (cellFin K u))) ∧
        (pure (cellFin K v) (tau (cellFin K v)) = true →
          P v (M_c v) = c (cellFin K v) (tau (cellFin K v))) := by
  classical
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hK2pos : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  let BadImp : Set (I × I) := {p : I × I | pure (cellFin K p.1) (cellFin K p.2) = false}
  let BadPure : Set (I × I) := {p : I × I |
    pure (cellFin K p.1) (cellFin K p.2) = true ∧ P p.1 p.2 ≠ c (cellFin K p.1) (cellFin K p.2)}
  have hBadImp : (volume.prod volume).real BadImp ≤ η := by
    let ImpF := Finset.univ.filter fun rs : Fin K × Fin K ↦ pure rs.1 rs.2 = false
    have h1sub : BadImp ⊆ ⋃ rs ∈ ImpF, (cellFin K ⁻¹' {rs.1}) ×ˢ (cellFin K ⁻¹' {rs.2}) :=
      fun ⟨u, v⟩ h ↦ Set.mem_iUnion₂.mpr
        ⟨(cellFin K u, cellFin K v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl, rfl⟩
    refine (prod_measureReal_mono h1sub).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
    simp_rw [measureReal_cellProd, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    exact (div_le_iff₀ hK2pos).mpr hcard
  have hBadPure : (volume.prod volume).real BadPure ≤ η := by
    let PureF := Finset.univ.filter fun rs : Fin K × Fin K ↦ pure rs.1 rs.2 = true
    have h2sub : BadPure ⊆ ⋃ rs ∈ PureF,
        ((cellFin K ⁻¹' {rs.1}) ×ˢ (cellFin K ⁻¹' {rs.2})) ∩ {p | P p.1 p.2 ≠ c rs.1 rs.2} :=
      fun ⟨u, v⟩ ⟨hp, hne⟩ ↦ Set.mem_iUnion₂.mpr ⟨(cellFin K u, cellFin K v),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, ⟨rfl, rfl⟩, hne⟩
    refine (prod_measureReal_mono h2sub).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun rs hrs ↦ hpure rs.1 rs.2 (Finset.mem_filter.mp hrs).2).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
        by positivity).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]; field_simp))
  have hBadMatch : (volume.prod volume).real
      {p : I × I | p ∈ BadPure ∧ cellFin K p.2 = tau (cellFin K p.1)} ≤ η / (K : ℝ) := by
    let MatchF := Finset.univ.filter fun r : Fin K ↦ pure r (tau r) = true
    have h3sub : {p : I × I | p ∈ BadPure ∧ cellFin K p.2 = tau (cellFin K p.1)} ⊆
        ⋃ r ∈ MatchF,
          ((cellFin K ⁻¹' {r}) ×ˢ (cellFin K ⁻¹' {tau r})) ∩ {p | P p.1 p.2 ≠ c r (tau r)} :=
      fun ⟨u, v⟩ ⟨⟨hp, hne⟩, htau⟩ ↦ Set.mem_iUnion₂.mpr ⟨cellFin K u,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← htau]⟩, ⟨rfl, htau⟩, by rwa [← htau]⟩
    refine (prod_measureReal_mono h3sub).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun r hr ↦ hpure r (tau r) (Finset.mem_filter.mp hr).2).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
        by positivity).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]; field_simp))
  have hBadPure_meas : MeasurableSet BadPure := by
    have hpair : Measurable (fun p : I × I ↦ (cellFin K p.1, cellFin K p.2)) :=
      (measurable_cellFin.comp measurable_fst).prodMk (measurable_cellFin.comp measurable_snd)
    exact ((measurable_of_countable (Function.uncurry pure)).comp hpair (measurableSet_singleton
      true)).inter (measurableSet_eq_fun hP_meas
        ((measurable_of_countable (Function.uncurry c)).comp hpair)).compl
  obtain ⟨shift, hc0, hc1, hshift⟩ := exists_shift_badEdge_measure_le tau BadPure hBadPure_meas
  let M_c : I → I := liftMatchingInv K tau shift hc0 hc1
  have hMatchPure : volume.real {u : I | (u, M_c u) ∈ BadPure} ≤ η :=
    hshift.trans <| (mul_le_mul_of_nonneg_left hBadMatch hKpos.le).trans_eq (by field_simp)
  let DiagM : Set (I × I) :=
    {p : I × I | cellFin K p.1 = cellFin K p.2 ∨ cellFin K p.2 = tau (cellFin K p.1)}
  let BadUcell : Set I := {u : I | cellFin K (M_c u) ≠ tau (cellFin K u)}
  have hBadUcell : volume.real BadUcell = 0 := by
    rw [measureReal_def, ae_iff.mp (liftMatchingInv_ae_cellFin tau hc0 hc1), ENNReal.toReal_zero]
  let BadBase : Set (I × I) :=
    {p : I × I | p.1 ∈ BadUcell} ∪ {p : I × I | p.2 ∈ BadUcell} ∪ DiagM ∪ BadImp ∪ BadPure ∪
      {p : I × I | (p.1, M_c p.1) ∈ BadPure} ∪ {p : I × I | (p.2, M_c p.2) ∈ BadPure}
  have h0u : (volume.prod volume).real {p : I × I | p.1 ∈ BadUcell} = 0 := by
    rw [measureReal_prod_fst, hBadUcell]
  have h0v : (volume.prod volume).real {p : I × I | p.2 ∈ BadUcell} = 0 := by
    rw [measureReal_prod_snd, hBadUcell]
  have hmu : (volume.prod volume).real {p : I × I | (p.1, M_c p.1) ∈ BadPure} ≤ η :=
    (measureReal_prod_fst {u : I | (u, M_c u) ∈ BadPure}).symm ▸ hMatchPure
  have hmv : (volume.prod volume).real {p : I × I | (p.2, M_c p.2) ∈ BadPure} ≤ η :=
    (measureReal_prod_snd {v : I | (v, M_c v) ∈ BadPure}).symm ▸ hMatchPure
  have hBase_le : (volume.prod volume).real BadBase ≤ 2 / (K : ℝ) + 4 * η := by
    have hU := fun {A B : Set (I × I)} {a b : ℝ} (ha : (volume.prod volume).real A ≤ a)
        (hb : (volume.prod volume).real B ≤ b) ↦
      (measureReal_union_le A B).trans (add_le_add ha hb)
    linarith [hU (hU (hU (hU (hU (hU h0u.le h0v.le) (measureReal_diagOrMatched_le tau))
      hBadImp) hBadPure) hmu) hmv]
  refine ⟨M_c, BadBase, isMPInvolution_liftMatchingInv tau htau_inv htau_ff hc0 hc1, hBase_le,
    fun {u v} huv ↦ ?_⟩
  have huc : cellFin K (M_c u) = tau (cellFin K u) :=
    not_not.mp fun h ↦ huv (.inl (.inl (.inl (.inl (.inl (.inl h))))))
  have hvc : cellFin K (M_c v) = tau (cellFin K v) :=
    not_not.mp fun h ↦ huv (.inl (.inl (.inl (.inl (.inl (.inr h))))))
  have hrs : cellFin K u ≠ cellFin K v := fun h ↦ huv (.inl (.inl (.inl (.inl (.inr (.inl h))))))
  have hpure_rs : pure (cellFin K u) (cellFin K v) = true :=
    Bool.eq_true_of_not_eq_false fun h ↦ huv (.inl (.inl (.inl (.inr h))))
  have hPuv : P u v = c (cellFin K u) (cellFin K v) :=
    not_not.mp fun hne ↦ huv (.inl (.inl (.inr ⟨hpure_rs, hne⟩)))
  refine ⟨huc, hvc, hrs, hpure_rs, hPuv, fun hpu ↦ ?_, fun hpv ↦ ?_⟩
  · exact not_not.mp fun hne ↦ huv (.inl (.inr ⟨by rwa [huc], by rwa [huc]⟩))
  · exact not_not.mp fun hne ↦ huv (.inr ⟨by rwa [hvc], by rwa [hvc]⟩)

private theorem measurable_fin_of_val {α : Type*} [MeasurableSpace α] {n : ℕ}
    {f : α → Fin n} (hf : Measurable fun a ↦ (f a : ℕ)) : Measurable f := fun s _ ↦ by
  have hpre : f ⁻¹' s = (fun a ↦ (f a : ℕ)) ⁻¹' (Fin.val '' s) := by
    ext a; exact ⟨fun ha ↦ ⟨f a, ha, rfl⟩, fun ⟨b, hb, h⟩ ↦ by cases Fin.ext h; exact hb⟩
  rw [hpre]; exact hf (Set.toFinite _).measurableSet

private theorem two_div_two_mul_lt {M : ℕ} {b : ℝ} (hb : 0 < b) (hM : 1 / b < (M : ℝ)) :
    2 / ((2 * M : ℕ) : ℝ) < b := by
  have hMp : (0 : ℝ) < M := (one_div_pos.mpr hb).trans hM
  rw [Nat.cast_mul, Nat.cast_ofNat, div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hb] at hM; nlinarith

private theorem graphonMinCritInv_le {M : I → I} (lam : I → I → ℝ) (hM : IsMPInvolution M) :
    graphonMinCritInv lam ≤ graphonCriticalMeasure lam M := by
  rw [graphonMinCritInv_def]
  exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact graphonCriticalMeasure_nonneg _ _⟩
    ⟨M, hM, rfl⟩

theorem exists_nat_graphonMinCritInv_lt_gammaPrimeAt {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (htop : ℓ ≠ ⊤)
    {lam : I → I → ℝ} (hlam : IsGraphonLabeling ℓ lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → graphonMinCritInv lam < gammaPrimeAt ℓ M + ε := by
  classical
  let m : ℕ := ℓ.toNat
  have hm_eq : (m : ℕ∞) = ℓ := ENat.natCast_toNat htop
  have hm_pos : 0 < m := Nat.succ_le_iff.mp (ENat.natCast_le_natCast.mp (hm_eq.symm ▸ hℓ))
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hlamNat : ∀ u v : I, ∃ k : ℕ, k < m ∧ lam u v = (k : ℝ) := fun u v ↦ by
    obtain ⟨k, hk, hkv⟩ := isGraphonLabeling_exists_nat_of_ne_top htop hlam u v
    exact ⟨k, ENat.natCast_lt_natCast.mp (hm_eq.symm ▸ hk), hkv⟩
  let P : I → I → Fin m := fun u v ↦
    ⟨min ⌊lam u v⌋₊ (m - 1),
      Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hm_pos Nat.one_pos)⟩
  have hP_eq : ∀ u v : I, ((P u v : ℕ) : ℝ) = lam u v := fun u v ↦ by
    obtain ⟨k, hk, hkv⟩ := hlamNat u v
    have hfl : min ⌊lam u v⌋₊ (m - 1) = k := by rw [hkv, Nat.floor_natCast]; omega
    change ((min ⌊lam u v⌋₊ (m - 1) : ℕ) : ℝ) = lam u v; rw [hfl, hkv]
  have hP_symm : ∀ u v : I, P u v = P v u := fun u v ↦ Fin.ext <|
    Nat.cast_injective <| by rw [hP_eq u v, hP_eq v u, isGraphonLabeling_symm hlam u v]
  have hP_meas : Measurable (Function.uncurry P) := measurable_fin_of_val
    ((measurable_of_countable fun k : ℕ ↦ min k (m - 1)).comp
      (Nat.measurable_floor.comp (isGraphonLabeling_measurable hlam)))
  let η : ℝ := ε / 8
  obtain ⟨M₀, hM₀⟩ := exists_block_reg_symm m P hP_symm hP_meas η (by positivity)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (1 / (ε / 4))
  refine ⟨max M₀ (max 1 M₂), fun M hM_ge ↦ ?_⟩
  have hM1 : 1 ≤ M := (le_max_left 1 M₂).trans ((le_max_right M₀ _).trans hM_ge)
  let K : ℕ := 2 * M; have : NeZero K := ⟨by omega⟩
  have hMK : M₀ ≤ K := by
    have : M₀ ≤ M := (le_max_left M₀ (max 1 M₂)).trans hM_ge; omega
  have h2divK : 2 / (K : ℝ) < ε / 4 := two_div_two_mul_lt (by positivity)
    (lt_of_lt_of_le hM₂ (by exact_mod_cast
      (le_max_right 1 M₂).trans ((le_max_right M₀ _).trans hM_ge)))
  obtain ⟨pure, c, hpure_symm, hc_symm, hbadCard, hpure_err⟩ := hM₀ K hMK
  let lamDisc : VertexPair K → ℕ := fun e ↦ Sym2.lift
    ⟨fun r s : Fin K ↦ if pure r s then (c r s : ℕ) else m - 1,
      fun r s ↦ by dsimp only; rw [hpure_symm r s, hc_symm r s]⟩ (e : Sym2 (Fin K))
  have hlamDisc_lt : ∀ e : VertexPair K, (lamDisc e : ℕ∞) < ℓ := fun ⟨s, _⟩ ↦ by
    induction s using Sym2.ind with | _ r t =>
      dsimp only [lamDisc]; rw [Sym2.lift_mk]; dsimp only
      rw [← hm_eq, ENat.natCast_lt_natCast]; split_ifs; exacts [(c r t).isLt, by omega]
  have hmin_lt : minCriticalRatioPrime K lamDisc < gammaPrimeAt ℓ M + ε / 4 := by
    refine lt_of_le_of_lt ?_ (lt_add_of_pos_right _ (by positivity)); rw [gammaPrimeAt_def]
    refine le_csSup ⟨1 / 2, ?_⟩ ⟨lamDisc, hlamDisc_lt, rfl⟩
    rintro _ ⟨lam', _, rfl⟩
    obtain ⟨μ₁, hμ₁, hle₁⟩ := exists_perfectMatching_criticalRatioPrime_le_half hM1 lam'
    rw [minCriticalRatioPrime_def]
    exact csInf_le_of_le ⟨0, by rintro _ ⟨_, _, rfl⟩; rw [criticalRatioPrime_apply]; positivity⟩
      ⟨μ₁, hμ₁, rfl⟩ hle₁
  obtain ⟨μ₀, hμ₀, hcard₀⟩ := exists_isMatching_card_eq (le_rfl : 2 * M ≤ 2 * M)
  rw [minCriticalRatioPrime_def] at hmin_lt
  have hne : (criticalRatioPrime K lamDisc '' {μ | μ.IsPerfectMatching}).Nonempty :=
    ⟨_, ⟨μ₀, (isPerfectMatching_iff_isMatching_card μ₀).mpr ⟨hμ₀, hcard₀⟩, rfl⟩⟩
  obtain ⟨_, ⟨μ, hμ, rfl⟩, hcrit_lt⟩ := exists_lt_of_csInf_lt hne hmin_lt
  have hμ' : μ.IsPerfectMatching := hμ
  let tau : Fin K → Fin K := fun r ↦ matchedNeighbor hμ'.1 (hμ'.2 r)
  obtain ⟨M_c, BadBase, hMc_inv, hBadBase_le, hgood⟩ := exists_lift_of_block_reg P hP_meas pure c
    η (by positivity) hbadCard hpure_err tau (fun r ↦ matchedNeighbor_involutive hμ'.1 (hμ'.2 r))
    (fun r ↦ (μ.adj_sub (matchedNeighbor_adj hμ'.1 (hμ'.2 r))).symm)
  let CritBlock : Set (I × I) := {p : I × I | ∃ hne : cellFin K p.1 ≠ cellFin K p.2,
    IsCriticalEdge lamDisc μ (mkVertexPair _ _ hne)}
  have hCrit_sub :
      {p : I × I | lam p.1 p.2 < max (lam p.1 (M_c p.1)) (lam p.2 (M_c p.2))} ⊆
      BadBase ∪ CritBlock := fun ⟨u, v⟩ hcrit ↦ by
    by_cases hbad : (u, v) ∈ BadBase
    · exact .inl hbad
    · right; obtain ⟨_, _, hrs, hpure_rs, hPuv, hmu_eq, hmv_eq⟩ := hgood hbad
      refine ⟨hrs, ?_⟩
      rw [isCriticalEdge_iff_lt_max_of_isPerfectMatching lamDisc hμ' hrs]
      have hlam_uv : lamDisc (mkVertexPair (cellFin K u) (cellFin K v) hrs) = (P u v : ℕ) := by
        dsimp only [lamDisc]; rw [coe_mkVertexPair]; simp [hpure_rs, hPuv]
      have hmatched_le : ∀ w : I, (pure (cellFin K w) (tau (cellFin K w)) = true →
          P w (M_c w) = c (cellFin K w) (tau (cellFin K w))) →
          (P w (M_c w) : ℕ) ≤ lamDisc (matchedEdge hμ' (cellFin K w)) := fun w hpw ↦ by
        dsimp only [lamDisc]; rw [coe_matchedEdge, Sym2.lift_mk]; dsimp only
        split_ifs with hp
        · rw [hpw hp]
        · have := (P w (M_c w)).isLt; omega
      have hcrit_P : (P u v : ℕ) < max (P u (M_c u) : ℕ) (P v (M_c v) : ℕ) := by
        have h1 : ((P u v : ℕ) : ℝ) < max ((P u (M_c u) : ℕ) : ℝ) ((P v (M_c v) : ℕ) : ℝ) := by
          rw [hP_eq, hP_eq, hP_eq]; exact hcrit
        exact (lt_max_iff.mp h1).elim (fun h ↦ lt_max_of_lt_left (Nat.cast_lt.mp h))
          fun h ↦ lt_max_of_lt_right (Nat.cast_lt.mp h)
      rw [hlam_uv]
      exact lt_of_lt_of_le hcrit_P (max_le_max (hmatched_le u hmu_eq) (hmatched_le v hmv_eq))
  have hCrit_meas : graphonCriticalMeasure lam M_c < gammaPrimeAt ℓ M + ε := by
    rw [graphonCriticalMeasure_def]
    have h1 := (prod_measureReal_mono hCrit_sub).trans ((measureReal_union_le _ _).trans
      (add_le_add hBadBase_le (measureReal_criticalBlock_le hM1 lamDisc)))
    dsimp [η] at h1; linarith
  exact lt_of_le_of_lt (graphonMinCritInv_le lam hMc_inv) hCrit_meas

private theorem graphonGammaPrimeInv_le_gammaPrime_of_ne_top {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ)
    (htop : ℓ ≠ ⊤) : graphonGammaPrimeInv ℓ ≤ gammaPrime ℓ := by
  rw [graphonGammaPrimeInv_of_one_le hℓ]
  refine csSup_le ⟨_, _, isGraphonLabeling_zero hℓ, rfl⟩ ?_
  rintro _ ⟨lam, hlam, rfl⟩
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨M₀, hM₀⟩ := exists_nat_graphonMinCritInv_lt_gammaPrimeAt hℓ htop hlam (by positivity :
    0 < ε / 2)
  have hev : ∀ᶠ M : ℕ in atTop, gammaPrimeAt ℓ M < gammaPrime ℓ + ε / 2 := by
    rw [gammaPrime_of_one_le hℓ]
    exact eventually_lt_add_pos_of_limsup_le (isBoundedUnder_le_gammaPrimeAt ℓ)
      le_rfl (by positivity)
  obtain ⟨M, hM0, hMlt⟩ := ((eventually_ge_atTop M₀).and hev).exists
  linarith [hM₀ M hM0]

private theorem graphonGammaPrimeInv_le_gammaPrime_top :
    graphonGammaPrimeInv ⊤ ≤ gammaPrime ⊤ := by
  classical
  rw [prop_linfty_gammaPrime, graphonGammaPrimeInv_of_one_le le_top]
  refine csSup_le ⟨_, _, isGraphonLabeling_zero le_top, rfl⟩ ?_
  rintro _ ⟨lam, hlam, rfl⟩
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let δ : ℝ := min (ε / 16) (1 / 16); have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  let η : ℝ := ε / 16
  let μ₃ : Measure ((I × I) × I) := (volume.prod volume).prod volume
  let D : ℕ → Set ((I × I) × I) := fun Q ↦ {t : (I × I) × I |
    0 < |lam t.1.1 t.2 - lam t.1.1 t.1.2| ∧ |lam t.1.1 t.2 - lam t.1.1 t.1.2| < 1 / ((Q : ℝ) + 1)}
  have hlamMeas : Measurable (Function.uncurry lam) := isGraphonLabeling_measurable hlam
  have hdiffMeas : Measurable (fun t : (I × I) × I ↦ |lam t.1.1 t.2 - lam t.1.1 t.1.2|) :=
    continuous_abs.measurable.comp
      ((hlamMeas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).sub
        (hlamMeas.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.comp measurable_fst))))
  have hDmeas : ∀ Q : ℕ, MeasurableSet (D Q) := fun Q ↦
    (hdiffMeas measurableSet_Ioi).inter (hdiffMeas measurableSet_Iio)
  have hDant : Antitone D := fun Q₁ Q₂ hQ t ht ↦ ⟨ht.1, lt_of_lt_of_le ht.2 <|
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hQ)⟩
  have hDinter : (⋂ Q : ℕ, D Q) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦ by
    obtain ⟨Q, hQ⟩ := exists_nat_one_div_lt (Set.mem_iInter.mp ht 0).1
    exact absurd (Set.mem_iInter.mp ht Q).2 (not_lt.mpr hQ.le)
  have htend : Tendsto (fun Q : ℕ ↦ μ₃.real (D Q)) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (fun Q ↦ (hDmeas Q).nullMeasurableSet) hDant
      ⟨0, (measure_lt_top μ₃ (D 0)).ne⟩
    rw [hDinter, measure_empty] at h1
    simpa [measureReal_def] using
      ENNReal.toReal_zero ▸ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  obtain ⟨Q, hQ⟩ := (htend.eventually (gt_mem_nhds (by positivity : 0 < δ ^ 2))).exists
  let slice : I × I → ℝ := fun p ↦ volume.real {v : I | (p, v) ∈ D Q}
  have hslice_meas : Measurable slice :=
    (_root_.measurable_measure_prodMk_left (hDmeas Q)).ennreal_toReal
  have hslice_int : Integrable slice (volume.prod volume) :=
    Integrable.of_bound hslice_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p ↦ by
      simpa [Real.norm_eq_abs] using abs_of_nonneg measureReal_nonneg ▸ measureReal_le_one)
  have hFubini : ∫ p : I × I, slice p ∂(volume.prod volume) = μ₃.real (D Q) := by
    rw [← mul_one (μ₃.real (D Q)), ← smul_eq_mul, ← integral_indicator_const _ (hDmeas Q),
      integral_prod _ ((integrable_const (1 : ℝ)).indicator (hDmeas Q))]
    symm; refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    change ∫ v : I, (Prod.mk p ⁻¹' D Q).indicator (fun _ ↦ (1 : ℝ)) v ∂volume = slice p
    rw [integral_indicator_const _ ((hDmeas Q).preimage measurable_prodMk_left),
      smul_eq_mul, mul_one]; rfl
  let BadPair₀ : Set (I × I) := {p : I × I | δ ≤ slice p}
  have hBadPair₀_meas : MeasurableSet BadPair₀ := hslice_meas measurableSet_Ici
  have hBadPair₀_le : (volume.prod volume).real BadPair₀ ≤ δ := by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) hslice_int δ
    rw [hFubini] at hmarkov
    exact le_of_mul_le_mul_left (hmarkov.trans (by rw [← sq]; exact hQ.le)) hδ
  let BadPairSym : Set (I × I) := BadPair₀ ∪ Prod.swap ⁻¹' BadPair₀
  have hBadPairSym_meas : MeasurableSet BadPairSym :=
    hBadPair₀_meas.union (hBadPair₀_meas.preimage measurable_swap)
  have hBadPairSym_symm : ∀ u v : I, (u, v) ∈ BadPairSym ↔ (v, u) ∈ BadPairSym :=
    fun _ _ ↦ by simp [BadPairSym, or_comm]
  have hBadPairSym_le : (volume.prod volume).real BadPairSym ≤ 2 * δ :=
    (measureReal_union_le _ _).trans (by
      rw [(Measure.measurePreserving_swap (μ := volume) (ν := volume)).measureReal_preimage
        hBadPair₀_meas.nullMeasurableSet]; linarith)
  let lamQ : I → I → ℕ := fun u v ↦ ⌊((Q : ℝ) + 1) * lam u v⌋₊
  have hlamQ_lt : ∀ u v : I, lamQ u v < Q + 2 := fun u v ↦ by
    have hle : ((Q : ℝ) + 1) * lam u v ≤ ((Q + 1 : ℕ) : ℝ) := by
      push_cast; nlinarith [(isGraphonLabeling_mem_Icc_of_top hlam u v).2]
    exact Nat.lt_succ_of_le (Nat.floor_le_of_le (by linarith))
  let P : I → I → Fin (Q + 3) := fun u v ↦
    if (u, v) ∈ BadPairSym then ⟨Q + 2, by omega⟩ else ⟨lamQ u v, by have := hlamQ_lt u v; omega⟩
  have hP_symm : ∀ u v : I, P u v = P v u := fun u v ↦ by
    by_cases h : (u, v) ∈ BadPairSym
    · simp [P, h, (hBadPairSym_symm u v).mp h]
    · simp [P, h, mt (hBadPairSym_symm u v).mpr h, lamQ, isGraphonLabeling_symm hlam u v]
  have hP_meas : Measurable (Function.uncurry P) := measurable_fin_of_val <| by
    have hv : (fun p : I × I ↦ (P p.1 p.2 : ℕ)) =
        fun p : I × I ↦ if p ∈ BadPairSym then Q + 2 else lamQ p.1 p.2 := by
      ext p; dsimp only [P]; split_ifs <;> rfl
    exact hv ▸ Measurable.ite hBadPairSym_meas measurable_const
      (Nat.measurable_floor.comp (measurable_const.mul hlamMeas))
  obtain ⟨M₀, hM₀⟩ := exists_block_reg_symm (Q + 3) P hP_symm hP_meas η (by positivity)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (1 / (ε / 4))
  let M : ℕ := max M₀ (max 1 M₂)
  have hM1 : 1 ≤ M := (le_max_left 1 M₂).trans (le_max_right _ _)
  let K : ℕ := 2 * M; have : NeZero K := ⟨by omega⟩
  have hMK : M₀ ≤ K := by have : M₀ ≤ M := le_max_left _ _; omega
  have h2divK : 2 / (K : ℝ) < ε / 4 := two_div_two_mul_lt (by positivity)
    (lt_of_lt_of_le hM₂ (by exact_mod_cast (le_max_right 1 M₂).trans (le_max_right _ _)))
  obtain ⟨pure, c, hpure_symm, hc_symm, hbadCard, hpure_err⟩ := hM₀ K hMK
  let GoodBlock : Fin K → Fin K → Bool := fun r s ↦ pure r s && decide ((c r s : ℕ) < Q + 2)
  have hGood_symm : ∀ r s, GoodBlock r s = GoodBlock s r := fun r s ↦ by
    simp only [GoodBlock, hpure_symm r s, hc_symm r s]
  let lamDisc : VertexPair K → ℕ := fun e ↦ Sym2.lift
    ⟨fun r s : Fin K ↦ if GoodBlock r s then (c r s : ℕ) else Q + 2,
      fun r s ↦ by dsimp only; rw [hGood_symm r s, hc_symm r s]⟩ (e : Sym2 (Fin K))
  obtain ⟨μ, hμ, hcrit_half⟩ := exists_perfectMatching_criticalRatioPrime_le_half hM1 lamDisc
  have hμ' : μ.IsPerfectMatching := hμ
  let tau : Fin K → Fin K := fun r ↦ matchedNeighbor hμ'.1 (hμ'.2 r)
  obtain ⟨M_c, BadBase, hMc_inv, hBadBase_le, hgood⟩ := exists_lift_of_block_reg P hP_meas pure c
    η (by positivity) hbadCard hpure_err tau (fun r ↦ matchedNeighbor_involutive hμ'.1 (hμ'.2 r))
    (fun r ↦ (μ.adj_sub (matchedNeighbor_adj hμ'.1 (hμ'.2 r))).symm)
  let BadSliceU : Set (I × I) := {p : I × I | (p.1, M_c p.1) ∉ BadPairSym ∧
    0 < |lam p.1 p.2 - lam p.1 (M_c p.1)| ∧
    |lam p.1 p.2 - lam p.1 (M_c p.1)| < 1 / ((Q : ℝ) + 1)}
  have hM_meas : Measurable M_c := hMc_inv.1.1.2.measurable
  have hBadSliceU_meas : MeasurableSet BadSliceU := by
    have h1 : Measurable (fun p : I × I ↦ (p.1, M_c p.1)) :=
      measurable_fst.prodMk (hM_meas.comp measurable_fst)
    have h2 : Measurable (fun p : I × I ↦ |lam p.1 p.2 - lam p.1 (M_c p.1)|) :=
      continuous_abs.measurable.comp (hlamMeas.sub (hlamMeas.comp h1))
    exact (hBadPairSym_meas.preimage h1).compl.inter
      ((h2 measurableSet_Ioi).inter (h2 measurableSet_Iio))
  have hBadSliceU_le : (volume.prod volume).real BadSliceU ≤ δ := by
    rw [← mul_one ((volume.prod volume).real BadSliceU), ← smul_eq_mul,
      ← integral_indicator_const _ hBadSliceU_meas,
      integral_prod _ ((integrable_const (1 : ℝ)).indicator hBadSliceU_meas)]
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (integrable_const δ)
        (Filter.Eventually.of_forall fun u ↦ ?_)).trans (by simp)
    change ∫ v : I, (Prod.mk u ⁻¹' BadSliceU).indicator (fun _ ↦ (1 : ℝ)) v ∂volume ≤ δ
    rw [integral_indicator_const _ (hBadSliceU_meas.preimage measurable_prodMk_left),
      smul_eq_mul, mul_one]
    by_cases hbps : (u, M_c u) ∈ BadPairSym
    · rw [show Prod.mk u ⁻¹' BadSliceU = ∅ by ext v; simp [BadSliceU, hbps], measureReal_empty]
      exact hδ.le
    · rw [show Prod.mk u ⁻¹' BadSliceU = {v : I | ((u, M_c u), v) ∈ D Q} by
        ext v; simp [BadSliceU, D, hbps]]
      exact (not_le.mp fun h ↦ hbps (.inl h)).le
  have hBadSliceV_le : (volume.prod volume).real (Prod.swap ⁻¹' BadSliceU) ≤ δ := by
    rwa [(Measure.measurePreserving_swap (μ := volume) (ν := volume)).measureReal_preimage
      hBadSliceU_meas.nullMeasurableSet]
  let CritBlock : Set (I × I) := {p : I × I | ∃ hne : cellFin K p.1 ≠ cellFin K p.2,
    IsCriticalEdge lamDisc μ (mkVertexPair _ _ hne)}
  have hCrit_sub :
      {p : I × I | lam p.1 p.2 < max (lam p.1 (M_c p.1)) (lam p.2 (M_c p.2))} ⊆
      BadBase ∪ BadPairSym ∪ BadSliceU ∪ (Prod.swap ⁻¹' BadSliceU) ∪ CritBlock :=
    fun ⟨u, v⟩ hcrit ↦ by
      by_cases hbad : (u, v) ∈ BadBase; · exact .inl (.inl (.inl (.inl hbad)))
      by_cases hbps : (u, v) ∈ BadPairSym; · exact .inl (.inl (.inl (.inr hbps)))
      by_cases hsu : (u, v) ∈ BadSliceU; · exact .inl (.inl (.inr hsu))
      by_cases hsv : (u, v) ∈ Prod.swap ⁻¹' BadSliceU; · exact .inl (.inr hsv)
      right; obtain ⟨_, _, hrs, hpure_rs, hPuv, hmu_eq, hmv_eq⟩ := hgood hbad
      refine ⟨hrs, ?_⟩
      rw [isCriticalEdge_iff_lt_max_of_isPerfectMatching lamDisc hμ' hrs]
      have hlamQ_uv : lamDisc (mkVertexPair (cellFin K u) (cellFin K v) hrs) = lamQ u v := by
        have hPeq : (P u v : ℕ) = lamQ u v := by simp [P, hbps]
        have hc_lt : (c (cellFin K u) (cellFin K v) : ℕ) < Q + 2 := by
          rw [← hPuv, hPeq]; exact hlamQ_lt u v
        have hG : GoodBlock (cellFin K u) (cellFin K v) = true := by
          simp [GoodBlock, hpure_rs, hc_lt]
        dsimp only [lamDisc]; rw [coe_mkVertexPair, Sym2.lift_mk]; simp [hG, ← hPuv, hPeq]
      have hbranch : ∀ a b : I, lam a b < lam a (M_c a) →
          (pure (cellFin K a) (tau (cellFin K a)) = true →
            P a (M_c a) = c (cellFin K a) (tau (cellFin K a))) →
          (a, b) ∉ BadSliceU → lamQ a b < lamDisc (matchedEdge hμ' (cellFin K a)) :=
        fun a b hlt hna hnbs ↦ by
          dsimp only [lamDisc]; rw [coe_matchedEdge, Sym2.lift_mk]; dsimp only
          split_ifs with hga
          · have hPeq : P a (M_c a) = c (cellFin K a) (tau (cellFin K a)) :=
              hna ((Bool.and_eq_true _ _).mp hga).1
            have hca : (c (cellFin K a) (tau (cellFin K a)) : ℕ) < Q + 2 :=
              of_decide_eq_true ((Bool.and_eq_true _ _).mp hga).2
            have hnbps : (a, M_c a) ∉ BadPairSym := fun h ↦ by
              have h1 : (P a (M_c a) : ℕ) = Q + 2 := by simp [P, h]
              have h2 := congrArg Fin.val hPeq; omega
            have hPval : (P a (M_c a) : ℕ) = lamQ a (M_c a) := by simp [P, hnbps]
            rw [← hPeq, hPval]
            have hge1 : 1 / ((Q : ℝ) + 1) ≤ |lam a b - lam a (M_c a)| := by
              by_contra hnot
              exact hnbs ⟨hnbps, abs_pos.mpr (sub_ne_zero.mpr hlt.ne), not_le.mp hnot⟩
            have hdiff : 1 / ((Q : ℝ) + 1) ≤ lam a (M_c a) - lam a b := by
              rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at hge1
            have hQp : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
            have h1 := mul_le_mul_of_nonneg_left hdiff hQp.le
            rw [mul_one_div_cancel hQp.ne'] at h1
            have hfl : ((lamQ a b : ℝ) + 1) ≤ ((Q : ℝ) + 1) * lam a (M_c a) := by
              linarith [Nat.floor_le
                (mul_nonneg hQp.le (isGraphonLabeling_mem_Icc_of_top hlam a b).1)]
            exact Nat.lt_of_succ_le (Nat.le_floor (by push_cast; exact hfl))
          · exact hlamQ_lt a b
      rw [hlamQ_uv]
      change lam u v < max (lam u (M_c u)) (lam v (M_c v)) at hcrit
      rcases lt_max_iff.mp hcrit with hlt | hlt
      · exact lt_max_of_lt_left (hbranch u v hlt hmu_eq hsu)
      · have hlt' : lam v u < lam v (M_c v) := by rwa [isGraphonLabeling_symm hlam v u]
        rw [show lamQ u v = lamQ v u by simp [lamQ, isGraphonLabeling_symm hlam u v]]
        exact lt_max_of_lt_right (hbranch v u hlt' hmv_eq (by simpa using hsv))
  have hCrit_meas : graphonCriticalMeasure lam M_c < 1 / 2 + ε := by
    rw [graphonCriticalMeasure_def]
    have hU := fun {A B : Set (I × I)} {a b : ℝ} (ha : (volume.prod volume).real A ≤ a)
        (hb : (volume.prod volume).real B ≤ b) ↦
      (measureReal_union_le A B).trans (add_le_add ha hb)
    have h1 := (prod_measureReal_mono hCrit_sub).trans
      (hU (hU (hU (hU hBadBase_le hBadPairSym_le) hBadSliceU_le) hBadSliceV_le)
        (measureReal_criticalBlock_le hM1 lamDisc))
    have hδle : δ ≤ ε / 16 := min_le_left _ _
    dsimp [η] at h1; linarith
  exact lt_of_le_of_lt (graphonMinCritInv_le lam hMc_inv) hCrit_meas

/-- Universal upper bound `graphonGammaPrimeInv ℓ ≤ gammaPrime ℓ` for all `ℓ : ℕ∞` (`1 ≤ ℓ`). -/
theorem graphonGammaPrimeInv_le_gammaPrime {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) :
    graphonGammaPrimeInv ℓ ≤ gammaPrime ℓ := by
  by_cases htop : ℓ = ⊤
  · subst htop; exact graphonGammaPrimeInv_le_gammaPrime_top
  · exact graphonGammaPrimeInv_le_gammaPrime_of_ne_top hℓ htop

end Papers.arxiv_2310_06826
