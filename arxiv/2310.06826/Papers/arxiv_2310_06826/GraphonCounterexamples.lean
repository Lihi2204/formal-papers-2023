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
public import TauCeti.MeasureTheory.Constructions.UnitInterval
public import Papers.arxiv_2310_06826.Defs
public import Papers.arxiv_2310_06826.GraphonLimits

import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.SetTheory.Cardinal.Basic
import Papers.arxiv_2310_06826.CriticalEdges
import Papers.arxiv_2310_06826.LabelBounds

/-!
# Exact Graphon Equivalences and Counterexamples to Unconstrained `Remark 6`

Exact equivalences between the combinatorial critical-edge ratios `gammaPrime ℓ` and the graphon
functionals (`graphonGammaPrimeInv`, `graphonGammaPrimeFixedFreeBij`, `graphonGammaPrimeBij`) for
`ℓ ∈ {1, 2, 3, ⊤}`, together with explicit counterexamples clarifying why `Remark 6`
(`ECs_AP_cliques.tex` lines 367–381) requires fixed-point-free measure-preserving involutions and
diagonal care:

- Diagonal degeneracy (`lamDiagZero`): changing a symmetric measurable labeling on the measure-zero
  diagonal leaves `graphonMinCritInv` and `graphonMinCritFixedFreeBij` unchanged while collapsing
  `graphonMinCritBij` to `0` (via `id`); over loopless labelings (`∀ x, lam x x = 0`), the
  bijective minimax vanishes identically.
- `W4` counterexample (`ℓ = 4`): explicit fixed-point-free measure-preserving bijection `rotThird`
  achieves critical measure `2 / 9`, whereas every a.e. measure-preserving involution on `W4` has
  critical measure at least `5 / 18` (`remark6_W4_separation`).
- `W3` counterexample (`ℓ = 3`): explicit fixed-point-free measure-preserving bijection `W3Shift`
  achieves critical measure `11 / 36`, strictly below the `1 / 3` involution floor
  (`remark6_W3_separation`).
-/

public section

namespace Papers.arxiv_2310_06826

open MeasureTheory Set Filter TauCeti.DenseGraphLimits TauCeti.unitInterval
open scoped unitInterval

/-! ### Measure-Theoretic Helpers and Permutations of Equal Cells -/

private theorem mp_of_bij {M : I → I} (h : IsMPBij M) : MeasurePreserving M volume volume :=
  ((isMPBij_iff M).mp h).2

private theorem mp_of_ff {M : I → I} (h : IsFixedFreeMPBij M) :
    MeasurePreserving M volume volume :=
  mp_of_bij ((isFixedFreeMPBij_iff M).mp h).1

private theorem ff_of_ff {M : I → I} (h : IsFixedFreeMPBij M) (x : I) : M x ≠ x :=
  ((isFixedFreeMPBij_iff M).mp h).2 x

private theorem ff_of_inv {M : I → I} (h : IsMPInvolution M) : IsFixedFreeMPBij M :=
  ((isMPInvolution_iff M).mp h).1

private theorem mpBij_of_inv {M : I → I} (h : IsMPInvolution M) : IsMPBij M :=
  ((isFixedFreeMPBij_iff M).mp (ff_of_inv h)).1

private theorem invol_of_inv {M : I → I} (h : IsMPInvolution M) (x : I) : M (M x) = x :=
  ((isMPInvolution_iff M).mp h).2 x

private theorem isMPBij_id : IsMPBij id :=
  (isMPBij_iff id).mpr ⟨Function.bijective_id, MeasurePreserving.id _⟩

private theorem prod_measureReal_prod (S T : Set I) :
    (volume.prod volume).real (S ×ˢ T) = volume.real S * volume.real T := by
  rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]; rfl

private theorem measureReal_iUnion_eq_sum {α ι : Type*} [Fintype ι] [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {s : ι → Set α}
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Function.onFun Disjoint s)) :
    μ.real (⋃ i, s i) = ∑ i, μ.real (s i) := by
  rw [measureReal_def, measure_iUnion hd hs, tsum_fintype,
    ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]; rfl

private theorem measureReal_add_compl_ge {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] (S : Set α) :
    1 ≤ μ.real S + μ.real Sᶜ := by
  have h1 : (1 : ℝ) = μ.real Set.univ := by simp [measureReal_def]
  rw [h1, ← Set.union_compl_self S]
  exact measureReal_union_le S Sᶜ

private theorem measureReal_eq_one_sub_compl {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {S : Set α} (hS : MeasurableSet S) :
    μ.real S = 1 - μ.real Sᶜ := by
  have h := measureReal_compl (μ := μ) hS
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at h ⊢
  linarith

private theorem isGraphonLabeling_of_step {k ℓ : ℕ} (_ : 0 < ℓ) (cls : I → Fin k)
    (hcls : Measurable cls) (pairLab : Fin k → Fin k → ℕ)
    (hsymm : ∀ i j, pairLab i j = pairLab j i) (hlt : ∀ i j, pairLab i j < ℓ) :
    IsGraphonLabeling (ℓ : ℕ∞) (fun u v ↦ (pairLab (cls u) (cls v) : ℝ)) := by
  rw [isGraphonLabeling_iff]
  refine ⟨fun u v ↦ by rw [hsymm], ?_, fun u v ↦ ?_⟩
  · exact (measurable_of_countable fun p : Fin k × Fin k ↦ (pairLab p.1 p.2 : ℝ)).comp
      ((hcls.comp measurable_fst).prodMk (hcls.comp measurable_snd))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (ENat.natCast_ne_top ℓ)]
    exact ⟨pairLab (cls u) (cls v), ENat.natCast_lt_natCast.mpr (hlt _ _), rfl⟩

private def ratI : Set I := {x : I | ∃ a : ℚ, (x : ℝ) = (a : ℝ)}

private theorem ratI_countable : ratI.Countable := by
  refine ((Set.countable_range fun a : ℚ ↦ (a : ℝ)).preimage
    Subtype.val_injective).mono fun x hx ↦ ?_
  obtain ⟨a, ha⟩ := hx; exact ⟨a, ha.symm⟩

private theorem ratI_infinite : ratI.Infinite := by
  let g : ℕ → I := fun n ↦
    ⟨1 / ((n : ℝ) + 1), by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have hgInj : Function.Injective g := fun m n h ↦ by
    have hv := congrArg Subtype.val h; simp only [g, one_div, inv_inj] at hv
    exact Nat.cast_injective (by linarith : (m : ℝ) = n)
  refine Set.infinite_of_injective_forall_mem hgInj fun n ↦ ⟨1 / ((n : ℚ) + 1), ?_⟩
  push_cast [g]; rfl

private noncomputable def ratIEquivInt : ratI ≃ ℤ :=
  let _ : Denumerable ratI :=
    Classical.choice (Set.countable_infinite_iff_nonempty_denumerable.mp
      ⟨ratI_countable, ratI_infinite⟩)
  (Denumerable.eqv ratI).trans Equiv.intEquivNat.symm

private theorem volume_ratI : volume ratI = 0 := ratI_countable.measure_zero volume

private noncomputable def cellShiftRaw {K : ℕ} [NeZero K] (pi : Fin K → Fin K) (x : I) : ℝ :=
  (x : ℝ) - ((cellFin K x : ℕ) : ℝ) / K + ((pi (cellFin K x) : ℕ) : ℝ) / K

private theorem cellShiftRaw_mem_Icc {K : ℕ} [NeZero K] (pi : Fin K → Fin K) (x : I) :
    cellShiftRaw pi x ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [cellShiftRaw]
  have hxlo : ((cellFin K x : ℕ) : ℝ) / K ≤ (x : ℝ) := by
    rw [coe_cellFin]; exact cellIdx_div_le K x
  have hxhi : (x : ℝ) ≤ (((cellFin K x : ℕ) : ℝ) + 1) / K := by
    rw [coe_cellFin]; exact le_cellIdx_add_one_div (NeZero.pos K) x
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  have hsle : ((pi (cellFin K x) : ℕ) : ℝ) + 1 ≤ K := by exact_mod_cast (pi (cellFin K x)).isLt
  have hs1 : ((pi (cellFin K x) : ℕ) : ℝ) / K + 1 / (K : ℝ) ≤ 1 := by
    rw [← add_div, div_le_one hKpos]; exact hsle
  rw [add_div] at hxhi
  exact ⟨by linarith [show (0 : ℝ) ≤ ((pi (cellFin K x) : ℕ) : ℝ) / K by positivity], by linarith⟩

private noncomputable def cellShift {K : ℕ} [NeZero K] (pi : Fin K → Fin K) (x : I) : I :=
  ⟨cellShiftRaw pi x, cellShiftRaw_mem_Icc pi x⟩

@[fun_prop]
private theorem measurable_cellShift {K : ℕ} [NeZero K] (pi : Fin K → Fin K) :
    Measurable (cellShift pi) :=
  ((measurable_subtype_coe.sub
    ((measurable_of_countable fun r : Fin K ↦ ((r : ℕ) : ℝ) / K).comp measurable_cellFin)).add
    ((measurable_of_countable fun r : Fin K ↦ ((pi r : ℕ) : ℝ) / K).comp
      measurable_cellFin)).subtype_mk

private theorem cellFin_eq_of_Ioo {K : ℕ} [NeZero K] (i : Fin K) {y : I}
    (hlo : (i : ℝ) / K ≤ (y : ℝ)) (hhi : (y : ℝ) < ((i : ℝ) + 1) / K) : cellFin K y = i := by
  apply Fin.ext; rw [coe_cellFin]
  rcases (Nat.succ_le_of_lt i.isLt).lt_or_eq with hlt | heq
  · exact (cellIdx_eq_iff_of_succ_lt hlt y).mpr ⟨hlo, hhi⟩
  · have hi : (i : ℕ) = K - 1 := by omega
    rw [hi, (cellIdx_eq_sub_one_iff (NeZero.pos K) y).mpr]; rwa [← hi]

private theorem cell_Ioo_of_not_mem_ratI {K : ℕ} [NeZero K] {x : I} (hx : x ∉ ratI) :
    ((cellFin K x : ℕ) : ℝ) / K < (x : ℝ) ∧ (x : ℝ) < (((cellFin K x : ℕ) : ℝ) + 1) / K := by
  have hlo : ((cellFin K x : ℕ) : ℝ) / K ≤ (x : ℝ) := by
    rw [coe_cellFin]; exact cellIdx_div_le K x
  have hhi : (x : ℝ) ≤ (((cellFin K x : ℕ) : ℝ) + 1) / K := by
    rw [coe_cellFin]; exact le_cellIdx_add_one_div (NeZero.pos K) x
  exact ⟨lt_of_le_of_ne hlo fun h ↦ hx ⟨(cellFin K x : ℚ) / K, by rw [← h]; push_cast; rfl⟩,
    lt_of_le_of_ne hhi fun h ↦ hx ⟨((cellFin K x : ℚ) + 1) / K, by rw [h]; push_cast; rfl⟩⟩

private theorem cellShift_not_mem_ratI {K : ℕ} [NeZero K] (pi : Fin K → Fin K)
    {x : I} (hx : x ∉ ratI) : cellShift pi x ∉ ratI := by
  rintro ⟨a, ha⟩; change cellShiftRaw pi x = (a : ℝ) at ha; dsimp only [cellShiftRaw] at ha
  refine hx ⟨a + (((cellFin K x : ℕ) : ℚ) - ((pi (cellFin K x) : ℕ) : ℚ)) / K, ?_⟩
  push_cast; rw [sub_div]; linarith

private theorem cellFin_cellShift_of_not_mem {K : ℕ} [NeZero K] (pi : Fin K → Fin K)
    {x : I} (hx : x ∉ ratI) : cellFin K (cellShift pi x) = pi (cellFin K x) := by
  obtain ⟨hlo, hhi⟩ := cell_Ioo_of_not_mem_ratI hx (K := K)
  refine cellFin_eq_of_Ioo (pi (cellFin K x)) ?_ ?_
  · change _ ≤ cellShiftRaw pi x; dsimp only [cellShiftRaw]; linarith
  · change cellShiftRaw pi x < _; dsimp only [cellShiftRaw]; rw [add_div] at hhi ⊢; linarith

private theorem measurePreserving_cellShift {K : ℕ} [NeZero K] (pi : Equiv.Perm (Fin K)) :
    MeasurePreserving (cellShift pi) volume volume := by
  refine ⟨measurable_cellShift pi, Measure.ext fun S hS ↦ ?_⟩
  rw [Measure.map_apply (measurable_cellShift pi) hS]
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (NeZero.pos K)
  let J : Fin K → Set I := fun r ↦ {x : I | x ∉ ratI ∧ cellFin K x = r}
  have hJ_meas : ∀ r, MeasurableSet (J r) := fun r ↦
    ratI_countable.measurableSet.compl.inter (measurable_cellFin (measurableSet_singleton r))
  have hJ_disj : Pairwise (Function.onFun Disjoint J) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  have hsplit : ∀ T : Set I, MeasurableSet T → volume T = ∑ r : Fin K, volume (T ∩ J r) :=
    fun T hT ↦ by
      have hU : T ∩ ratIᶜ = ⋃ r : Fin K, (T ∩ J r) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion, J]
        exact ⟨fun ⟨ht, hx⟩ ↦ ⟨cellFin K x, ht, hx, rfl⟩, fun ⟨_, ht, hx, _⟩ ↦ ⟨ht, hx⟩⟩
      rw [← measure_sdiff_null volume_ratI, Set.sdiff_eq, hU]
      exact (measure_iUnion (fun _ _ h ↦ (hJ_disj h).mono Set.inter_subset_right
        Set.inter_subset_right) (fun r ↦ hT.inter (hJ_meas r))).trans (tsum_fintype _)
  have hf_J : ∀ r : Fin K, volume (cellShift pi ⁻¹' S ∩ J r) = volume (S ∩ J (pi r)) := fun r ↦ by
    let d : ℝ := ((pi r : ℕ) : ℝ) / K - (r : ℝ) / K
    have hfx_eq : ∀ {xI : I}, xI ∈ J r → (cellShift pi xI : ℝ) = (xI : ℝ) + d := fun hxJ ↦ by
      change cellShiftRaw pi _ = _; dsimp only [cellShiftRaw, d]; rw [hxJ.2]; ring
    have himg : Subtype.val '' (cellShift pi ⁻¹' S ∩ J r) =
        (fun t : ℝ ↦ t + d) ⁻¹' (Subtype.val '' (S ∩ J (pi r))) := by
      ext x; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]; constructor
      · rintro ⟨xI, ⟨hxS, hxnr, hxc⟩, rfl⟩
        exact ⟨cellShift pi xI, ⟨hxS, cellShift_not_mem_ratI pi hxnr,
          (cellFin_cellShift_of_not_mem pi hxnr).trans (congrArg pi hxc)⟩, hfx_eq ⟨hxnr, hxc⟩⟩
      · rintro ⟨yI, ⟨hyS, hynr, hyc⟩, hy⟩
        obtain ⟨hylo, hyhi⟩ := cell_Ioo_of_not_mem_ratI hynr (K := K)
        rw [hyc] at hylo hyhi
        have hlo : (r : ℝ) / K < x := by dsimp [d] at hy; linarith
        have hhi : x < ((r : ℝ) + 1) / K := by dsimp [d] at hy; rw [add_div] at hyhi ⊢; linarith
        have hr0 : (0 : ℝ) ≤ (r : ℝ) / K := by positivity
        have hr1 : ((r : ℝ) + 1) / K ≤ 1 := (div_le_one hKpos).mpr (by exact_mod_cast r.isLt)
        let xI : I := ⟨x, ⟨by linarith, by linarith⟩⟩
        have hxnr : xI ∉ ratI := fun ⟨a, ha⟩ ↦ hynr ⟨a + (((pi r : ℕ) : ℚ) - (r : ℕ)) / K, by
          change x = (a : ℝ) at ha; dsimp [d] at hy; push_cast; rw [sub_div]; linarith⟩
        have hxJ : xI ∈ J r := ⟨hxnr, cellFin_eq_of_Ioo r hlo.le hhi⟩
        exact ⟨xI, ⟨(Subtype.ext ((hfx_eq hxJ).trans hy.symm)) ▸ hyS, hxJ⟩, rfl⟩
    rw [unitInterval.volume_apply, himg, (measurePreserving_add_right volume d).measure_preimage
      (_root_.unitInterval.measurableEmbedding_coe.measurableSet_image.mpr
        (hS.inter (hJ_meas (pi r)))).nullMeasurableSet, ← unitInterval.volume_apply]
  rw [hsplit (cellShift pi ⁻¹' S) (hS.preimage (measurable_cellShift pi)), hsplit S hS]
  simp_rw [hf_J]; exact Fintype.sum_bijective pi pi.bijective _ _ (fun _ ↦ rfl)

/-- Lift a permutation `pi` of `Fin K` with no fixed points to a fixed-point-free measure-preserving
bijection on `unitInterval`. -/
noncomputable def liftPermBij (K : ℕ) [NeZero K] (pi : Equiv.Perm (Fin K)) (x : I) : I := by
  classical exact
    if hx : x ∈ ratI then (ratIEquivInt.symm (ratIEquivInt ⟨x, hx⟩ + 1) : I) else cellShift pi x

private theorem liftPermBij_of_mem {K : ℕ} [NeZero K] (pi : Equiv.Perm (Fin K)) {x : I}
    (hx : x ∈ ratI) :
    liftPermBij K pi x = (ratIEquivInt.symm (ratIEquivInt ⟨x, hx⟩ + 1) : I) := by
  classical simp [liftPermBij, hx]

private theorem liftPermBij_eq_cellShift {K : ℕ} [NeZero K] (pi : Equiv.Perm (Fin K)) {x : I}
    (hx : x ∉ ratI) : liftPermBij K pi x = cellShift pi x := by
  classical simp [liftPermBij, hx]

private theorem liftPermBij_ae_cellFin {K : ℕ} [NeZero K] (pi : Equiv.Perm (Fin K)) :
    ∀ᵐ x ∂volume, cellFin K (liftPermBij K pi x) = pi (cellFin K x) := by
  filter_upwards [compl_mem_ae_iff.mpr volume_ratI] with x hx
  rw [liftPermBij_eq_cellShift pi hx]; exact cellFin_cellShift_of_not_mem pi hx

theorem isFixedFreeMPBij_liftPermBij {K : ℕ} [NeZero K] (pi : Equiv.Perm (Fin K))
    (hff : ∀ r, pi r ≠ r) : IsFixedFreeMPBij (liftPermBij K pi) := by
  classical
  let inv : I → I := fun x ↦
    if hx : x ∈ ratI then (ratIEquivInt.symm (ratIEquivInt ⟨x, hx⟩ - 1) : I)
    else cellShift pi.symm x
  have hcellInv : ∀ pi' : Equiv.Perm (Fin K), ∀ x, x ∉ ratI →
      cellShift pi'.symm (cellShift pi' x) = x := fun pi' x hx ↦ by
    apply Subtype.ext; change cellShiftRaw pi'.symm (cellShift pi' x) = (x : ℝ)
    dsimp only [cellShiftRaw]; rw [cellFin_cellShift_of_not_mem pi' hx, Equiv.symm_apply_apply]
    change cellShiftRaw pi' x - _ + _ = _; dsimp only [cellShiftRaw]; ring
  have hleft : Function.LeftInverse inv (liftPermBij K pi) := fun x ↦ by
    by_cases hx : x ∈ ratI
    · set y := liftPermBij K pi x
      have hy_eq : y = (ratIEquivInt.symm (ratIEquivInt ⟨x, hx⟩ + 1) : I) :=
        liftPermBij_of_mem pi hx
      have hy : y ∈ ratI := hy_eq ▸ Subtype.prop _
      simp only [inv, hy, ↓reduceDIte]
      rw [show (⟨y, hy⟩ : ratI) = ratIEquivInt.symm (ratIEquivInt ⟨x, hx⟩ + 1) from
          Subtype.ext <| Subtype.ext <| congrArg Subtype.val hy_eq,
        Equiv.apply_symm_apply, add_sub_cancel_right, Equiv.symm_apply_apply]
    · have hy : liftPermBij K pi x ∉ ratI :=
        liftPermBij_eq_cellShift pi hx ▸ cellShift_not_mem_ratI pi hx
      simp only [inv, hy, ↓reduceDIte]
      rw [liftPermBij_eq_cellShift pi hx]
      exact hcellInv pi x hx
  have hright : Function.RightInverse inv (liftPermBij K pi) := fun x ↦ by
    by_cases hx : x ∈ ratI
    · set y := inv x
      have hy_eq : y = (ratIEquivInt.symm (ratIEquivInt ⟨x, hx⟩ - 1) : I) := by
        simp only [y, inv, hx, ↓reduceDIte]
      have hy : y ∈ ratI := hy_eq ▸ Subtype.prop _
      rw [liftPermBij_of_mem pi hy,
        show (⟨y, hy⟩ : ratI) = ratIEquivInt.symm (ratIEquivInt ⟨x, hx⟩ - 1) from
          Subtype.ext <| Subtype.ext <| congrArg Subtype.val hy_eq,
        Equiv.apply_symm_apply, sub_add_cancel, Equiv.symm_apply_apply]
    · have hy : inv x ∉ ratI := by
        simp only [inv, hx, ↓reduceDIte]; exact cellShift_not_mem_ratI pi.symm hx
      rw [liftPermBij_eq_cellShift pi hy]
      simp only [inv, hx, ↓reduceDIte]
      simpa using hcellInv pi.symm x hx
  have hff_all : ∀ x : I, liftPermBij K pi x ≠ x := fun x heq ↦ by
    by_cases hx : x ∈ ratI
    · have h2 := congrArg ratIEquivInt (Subtype.ext
        (by simpa [liftPermBij_of_mem pi hx] using heq) :
        ratIEquivInt.symm (ratIEquivInt ⟨x, hx⟩ + 1) = ⟨x, hx⟩)
      rw [Equiv.apply_symm_apply] at h2; omega
    · have hc := congrArg (cellFin K) heq
      rw [liftPermBij_eq_cellShift pi hx, cellFin_cellShift_of_not_mem pi hx] at hc
      exact hff _ hc
  have hmeas : Measurable (liftPermBij K pi) := fun S hS ↦ by
    have hpre : liftPermBij K pi ⁻¹' S =
        (ratI ∩ liftPermBij K pi ⁻¹' S) ∪ (ratIᶜ ∩ cellShift pi ⁻¹' S) := by
      ext x; by_cases hx : x ∈ ratI <;> simp [hx, liftPermBij_eq_cellShift pi]
    rw [hpre]
    exact (ratI_countable.mono Set.inter_subset_left).measurableSet.union
      (ratI_countable.measurableSet.compl.inter (hS.preimage (measurable_cellShift pi)))
  have hae : liftPermBij K pi =ᵐ[volume] cellShift pi := by
    filter_upwards [compl_mem_ae_iff.mpr volume_ratI] with x hx
    exact liftPermBij_eq_cellShift pi hx
  rw [isFixedFreeMPBij_iff, isMPBij_iff]
  exact ⟨⟨⟨hleft.injective, hright.surjective⟩,
    ⟨hmeas, (Measure.map_congr hae).trans (measurePreserving_cellShift pi).map_eq⟩⟩, hff_all⟩

/-! ### Step-Labeling Critical Measure and Transition Matrix Infrastructure -/

private noncomputable def transMeas {k : ℕ} (cls : I → Fin k) (M : I → I) (i j : Fin k) : ℝ :=
  volume.real {u : I | cls u = i ∧ cls (M u) = j}

private theorem transMeas_nonneg {k : ℕ} (cls : I → Fin k) (M : I → I) (i j : Fin k) :
    0 ≤ transMeas cls M i j := measureReal_nonneg

private theorem transMeas_row_sum {k : ℕ} (cls : I → Fin k) (hcls : Measurable cls)
    {M : I → I} (hM : Measurable M) (i : Fin k) :
    ∑ j : Fin k, transMeas cls M i j = volume.real {u : I | cls u = i} := by
  let S : Fin k → Set I := fun j ↦ {u : I | cls u = i ∧ cls (M u) = j}
  have hU : (⋃ j : Fin k, S j) = {u : I | cls u = i} := by
    ext u; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, S]
    exact ⟨fun ⟨_, h⟩ ↦ h.1, fun h ↦ ⟨_, h, rfl⟩⟩
  change ∑ j : Fin k, volume.real (S j) = _
  rw [← measureReal_iUnion_eq_sum (s := S)
      (fun j ↦ (hcls (measurableSet_singleton i)).inter
        ((hcls.comp hM) (measurableSet_singleton j)))
      (fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)), hU]

private theorem transMeas_col_sum {k : ℕ} (cls : I → Fin k) (hcls : Measurable cls)
    {M : I → I} (hM : MeasurePreserving M volume volume) (j : Fin k) :
    ∑ i : Fin k, transMeas cls M i j = volume.real {u : I | cls u = j} := by
  let S : Fin k → Set I := fun i ↦ {u : I | cls u = i ∧ cls (M u) = j}
  have hU : (⋃ i : Fin k, S i) = M ⁻¹' (cls ⁻¹' {j}) := by
    ext u; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, S]
    exact ⟨fun ⟨_, h⟩ ↦ h.2, fun h ↦ ⟨_, rfl, h⟩⟩
  change ∑ i : Fin k, volume.real (S i) = volume.real (cls ⁻¹' {j})
  rw [← hM.measureReal_preimage (hcls (measurableSet_singleton j)).nullMeasurableSet, ← hU,
    measureReal_iUnion_eq_sum (s := S)
      (fun i ↦ (hcls (measurableSet_singleton i)).inter
        ((hcls.comp hM.measurable) (measurableSet_singleton j)))
      (fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1))]

private theorem transMeas_symm {k : ℕ} (cls : I → Fin k) (hcls : Measurable cls)
    {M : I → I} (hM : MeasurePreserving M volume volume) (hinv : ∀ᵐ u ∂volume, M (M u) = u)
    (i j : Fin k) : transMeas cls M i j = transMeas cls M j i := by
  let A : Set I := cls ⁻¹' {j} ∩ (cls ∘ M) ⁻¹' {i}
  have hae : M ⁻¹' A =ᵐ[volume] {u : I | cls u = i ∧ cls (M u) = j} := by
    filter_upwards [hinv] with u hu
    simp only [A, Set.mem_preimage, Set.mem_inter_iff, Set.mem_singleton_iff,
      Function.comp_apply, hu, and_comm]
  have hAm : MeasurableSet A :=
    (hcls (measurableSet_singleton j)).inter ((hcls.comp hM.measurable) (measurableSet_singleton i))
  rw [transMeas, ← measureReal_congr hae, hM.measureReal_preimage hAm.nullMeasurableSet]; rfl

private theorem measureReal_sep_filter {k : ℕ} (cls : I → Fin k) (hcls : Measurable cls)
    {M : I → I} (hM : Measurable M) (i : Fin k) (p : Fin k → Prop) [DecidablePred p] :
    volume.real {u : I | cls u = i ∧ p (cls (M u))} =
      ∑ j ∈ Finset.univ.filter p, transMeas cls M i j := by
  let S : Fin k → Set I := fun j ↦ {u : I | cls u = i ∧ cls (M u) = j}
  have hSmeas : ∀ j, MeasurableSet (S j) := fun j ↦
    (hcls (measurableSet_singleton i)).inter ((hcls.comp hM) (measurableSet_singleton j))
  have hSdisj : Pairwise (Function.onFun Disjoint S) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  have hU : {u : I | cls u = i ∧ p (cls (M u))} = ⋃ j : Fin k, if p j then S j else ∅ := by
    ext u; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, S]
    refine ⟨fun ⟨hi, hp⟩ ↦ ⟨cls (M u), by simp [hp, hi]⟩, fun ⟨j, hj⟩ ↦ ?_⟩
    split_ifs at hj with hp
    · exact ⟨hj.1, hj.2 ▸ hp⟩
    · exact (Set.notMem_empty _ hj).elim
  rw [hU, measureReal_iUnion_eq_sum (fun j ↦ by split_ifs; exacts [hSmeas j, MeasurableSet.empty])
    (fun j₁ j₂ hne ↦ by
      dsimp only [Function.onFun]
      split_ifs <;> first | exact hSdisj hne | exact disjoint_bot_left |
        exact disjoint_bot_right),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> [rfl; exact measureReal_empty]

private theorem graphonCriticalMeasure_step_eq_one_sub {k : ℕ} (cls : I → Fin k)
    (hcls : Measurable cls) (pairLab : Fin k → Fin k → ℕ)
    (_ : ∀ i j, pairLab i j = pairLab j i) {M : I → I} (hM : Measurable M) :
    graphonCriticalMeasure (fun u v ↦ (pairLab (cls u) (cls v) : ℝ)) M =
      1 - ∑ i : Fin k, ∑ j : Fin k,
        (∑ t ∈ Finset.univ.filter (fun t ↦ pairLab i t ≤ pairLab i j), transMeas cls M i t) *
        (∑ s ∈ Finset.univ.filter (fun s ↦ pairLab j s ≤ pairLab i j), transMeas cls M j s) := by
  let lam : I → I → ℝ := fun u v ↦ (pairLab (cls u) (cls v) : ℝ)
  let Crit : Set (I × I) :=
    {p : I × I | lam p.1 p.2 < max (lam p.1 (M p.1)) (lam p.2 (M p.2))}
  have hlamMeas : Measurable (Function.uncurry lam) :=
    (measurable_of_countable fun p : Fin k × Fin k ↦ (pairLab p.1 p.2 : ℝ)).comp
      ((hcls.comp measurable_fst).prodMk (hcls.comp measurable_snd))
  have hCritMeas : MeasurableSet Crit := measurableSet_lt hlamMeas
    ((hlamMeas.comp (measurable_fst.prodMk (hM.comp measurable_fst))).max
      (hlamMeas.comp (measurable_snd.prodMk (hM.comp measurable_snd))))
  let B : Fin k × Fin k → Set (I × I) := fun ij ↦
    {u : I | cls u = ij.1 ∧ pairLab ij.1 (cls (M u)) ≤ pairLab ij.1 ij.2} ×ˢ
    {v : I | cls v = ij.2 ∧ pairLab ij.2 (cls (M v)) ≤ pairLab ij.1 ij.2}
  have hBmeas : ∀ ij : Fin k × Fin k, MeasurableSet (B ij) := fun ij ↦ by
    let P₁ : Set (Fin k) := {t : Fin k | pairLab ij.1 t ≤ pairLab ij.1 ij.2}
    let P₂ : Set (Fin k) := {s : Fin k | pairLab ij.2 s ≤ pairLab ij.1 ij.2}
    have h1 : {u : I | cls u = ij.1 ∧ pairLab ij.1 (cls (M u)) ≤ pairLab ij.1 ij.2} =
        cls ⁻¹' {ij.1} ∩ (cls ∘ M) ⁻¹' P₁ := rfl
    have h2 : {v : I | cls v = ij.2 ∧ pairLab ij.2 (cls (M v)) ≤ pairLab ij.1 ij.2} =
        cls ⁻¹' {ij.2} ∩ (cls ∘ M) ⁻¹' P₂ := rfl
    change MeasurableSet (_ ×ˢ _)
    rw [h1, h2]
    exact ((hcls (measurableSet_singleton ij.1)).inter
        ((hcls.comp hM) (Set.toFinite P₁).measurableSet)).prod
      ((hcls (measurableSet_singleton ij.2)).inter
        ((hcls.comp hM) (Set.toFinite P₂).measurableSet))
  have hBdisj : Pairwise (Function.onFun Disjoint B) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ ⟨hu₁, hv₁⟩ ⟨hu₂, hv₂⟩ ↦
      hne (Prod.ext (hu₁.1.symm.trans hu₂.1) (hv₁.1.symm.trans hv₂.1))
  have hCompl : Critᶜ = ⋃ ij : Fin k × Fin k, B ij := by
    ext ⟨u, v⟩; simp only [Crit, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, max_le_iff,
      Set.mem_iUnion, Prod.exists, B, Set.mem_prod]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨cls u, cls v, ⟨rfl, Nat.cast_le.mp h1⟩, ⟨rfl, ?_⟩⟩
      change (pairLab (cls v) (cls (M v)) : ℝ) ≤ (pairLab (cls u) (cls v) : ℝ) at h2
      exact Nat.cast_le.mp h2
    · rintro ⟨_, _, ⟨rfl, h1⟩, ⟨rfl, h2⟩⟩
      refine ⟨Nat.cast_le.mpr h1, ?_⟩
      change (pairLab (cls v) (cls (M v)) : ℝ) ≤ (pairLab (cls u) (cls v) : ℝ)
      exact Nat.cast_le.mpr h2
  rw [graphonCriticalMeasure_def, measureReal_eq_one_sub_compl hCritMeas, hCompl,
    measureReal_iUnion_eq_sum hBmeas hBdisj]
  simp_rw [B, prod_measureReal_prod, Fintype.sum_prod_type]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [measureReal_sep_filter cls hcls hM i (fun t ↦ pairLab i t ≤ pairLab i j),
    measureReal_sep_filter cls hcls hM j (fun s ↦ pairLab j s ≤ pairLab i j)]

/-! ### Exact Equivalences for `ℓ ∈ {1, 2, 3, ⊤}` -/

private theorem graphonGammaPrime_eq_of_witness {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) {c : ℝ}
    (hgp : gammaPrime ℓ ≤ c) {lam : I → I → ℝ} (hlam : IsGraphonLabeling ℓ lam)
    (hlb : ∀ M : I → I, MeasurePreserving M volume volume → c ≤ graphonCriticalMeasure lam M) :
    graphonGammaPrimeBij ℓ = c ∧ graphonGammaPrimeFixedFreeBij ℓ = c ∧
      graphonGammaPrimeInv ℓ = c := by
  have h1 : c ≤ graphonMinCritBij lam := by
    rw [graphonMinCritBij_def]; obtain ⟨M₀, hM₀⟩ := exists_isMPInvolution
    refine le_csInf ⟨_, M₀, mpBij_of_inv hM₀, rfl⟩ ?_
    rintro _ ⟨M, hM, rfl⟩; exact hlb M (mp_of_bij hM)
  have h2 : graphonMinCritBij lam ≤ graphonGammaPrimeBij ℓ := by
    rw [graphonGammaPrimeBij_of_one_le hℓ]
    refine le_csSup ⟨1, ?_⟩ ⟨lam, hlam, rfl⟩
    rintro _ ⟨lam', _, rfl⟩
    exact (graphonMinCritBij_le_fixedFree lam').trans
      ((graphonMinCritFixedFree_le_inv lam').trans (graphonMinCritInv_le_one lam'))
  have h3 : graphonGammaPrimeInv ℓ ≤ c := (graphonGammaPrimeInv_le_gammaPrime hℓ).trans hgp
  have hBij : graphonGammaPrimeBij ℓ = c := le_antisymm
    ((graphonGammaPrimeBij_le_fixedFree ℓ).trans
      ((graphonGammaPrimeFixedFree_le_inv ℓ).trans h3)) (h1.trans h2)
  have hFF : graphonGammaPrimeFixedFreeBij ℓ = c := le_antisymm
    ((graphonGammaPrimeFixedFree_le_inv ℓ).trans h3)
    (hBij ▸ graphonGammaPrimeBij_le_fixedFree ℓ)
  exact ⟨hBij, hFF, le_antisymm h3 (hFF ▸ graphonGammaPrimeFixedFree_le_inv ℓ)⟩

theorem graphonGammaPrimeInv_one : graphonGammaPrimeInv 1 = 0 :=
  (graphonGammaPrime_eq_of_witness le_rfl gammaPrime_one.le (isGraphonLabeling_zero le_rfl)
    fun _ _ ↦ graphonCriticalMeasure_nonneg _ _).2.2

theorem graphonGammaPrimeFixedFreeBij_one : graphonGammaPrimeFixedFreeBij 1 = 0 :=
  (graphonGammaPrime_eq_of_witness le_rfl gammaPrime_one.le (isGraphonLabeling_zero le_rfl)
    fun _ _ ↦ graphonCriticalMeasure_nonneg _ _).2.1

theorem graphonGammaPrimeBij_one : graphonGammaPrimeBij 1 = 0 :=
  (graphonGammaPrime_eq_of_witness le_rfl gammaPrime_one.le (isGraphonLabeling_zero le_rfl)
    fun _ _ ↦ graphonCriticalMeasure_nonneg _ _).1

private noncomputable def lamTwoI (u v : I) : ℝ :=
  if cellFin 4 u ≠ 0 ∧ cellFin 4 v ≠ 0 then 1 else 0

private theorem isGraphonLabeling_lamTwoI : IsGraphonLabeling 2 lamTwoI := by
  let cls : I → Fin 2 := fun u ↦ if cellFin 4 u = 0 then 0 else 1
  let pairLab : Fin 2 → Fin 2 → ℕ := fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
  have heq : lamTwoI = fun u v ↦ (pairLab (cls u) (cls v) : ℝ) := by
    ext u v; dsimp [lamTwoI, cls, pairLab]; split_ifs <;> simp_all
  rw [heq]; exact isGraphonLabeling_of_step (ℓ := 2) (by decide) cls
    ((measurable_of_countable fun r : Fin 4 ↦ if r = 0 then (0 : Fin 2) else 1).comp
      measurable_cellFin) pairLab
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)

private theorem lamTwoI_critical_ge {M : I → I} (hM : MeasurePreserving M volume volume) :
    1 / 4 ≤ graphonCriticalMeasure lamTwoI M := by
  let A₀ : Set I := {u : I | cellFin 4 u = 0}; let A₁ : Set I := {u : I | cellFin 4 u ≠ 0}
  let S : Set I := A₁ ∩ M ⁻¹' A₁
  have hA₀m : MeasurableSet A₀ := measurable_cellFin (measurableSet_singleton 0)
  have hA₁m : MeasurableSet A₁ := hA₀m.compl
  have hSm : MeasurableSet S := hA₁m.inter (hA₁m.preimage hM.measurable)
  have hA₀vol : volume.real A₀ = 1 / 4 := by
    rw [show A₀ = cellFin 4 ⁻¹' (({0} : Finset (Fin 4)) : Set (Fin 4)) by
        ext u
        simp only [A₀, Set.mem_preimage, Finset.mem_coe, Finset.mem_singleton, Set.mem_ofPred_eq],
      volume_real_preimage_cellFin]
    norm_num
  have hA₁vol : volume.real A₁ = 3 / 4 := by
    rw [show A₁ = A₀ᶜ by ext; simp [A₀, A₁], measureReal_eq_one_sub_compl hA₀m.compl,
      compl_compl, hA₀vol]
    norm_num
  have hSvol : 1 / 2 ≤ volume.real S := by
    have hsub : A₁ ⊆ S ∪ M ⁻¹' A₀ := fun u hu ↦ by
      by_cases hc : cellFin 4 (M u) = 0
      · exact .inr hc
      · exact .inl ⟨hu, hc⟩
    have h1 := (measureReal_mono (μ := volume) hsub (measure_ne_top volume _)).trans
      (measureReal_union_le S (M ⁻¹' A₀))
    rw [hA₁vol, hM.measureReal_preimage hA₀m.nullMeasurableSet, hA₀vol] at h1; linarith
  have hCritSub : (A₀ ×ˢ S) ∪ (S ×ˢ A₀) ⊆
      {p : I × I | lamTwoI p.1 p.2 < max (lamTwoI p.1 (M p.1)) (lamTwoI p.2 (M p.2))} := by
    rintro ⟨u, v⟩ (⟨hu, hv, hmv⟩ | ⟨⟨hu, hmu⟩, hv⟩)
    · simp only [A₀, A₁, Set.mem_preimage, Set.mem_ofPred_eq] at hu hv hmv
      have h0 : lamTwoI u v = 0 := by simp [lamTwoI, hu]
      have h1 : lamTwoI v (M v) = 1 := by simp [lamTwoI, hv, hmv]
      change lamTwoI u v < max (lamTwoI u (M u)) (lamTwoI v (M v))
      rw [h0, h1]; exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    · simp only [A₀, A₁, Set.mem_preimage, Set.mem_ofPred_eq] at hu hmu hv
      have h0 : lamTwoI u v = 0 := by simp [lamTwoI, hv]
      have h1 : lamTwoI u (M u) = 1 := by simp [lamTwoI, hu, hmu]
      change lamTwoI u v < max (lamTwoI u (M u)) (lamTwoI v (M v))
      rw [h0, h1]; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdisj : Disjoint (A₀ ×ˢ S) (S ×ˢ A₀) :=
    Set.disjoint_left.mpr fun _ ⟨hu0, _⟩ ⟨⟨hu1, _⟩, _⟩ ↦ hu1 hu0
  rw [graphonCriticalMeasure_def]
  have hm := measureReal_mono (μ := volume.prod volume) hCritSub
    (measure_ne_top (volume.prod volume) _)
  rw [measureReal_union hdisj (hSm.prod hA₀m),
    prod_measureReal_prod, prod_measureReal_prod, hA₀vol] at hm
  linarith

theorem graphonGammaPrimeBij_two : graphonGammaPrimeBij 2 = 1 / 4 :=
  (graphonGammaPrime_eq_of_witness (by norm_num) gammaPrime_two.le isGraphonLabeling_lamTwoI
    fun _ ↦ lamTwoI_critical_ge).1

theorem graphonGammaPrimeFixedFreeBij_two : graphonGammaPrimeFixedFreeBij 2 = 1 / 4 :=
  (graphonGammaPrime_eq_of_witness (by norm_num) gammaPrime_two.le isGraphonLabeling_lamTwoI
    fun _ ↦ lamTwoI_critical_ge).2.1

theorem graphonGammaPrimeInv_two : graphonGammaPrimeInv 2 = 1 / 4 :=
  (graphonGammaPrime_eq_of_witness (by norm_num) gammaPrime_two.le isGraphonLabeling_lamTwoI
    fun _ ↦ lamTwoI_critical_ge).2.2

private def clsThreeMap : Fin 8 → Fin 3 := ![0, 1, 1, 2, 2, 2, 2, 2]

private noncomputable def clsThreeI (u : I) : Fin 3 := clsThreeMap (cellFin 8 u)

private def pairLabelThreeI : Fin 3 → Fin 3 → ℕ
  | 2, 2 => 2
  | 1, 2 => 1
  | 2, 1 => 1
  | _, _ => 0

private noncomputable def lamThreeI (u v : I) : ℝ :=
  (pairLabelThreeI (clsThreeI u) (clsThreeI v) : ℝ)

private theorem isGraphonLabeling_lamThreeI : IsGraphonLabeling 3 lamThreeI :=
  isGraphonLabeling_of_step (ℓ := 3) (by decide) clsThreeI
    ((measurable_of_countable clsThreeMap).comp measurable_cellFin)
    pairLabelThreeI (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)

private theorem lamThreeI_critical_ge {M : I → I} (hM : MeasurePreserving M volume volume) :
    3 / 8 ≤ graphonCriticalMeasure lamThreeI M := by
  have hcls : Measurable clsThreeI := (measurable_of_countable clsThreeMap).comp measurable_cellFin
  have hvol : ∀ i : Fin 3, volume.real {u : I | clsThreeI u = i} =
      if i = 0 then 1 / 8 else if i = 1 then 1 / 4 else 5 / 8 := fun i ↦ by
    have hpre : {u : I | clsThreeI u = i} =
        cellFin 8 ⁻¹' ((Finset.univ.filter fun r : Fin 8 ↦ clsThreeMap r = i : Finset (Fin 8)) :
          Set (Fin 8)) := by
      ext u
      simp only [clsThreeI, Set.mem_preimage, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and, Set.mem_ofPred_eq]
    rw [hpre, volume_real_preimage_cellFin]
    have hc0 : (Finset.univ.filter fun r : Fin 8 ↦ clsThreeMap r = 0).card = 1 := by decide
    have hc1 : (Finset.univ.filter fun r : Fin 8 ↦ clsThreeMap r = 1).card = 2 := by decide
    have hc2 : (Finset.univ.filter fun r : Fin 8 ↦ clsThreeMap r = 2).card = 5 := by decide
    fin_cases i <;> simp [hc0, hc1, hc2]; norm_num
  have hcrit := graphonCriticalMeasure_step_eq_one_sub clsThreeI hcls pairLabelThreeI
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl) hM.measurable
  change graphonCriticalMeasure lamThreeI M = _ at hcrit
  let p := transMeas clsThreeI M
  have hnn : ∀ i j, 0 ≤ p i j := fun i j ↦ transMeas_nonneg _ _ _ _
  have hrow0 := transMeas_row_sum clsThreeI hcls hM.measurable 0
  have hrow1 := transMeas_row_sum clsThreeI hcls hM.measurable 1
  have hrow2 := transMeas_row_sum clsThreeI hcls hM.measurable 2
  have hcol0 := transMeas_col_sum clsThreeI hcls hM 0
  have hcol1 := transMeas_col_sum clsThreeI hcls hM 1
  rw [hvol 0] at hrow0 hcol0
  rw [hvol 1] at hrow1 hcol1
  rw [hvol 2] at hrow2
  simp only [Fin.sum_univ_three, Finset.sum_filter] at hrow0 hrow1 hrow2 hcol0 hcol1 hcrit
  norm_num [pairLabelThreeI] at hcrit hrow0 hrow1 hrow2 hcol0 hcol1
  let P := p 2 0; let Q := p 2 1; let R := p 1 2
  have hP0 : 0 ≤ P := hnn 2 0; have hQ0 : 0 ≤ Q := hnn 2 1; have hR0 : 0 ≤ R := hnn 1 2
  have hP8 : P ≤ 1 / 8 := by dsimp [P, p]; linarith [hnn 0 0, hnn 1 0]
  have hQ4 : Q ≤ 1 / 4 := by dsimp [Q, p]; linarith [hnn 0 1, hnn 1 1]
  have hRge : P + Q - 1 / 8 ≤ R := by dsimp [P, Q, R, p]; linarith [hnn 0 0, hnn 0 1]
  have hRle : R ≤ 1 / 4 := by dsimp [R, p]; linarith [hnn 1 0, hnn 1 1]
  have hu : transMeas clsThreeI M 1 0 + transMeas clsThreeI M 1 1 = 1 / 4 - R := by
    dsimp [R, p]; linarith
  have hexp : 5 / 8 - (1 - graphonCriticalMeasure lamThreeI M) =
      5 / 8 - (25 / 64 + 1 / 2 * (P + Q) + 1 / 4 * P + (3 / 8 - R) ^ 2) := by
    rw [hcrit, hrow0, hrow2, hu]
    dsimp [P, Q, R, p]
    ring
  rcases le_or_gt (P + Q) (1 / 8) with hle | hlt
  · have hsq : (3 / 8 - R) ^ 2 ≤ (3 / 8) ^ 2 := by nlinarith
    have hpos : 0 ≤ 1 / 2 * (1 / 8 - (P + Q)) + 1 / 4 * (1 / 8 - P) := by nlinarith
    linarith
  · have hsq : (3 / 8 - R) ^ 2 ≤ (1 / 2 - (P + Q)) ^ 2 := by nlinarith
    have hpos : 0 ≤ 1 / 4 * (1 / 8 - P) + (P + Q - 1 / 8) * (3 / 8 - (P + Q)) := by nlinarith
    linarith

theorem graphonGammaPrimeBij_three : graphonGammaPrimeBij 3 = 3 / 8 :=
  (graphonGammaPrime_eq_of_witness (by norm_num) gammaPrime_three.le isGraphonLabeling_lamThreeI
    fun _ ↦ lamThreeI_critical_ge).1

theorem graphonGammaPrimeFixedFreeBij_three : graphonGammaPrimeFixedFreeBij 3 = 3 / 8 :=
  (graphonGammaPrime_eq_of_witness (by norm_num) gammaPrime_three.le isGraphonLabeling_lamThreeI
    fun _ ↦ lamThreeI_critical_ge).2.1

theorem graphonGammaPrimeInv_three : graphonGammaPrimeInv 3 = 3 / 8 :=
  (graphonGammaPrime_eq_of_witness (by norm_num) gammaPrime_three.le isGraphonLabeling_lamThreeI
    fun _ ↦ lamThreeI_critical_ge).2.2

/-- The canonical minimum graphon `W(u, v) = min u v` on `unitInterval`. -/
noncomputable def minGraphon : Graphon I volume where
  toFun u v := min (u : ℝ) (v : ℝ)
  symm' _ _ := min_comm _ _
  meas' := (measurable_subtype_coe.comp measurable_fst).min
    (measurable_subtype_coe.comp measurable_snd)
  bdd' := ⟨1, fun u v ↦ abs_le.mpr
    ⟨by linarith [u.2.1, v.2.1, le_min u.2.1 v.2.1],
      by linarith [u.2.2, min_le_left (u : ℝ) (v : ℝ)]⟩⟩
  mem01' u v := ⟨le_min u.2.1 v.2.1, (min_le_left _ _).trans u.2.2⟩

@[simp]
theorem minGraphon_apply (u v : I) : minGraphon u v = min (u : ℝ) (v : ℝ) := by rfl

private theorem minGraphon_critical_ge {M : I → I} (hM : MeasurePreserving M volume volume) :
    1 / 2 ≤ graphonCriticalMeasure ⇑minGraphon M := by
  let L : I → ℝ := fun u ↦ min (u : ℝ) (M u : ℝ)
  have hLmeas : Measurable L :=
    measurable_subtype_coe.min (measurable_subtype_coe.comp hM.measurable)
  let C₁ : Set (I × I) := {p : I × I | (p.2 : ℝ) < L p.1}
  let C₂ : Set (I × I) := {p : I × I | (p.1 : ℝ) < L p.2}
  have hC₁m : MeasurableSet C₁ :=
    measurableSet_lt (measurable_subtype_coe.comp measurable_snd) (hLmeas.comp measurable_fst)
  have hC₂m : MeasurableSet C₂ :=
    measurableSet_lt (measurable_subtype_coe.comp measurable_fst) (hLmeas.comp measurable_snd)
  have hdisj : Disjoint C₁ C₂ := Set.disjoint_left.mpr fun ⟨u, v⟩ h1 h2 ↦
    by linarith [lt_of_lt_of_le h1 (min_le_left (u : ℝ) (M u : ℝ)),
      lt_of_lt_of_le h2 (min_le_left (v : ℝ) (M v : ℝ))]
  have hsub : C₁ ∪ C₂ ⊆ {p : I × I | minGraphon p.1 p.2 <
      max (minGraphon p.1 (M p.1)) (minGraphon p.2 (M p.2))} := by
    rintro ⟨u, v⟩ (h1 | h2)
    · dsimp only [C₁, L, Set.mem_ofPred_eq] at h1
      simp only [Set.mem_ofPred_eq, minGraphon_apply]
      exact (min_le_right (u : ℝ) (v : ℝ)).trans_lt (h1.trans_le (le_max_left _ _))
    · dsimp only [C₂, L, Set.mem_ofPred_eq] at h2
      simp only [Set.mem_ofPred_eq, minGraphon_apply]
      exact (min_le_left (u : ℝ) (v : ℝ)).trans_lt (h2.trans_le (le_max_right _ _))
  have hC₂eq : (volume.prod volume).real C₂ = (volume.prod volume).real C₁ := by
    have hpre : Prod.swap ⁻¹' C₁ = C₂ := by ext ⟨u, v⟩; rfl
    rw [← hpre, (Measure.measurePreserving_swap (μ := volume) (ν := volume)).measureReal_preimage
      hC₁m.nullMeasurableSet]
  have hC₁_swap : (volume.prod volume).real C₁ =
      ∫ t : I, volume.real {u : I | (t : ℝ) < L u} ∂volume := by
    rw [← mul_one ((volume.prod volume).real C₁), ← smul_eq_mul, ← integral_indicator_const _ hC₁m,
      integral_prod_symm _ ((integrable_const (1 : ℝ)).indicator hC₁m)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    have hpre_eq : (fun u : I ↦ (u, t)) ⁻¹' C₁ = {u : I | (t : ℝ) < L u} := rfl
    change ∫ u : I, ((fun u : I ↦ (u, t)) ⁻¹' C₁).indicator (fun _ ↦ (1 : ℝ)) u ∂volume =
      volume.real {u : I | (t : ℝ) < L u}
    rw [hpre_eq, integral_indicator_const _ (measurableSet_lt measurable_const hLmeas),
      smul_eq_mul, mul_one]
  have hslice_ge : ∀ t : I, max (0 : ℝ) (1 - 2 * (t : ℝ)) ≤
      volume.real {u : I | (t : ℝ) < L u} := fun t ↦ by
    refine max_le measureReal_nonneg ?_
    have hcomp : ({u : I | (t : ℝ) < L u})ᶜ ⊆ Set.Iic t ∪ M ⁻¹' Set.Iic t := fun u hu ↦ by
      change ¬ ((t : ℝ) < min (u : ℝ) (M u : ℝ)) at hu
      rw [not_lt, min_le_iff] at hu; exact hu
    have hle := (measureReal_mono (μ := volume) hcomp (measure_ne_top volume _)).trans
      (measureReal_union_le _ _)
    have hIic : volume.real (Set.Iic t) = (t : ℝ) := by
      rw [measureReal_def, _root_.unitInterval.volume_Iic, ENNReal.toReal_ofReal t.2.1]
    rw [hM.measureReal_preimage measurableSet_Iic.nullMeasurableSet, hIic] at hle
    have hsum := measureReal_add_compl_ge (μ := volume) {u : I | (t : ℝ) < L u}
    linarith
  have hslice_int : Integrable (fun t : I ↦ volume.real {u : I | (t : ℝ) < L u}) volume :=
    Integrable.of_bound
      ((_root_.measurable_measure_prodMk_right hC₁m).ennreal_toReal.aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hcont : Continuous (fun t : I ↦ max (0 : ℝ) (1 - 2 * (t : ℝ))) := by fun_prop
  have hlow_int : Integrable (fun t : I ↦ max (0 : ℝ) (1 - 2 * (t : ℝ))) volume :=
    integrableOn_univ.mp (hcont.continuousOn.integrableOn_compact isCompact_univ)
  have h14 : (1 / 4 : ℝ) = ∫ t : I, max (0 : ℝ) (1 - 2 * (t : ℝ)) ∂volume := by
    rw [← TauCeti.intervalIntegral_eq_integral_unitInterval (fun x : ℝ ↦ max 0 (1 - 2 * x))]
    have hcontR : Continuous (fun t : ℝ ↦ max 0 (1 - 2 * t)) := by fun_prop
    have hInt : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ max 0 (1 - 2 * t)) volume a b :=
      fun a b ↦ hcontR.intervalIntegrable a b
    rw [← intervalIntegral.integral_add_adjacent_intervals (hInt 0 (1 / 2)) (hInt (1 / 2) 1),
      intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        (fun t ht ↦ max_eq_right (by linarith [ht.2])),
      intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
        (fun t ht ↦ max_eq_left (by linarith [ht.1])),
      intervalIntegral.integral_zero, add_zero]
    have hsym : ∫ x in (0 : ℝ)..1 / 2, (1 - 2 * (1 / 2 - x)) =
        ∫ x in (0 : ℝ)..1 / 2, (1 - 2 * x) := by
      simpa [sub_self, sub_zero] using
        intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ 1 - 2 * x) (1 / 2)
          (a := 0) (b := 1 / 2)
    have hadd := intervalIntegral.integral_add (μ := volume)
      ((by fun_prop : Continuous fun x : ℝ ↦ 1 - 2 * x).intervalIntegrable (μ := volume) 0
        (1 / 2))
      ((by fun_prop : Continuous fun x : ℝ ↦ 1 - 2 * (1 / 2 - x)).intervalIntegrable
        (μ := volume) 0 (1 / 2))
    have hconst : (∫ x in (0 : ℝ)..1 / 2, ((1 - 2 * x) + (1 - 2 * (1 / 2 - x)))) = 1 / 2 := by
      rw [show (fun x : ℝ ↦ (1 - 2 * x) + (1 - 2 * (1 / 2 - x))) = fun _ ↦ (1 : ℝ) by ext; ring,
        intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    linarith
  have hC₁ge : 1 / 4 ≤ (volume.prod volume).real C₁ := by
    rw [hC₁_swap, h14]; exact integral_mono hlow_int hslice_int hslice_ge
  rw [graphonCriticalMeasure_def]
  have hm := measureReal_mono (μ := volume.prod volume) hsub
    (measure_ne_top (volume.prod volume) _)
  rw [measureReal_union hdisj hC₂m, hC₂eq] at hm
  linarith

theorem graphonGammaPrimeBij_top : graphonGammaPrimeBij ⊤ = 1 / 2 :=
  (graphonGammaPrime_eq_of_witness le_top prop_linfty_gammaPrime.le
    (isGraphonLabeling_top_of_graphon minGraphon) fun _ ↦ minGraphon_critical_ge).1

theorem graphonGammaPrimeFixedFreeBij_top : graphonGammaPrimeFixedFreeBij ⊤ = 1 / 2 :=
  (graphonGammaPrime_eq_of_witness le_top prop_linfty_gammaPrime.le
    (isGraphonLabeling_top_of_graphon minGraphon) fun _ ↦ minGraphon_critical_ge).2.1

theorem graphonGammaPrimeInv_top : graphonGammaPrimeInv ⊤ = 1 / 2 :=
  (graphonGammaPrime_eq_of_witness le_top prop_linfty_gammaPrime.le
    (isGraphonLabeling_top_of_graphon minGraphon) fun _ ↦ minGraphon_critical_ge).2.2

/-! ### Diagonal Degeneracy Under Unconstrained Measure-Preserving Bijections -/

/-- Modify a symmetric labeling by setting its diagonal `u = v` to `0`. -/
noncomputable def lamDiagZero (lam : I → I → ℝ) (u v : I) : ℝ :=
  if u = v then 0 else lam u v

theorem lamDiagZero_def (lam : I → I → ℝ) :
    lamDiagZero lam = fun u v ↦ if u = v then 0 else lam u v := by rfl

@[simp]
theorem lamDiagZero_apply (lam : I → I → ℝ) (u v : I) :
    lamDiagZero lam u v = if u = v then 0 else lam u v := by rfl

theorem isGraphonLabeling_lamDiagZero {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) {lam : I → I → ℝ}
    (hlam : IsGraphonLabeling ℓ lam) : IsGraphonLabeling ℓ (lamDiagZero lam) := by
  classical
  rw [isGraphonLabeling_iff]
  refine ⟨fun u v ↦ ?_, ?_, fun u v ↦ ?_⟩
  · by_cases h : u = v <;> simp [lamDiagZero_apply, h, eq_comm, isGraphonLabeling_symm hlam]
  · exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd) measurable_const
      (isGraphonLabeling_measurable hlam)
  · by_cases htop : ℓ = ⊤
    · subst htop; simp only [↓reduceIte, lamDiagZero_apply]; split_ifs
      · exact ⟨le_rfl, zero_le_one⟩
      · exact isGraphonLabeling_mem_Icc_of_top hlam u v
    · simp only [htop, ↓reduceIte, lamDiagZero_apply]; split_ifs
      · exact ⟨0, lt_of_lt_of_le (by simp) hℓ, Nat.cast_zero.symm⟩
      · exact isGraphonLabeling_exists_nat_of_ne_top htop hlam u v

theorem lamDiagZero_ae_eq (lam : I → I → ℝ) :
    Function.uncurry (lamDiagZero lam) =ᵐ[volume.prod volume] Function.uncurry lam := by
  have hdiag : (volume.prod volume) (Set.diagonal I) = 0 := by
    have hdiagM : MeasurableSet (Set.diagonal I) :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have h0 : (volume.prod volume).real (Set.diagonal I) = 0 := by
      rw [← mul_one ((volume.prod volume).real (Set.diagonal I)), ← smul_eq_mul,
        ← integral_indicator_const _ hdiagM,
        integral_prod _ ((integrable_const (1 : ℝ)).indicator hdiagM)]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      change ∫ v : I, (Prod.mk u ⁻¹' Set.diagonal I).indicator (fun _ ↦ (1 : ℝ)) v ∂volume = 0
      rw [show Prod.mk u ⁻¹' Set.diagonal I = {u} by ext v; simp [eq_comm],
        integral_indicator_const _ (measurableSet_singleton u), smul_eq_mul, mul_one,
        measureReal_def, (Set.finite_singleton u).measure_zero volume, ENNReal.toReal_zero]
    rwa [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)] at h0
  filter_upwards [compl_mem_ae_iff.mpr hdiag] with ⟨u, v⟩ huv
  simp [lamDiagZero_apply, show u ≠ v from huv]

private theorem graphonCriticalMeasure_id_eq_zero {lam : I → I → ℝ} (hnn : ∀ u v, 0 ≤ lam u v)
    (hdiag : ∀ x, lam x x = 0) : graphonCriticalMeasure lam id = 0 := by
  rw [graphonCriticalMeasure_def]
  have hempty : {p : I × I | lam p.1 p.2 < max (lam p.1 (id p.1)) (lam p.2 (id p.2))} = ∅ := by
    ext ⟨u, v⟩; simp [hdiag u, hdiag v, hnn u v]
  rw [hempty, measureReal_empty]

private theorem graphonMinCritBij_id_eq_zero {lam : I → I → ℝ} (hnn : ∀ u v, 0 ≤ lam u v)
    (hdiag : ∀ x, lam x x = 0) : graphonMinCritBij lam = 0 := by
  rw [graphonMinCritBij_def]
  exact le_antisymm
    (csInf_le_of_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact graphonCriticalMeasure_nonneg _ _⟩
      ⟨id, isMPBij_id, rfl⟩ (graphonCriticalMeasure_id_eq_zero hnn hdiag).le)
    (le_csInf ⟨graphonCriticalMeasure lam id, id, isMPBij_id, rfl⟩
      (by rintro _ ⟨_, _, rfl⟩; exact graphonCriticalMeasure_nonneg _ _))

theorem graphonCriticalMeasure_lamDiagZero_id {lam : I → I → ℝ} (hnn : ∀ u v, 0 ≤ lam u v) :
    graphonCriticalMeasure (lamDiagZero lam) id = 0 :=
  graphonCriticalMeasure_id_eq_zero
    (fun u v ↦ by dsimp [lamDiagZero]; split_ifs; exacts [le_rfl, hnn u v])
    (fun x ↦ by simp)

theorem graphonMinCritBij_lamDiagZero {lam : I → I → ℝ} (hnn : ∀ u v, 0 ≤ lam u v) :
    graphonMinCritBij (lamDiagZero lam) = 0 :=
  graphonMinCritBij_id_eq_zero
    (fun u v ↦ by dsimp [lamDiagZero]; split_ifs; exacts [le_rfl, hnn u v])
    (fun x ↦ by simp)

theorem graphonCriticalMeasure_lamDiagZero_of_fixedFree (lam : I → I → ℝ) {M : I → I}
    (hff : ∀ x : I, M x ≠ x) :
    graphonCriticalMeasure (lamDiagZero lam) M = graphonCriticalMeasure lam M := by
  have hae : {p : I × I | lamDiagZero lam p.1 p.2 <
      max (lamDiagZero lam p.1 (M p.1)) (lamDiagZero lam p.2 (M p.2))} =ᵐ[volume.prod volume]
      {p : I × I | lam p.1 p.2 < max (lam p.1 (M p.1)) (lam p.2 (M p.2))} := by
    filter_upwards [lamDiagZero_ae_eq lam] with ⟨u, v⟩ huv
    change lamDiagZero lam u v = lam u v at huv
    simp only [huv, lamDiagZero_apply, (hff u).symm, (hff v).symm, ↓reduceIte]
  rw [graphonCriticalMeasure_def, graphonCriticalMeasure_def, measureReal_congr hae]

theorem graphonMinCritFixedFreeBij_lamDiagZero (lam : I → I → ℝ) :
    graphonMinCritFixedFreeBij (lamDiagZero lam) = graphonMinCritFixedFreeBij lam := by
  rw [graphonMinCritFixedFreeBij_def, graphonMinCritFixedFreeBij_def]; congr 1
  ext x; constructor <;> rintro ⟨M, hM, rfl⟩
  · exact ⟨M, hM, (graphonCriticalMeasure_lamDiagZero_of_fixedFree lam (ff_of_ff hM)).symm⟩
  · exact ⟨M, hM, graphonCriticalMeasure_lamDiagZero_of_fixedFree lam (ff_of_ff hM)⟩

theorem graphonMinCritInv_lamDiagZero (lam : I → I → ℝ) :
    graphonMinCritInv (lamDiagZero lam) = graphonMinCritInv lam := by
  rw [graphonMinCritInv_def, graphonMinCritInv_def]; congr 1
  ext x; constructor <;> rintro ⟨M, hM, rfl⟩
  · exact ⟨M, hM, (graphonCriticalMeasure_lamDiagZero_of_fixedFree lam
      (ff_of_ff (ff_of_inv hM))).symm⟩
  · exact ⟨M, hM, graphonCriticalMeasure_lamDiagZero_of_fixedFree lam (ff_of_ff (ff_of_inv hM))⟩

/-- Over loopless graphon labelings (`∀ x, lam x x = 0`), unrestricted `IsMPBij` collapses to `0`.
-/
theorem graphonGammaPrimeBij_loopless_eq_zero {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) :
    sSup (graphonMinCritBij '' {lam : I → I → ℝ | IsGraphonLabeling ℓ lam ∧ ∀ x, lam x x = 0}) =
      0 := by
  have hcrit0 : ∀ lam : I → I → ℝ, IsGraphonLabeling ℓ lam → (∀ x, lam x x = 0) →
      graphonMinCritBij lam = 0 := fun lam hlam hdiag ↦
    graphonMinCritBij_id_eq_zero (fun u v ↦ by
      by_cases htop : ℓ = ⊤
      · subst htop; exact (isGraphonLabeling_mem_Icc_of_top hlam u v).1
      · obtain ⟨k, _, hk⟩ := isGraphonLabeling_exists_nat_of_ne_top htop hlam u v
        rw [hk]; exact Nat.cast_nonneg k) hdiag
  refine le_antisymm (csSup_le ⟨_, _, ⟨isGraphonLabeling_zero hℓ, fun _ ↦ rfl⟩, rfl⟩ ?_) ?_
  · rintro _ ⟨lam, ⟨hlam, hdiag⟩, rfl⟩; exact (hcrit0 lam hlam hdiag).le
  · refine le_csSup ⟨0, ?_⟩ ⟨_, ⟨isGraphonLabeling_zero hℓ, fun _ ↦ rfl⟩,
      hcrit0 _ (isGraphonLabeling_zero hℓ) (fun _ ↦ rfl)⟩
    rintro _ ⟨lam, ⟨hlam, hdiag⟩, rfl⟩; exact (hcrit0 lam hlam hdiag).le

/-- Changing a 2-label step function only on the null diagonal leaves `graphonMinCritInv` invariant
while collapsing `graphonMinCritBij` from `≥ 1 / 4` to `0`. -/
theorem diagonal_ae_noninvariance_example :
    ∃ lam : I → I → ℝ, IsGraphonLabeling 2 lam ∧ IsGraphonLabeling 2 (lamDiagZero lam) ∧
      Function.uncurry (lamDiagZero lam) =ᵐ[volume.prod volume] Function.uncurry lam ∧
      graphonMinCritInv (lamDiagZero lam) = graphonMinCritInv lam ∧
      1 / 4 ≤ graphonMinCritBij lam ∧ graphonMinCritBij (lamDiagZero lam) = 0 := by
  have hnn : ∀ u v, 0 ≤ lamTwoI u v := fun u v ↦ by dsimp [lamTwoI]; split_ifs <;> norm_num
  refine ⟨lamTwoI, isGraphonLabeling_lamTwoI, isGraphonLabeling_lamDiagZero (by norm_num)
    isGraphonLabeling_lamTwoI, lamDiagZero_ae_eq lamTwoI, graphonMinCritInv_lamDiagZero lamTwoI,
    ?_, graphonMinCritBij_lamDiagZero hnn⟩
  rw [graphonMinCritBij_def]; obtain ⟨M₀, hM₀⟩ := exists_isMPInvolution
  refine le_csInf ⟨_, M₀, mpBij_of_inv hM₀, rfl⟩ ?_
  rintro _ ⟨M, hM, rfl⟩; exact lamTwoI_critical_ge (mp_of_bij hM)

/-! ### `W4` and `W3` Fixed-Labeling Separations (`2 / 9 < 5 / 18` and `11 / 36 < 1 / 3`) -/

private theorem transMeas_liftPermBij {K k : ℕ} [NeZero K] (clsK : Fin K → Fin k)
    (pi : Equiv.Perm (Fin K)) (i j : Fin k) :
    transMeas (fun u ↦ clsK (cellFin K u)) (liftPermBij K pi) i j =
      (((Finset.univ.filter fun r : Fin K ↦ clsK r = i ∧ clsK (pi r) = j).card : ℕ) : ℝ) /
        (K : ℝ) := by
  let C : Finset (Fin K) := Finset.univ.filter fun r : Fin K ↦ clsK r = i ∧ clsK (pi r) = j
  have hae : {u : I | clsK (cellFin K u) = i ∧ clsK (cellFin K (liftPermBij K pi u)) = j} =ᵐ[volume]
      cellFin K ⁻¹' (C : Set (Fin K)) := by
    filter_upwards [liftPermBij_ae_cellFin pi] with u hu
    simp only [Set.mem_preimage, Finset.mem_coe, C, Finset.mem_filter, Finset.mem_univ,
      true_and, hu]
  rw [transMeas, measureReal_congr hae, volume_real_preimage_cellFin]

/-- Four-label step graphon on equal thirds `[0, 1/3), [1/3, 2/3), [2/3, 1]` with symmetric
matrix `[[3, 0, 1], [0, 3, 2], [1, 2, 3]]`. -/
noncomputable def W4 (u v : I) : ℝ :=
  ((![![3, 0, 1], ![0, 3, 2], ![1, 2, 3]] (cellFin 3 u) (cellFin 3 v) : ℕ) : ℝ)

theorem W4_def : W4 = fun u v ↦
    ((![![3, 0, 1], ![0, 3, 2], ![1, 2, 3]] (cellFin 3 u) (cellFin 3 v) : ℕ) : ℝ) := by rfl

@[simp]
theorem W4_apply (u v : I) : W4 u v =
    ((![![3, 0, 1], ![0, 3, 2], ![1, 2, 3]] (cellFin 3 u) (cellFin 3 v) : ℕ) : ℝ) := by rfl

theorem isGraphonLabeling_W4 : IsGraphonLabeling 4 W4 :=
  isGraphonLabeling_of_step (ℓ := 4) (by decide) (cellFin 3) measurable_cellFin
    ![![3, 0, 1], ![0, 3, 2], ![1, 2, 3]]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)

private def rot3Perm : Equiv.Perm (Fin 3) :=
  ⟨![1, 2, 0], ![2, 0, 1], fun r ↦ by fin_cases r <;> rfl, fun r ↦ by fin_cases r <;> rfl⟩

/-- Fixed-point-free measure-preserving bijection shifting by `+1 / 3 (mod 1)` a.e. and by
`z ↦ z + 1` on `ℚ ∩ I`. -/
noncomputable def rotThird : I → I := liftPermBij 3 rot3Perm

theorem isFixedFreeMPBij_rotThird : IsFixedFreeMPBij rotThird :=
  isFixedFreeMPBij_liftPermBij rot3Perm (fun r ↦ by fin_cases r <;> decide)

theorem exists_fixedFreeBij_W4_critical_eq :
    ∃ M : I → I, IsFixedFreeMPBij M ∧ graphonCriticalMeasure W4 M = 2 / 9 := by
  refine ⟨rotThird, isFixedFreeMPBij_rotThird, ?_⟩
  have hcrit := graphonCriticalMeasure_step_eq_one_sub (cellFin 3) measurable_cellFin
    ![![3, 0, 1], ![0, 3, 2], ![1, 2, 3]]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (mp_of_ff isFixedFreeMPBij_rotThird).measurable
  change graphonCriticalMeasure W4 rotThird = _ at hcrit
  have hp := transMeas_liftPermBij (id : Fin 3 → Fin 3) rot3Perm
  simp only [id_eq] at hp
  change ∀ i j, transMeas (cellFin 3) rotThird i j = _ at hp
  have hpv : ∀ i j : Fin 3, transMeas (cellFin 3) rotThird i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 / 3 else 0 :=
    fun i j ↦ by
      rw [hp i j]
      have hc : (Finset.univ.filter fun r : Fin 3 ↦ r = i ∧ rot3Perm r = j).card =
          if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0 := by
        fin_cases i <;> fin_cases j <;> decide
      rw [hc]; split_ifs <;> norm_num
  simp only [hpv, Fin.sum_univ_three, Finset.sum_filter] at hcrit
  simp only [Fin.reduceEq, and_true, and_false, or_self, or_false,
    false_or, ite_true, ite_false] at hcrit
  norm_num at hcrit; exact hcrit

theorem W4_involution_critical_ge {M : I → I} (hM : MeasurePreserving M volume volume)
    (hinv : ∀ᵐ x ∂volume, M (M x) = x) : 5 / 18 ≤ graphonCriticalMeasure W4 M := by
  have hvol : ∀ i : Fin 3, volume.real {u : I | cellFin 3 u = i} = 1 / 3 := fun i ↦ by
    rw [show {u : I | cellFin 3 u = i} = cellFin 3 ⁻¹' (({i} : Finset (Fin 3)) : Set (Fin 3))
      by ext u; simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_singleton,
        Set.mem_ofPred_eq], volume_real_preimage_cellFin]
    norm_num
  have hcrit := graphonCriticalMeasure_step_eq_one_sub (cellFin 3) measurable_cellFin
    ![![3, 0, 1], ![0, 3, 2], ![1, 2, 3]]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl) hM.measurable
  change graphonCriticalMeasure W4 M = _ at hcrit
  have hsym : ∀ i j, transMeas (cellFin 3) M i j = transMeas (cellFin 3) M j i :=
    fun i j ↦ transMeas_symm (cellFin 3) measurable_cellFin hM hinv i j
  let p := transMeas (cellFin 3) M
  have hnn : ∀ i j, 0 ≤ p i j := fun i j ↦ transMeas_nonneg _ _ _ _
  have hr0 := transMeas_row_sum (cellFin 3) measurable_cellFin hM.measurable 0
  have hr1 := transMeas_row_sum (cellFin 3) measurable_cellFin hM.measurable 1
  have hr2 := transMeas_row_sum (cellFin 3) measurable_cellFin hM.measurable 2
  rw [hvol] at hr0 hr1 hr2
  simp only [Fin.sum_univ_three, Finset.sum_filter] at hr0 hr1 hr2 hcrit
  norm_num at hcrit
  rw [hsym 1 0] at hr1 hcrit
  rw [hsym 2 0, hsym 2 1] at hr2 hcrit
  let x := p 0 1; let y := p 0 2; let z := p 1 2
  let a := 1 / 3 - x - y; let b := 1 / 3 - x - z; let c := 1 / 3 - y - z; let s := b + c
  have ha0 : 0 ≤ a := by dsimp [a, x, y, p]; linarith [hnn 0 0]
  have hs0 : 0 ≤ s := by dsimp [s, b, c, x, y, z, p]; linarith [hnn 1 1, hnn 2 2]
  have hax : a ≤ 1 / 3 := by dsimp [a, x, y, p]; linarith [hnn 0 1, hnn 0 2]
  have hsle : s ≤ 2 / 3 := by dsimp [s, b, c, x, y, z, p]; linarith [hnn 0 1, hnn 0 2, hnn 1 2]
  have hid : 7 / 9 - 4 * (x ^ 2 + (x + y) * y + (x + z) * (y + z)) =
      a * (2 - 3 * a) + s * (4 / 3 - s) := by dsimp [a, s, b, c]; ring
  have hnonneg : 0 ≤ a * (2 - 3 * a) + s * (4 / 3 - s) := by nlinarith
  have hsum : 1 - graphonCriticalMeasure W4 M =
      1 / 3 + 2 * (x ^ 2 + (x + y) * y + (x + z) * (y + z)) := by
    rw [hcrit, hr0, hr1, hr2]; dsimp [x, y, z, p]; ring
  linarith

theorem W4_minCritInv_ge : 5 / 18 ≤ graphonMinCritInv W4 := by
  rw [graphonMinCritInv_def]; obtain ⟨M₀, hM₀⟩ := exists_isMPInvolution
  refine le_csInf ⟨_, M₀, hM₀, rfl⟩ ?_; rintro _ ⟨M, hM, rfl⟩
  exact W4_involution_critical_ge (mp_of_ff (ff_of_inv hM))
    (Filter.Eventually.of_forall (invol_of_inv hM))

/-- Strict separation on `W4` between fixed-free measure-preserving bijections (`≤ 2 / 9`) and
fixed-free measure-preserving involutions (`≥ 5 / 18`). -/
theorem remark6_W4_separation :
    sInf (graphonCriticalMeasure W4 '' {M : I → I | IsFixedFreeMPBij M}) ≤ 2 / 9 ∧
      5 / 18 ≤ sInf (graphonCriticalMeasure W4 '' {M : I → I | IsMPInvolution M}) := by
  obtain ⟨M, hM, hcrit⟩ := exists_fixedFreeBij_W4_critical_eq
  refine ⟨csInf_le_of_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact graphonCriticalMeasure_nonneg _ _⟩
    ⟨M, hM, rfl⟩ hcrit.le, ?_⟩
  simpa only [← graphonMinCritInv_def] using W4_minCritInv_ge

/-- Three-label step graphon on weights `(1/6, 1/3, 1/2)` with symmetric matrix
`[[2, 0, 2], [0, 0, 1], [2, 1, 2]]`. -/
noncomputable def W3 (u v : I) : ℝ :=
  ((![![2, 0, 2], ![0, 0, 1], ![2, 1, 2]] (![0, 1, 1, 2, 2, 2] (cellFin 6 u))
    (![0, 1, 1, 2, 2, 2] (cellFin 6 v)) : ℕ) : ℝ)

theorem W3_def : W3 = fun u v ↦
    ((![![2, 0, 2], ![0, 0, 1], ![2, 1, 2]] (![0, 1, 1, 2, 2, 2] (cellFin 6 u))
      (![0, 1, 1, 2, 2, 2] (cellFin 6 v)) : ℕ) : ℝ) := by rfl

@[simp]
theorem W3_apply (u v : I) : W3 u v =
    ((![![2, 0, 2], ![0, 0, 1], ![2, 1, 2]] (![0, 1, 1, 2, 2, 2] (cellFin 6 u))
      (![0, 1, 1, 2, 2, 2] (cellFin 6 v)) : ℕ) : ℝ) := by rfl

theorem isGraphonLabeling_W3 : IsGraphonLabeling 3 W3 :=
  isGraphonLabeling_of_step (ℓ := 3) (by decide) (fun u ↦ ![0, 1, 1, 2, 2, 2] (cellFin 6 u))
    ((measurable_of_countable _).comp measurable_cellFin) ![![2, 0, 2], ![0, 0, 1], ![2, 1, 2]]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide)

private def w3Perm : Equiv.Perm (Fin 6) :=
  ⟨![3, 0, 4, 1, 5, 2], ![1, 3, 5, 0, 2, 4],
    fun r ↦ by fin_cases r <;> rfl, fun r ↦ by fin_cases r <;> rfl⟩

/-- Fixed-point-free measure-preserving bijection on `unitInterval` inducing two 3-cycles on
equal sixths. -/
noncomputable def W3Shift : I → I := liftPermBij 6 w3Perm

theorem isFixedFreeMPBij_W3Shift : IsFixedFreeMPBij W3Shift :=
  isFixedFreeMPBij_liftPermBij w3Perm (fun r ↦ by fin_cases r <;> decide)

theorem exists_fixedFreeBij_W3_critical_eq :
    ∃ M : I → I, IsFixedFreeMPBij M ∧ graphonCriticalMeasure W3 M = 11 / 36 := by
  refine ⟨W3Shift, isFixedFreeMPBij_W3Shift, ?_⟩
  have hcls : Measurable (fun u ↦ (![0, 1, 1, 2, 2, 2] : Fin 6 → Fin 3) (cellFin 6 u)) :=
    (measurable_of_countable _).comp measurable_cellFin
  have hcrit := graphonCriticalMeasure_step_eq_one_sub _ hcls
    ![![2, 0, 2], ![0, 0, 1], ![2, 1, 2]]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (mp_of_ff isFixedFreeMPBij_W3Shift).measurable
  change graphonCriticalMeasure W3 W3Shift = _ at hcrit
  have hp := transMeas_liftPermBij (![0, 1, 1, 2, 2, 2] : Fin 6 → Fin 3) w3Perm
  change ∀ i j, transMeas (fun u ↦ ![0, 1, 1, 2, 2, 2] (cellFin 6 u)) W3Shift i j = _ at hp
  have hpv : ∀ i j : Fin 3,
      transMeas (fun u ↦ ![0, 1, 1, 2, 2, 2] (cellFin 6 u)) W3Shift i j =
        if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) then 1 / 6
        else if i = 2 ∧ j = 1 then 1 / 3 else 0 := fun i j ↦ by
    rw [hp i j]
    have hc : (Finset.univ.filter fun r : Fin 6 ↦
        (![0, 1, 1, 2, 2, 2] : Fin 6 → Fin 3) r = i ∧
        (![0, 1, 1, 2, 2, 2] : Fin 6 → Fin 3) (w3Perm r) = j).card =
        if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) then 1
        else if i = 2 ∧ j = 1 then 2 else 0 := by fin_cases i <;> fin_cases j <;> decide
    rw [hc]; split_ifs <;> norm_num
  simp only [hpv, Fin.sum_univ_three, Finset.sum_filter] at hcrit
  simp only [Fin.reduceEq, and_true, and_false, or_self, or_false,
    false_or, ite_true, ite_false] at hcrit
  norm_num at hcrit; exact hcrit

theorem W3_involution_critical_ge {M : I → I} (hM : MeasurePreserving M volume volume)
    (hinv : ∀ᵐ x ∂volume, M (M x) = x) : 1 / 3 ≤ graphonCriticalMeasure W3 M := by
  let clsW3 : I → Fin 3 := fun u ↦ ![0, 1, 1, 2, 2, 2] (cellFin 6 u)
  have hcls : Measurable clsW3 := (measurable_of_countable _).comp measurable_cellFin
  have hvol : ∀ i : Fin 3, volume.real {u : I | clsW3 u = i} =
      if i = 0 then 1 / 6 else if i = 1 then 1 / 3 else 1 / 2 := fun i ↦ by
    have hpre : {u : I | clsW3 u = i} = cellFin 6 ⁻¹'
        ((Finset.univ.filter fun r : Fin 6 ↦ (![0, 1, 1, 2, 2, 2] : Fin 6 → Fin 3) r = i :
          Finset (Fin 6)) : Set (Fin 6)) := by
      ext u
      simp only [clsW3, Set.mem_preimage, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and, Set.mem_ofPred_eq]
    rw [hpre, volume_real_preimage_cellFin]
    have hc0 : (Finset.univ.filter fun r : Fin 6 ↦
        (![0, 1, 1, 2, 2, 2] : Fin 6 → Fin 3) r = 0).card = 1 := by decide
    have hc1 : (Finset.univ.filter fun r : Fin 6 ↦
        (![0, 1, 1, 2, 2, 2] : Fin 6 → Fin 3) r = 1).card = 2 := by decide
    have hc2 : (Finset.univ.filter fun r : Fin 6 ↦
        (![0, 1, 1, 2, 2, 2] : Fin 6 → Fin 3) r = 2).card = 3 := by decide
    fin_cases i <;> simp [hc0, hc1, hc2] <;> norm_num
  have hcrit := graphonCriticalMeasure_step_eq_one_sub clsW3 hcls
    ![![2, 0, 2], ![0, 0, 1], ![2, 1, 2]]
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl) hM.measurable
  change graphonCriticalMeasure W3 M = _ at hcrit
  have hsym : ∀ i j, transMeas clsW3 M i j = transMeas clsW3 M j i :=
    fun i j ↦ transMeas_symm clsW3 hcls hM hinv i j
  let p := transMeas clsW3 M
  have hnn : ∀ i j, 0 ≤ p i j := fun i j ↦ transMeas_nonneg _ _ _ _
  have hr0 := transMeas_row_sum clsW3 hcls hM.measurable 0
  have hr1 := transMeas_row_sum clsW3 hcls hM.measurable 1
  have hr2 := transMeas_row_sum clsW3 hcls hM.measurable 2
  rw [hvol 0] at hr0; rw [hvol 1] at hr1; rw [hvol 2] at hr2
  simp only [Fin.sum_univ_three, Finset.sum_filter] at hr0 hr1 hr2 hcrit
  norm_num at hcrit hr0 hr1 hr2
  rw [hsym 1 0] at hr1 hcrit
  rw [hsym 2 0, hsym 2 1] at hr2 hcrit
  let x := p 0 1; let z := p 1 2
  have hx0 : 0 ≤ x := hnn 0 1; have hz0 : 0 ≤ z := hnn 1 2
  have hx16 : x ≤ 1 / 6 := by dsimp [x, p]; linarith [hnn 0 0, hnn 0 2]
  have hz13 : z ≤ 1 / 3 := by dsimp [z, p]; linarith [hnn 1 1]
  have h11 : transMeas clsW3 M 0 1 + transMeas clsW3 M 1 1 = 1 / 3 - z := by
    dsimp [z, p]; linarith
  have hid : 2 / 3 - (1 - graphonCriticalMeasure W3 M) = (1 / 3 - z) * (1 / 3 - 2 * x + z) := by
    rw [hcrit, hr0, hr1, hr2, h11]; dsimp [x, z, p]; ring
  have hpos : 0 ≤ (1 / 3 - z) * (1 / 3 - 2 * x + z) := by nlinarith
  linarith

theorem remark6_W3_separation :
    graphonMinCritFixedFreeBij W3 ≤ 11 / 36 ∧ 1 / 3 ≤ graphonMinCritInv W3 := by
  obtain ⟨M, hM, hcrit⟩ := exists_fixedFreeBij_W3_critical_eq
  refine ⟨?_, ?_⟩
  · rw [graphonMinCritFixedFreeBij_def]
    exact csInf_le_of_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact graphonCriticalMeasure_nonneg _ _⟩
      ⟨M, hM, rfl⟩ hcrit.le
  · rw [graphonMinCritInv_def]; obtain ⟨M₀, hM₀⟩ := exists_isMPInvolution
    refine le_csInf ⟨_, M₀, hM₀, rfl⟩ ?_; rintro _ ⟨M', hM', rfl⟩
    exact W3_involution_critical_ge (mp_of_ff (ff_of_inv hM'))
      (Filter.Eventually.of_forall (invol_of_inv hM'))

end Papers.arxiv_2310_06826
