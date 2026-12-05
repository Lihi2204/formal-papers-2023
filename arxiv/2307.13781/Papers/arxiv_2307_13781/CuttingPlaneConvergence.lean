module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arka Das, Ankur Sinha, Sachin Jayaswal, "An
   Exact Algorithm for Optimization Problems with Inverse S-shaped Function", arXiv:2307.13781,
   https://arxiv.org/abs/2307.13781. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13781.CompactAttainment

import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact

/-!
# Compact-Domain Minimizer Attainment for `Mod-S^c-Linear` and Cutting-Plane Convergence

Establishes compact-domain minimizer attainment for the outer-approximation MILP `Mod-S^c-Linear`,
existence of Kelley cutting-plane sequences, and asymptotic convergence of the primal-dual
cutting-plane gap `UB_C - LB_C → 0` (together with finite `ε`-stopping) for the cutting-plane
algorithm (`CuttingPlaneAlgo`, Appendix C) of Arka Das, Ankur Sinha, and Sachin Jayaswal, *An
Exact Algorithm for Optimization Problems with Inverse S-shaped Function* (`arXiv:2307.13781`),
under standard Lean axioms:

1. **Compact-domain attainment for `Mod-S^c-Linear`**:
   `InverseSProblem.exists_isModSCLinearOptimal_of_nonempty`,
   `InverseSProblem.exists_isModSCLinearOptimal`,
   `InverseSProblem.exists_isModSCLinearOptimal_of_uniform_bigM2`, and
   `InverseSProblem.exists_isModSCLinearOptimal_of_convex`.
2. **Existence of Kelley outer-approximation sequences**:
   `InverseSProblem.exists_isKelleySeq_modSCLinear`.
3. **Asymptotic convergence and finite `ε`-termination**:
   `InverseSProblem.cuttingPlane_gap_tendsto_zero` and
   `InverseSProblem.cuttingPlane_terminates_eps`.
-/

public section

namespace Papers.arxiv_2307_13781

open PaperLib
open scoped Matrix

variable {ιI ιJ ιM ιN : Type*}

/-! ### 1. Compact-domain minimizer attainment for `Mod-S^c-Linear` -/

section ModSCLinearAttainment

private noncomputable def extendOn (S_j : Finset ℝ) (f : {r : ℝ // r ∈ S_j} → ℝ) (r : ℝ) : ℝ :=
  @dite ℝ (r ∈ S_j) (Classical.propDecidable _) (fun hr ↦ f ⟨r, hr⟩) (fun _ ↦ 0)

private lemma extendOn_of_mem {S_j : Finset ℝ} (f : {r : ℝ // r ∈ S_j} → ℝ) {r : ℝ} (hr : r ∈ S_j) :
    extendOn S_j f r = f ⟨r, hr⟩ := by
  dsimp only [extendOn]
  split_ifs
  rfl

private noncomputable def betaBound (P : InverseSProblem ιI ιJ ιM ιN) (M2 : ιJ → ℝ) (j : ιJ) : ℝ :=
  if P.e j < P.K j then
    (|P.phiCap j (P.K j)| + |P.phiCap j (P.e j)| + 2 * max 0 (M2 j)) / (P.K j - P.e j)
  else 0

private lemma betaBound_nonneg (P : InverseSProblem ιI ιJ ιM ιN) (M2 : ιJ → ℝ) (j : ιJ) :
    0 ≤ betaBound P M2 j := by
  rw [betaBound]
  split_ifs with hlt
  · exact div_nonneg (by positivity) (sub_nonneg.mpr (le_of_lt hlt))
  · exact le_rfl

private noncomputable def alphaBound (P : InverseSProblem ιI ιJ ιM ιN) (M2 : ιJ → ℝ) (j : ιJ) :
    ℝ :=
  |P.phiCap j (P.e j)| + max 0 (M2 j) + betaBound P M2 j * |P.e j|

private abbrev ModSCLinearTuple (S : ιJ → Finset ℝ) (ιI ιJ ιN : Type*) :=
  (Matrix ιI ιJ ℝ × (ιN → ℤ) × (ιJ → ℝ)) ×
    (ιJ → ℝ) × (ιJ → ℝ) × (ιJ → ℝ) × (ιJ → ℝ) × (ιJ → ℝ) × (ιJ → ℝ) ×
    (ιJ → ℝ) × (ιJ → ℝ) ×
    (∀ j, {r : ℝ // r ∈ S j} → ℝ) × (∀ j, {r : ℝ // r ∈ S j} → ℝ) ×
    (∀ j, {r : ℝ // r ∈ S j} → ℝ)

private noncomputable def modSCLinearToTuple (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (q : ModSCLinearPoint ιI ιJ ιN) : ModSCLinearTuple S ιI ιJ ιN :=
  (q.toOrig, q.toModSC.l₀, q.toModSC.l₁, q.toModSC.w, q.toModSC.p, q.toModSC.ζ, q.s,
    (fun j ↦ if P.e j < P.K j then q.toModSC.α j
      else P.phiCap j (P.e j) + q.toModSC.γ j (P.e j)),
    (fun j ↦ if P.e j < P.K j then q.toModSC.β j else 0),
    (fun j r ↦ q.toModSC.γ j r.1),
    (fun j r ↦ q.toModSC.μ j r.1),
    (fun j r ↦ q.u j r.1))

private noncomputable def tupleToModSCLinear (S : ιJ → Finset ℝ)
    (t : ModSCLinearTuple S ιI ιJ ιN) : ModSCLinearPoint ιI ιJ ιN :=
  ⟨⟨t.1.1, t.1.2.1, t.1.2.2, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1,
      t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1,
      (fun j ↦ extendOn (S j) (t.2.2.2.2.2.2.2.2.2.1 j)),
      (fun j ↦ extendOn (S j) (t.2.2.2.2.2.2.2.2.2.2.1 j))⟩,
    (fun j ↦ extendOn (S j) (t.2.2.2.2.2.2.2.2.2.2.2 j)),
    t.2.2.2.2.2.2.1⟩

private noncomputable def modSCLinearBox (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 M2 : ιJ → ℝ) : Set (ModSCLinearTuple S ιI ιJ ιN) :=
  P.origFeasible ×ˢ
    (Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1) ×ˢ
    (Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1) ×ˢ
    (Set.univ.pi fun j ↦ Set.Icc (0 : ℝ) (max 0 (M0 j))) ×ˢ
    (Set.univ.pi fun j ↦ Set.Icc (0 : ℝ) (max 0 (M1 j))) ×ˢ
    (Set.univ.pi fun j ↦ Set.Icc (0 : ℝ) (M0 j)) ×ˢ
    (Set.univ.pi fun j ↦ Set.Icc (0 : ℝ) (M1 j)) ×ˢ
    (Set.univ.pi fun j ↦ Set.Icc (-alphaBound P M2 j) (alphaBound P M2 j)) ×ˢ
    (Set.univ.pi fun j ↦ Set.Icc (-betaBound P M2 j) (betaBound P M2 j)) ×ˢ
    (Set.univ.pi fun j ↦ Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) (max 0 (M2 j))) ×ˢ
    (Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1) ×ˢ
    (Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1)

private lemma isCompact_modSCLinearBox (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 M2 : ιJ → ℝ) (hCompact : IsCompact P.origFeasible) :
    IsCompact (modSCLinearBox P S M0 M1 M2) := by
  have h1 : ∀ (a b : ιJ → ℝ), IsCompact (Set.univ.pi fun j ↦ Set.Icc (a j) (b j)) :=
    fun _ _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have h2 : ∀ (a b : ℝ),
      IsCompact (Set.univ.pi fun j ↦ Set.univ.pi fun (_ : {r // r ∈ S j}) ↦ Set.Icc a b) :=
    fun _ _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hCompact.prod ((h1 _ _).prod ((h1 _ _).prod ((h1 _ _).prod ((h1 _ _).prod
    ((h1 _ _).prod ((h1 _ _).prod ((h1 _ _).prod ((h1 _ _).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        ((h2 0 1).prod (h2 0 1)))))))))))

private lemma bigMProdFeasible_var_le {M l v w : ℝ} (hl : Optimization.IsBinary l)
    (h : BigMProdFeasible M l v w) : v ≤ M := by
  have hw := (bigMProdFeasible_iff M l v w).mp h
  rcases (Optimization.isBinary_iff l).mp hl with rfl | rfl
  · rw [mul_zero] at hw; linarith [hw.1, hw.2.1, hw.2.2]
  · rw [mul_one] at hw; linarith [hw.2.1, hw.2.2]

private lemma bigMProdFeasible_out_mem_Icc {M l v w : ℝ} (hl : Optimization.IsBinary l)
    (h : BigMProdFeasible M l v w) : w ∈ Set.Icc 0 (max 0 M) := by
  have hw := (bigMProdFeasible_iff M l v w).mp h
  refine ⟨hw.1, ?_⟩
  rcases (Optimization.isBinary_iff l).mp hl with rfl | rfl
  · rw [mul_zero] at hw; exact hw.2.1.trans (le_max_left 0 M)
  · rw [mul_one] at hw; exact hw.2.1.trans (le_max_right 0 M)

private lemma isBinary_mem_Icc_zero_one {x : ℝ} (hx : Optimization.IsBinary x) :
    x ∈ Set.Icc 0 1 := by
  rcases (Optimization.isBinary_iff x).mp hx with h0 | h1
  · rw [h0]; exact ⟨le_rfl, zero_le_one⟩
  · rw [h1]; exact ⟨zero_le_one, le_rfl⟩

private lemma modSCLinearToTuple_mem_box (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S : ιJ → Finset ℝ} (hS : P.CoversBounds S)
    {M0 M1 M2 M3 : ιJ → ℝ} {H : ιJ → Set ℝ} {slope : ιJ → ℝ → ℝ}
    {q : ModSCLinearPoint ιI ιJ ιN}
    (hq : q ∈ P.modSCLinearFeasible S M0 M1 M2 M3 H slope) :
    modSCLinearToTuple P S q ∈ modSCLinearBox P S M0 M1 M2 := by
  have hS' := (P.coversBounds_iff S).mp hS
  have hmem := (P.mem_modSCLinearFeasible_iff S M0 M1 M2 M3 H slope).mp hq
  have hbase := (P.mem_modSCLinearBaseSet_iff S M0 M1 M2 M3).mp hmem.1
  have hbin := P.mem_binaryFeasible_iff.mp hbase.1
  have horig : q.toOrig ∈ P.origFeasible := by
    simpa only [ModSCLinearPoint.toBinary_toOrig] using hbin.1
  have hl0_bin : ∀ j, Optimization.IsBinary (q.toModSC.l₀ j) := fun j ↦ by
    simpa only [ModSCLinearPoint.toBinary_l₀] using (hbin.2.1 j).1
  have hl1_bin : ∀ j, Optimization.IsBinary (q.toModSC.l₁ j) := fun j ↦ by
    simpa only [ModSCLinearPoint.toBinary_l₁] using (hbin.2.1 j).2
  have hγ_bnd : ∀ j, ∀ r ∈ S j, q.toModSC.γ j r ∈ Set.Icc 0 (max 0 (M2 j)) := by
    intro j r hr
    have hcs := (isCompSlackLinearized_iff _ _ _ _ _ _).mp (hbase.2.2.2 j).2.2 r hr
    refine ⟨hcs.1, ?_⟩
    rcases (Optimization.isBinary_iff (q.u j r)).mp hcs.2.2.1 with h0 | h1
    · rw [h0, mul_zero] at hcs; exact hcs.2.2.2.1.trans (le_max_left 0 (M2 j))
    · rw [h1, mul_one] at hcs; exact hcs.2.2.2.1.trans (le_max_right 0 (M2 j))
  have hβ_bnd : ∀ j, (if P.e j < P.K j then q.toModSC.β j else 0) ∈
      Set.Icc (-betaBound P M2 j) (betaBound P M2 j) := by
    intro j
    split_ifs with hlt
    · apply abs_le.mp
      have h1 := (hbase.2.2.2 j).2.1 (P.e j) (hS' j).1
      have h2 := (hbase.2.2.2 j).2.1 (P.K j) (hS' j).2.1
      have hsub_eq : q.toModSC.β j * (P.K j - P.e j) =
          P.phiCap j (P.K j) - P.phiCap j (P.e j) +
            q.toModSC.γ j (P.K j) - q.toModSC.γ j (P.e j) := by linarith
      have hpos : 0 < P.K j - P.e j := sub_pos.mpr hlt
      have hγe := hγ_bnd j (P.e j) (hS' j).1
      have hγK := hγ_bnd j (P.K j) (hS' j).2.1
      have hβ_eq : q.toModSC.β j =
          (P.phiCap j (P.K j) - P.phiCap j (P.e j) +
            q.toModSC.γ j (P.K j) - q.toModSC.γ j (P.e j)) / (P.K j - P.e j) :=
        (eq_div_iff (ne_of_gt hpos)).mpr hsub_eq
      rw [hβ_eq, abs_div, abs_of_pos hpos, betaBound, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      gcongr
      have h1' : |P.phiCap j (P.K j) - P.phiCap j (P.e j)| ≤
          |P.phiCap j (P.K j)| + |P.phiCap j (P.e j)| := abs_sub _ _
      have h2' : |q.toModSC.γ j (P.K j)| ≤ max 0 (M2 j) :=
        abs_le.mpr ⟨by linarith [hγK.1, le_max_left (0 : ℝ) (M2 j)], hγK.2⟩
      have h3' : |q.toModSC.γ j (P.e j)| ≤ max 0 (M2 j) :=
        abs_le.mpr ⟨by linarith [hγe.1, le_max_left (0 : ℝ) (M2 j)], hγe.2⟩
      linarith [abs_sub (P.phiCap j (P.K j) - P.phiCap j (P.e j) + q.toModSC.γ j (P.K j))
        (q.toModSC.γ j (P.e j)),
        abs_add_le (P.phiCap j (P.K j) - P.phiCap j (P.e j)) (q.toModSC.γ j (P.K j))]
    · simp [betaBound, hlt]
  refine ⟨horig, fun j _ ↦ isBinary_mem_Icc_zero_one (hl0_bin j),
    fun j _ ↦ isBinary_mem_Icc_zero_one (hl1_bin j),
    fun j _ ↦ bigMProdFeasible_out_mem_Icc (hl0_bin j) (hbase.2.1 j).1,
    fun j _ ↦ bigMProdFeasible_out_mem_Icc (hl1_bin j) (hbase.2.1 j).2.1,
    fun j _ ↦ ?_, fun j _ ↦ ⟨(hbase.2.1 j).2.2,
      bigMProdFeasible_var_le (hl1_bin j) (hbase.2.1 j).2.1⟩,
    fun j _ ↦ ?_, fun j _ ↦ hβ_bnd j, fun j _ r _ ↦ hγ_bnd j r.1 r.2,
    fun j _ r _ ↦ ⟨((innerApproxFeasible_iff _ _ _).mp (hbase.2.2.2 j).1).1 r.1 r.2,
      innerApproxFeasible_le_one (hbase.2.2.2 j).1 r.1 r.2⟩,
    fun j _ r _ ↦ isBinary_mem_Icc_zero_one
      ((isCompSlackLinearized_iff _ _ _ _ _ _).mp (hbase.2.2.2 j).2.2 r.1 r.2).2.2.1⟩
  · refine ⟨?_, bigMProdFeasible_var_le (hl0_bin j) (hbase.2.1 j).1⟩
    have hnn : 0 ≤ innerApproxObj (P.phiCap j) (S j) (q.toModSC.μ j) := by
      rw [innerApproxObj_def]
      refine Finset.sum_nonneg fun r hr ↦
        mul_nonneg (((innerApproxFeasible_iff _ _ _).mp (hbase.2.2.2 j).1).1 r hr) ?_
      rw [P.phiCap_def]; exact (hφ j).concaveExt_nonneg ((hS' j).2.2 hr)
    exact hnn.trans (hbase.2.2.1 j)
  · dsimp only [modSCLinearToTuple]
    apply abs_le.mp
    have hγe := hγ_bnd j (P.e j) (hS' j).1
    have hγe_abs : |q.toModSC.γ j (P.e j)| ≤ max 0 (M2 j) :=
      abs_le.mpr ⟨by linarith [hγe.1, le_max_left (0 : ℝ) (M2 j)], hγe.2⟩
    dsimp only [alphaBound]
    split_ifs with hlt
    · have h1 := (hbase.2.2.2 j).2.1 (P.e j) (hS' j).1
      have hα_eq : q.toModSC.α j =
          P.phiCap j (P.e j) + q.toModSC.γ j (P.e j) - q.toModSC.β j * P.e j := by linarith
      have hβ_abs : |q.toModSC.β j| ≤ betaBound P M2 j := by
        have hb := Set.mem_Icc.mp (hβ_bnd j); simp only [hlt, ↓reduceIte] at hb; exact abs_le.mpr hb
      rw [hα_eq]
      have htri := (abs_sub (P.phiCap j (P.e j) +
        q.toModSC.γ j (P.e j)) (q.toModSC.β j * P.e j)).trans
        (add_le_add_left (abs_add_le (P.phiCap j (P.e j)) (q.toModSC.γ j (P.e j)))
          |q.toModSC.β j * P.e j|)
      rw [abs_mul] at htri
      nlinarith [abs_nonneg (P.e j)]
    · have h0 : 0 ≤ betaBound P M2 j * |P.e j| :=
        mul_nonneg (betaBound_nonneg P M2 j) (abs_nonneg _)
      linarith [abs_add_le (P.phiCap j (P.e j)) (q.toModSC.γ j (P.e j))]

private lemma tupleToModSCLinear_modSCLinearToTuple_mem (P : InverseSProblem ιI ιJ ιM ιN)
    {S : ιJ → Finset ℝ} (hS : P.CoversBounds S)
    {M0 M1 M2 M3 : ιJ → ℝ} {H : ιJ → Set ℝ} {slope : ιJ → ℝ → ℝ}
    {q : ModSCLinearPoint ιI ιJ ιN}
    (hq : q ∈ P.modSCLinearFeasible S M0 M1 M2 M3 H slope) :
    tupleToModSCLinear S (modSCLinearToTuple P S q) ∈
      P.modSCLinearFeasible S M0 M1 M2 M3 H slope := by
  have hS' := (P.coversBounds_iff S).mp hS
  have hmem := (P.mem_modSCLinearFeasible_iff S M0 M1 M2 M3 H slope).mp hq
  have hbase := (P.mem_modSCLinearBaseSet_iff S M0 M1 M2 M3).mp hmem.1
  let q' := tupleToModSCLinear S (modSCLinearToTuple P S q)
  have hbin_eq : q'.toBinary = q.toBinary := by
    rw [ModSCLinearPoint.toBinary_def, ModSCLinearPoint.toBinary_def,
      ModSCPoint.toBinary_def, ModSCPoint.toBinary_def]
    dsimp only [q', tupleToModSCLinear, modSCLinearToTuple]
    rw [ModSCLinearPoint.toOrig_def, ModSCPoint.toOrig_def]
  have hμ_eq : ∀ j, ∀ r ∈ S j, q'.toModSC.μ j r = q.toModSC.μ j r := fun j r hr ↦
    extendOn_of_mem _ hr
  have hγ_eq : ∀ j, ∀ r ∈ S j, q'.toModSC.γ j r = q.toModSC.γ j r := fun j r hr ↦
    extendOn_of_mem _ hr
  have hu_eq : ∀ j, ∀ r ∈ S j, q'.u j r = q.u j r := fun j r hr ↦
    extendOn_of_mem _ hr
  rw [P.mem_modSCLinearFeasible_iff]
  refine ⟨?_, ?_⟩
  swap
  · dsimp only [tupleToModSCLinear, modSCLinearToTuple]
    rw [ModSCLinearPoint.toOrig_def, ModSCPoint.toOrig_def]; exact hmem.2
  rw [P.mem_modSCLinearBaseSet_iff]
  refine ⟨hbin_eq ▸ hbase.1, hbase.2.1, fun j ↦ ?_, fun j ↦ ⟨?_, ?_, ?_⟩⟩
  · have hsum : innerApproxObj (P.phiCap j) (S j) (q'.toModSC.μ j) =
        innerApproxObj (P.phiCap j) (S j) (q.toModSC.μ j) := by
      rw [innerApproxObj_def, innerApproxObj_def]
      exact Finset.sum_congr rfl fun r hr ↦ by rw [hμ_eq j r hr]
    rw [hsum]; exact hbase.2.2.1 j
  · have hf := (innerApproxFeasible_iff _ _ _).mp (hbase.2.2.2 j).1
    rw [innerApproxFeasible_iff]
    refine ⟨fun r hr ↦ by rw [hμ_eq j r hr]; exact hf.1 r hr,
      (Finset.sum_congr rfl fun r hr ↦ hμ_eq j r hr).trans hf.2.1, ?_⟩
    dsimp only [tupleToModSCLinear, modSCLinearToTuple]
    rw [ModSCLinearPoint.toOrig_def, ModSCPoint.toOrig_def]; dsimp only
    exact (Finset.sum_congr rfl fun r hr ↦ by rw [extendOn_of_mem _ hr]).trans hf.2.2
  · intro r hr
    rw [hγ_eq j r hr]; dsimp [q', tupleToModSCLinear, modSCLinearToTuple]
    split_ifs with hlt
    · exact (hbase.2.2.2 j).2.1 r hr
    · have hr_Icc := (hS' j).2.2 hr
      have heK : P.e j = P.K j := le_antisymm ((hS' j).2.2 (hS' j).1).2 (not_lt.mp hlt)
      rw [le_antisymm (heK ▸ hr_Icc.2) hr_Icc.1]; ring
  · rw [isCompSlackLinearized_iff]; intro r hr
    rw [hγ_eq j r hr, hμ_eq j r hr, hu_eq j r hr]
    exact (isCompSlackLinearized_iff _ _ _ _ _ _).mp (hbase.2.2.2 j).2.2 r hr

private lemma continuous_finset_sum_real {α β : Type*} [TopologicalSpace α]
    (s : Finset β) {f : β → α → ℝ} (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x ↦ ∑ b ∈ s, f b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert b s hbs ih =>
    have heq : (fun x ↦ ∑ c ∈ insert b s, f c x) = fun x ↦ f b x + ∑ c ∈ s, f c x :=
      funext fun x ↦ Finset.sum_insert hbs
    rw [heq]
    exact (hf b (Finset.mem_insert_self b s)).add (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

private lemma isClosed_modSCLinearFeasible_subtype (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 M2 M3 : ιJ → ℝ) (H : ιJ → Set ℝ) (slope : ιJ → ℝ → ℝ) :
    IsClosed {t : modSCLinearBox P S M0 M1 M2 |
      tupleToModSCLinear S t.1 ∈ P.modSCLinearFeasible S M0 M1 M2 M3 H slope} := by
  let B := modSCLinearBox P S M0 M1 M2
  let zc : ιJ → B → ℝ := fun j t ↦ t.1.1.2.2 j
  let l0c : ιJ → B → ℝ := fun j t ↦ t.1.2.1 j
  let l1c : ιJ → B → ℝ := fun j t ↦ t.1.2.2.1 j
  let wc : ιJ → B → ℝ := fun j t ↦ t.1.2.2.2.1 j
  let pc : ιJ → B → ℝ := fun j t ↦ t.1.2.2.2.2.1 j
  let ζc : ιJ → B → ℝ := fun j t ↦ t.1.2.2.2.2.2.1 j
  let sc : ιJ → B → ℝ := fun j t ↦ t.1.2.2.2.2.2.2.1 j
  let αc : ιJ → B → ℝ := fun j t ↦ t.1.2.2.2.2.2.2.2.1 j
  let βc : ιJ → B → ℝ := fun j t ↦ t.1.2.2.2.2.2.2.2.2.1 j
  let γc : ∀ j, {r : ℝ // r ∈ S j} → B → ℝ := fun j r t ↦ t.1.2.2.2.2.2.2.2.2.2.1 j r
  let μc : ∀ j, {r : ℝ // r ∈ S j} → B → ℝ := fun j r t ↦ t.1.2.2.2.2.2.2.2.2.2.2.1 j r
  let uc : ∀ j, {r : ℝ // r ∈ S j} → B → ℝ := fun j r t ↦ t.1.2.2.2.2.2.2.2.2.2.2.2 j r
  have p1 : Continuous (fun t : B ↦ t.1.1) := continuous_fst.comp continuous_subtype_val
  have p2 : Continuous (fun t : B ↦ t.1.2) := continuous_snd.comp continuous_subtype_val
  have p2_2 : Continuous (fun t : B ↦ t.1.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp p2)
  have p2_5 : Continuous (fun t : B ↦ t.1.2.2.2.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp p2_2))
  have p2_8 : Continuous (fun t : B ↦ t.1.2.2.2.2.2.2.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp p2_5))
  have hz_cont : ∀ j, Continuous (zc j) := fun j ↦
    (continuous_apply j).comp (continuous_snd.comp (continuous_snd.comp p1))
  have hl0_cont : ∀ j, Continuous (l0c j) := fun j ↦
    (continuous_apply j).comp (continuous_fst.comp p2)
  have hl1_cont : ∀ j, Continuous (l1c j) := fun j ↦
    (continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp p2))
  have hw_cont : ∀ j, Continuous (wc j) := fun j ↦
    (continuous_apply j).comp (continuous_fst.comp p2_2)
  have hp_cont : ∀ j, Continuous (pc j) := fun j ↦
    (continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp p2_2))
  have hζ_cont : ∀ j, Continuous (ζc j) := fun j ↦
    (continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp p2_2)))
  have hs_cont : ∀ j, Continuous (sc j) := fun j ↦
    (continuous_apply j).comp (continuous_fst.comp p2_5)
  have hα_cont : ∀ j, Continuous (αc j) := fun j ↦
    (continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp p2_5))
  have hβ_cont : ∀ j, Continuous (βc j) := fun j ↦
    (continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp p2_5)))
  have hγ_cont : ∀ j r, Continuous (γc j r) := fun j r ↦
    (continuous_apply r).comp ((continuous_apply j).comp (continuous_fst.comp p2_8))
  have hμ_cont : ∀ j r, Continuous (μc j r) := fun j r ↦
    (continuous_apply r).comp ((continuous_apply j).comp
      (continuous_fst.comp (continuous_snd.comp p2_8)))
  have hu_cont : ∀ j r, Continuous (uc j r) := fun j r ↦
    (continuous_apply r).comp ((continuous_apply j).comp
      (continuous_snd.comp (continuous_snd.comp p2_8)))
  have hset : {t : B | tupleToModSCLinear S t.1 ∈ P.modSCLinearFeasible S M0 M1 M2 M3 H slope} =
      (⋂ j, (({t : B | l0c j t = 0} ∪ {t : B | l0c j t = 1}) ∩
        ({t : B | l1c j t = 0} ∪ {t : B | l1c j t = 1}))) ∩
      (⋂ j, {t : B | l0c j t + l1c j t ≤ 1}) ∩
      (⋂ j, ({t : B | P.z₀ j * l1c j t ≤ zc j t} ∩
        {t : B | zc j t ≤ P.K j * l1c j t + P.z₀ j * l0c j t})) ∩
      (⋂ j, ({t : B | 0 ≤ wc j t} ∩ {t : B | wc j t ≤ M0 j * l0c j t} ∩
        {t : B | M0 j * l0c j t + ζc j t - M0 j ≤ wc j t})) ∩
      (⋂ j, ({t : B | 0 ≤ pc j t} ∩ {t : B | pc j t ≤ M1 j * l1c j t} ∩
        {t : B | M1 j * l1c j t + sc j t - M1 j ≤ pc j t} ∩ {t : B | 0 ≤ sc j t})) ∩
      (⋂ j, {t : B | ∑ r ∈ (S j).attach, μc j r t * P.phiCap j r.1 ≤ ζc j t}) ∩
      (⋂ j, ((⋂ r : {r // r ∈ S j}, {t : B | 0 ≤ μc j r t}) ∩
        {t : B | ∑ r ∈ (S j).attach, μc j r t = 1} ∩
        {t : B | ∑ r ∈ (S j).attach, μc j r t * r.1 = zc j t})) ∩
      (⋂ j, ⋂ r : {r // r ∈ S j},
        {t : B | P.phiCap j r.1 - αc j t - βc j t * r.1 + γc j r t = 0}) ∩
      (⋂ j, ⋂ r : {r // r ∈ S j}, ({t : B | 0 ≤ γc j r t} ∩ {t : B | 0 ≤ μc j r t} ∩
        ({t : B | uc j r t = 0} ∪ {t : B | uc j r t = 1}) ∩
        {t : B | γc j r t ≤ M2 j * uc j r t} ∩
        {t : B | μc j r t ≤ M3 j * (1 - uc j r t)})) ∩
      (⋂ j, ⋂ h ∈ H j, {t : B | P.phiCup j h + slope j h * (zc j t - h) ≤ sc j t}) := by
    ext t
    have horig : (tupleToModSCLinear S t.1).toBinary.toOrig ∈ P.origFeasible := by
      rw [ModSCLinearPoint.toBinary_toOrig, ModSCLinearPoint.toOrig_def, ModSCPoint.toOrig_def]
      exact t.2.1
    have hsum_eq : ∀ (j : ιJ) (f : {r // r ∈ S j} → ℝ) (g : ℝ → ℝ),
        (∑ r ∈ S j, extendOn (S j) f r * g r) = ∑ r ∈ (S j).attach, f r * g r.1 := by
      intro j f g; rw [← Finset.sum_attach (S j) (fun r ↦ extendOn (S j) f r * g r)]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [extendOn_of_mem f r.2]
    have hsum_one : ∀ (j : ιJ) (f : {r // r ∈ S j} → ℝ),
        (∑ r ∈ S j, extendOn (S j) f r) = ∑ r ∈ (S j).attach, f r := fun j f ↦ by
      simpa only [mul_one] using hsum_eq j f (fun _ ↦ 1)
    simp only [P.mem_modSCLinearFeasible_iff, P.mem_modSCLinearBaseSet_iff,
      P.mem_binaryFeasible_iff, bigMProdFeasible_iff, isCompSlackLinearized_iff,
      Optimization.isBinary_iff, horig, true_and, ModSCLinearPoint.toBinary_l₀,
      ModSCLinearPoint.toBinary_l₁, ModSCLinearPoint.toBinary_z, innerApproxObj_def,
      innerApproxFeasible_iff, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_union]
    dsimp only [tupleToModSCLinear, l0c, l1c, zc, wc, pc, ζc, sc, αc, βc, γc, μc, uc]
    constructor
    · rintro ⟨⟨⟨hbin1, hbin2, hbin3⟩, hbm, hia, h3'⟩, hcuts⟩
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hbin1, hbin2⟩, hbin3⟩,
        fun j ↦ ⟨⟨(hbm j).1.1, (hbm j).1.2.1⟩, (hbm j).1.2.2⟩⟩,
        fun j ↦ ⟨⟨⟨(hbm j).2.1.1, (hbm j).2.1.2.1⟩, (hbm j).2.1.2.2⟩, (hbm j).2.2⟩⟩,
        fun j ↦ by rw [← hsum_eq]; exact hia j⟩,
        fun j ↦ ⟨⟨fun r ↦ by simpa [extendOn_of_mem _ r.2] using (h3' j).1.1 r.1 r.2,
          by rw [← hsum_one]; exact (h3' j).1.2.1⟩,
          by rw [← hsum_eq j _ (fun r ↦ r)]; exact (h3' j).1.2.2⟩⟩,
        fun j r ↦ by simpa [extendOn_of_mem _ r.2] using (h3' j).2.1 r.1 r.2⟩,
        fun j r ↦ ?_⟩, hcuts⟩
      have hr := (h3' j).2.2 r.1 r.2
      rw [extendOn_of_mem _ r.2, extendOn_of_mem _ r.2, extendOn_of_mem _ r.2] at hr
      exact ⟨⟨⟨⟨hr.1, hr.2.1⟩, hr.2.2.1⟩, hr.2.2.2.1⟩, hr.2.2.2.2⟩
    · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨hbin1, hbin2⟩, hbin3⟩, hbm1⟩, hbm2⟩, hia⟩, h3'⟩, h4a⟩, h4b⟩, hcuts⟩
      refine ⟨⟨⟨hbin1, hbin2, hbin3⟩,
        fun j ↦ ⟨⟨(hbm1 j).1.1, (hbm1 j).1.2, (hbm1 j).2⟩,
          ⟨(hbm2 j).1.1.1, (hbm2 j).1.1.2, (hbm2 j).1.2⟩, (hbm2 j).2⟩,
        fun j ↦ by rw [hsum_eq]; exact hia j,
        fun j ↦ ⟨⟨fun r hr ↦ by rw [extendOn_of_mem _ hr]; exact (h3' j).1.1 ⟨r, hr⟩,
          by rw [hsum_one]; exact (h3' j).1.2,
          by rw [hsum_eq j _ (fun r ↦ r)]; exact (h3' j).2⟩,
        fun r hr ↦ by rw [extendOn_of_mem _ hr]; exact h4a j ⟨r, hr⟩,
        fun r hr ↦ ?_⟩⟩, hcuts⟩
      rw [extendOn_of_mem _ hr, extendOn_of_mem _ hr, extendOn_of_mem _ hr]
      exact ⟨(h4b j ⟨r, hr⟩).1.1.1.1, (h4b j ⟨r, hr⟩).1.1.1.2, (h4b j ⟨r, hr⟩).1.1.2,
        (h4b j ⟨r, hr⟩).1.2, (h4b j ⟨r, hr⟩).2⟩
  rw [hset]
  have cEq {f g : B → ℝ} (hf : Continuous f) (hg : Continuous g) : IsClosed {t | f t = g t} :=
    isClosed_eq hf hg
  have cLe {f g : B → ℝ} (hf : Continuous f) (hg : Continuous g) : IsClosed {t | f t ≤ g t} :=
    isClosed_le hf hg
  refine (((((((((isClosed_iInter fun j ↦ ?_).inter (isClosed_iInter fun j ↦ ?_)).inter
    (isClosed_iInter fun j ↦ ?_)).inter (isClosed_iInter fun j ↦ ?_)).inter
    (isClosed_iInter fun j ↦ ?_)).inter (isClosed_iInter fun j ↦ ?_)).inter
    (isClosed_iInter fun j ↦ ?_)).inter (isClosed_iInter fun j ↦ isClosed_iInter fun r ↦ ?_)).inter
    (isClosed_iInter fun j ↦ isClosed_iInter fun r ↦ ?_)).inter
    (isClosed_iInter fun j ↦ isClosed_biInter fun h _ ↦ ?_)
  · exact ((cEq (hl0_cont j) continuous_const).union (cEq (hl0_cont j) continuous_const)).inter
      ((cEq (hl1_cont j) continuous_const).union (cEq (hl1_cont j) continuous_const))
  · exact cLe ((hl0_cont j).add (hl1_cont j)) continuous_const
  · exact (cLe (continuous_const.mul (hl1_cont j)) (hz_cont j)).inter
      (cLe (hz_cont j)
        ((continuous_const.mul (hl1_cont j)).add (continuous_const.mul (hl0_cont j))))
  · exact ((cLe continuous_const (hw_cont j)).inter
        (cLe (hw_cont j) (continuous_const.mul (hl0_cont j)))).inter
      (cLe (((continuous_const.mul (hl0_cont j)).add (hζ_cont j)).sub continuous_const) (hw_cont j))
  · exact (((cLe continuous_const (hp_cont j)).inter
        (cLe (hp_cont j) (continuous_const.mul (hl1_cont j)))).inter
      (cLe (((continuous_const.mul (hl1_cont j)).add (hs_cont j)).sub continuous_const)
        (hp_cont j))).inter (cLe continuous_const (hs_cont j))
  · exact cLe (continuous_finset_sum_real (S j).attach fun r _ ↦ (hμ_cont j r).mul continuous_const)
      (hζ_cont j)
  · exact ((isClosed_iInter fun r ↦ cLe continuous_const (hμ_cont j r)).inter
      (cEq (continuous_finset_sum_real (S j).attach fun r _ ↦ hμ_cont j r) continuous_const)).inter
      (cEq (continuous_finset_sum_real (S j).attach fun r _ ↦ (hμ_cont j r).mul continuous_const)
        (hz_cont j))
  · exact cEq (((continuous_const.sub (hα_cont j)).sub ((hβ_cont j).mul continuous_const)).add
      (hγ_cont j r)) continuous_const
  · exact ((((cLe continuous_const (hγ_cont j r)).inter (cLe continuous_const (hμ_cont j r))).inter
      ((cEq (hu_cont j r) continuous_const).union (cEq (hu_cont j r) continuous_const))).inter
      (cLe (hγ_cont j r) (continuous_const.mul (hu_cont j r)))).inter
      (cLe (hμ_cont j r) (continuous_const.mul (continuous_const.sub (hu_cont j r))))
  · exact cLe (continuous_const.add (continuous_const.mul ((hz_cont j).sub continuous_const)))
      (hs_cont j)

/-- Compact-domain minimizer attainment for the outer-approximation MILP `Mod-S^c-Linear`
whenever its feasible set is nonempty. -/
theorem InverseSProblem.exists_isModSCLinearOptimal_of_nonempty
    [Fintype ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (hf : Continuous P.f) (hCompact : IsCompact P.origFeasible)
    {S : ιJ → Finset ℝ} (hS : P.CoversBounds S)
    {M0 M1 M2 M3 : ιJ → ℝ} {H : ιJ → Set ℝ} {slope : ιJ → ℝ → ℝ}
    (hne : (P.modSCLinearFeasible S M0 M1 M2 M3 H slope).Nonempty) :
    ∃ q, P.IsModSCLinearOptimal S M0 M1 M2 M3 H slope q := by
  have : CompactSpace (modSCLinearBox P S M0 M1 M2) :=
    isCompact_iff_compactSpace.mp (isCompact_modSCLinearBox P S M0 M1 M2 hCompact)
  let F : Set (modSCLinearBox P S M0 M1 M2) :=
    {t | tupleToModSCLinear S t.1 ∈ P.modSCLinearFeasible S M0 M1 M2 M3 H slope}
  have hF_compact : IsCompact F :=
    (isClosed_modSCLinearFeasible_subtype P S M0 M1 M2 M3 H slope).isCompact
  have hF_ne : F.Nonempty := by
    obtain ⟨q₀, hq₀⟩ := hne
    exact ⟨⟨modSCLinearToTuple P S q₀, modSCLinearToTuple_mem_box P hφ hS hq₀⟩,
      tupleToModSCLinear_modSCLinearToTuple_mem P hS hq₀⟩
  let obj : modSCLinearBox P S M0 M1 M2 → ℝ := fun t ↦
    P.modSCLinearObj (tupleToModSCLinear S t.1)
  have hObj_cont : Continuous obj := by
    have heq : obj = fun t : modSCLinearBox P S M0 M1 M2 ↦
        P.f (t.1.1.1, fun n ↦ (t.1.1.2.1 n : ℝ)) +
          ∑ j : ιJ, t.1.2.2.2.1 j + ∑ j : ιJ, t.1.2.2.2.2.1 j := by
      ext t; dsimp only [obj]; rw [P.modSCLinearObj_def]; dsimp [tupleToModSCLinear]
      have hcast : intVecCast t.1.1.2.1 = fun n ↦ (t.1.1.2.1 n : ℝ) := intVecCast_def _
      rw [hcast]
    rw [heq]
    have p1 : Continuous (fun t : modSCLinearBox P S M0 M1 M2 ↦ t.1.1) :=
      continuous_fst.comp continuous_subtype_val
    have p2 : Continuous (fun t : modSCLinearBox P S M0 M1 M2 ↦ t.1.2.2.2) :=
      continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
    have hcast_cont : Continuous (fun t : modSCLinearBox P S M0 M1 M2 ↦
        fun n ↦ (t.1.1.2.1 n : ℝ)) :=
      continuous_pi fun n ↦ (continuous_of_discreteTopology (α := ℤ)).comp
        ((continuous_apply n).comp (continuous_fst.comp (continuous_snd.comp p1)))
    exact ((hf.comp ((continuous_fst.comp p1).prodMk hcast_cont)).add
      (continuous_finset_sum_real Finset.univ fun j _ ↦
        (continuous_apply j).comp (continuous_fst.comp p2))).add
      (continuous_finset_sum_real Finset.univ fun j _ ↦
        (continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp p2)))
  obtain ⟨tStar, htStar_mem, htStar_min⟩ := hF_compact.exists_isMinOn hF_ne hObj_cont.continuousOn
  refine ⟨tupleToModSCLinear S tStar.1,
    (P.isModSCLinearOptimal_iff S M0 M1 M2 M3 H slope _).mpr ⟨htStar_mem, ?_⟩⟩
  intro q' hq'
  let t' : modSCLinearBox P S M0 M1 M2 :=
    ⟨modSCLinearToTuple P S q', modSCLinearToTuple_mem_box P hφ hS hq'⟩
  have hobj_eq : obj t' = P.modSCLinearObj q' := by
    dsimp only [obj, t']; rw [P.modSCLinearObj_def, P.modSCLinearObj_def]
    dsimp only [tupleToModSCLinear, modSCLinearToTuple]
    rw [ModSCLinearPoint.toOrig_def, ModSCPoint.toOrig_def]
  rw [← hobj_eq]
  exact htStar_min (tupleToModSCLinear_modSCLinearToTuple_mem P hS hq')

private theorem modSCLinearFeasible_nonempty_of_orig
    [Finite ιJ]
    (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (hne : P.origFeasible.Nonempty)
    {S : ιJ → Finset ℝ} (hS : P.CoversBounds S)
    {M0 M1 M2 M3 : ιJ → ℝ}
    (hM0 : ∀ j, P.bigM0 j ≤ M0 j) (hM1 : ∀ j, P.bigM1 j ≤ M1 j)
    (hM2 : ∀ j, ∀ z ∈ Set.Icc (P.e j) (P.K j),
      ∃ μ α β γ u, IsInnerApproxKKT (P.phiCap j) (S j) z μ α β γ ∧
        IsCompSlackLinearized (S j) (M2 j) (M3 j) μ γ u)
    {H : ιJ → Set ℝ} {slope : ιJ → ℝ → ℝ}
    (hSub : ∀ j, ∀ h ∈ H j,
      IsConvexSubgrad (P.phiCup j) (Set.Icc (P.e j) (P.K j)) h (slope j h)) :
    (P.modSCLinearFeasible S M0 M1 M2 M3 H slope).Nonempty := by
  have := Fintype.ofFinite ιJ
  obtain ⟨r, hr⟩ := hne
  obtain ⟨q₀, hq₀, _, _⟩ := P.exists_modSCFeasible_lift_of_orig hφ hS hr
  have hmem := (P.mem_modSCFeasible_iff S P.bigM0 P.bigM1).mp hq₀
  have hbin := P.mem_binaryFeasible_iff.mp hmem.1
  have horig := P.mem_origFeasible_iff.mp hbin.1
  have hz_mem : ∀ j, q₀.z j ∈ Set.Icc (P.e j) (P.K j) := fun j ↦ by
    simpa only [ModSCPoint.toBinary_toOrig, ModSCPoint.toOrig_snd_snd] using horig.2 j
  have hex : ∀ j, ∃ μ α β γ u, IsInnerApproxKKT (P.phiCap j) (S j) (q₀.z j) μ α β γ ∧
      IsCompSlackLinearized (S j) (M2 j) (M3 j) μ γ u := fun j ↦ hM2 j (q₀.z j) (hz_mem j)
  choose μ α β γ u hKKT hlin using hex
  let q : ModSCLinearPoint ιI ιJ ιN :=
    ⟨⟨q₀.x, q₀.y, q₀.z, q₀.l₀, q₀.l₁, q₀.w, q₀.p, q₀.ζ, α, β, γ, μ⟩, u,
      fun j ↦ max 0 (P.phiCup j (q₀.z j))⟩
  have hbin_eq : q.toBinary = q₀.toBinary := by
    rw [ModSCLinearPoint.toBinary_def, ModSCPoint.toBinary_def, ModSCPoint.toBinary_def]
  rw [Set.Nonempty]
  refine ⟨q, (P.mem_modSCLinearFeasible_iff S M0 M1 M2 M3 H slope).mpr ⟨?_, fun j h hh ↦ ?_⟩⟩
  · rw [P.mem_modSCLinearBaseSet_iff]
    refine ⟨hbin_eq ▸ hmem.1, fun j ↦ ⟨?_, ?_, le_max_left 0 _⟩, fun j ↦ ?_, fun j ↦ ?_⟩
    · exact (hmem.2.1 j).1.mono_const
        (by simpa only [ModSCPoint.toBinary_l₀] using (hbin.2.1 j).1) (hM0 j)
    · have hp0 := (hmem.2.1 j).2.mono_const
        (by simpa only [ModSCPoint.toBinary_l₁] using (hbin.2.1 j).2) (hM1 j)
      have hp := (bigMProdFeasible_iff _ _ _ _).mp hp0
      rw [bigMProdFeasible_iff]; refine ⟨hp.1, hp.2.1, ?_⟩; dsimp only [q]
      have hl1 : Optimization.IsBinary (q₀.l₁ j) := by
        simpa only [ModSCPoint.toBinary_l₁] using (hbin.2.1 j).2
      rcases (Optimization.isBinary_iff (q₀.l₁ j)).mp hl1 with h0 | h1
      · rw [h0, mul_zero] at hp ⊢
        rcases le_total 0 (P.phiCup j (q₀.z j)) with hnn | hnp
        · rw [max_eq_right hnn]; linarith [hp.2.2]
        · rw [max_eq_left hnp]; linarith [hp.1, P.bigM1_nonneg j (hφ j), hM1 j]
      · have hz_ge : P.z₀ j ≤ q₀.z j := by
          have hb := (hbin.2.2.2 j).1
          simpa only [ModSCPoint.toBinary_l₁, ModSCPoint.toBinary_z, h1, mul_one] using hb
        have hcup_nn : 0 ≤ P.phiCup j (q₀.z j) := by
          rw [P.phiCup_def]; exact (hφ j).convexExt_nonneg_of_ge ⟨hz_ge, (hz_mem j).2⟩
        rw [max_eq_right hcup_nn]; exact hp.2.2
    · change innerApproxObj (P.phiCap j) (S j) (μ j) ≤ q₀.ζ j
      rw [(hKKT j).obj_eq_innerApproxVal]; exact P.modSC_innerApprox_le_zeta hq₀ j
    · have hKKT' := (isInnerApproxKKT_iff _ _ _ _ _ _ _).mp (hKKT j)
      exact ⟨hKKT'.1, hKKT'.2.1, hlin j⟩
  · dsimp only [q]
    exact ((isConvexSubgrad_iff _ _ _ _).mp (hSub j h hh) (q₀.z j) (hz_mem j)).trans
      (le_max_right 0 _)

/-- Compact-domain minimizer attainment for `Mod-S^c-Linear` under valid Big-$M$ constants
`M0 ≥ P.bigM0`, `M1 ≥ P.bigM1`, and `M2, M3`. -/
theorem InverseSProblem.exists_isModSCLinearOptimal
    [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (hf : Continuous P.f) (hCompact : IsCompact P.origFeasible) (hne : P.origFeasible.Nonempty)
    {S : ιJ → Finset ℝ} (hS : P.CoversBounds S) {M0 M1 M2 M3 : ιJ → ℝ}
    (hM0 : ∀ j, P.bigM0 j ≤ M0 j) (hM1 : ∀ j, P.bigM1 j ≤ M1 j)
    (hM2 : ∀ j, ∀ z ∈ Set.Icc (P.e j) (P.K j),
      ∃ μ α β γ u, IsInnerApproxKKT (P.phiCap j) (S j) z μ α β γ ∧
        IsCompSlackLinearized (S j) (M2 j) (M3 j) μ γ u)
    {H : ιJ → Set ℝ} {slope : ιJ → ℝ → ℝ}
    (hSub : ∀ j, ∀ h ∈ H j,
      IsConvexSubgrad (P.phiCup j) (Set.Icc (P.e j) (P.K j)) h (slope j h)) :
    ∃ q, P.IsModSCLinearOptimal S M0 M1 M2 M3 H slope q :=
  P.exists_isModSCLinearOptimal_of_nonempty hφ hf hCompact hS
    (modSCLinearFeasible_nonempty_of_orig P hφ hne hS hM0 hM1 hM2 hSub)

/-- Compact-domain minimizer attainment for `Mod-S^c-Linear` with tight Big-$M$ constants
`P.bigM0, P.bigM1` and uniform nonnegative `M2` (`M3 = 1`). -/
theorem InverseSProblem.exists_isModSCLinearOptimal_of_uniform_bigM2
    [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (hf : Continuous P.f) (hCompact : IsCompact P.origFeasible) (hne : P.origFeasible.Nonempty)
    {S : ιJ → Finset ℝ} (hS : P.CoversBounds S) {H : ιJ → Set ℝ} {slope : ιJ → ℝ → ℝ}
    (hSub : ∀ j, ∀ h ∈ H j,
      IsConvexSubgrad (P.phiCup j) (Set.Icc (P.e j) (P.K j)) h (slope j h)) :
    ∃ M2 : ιJ → ℝ, (∀ j, 0 ≤ M2 j) ∧
      ∃ qStar, P.IsModSCLinearOptimal S P.bigM0 P.bigM1 M2 (fun _ ↦ 1) H slope qStar := by
  have hS' := (P.coversBounds_iff S).mp hS
  have hexM2 : ∀ j, ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ z ∈ Set.Icc (P.e j) (P.K j),
      ∃ μ α β γ u, IsInnerApproxKKT (P.phiCap j) (S j) z μ α β γ ∧
        IsCompSlackLinearized (S j) M₂ 1 μ γ u := fun j ↦ by
    have hconc : ConcaveOn ℝ (Set.Icc (P.e j) (P.K j)) (P.phiCap j) := by
      have heq : P.phiCap j = concaveExt (P.φ j) (P.z₀ j) (P.dMinus j) := funext (P.phiCap_def j)
      rw [heq]; exact (hφ j).concaveOn_concaveExt
    exact exists_uniform_bigM2 hconc (hS' j).1 (hS' j).2.1 (hS' j).2.2
  choose M2 hM2_nn hM2 using hexM2
  exact ⟨M2, hM2_nn, P.exists_isModSCLinearOptimal hφ hf hCompact hne hS
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hM2 hSub⟩

/-- Compact-domain minimizer attainment for `Mod-S^c-Linear` with tight Big-$M$ constants under
global convexity of `P.f` and `P.g m` and a uniform `(x, y)` bound. -/
theorem InverseSProblem.exists_isModSCLinearOptimal_of_convex
    [Finite ιI] [Fintype ιJ] [Finite ιN] (P : InverseSProblem ιI ιJ ιM ιN)
    (hf : ConvexOn ℝ Set.univ P.f) (hg : ∀ m, ConvexOn ℝ Set.univ (P.g m))
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (hBound : ∃ B : ℝ, ∀ p ∈ P.origFeasible,
      (∀ i j, |p.1 i j| ≤ B) ∧ (∀ n, |(p.2.1 n : ℝ)| ≤ B))
    (hne : P.origFeasible.Nonempty) {S : ιJ → Finset ℝ} (hS : P.CoversBounds S)
    {H : ιJ → Set ℝ} {slope : ιJ → ℝ → ℝ}
    (hSub : ∀ j, ∀ h ∈ H j,
      IsConvexSubgrad (P.phiCup j) (Set.Icc (P.e j) (P.K j)) h (slope j h)) :
    ∃ M2 : ιJ → ℝ, (∀ j, 0 ≤ M2 j) ∧
      ∃ qStar, P.IsModSCLinearOptimal S P.bigM0 P.bigM1 M2 (fun _ ↦ 1) H slope qStar :=
  P.exists_isModSCLinearOptimal_of_uniform_bigM2 hφ (convexOn_univ_continuous_prod2 hf)
    (P.isCompact_origFeasible_of_convex hg hBound) hne hS hSub

end ModSCLinearAttainment

/-! ### 2. Existence of Kelley cutting-plane sequences and asymptotic convergence -/

section CuttingPlaneConvergence

private lemma kelleyRelaxedSet_cpCut_eq_clamped (P : InverseSProblem ιI ιJ ιM ιN)
    (S : ιJ → Finset ℝ) (M0 M1 M2 M3 : ιJ → ℝ) (slope : ιJ → ℝ → ℝ)
    (F : Set (ModSCLinearPoint ιI ιJ ιN)) :
    Optimization.kelleyRelaxedSet (P.modSCLinearBaseSet S M0 M1 M2 M3) (P.cpCut slope) F =
      P.modSCLinearFeasible S M0 M1 M2 M3
        (fun j ↦ (fun r : ModSCLinearPoint ιI ιJ ιN ↦
          max (P.e j) (min (r.toModSC.z j) (P.K j))) '' F) slope := by
  ext q
  simp only [Optimization.mem_kelleyRelaxedSet_iff, P.mem_modSCLinearFeasible_iff, P.cpCut_def]
  refine ⟨fun ⟨hq, hcuts⟩ ↦ ⟨hq, fun j h hh ↦ ?_⟩, fun ⟨hq, hcuts⟩ ↦ ⟨hq, fun r hrF j ↦ ?_⟩⟩
  · rcases hh with ⟨r, hrF, rfl⟩; linarith [hcuts r hrF j]
  · linarith [hcuts j (max (P.e j) (min (r.toModSC.z j) (P.K j))) ⟨r, hrF, rfl⟩]

/-- Existence of a Kelley cutting-plane sequence `seq : ℕ → ModSCLinearPoint ιI ιJ ιN` for
`Mod-S^c-Linear` starting from any initial cut-center set `F₀`. -/
theorem InverseSProblem.exists_isKelleySeq_modSCLinear
    [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    (hf : Continuous P.f) (hCompact : IsCompact P.origFeasible) (hne : P.origFeasible.Nonempty)
    {S : ιJ → Finset ℝ} (hS : P.CoversBounds S) {M0 M2 : ιJ → ℝ} (hM0 : ∀ j, P.bigM0 j ≤ M0 j)
    (hM2 : ∀ j, ∀ z ∈ Set.Icc (P.e j) (P.K j),
      ∃ μ α β γ u, IsInnerApproxKKT (P.phiCap j) (S j) z μ α β γ ∧
        IsCompSlackLinearized (S j) (M2 j) 1 μ γ u)
    {slope : ιJ → ℝ → ℝ}
    (hSub : ∀ j, ∀ v ∈ Set.Icc (P.e j) (P.K j),
      IsConvexSubgrad (P.phiCup j) (Set.Icc (P.e j) (P.K j)) v (slope j v))
    (F₀ : Set (ModSCLinearPoint ιI ιJ ιN)) :
    ∃ seq : ℕ → ModSCLinearPoint ιI ιJ ιN,
      Optimization.IsKelleySeq (P.modSCLinearBaseSet S M0 P.bigM1 M2 (fun _ ↦ 1))
        P.modSCLinearObj (P.cpCut slope) (Optimization.kelleyCutSeq F₀ seq) seq := by
  let K := P.modSCLinearBaseSet S M0 P.bigM1 M2 (fun _ ↦ 1)
  have hStep : ∀ F : Set (ModSCLinearPoint ιI ιJ ιN),
      ∃ q ∈ Optimization.kelleyRelaxedSet K (P.cpCut slope) F,
        IsMinOn P.modSCLinearObj (Optimization.kelleyRelaxedSet K (P.cpCut slope) F) q := by
    intro F
    let H : ιJ → Set ℝ := fun j ↦
      (fun r : ModSCLinearPoint ιI ιJ ιN ↦ max (P.e j) (min (r.toModSC.z j) (P.K j))) '' F
    have hH : ∀ j, ∀ h ∈ H j,
        IsConvexSubgrad (P.phiCup j) (Set.Icc (P.e j) (P.K j)) h (slope j h) := by
      rintro j _ ⟨r, _, rfl⟩
      exact hSub j _ ⟨le_max_left _ _, max_le (hφ j).e_le_K (min_le_right _ _)⟩
    obtain ⟨q, hq⟩ := P.exists_isModSCLinearOptimal hφ hf hCompact hne hS hM0 (fun _ ↦ le_rfl)
      hM2 hH
    have hq' := (P.isModSCLinearOptimal_iff S M0 P.bigM1 M2 (fun _ ↦ 1) H slope q).mp hq
    rw [kelleyRelaxedSet_cpCut_eq_clamped]; exact ⟨q, hq'.1, hq'.2⟩
  let nextPt : Set (ModSCLinearPoint ιI ιJ ιN) → ModSCLinearPoint ιI ιJ ιN :=
    fun F ↦ (hStep F).choose
  let FSeq : ℕ → Set (ModSCLinearPoint ιI ιJ ιN) := Nat.rec F₀ (fun _ F ↦ insert (nextPt F) F)
  let seq : ℕ → ModSCLinearPoint ιI ιJ ιN := fun t ↦ nextPt (FSeq t)
  have hFEq : ∀ t, Optimization.kelleyCutSeq F₀ seq t = FSeq t := fun t ↦ by
    induction t with | zero => rfl | succ t ih => rw [Optimization.kelleyCutSeq_succ, ih]
  exact ⟨seq, Optimization.monotone_kelleyCutSeq F₀ seq,
    Optimization.mem_kelleyCutSeq_succ_self F₀ seq,
    fun t ↦ hFEq t ▸ (hStep (FSeq t)).choose_spec.1,
    fun t ↦ hFEq t ▸ (hStep (FSeq t)).choose_spec.2⟩

private lemma cpGap_le_sum_posPart [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    {S : ιJ → Finset ℝ} {M0 M2 M3 : ιJ → ℝ} {q : ModSCLinearPoint ιI ιJ ιN}
    (hq : q ∈ P.modSCLinearBaseSet S M0 P.bigM1 M2 M3) :
    P.cpUpperBound q - P.cpLowerBound q ≤
      ∑ j : ιJ, max 0 (P.phiCup j (q.toModSC.z j) - q.s j) := by
  have hbase := (P.mem_modSCLinearBaseSet_iff S M0 P.bigM1 M2 M3).mp hq
  have hbin := P.mem_binaryFeasible_iff.mp hbase.1
  rw [P.cpUpperBound_def, P.cpLowerBound_def, P.modSCLinearObj_def]
  have hdiff : P.f (q.toModSC.x, intVecCast q.toModSC.y) +
      ∑ j : ιJ, q.toModSC.w j + ∑ j : ιJ, q.toModSC.l₁ j * P.phiCup j (q.toModSC.z j) -
      (P.f (q.toModSC.x, intVecCast q.toModSC.y) +
        ∑ j : ιJ, q.toModSC.w j + ∑ j : ιJ, q.toModSC.p j) =
      ∑ j : ιJ, (q.toModSC.l₁ j * P.phiCup j (q.toModSC.z j) - q.toModSC.p j) := by
    have hsub := (Finset.sum_sub_distrib
      (fun j ↦ q.toModSC.l₁ j * P.phiCup j (q.toModSC.z j)) (fun j ↦ q.toModSC.p j)
      (s := Finset.univ)).symm
    linarith
  rw [hdiff]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hl1 : Optimization.IsBinary (q.toModSC.l₁ j) := by
    simpa only [ModSCLinearPoint.toBinary_l₁] using (hbin.2.1 j).2
  have hp := (bigMProdFeasible_iff _ _ _ _).mp (hbase.2.1 j).2.1
  rcases (Optimization.isBinary_iff (q.toModSC.l₁ j)).mp hl1 with h0 | h1
  · rw [h0, zero_mul, zero_sub]; exact (neg_nonpos.mpr hp.1).trans (le_max_left 0 _)
  · rw [h1] at hp ⊢; rw [mul_one] at hp; rw [one_mul]
    have hsp : q.s j ≤ q.toModSC.p j := by linarith [hp.2.2]
    exact (sub_le_sub_left hsp _).trans (le_max_right 0 _)

private lemma tendsto_finset_sum_real {β : Type*} (s : Finset β) {f : β → ℕ → ℝ}
    (hf : ∀ b ∈ s, Filter.Tendsto (f b) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ ∑ b ∈ s, f b k) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert b s hbs ih =>
    have heq : (fun k ↦ ∑ c ∈ insert b s, f c k) = fun k ↦ f b k + ∑ c ∈ s, f c k :=
      funext fun k ↦ Finset.sum_insert hbs
    rw [heq, ← add_zero (0 : ℝ)]
    exact (hf b (Finset.mem_insert_self b s)).add (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

/-- Global cutting-plane gap convergence (`UB_C - LB_C → 0`): along any Kelley sequence of
`Mod-S^c-Linear` with bounded supporting subgradients on `[e_j, K_j]`, the optimality gap
`cpUpperBound (seq t) - cpLowerBound (seq t)` converges to `0` as `t → ∞`. -/
theorem InverseSProblem.cuttingPlane_gap_tendsto_zero
    [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S : ιJ → Finset ℝ} {M0 M2 M3 : ιJ → ℝ} {slope : ιJ → ℝ → ℝ}
    (hSub : ∀ j, ∀ v ∈ Set.Icc (P.e j) (P.K j),
      IsConvexSubgrad (P.phiCup j) (Set.Icc (P.e j) (P.K j)) v (slope j v))
    (hSlopeBdd : ∀ j, ∃ C : ℝ, ∀ v ∈ Set.Icc (P.e j) (P.K j), |slope j v| ≤ C)
    {F : ℕ → Set (ModSCLinearPoint ιI ιJ ιN)} {seq : ℕ → ModSCLinearPoint ιI ιJ ιN}
    (hSeq : Optimization.IsKelleySeq (P.modSCLinearBaseSet S M0 P.bigM1 M2 M3)
      P.modSCLinearObj (P.cpCut slope) F seq) :
    Filter.Tendsto (fun t ↦ P.cpUpperBound (seq t) - P.cpLowerBound (seq t))
      Filter.atTop (nhds 0) := by
  let gap : ℕ → ℝ := fun t ↦ P.cpUpperBound (seq t) - P.cpLowerBound (seq t)
  have hgap_nn : ∀ t, 0 ≤ gap t := fun t ↦
    sub_nonneg.mpr (P.cpLowerBound_le_cpUpperBound_of_isKelleySeq hφ hSub hSeq t)
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot; push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hex : ∀ N : ℕ, ∃ t ≥ N, ε ≤ gap t := fun N ↦ by
    obtain ⟨t, htN, hdist⟩ := hfreq N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hgap_nn t)] at hdist; exact ⟨t, htN, hdist⟩
  let φ : ℕ → ℕ := Nat.rec (hex 0).choose (fun _ k ↦ (hex (k + 1)).choose)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hex (φ k + 1)).choose_spec.1
  have hφ_ge : ∀ k, ε ≤ gap (φ k) := fun k ↦ by
    cases k with | zero => exact (hex 0).choose_spec.2 | succ k => exact (hex (φ k +
      1)).choose_spec.2
  let Kbox : Set ((ιJ → ℝ) × (ιJ → ℝ)) :=
    (Set.univ.pi fun j ↦ Set.Icc (P.e j) (P.K j)) ×ˢ
      (Set.univ.pi fun j ↦ Set.Icc (0 : ℝ) (P.bigM1 j))
  have hKbox : IsCompact Kbox :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hpair_mem : ∀ k, ((seq (φ k)).toModSC.z, (seq (φ k)).s) ∈ Kbox := fun k ↦ by
    have hbase := (P.mem_modSCLinearBaseSet_iff S M0 P.bigM1 M2 M3).mp (hSeq.mem_domain (φ k))
    have hbin := P.mem_binaryFeasible_iff.mp hbase.1
    have horig := P.mem_origFeasible_iff.mp hbin.1
    refine ⟨fun j _ ↦ ?_, fun j _ ↦ ?_⟩
    · simpa only [ModSCLinearPoint.toBinary_toOrig, ModSCLinearPoint.toOrig_def,
        ModSCPoint.toOrig_snd_snd] using horig.2 j
    · have hl1 : Optimization.IsBinary ((seq (φ k)).toModSC.l₁ j) := by
        simpa only [ModSCLinearPoint.toBinary_l₁] using (hbin.2.1 j).2
      exact ⟨(hbase.2.1 j).2.2, bigMProdFeasible_var_le hl1 (hbase.2.1 j).2.1⟩
  obtain ⟨⟨zStar, sStar⟩, hzStar_mem, ψ, hψ_mono, hlim⟩ := hKbox.tendsto_subseq hpair_mem
  let η : ℕ → ℕ := φ ∘ ψ
  have hη_mono : StrictMono η := hφ_mono.comp hψ_mono
  have hz_lim : ∀ j, Filter.Tendsto (fun k ↦ (seq (η k)).toModSC.z j)
      Filter.atTop (nhds (zStar j)) := fun j ↦
    ((continuous_apply j).comp continuous_fst).continuousAt.tendsto.comp hlim
  have hs_lim : ∀ j, Filter.Tendsto (fun k ↦ (seq (η k)).s j)
      Filter.atTop (nhds (sStar j)) := fun j ↦
    ((continuous_apply j).comp continuous_snd).continuousAt.tendsto.comp hlim
  have hcup_lim : ∀ j, Filter.Tendsto (fun k ↦ P.phiCup j ((seq (η k)).toModSC.z j))
      Filter.atTop (nhds (P.phiCup j (zStar j))) := fun j ↦ by
    have hcup_cont : ContinuousOn (P.phiCup j) (Set.Icc (P.e j) (P.K j)) := by
      have heq : P.phiCup j = convexExt (P.φ j) (P.z₀ j) (P.dPlus j) := funext (P.phiCup_def j)
      rw [heq]; exact (hφ j).continuousOn_convexExt
    exact (hcup_cont (zStar j) (hzStar_mem.1 j trivial)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr
        ⟨hz_lim j, Filter.Eventually.of_forall fun k ↦ (hpair_mem (ψ k)).1 j trivial⟩)
  have hcup_le_s : ∀ j, P.phiCup j (zStar j) ≤ sStar j := fun j ↦ by
    obtain ⟨C, hC⟩ := hSlopeBdd j
    have hcut_ineq : ∀ k : ℕ,
        P.phiCup j ((seq (η k)).toModSC.z j) +
          slope j ((seq (η k)).toModSC.z j) *
            ((seq (η (k + 1))).toModSC.z j - (seq (η k)).toModSC.z j) ≤
          (seq (η (k + 1))).s j := fun k ↦ by
      have hrel := (hSeq.mem_relaxed (η (k + 1))).2 (seq (η k))
        (hSeq.mem_cuts_of_lt (hη_mono (Nat.lt_succ_self k))) j
      have hz_Icc : (seq (η k)).toModSC.z j ∈ Set.Icc (P.e j) (P.K j) :=
        (hpair_mem (ψ k)).1 j trivial
      rw [P.cpCut_eq_of_mem_Icc slope hz_Icc] at hrel; linarith
    have hΔz : Filter.Tendsto
        (fun k ↦ |(seq (η (k + 1))).toModSC.z j - (seq (η k)).toModSC.z j|)
        Filter.atTop (nhds 0) := by
      simpa only [Function.comp_def, sub_self, abs_zero] using
        (((hz_lim j).comp (Filter.tendsto_add_atTop_nat 1)).sub (hz_lim j)).abs
    have hterm_abs : Filter.Tendsto
        (fun k ↦ |slope j ((seq (η k)).toModSC.z j) *
          ((seq (η (k + 1))).toModSC.z j - (seq (η k)).toModSC.z j)|)
        Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [mul_zero] using hΔz.const_mul C) (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hC _ ((hpair_mem (ψ k)).1 j trivial)) (abs_nonneg _)
    have hterm_zero : Filter.Tendsto
        (fun k ↦ slope j ((seq (η k)).toModSC.z j) *
          ((seq (η (k + 1))).toModSC.z j - (seq (η k)).toModSC.z j))
        Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa only [neg_zero] using hterm_abs.neg) hterm_abs
        (fun _ ↦ neg_abs_le _) (fun _ ↦ le_abs_self _)
    have hlim_le := le_of_tendsto_of_tendsto' ((hcup_lim j).add hterm_zero)
      ((hs_lim j).comp (Filter.tendsto_add_atTop_nat 1)) hcut_ineq
    linarith
  have hsum_zero : Filter.Tendsto
      (fun k ↦ ∑ j : ιJ, max 0 (P.phiCup j ((seq (η k)).toModSC.z j) - (seq (η k)).s j))
      Filter.atTop (nhds 0) := by
    refine tendsto_finset_sum_real Finset.univ fun j _ ↦ ?_
    have hmax_cont : Continuous (fun x : ℝ ↦ max (0 : ℝ) x) := continuous_const.max continuous_id
    have hmax_lim := hmax_cont.continuousAt.tendsto.comp ((hcup_lim j).sub (hs_lim j))
    have hmax_eq : max (0 : ℝ) (P.phiCup j (zStar j) - sStar j) = 0 :=
      max_eq_left (sub_nonpos.mpr (hcup_le_s j))
    simpa only [Function.comp_def, hmax_eq] using hmax_lim
  have hε_le : ε ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hsum_zero fun k ↦
    (hφ_ge (ψ k)).trans (cpGap_le_sum_posPart P (hSeq.mem_domain (η k)))
  linarith

/-- Finite `ε`-termination of `CuttingPlaneAlgo`: for every `ε > 0`, there exists an iteration `t`
at which `cpUpperBound (seq t) - cpLowerBound (seq t) ≤ ε`. -/
theorem InverseSProblem.cuttingPlane_terminates_eps
    [Fintype ιJ] (P : InverseSProblem ιI ιJ ιM ιN)
    (hφ : ∀ j, IsInverseSShaped (P.φ j) (P.e j) (P.z₀ j) (P.K j) (P.dMinus j) (P.dPlus j))
    {S : ιJ → Finset ℝ} {M0 M2 M3 : ιJ → ℝ} {slope : ιJ → ℝ → ℝ}
    (hSub : ∀ j, ∀ v ∈ Set.Icc (P.e j) (P.K j),
      IsConvexSubgrad (P.phiCup j) (Set.Icc (P.e j) (P.K j)) v (slope j v))
    (hSlopeBdd : ∀ j, ∃ C : ℝ, ∀ v ∈ Set.Icc (P.e j) (P.K j), |slope j v| ≤ C)
    {F : ℕ → Set (ModSCLinearPoint ιI ιJ ιN)} {seq : ℕ → ModSCLinearPoint ιI ιJ ιN}
    (hSeq : Optimization.IsKelleySeq (P.modSCLinearBaseSet S M0 P.bigM1 M2 M3)
      P.modSCLinearObj (P.cpCut slope) F seq)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, P.cpUpperBound (seq t) - P.cpLowerBound (seq t) ≤ ε :=
  ((P.cuttingPlane_gap_tendsto_zero hφ hSub hSlopeBdd hSeq).eventually (Iic_mem_nhds hε)).exists

end CuttingPlaneConvergence

end Papers.arxiv_2307_13781

end
