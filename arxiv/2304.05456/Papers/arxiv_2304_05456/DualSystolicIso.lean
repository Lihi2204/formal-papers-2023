module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Carmon, Amir Yehudayoff, "Dual
   Systolic Graphs", arXiv:2304.05456, https://arxiv.org/abs/2304.05456. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_05456.PseudoCubeIso

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Double-Logarithmic Isoperimetry for Dual Systolic Graphs

Bootstrapping dynamics and the $\Omega(\log \log s)$ isoperimetric improvement for weakly dual
systolic and dual systolic graphs from Daniel Carmon and Amir Yehudayoff,
"Dual systolic graphs" (`arXiv:2304.05456`).

## Main declarations

- `IsDimIndepBoundingFn`, `isDimIndepBoundingFn_isoProfile`, `bootstrapOp`, `bootstrap_mechanism`
- `nextLogRootCoeff`, `log_roots`, `logRootCoeff`, `logRootCoeff_le_four_mul`
- `edgeExpansion_ge_sub_loglog_of_isWeaklyDualSystolic`,
  `isoProfile_ge_sub_loglog_of_isWeaklyDualSystolic`,
  `isoProfileReal_ge_sub_loglog_of_isWeaklyDualSystolic`
- `edgeExpansion_ge_sub_loglog_of_isDualSystolic`,
  `isoProfile_ge_sub_loglog_of_isDualSystolic`,
  `isoProfileReal_ge_sub_loglog_of_isDualSystolic`

## Source correspondence

- `main.tex:1197-1307`: `IsDimIndepBoundingFn`, `bootstrapOp`, `bootstrap_mechanism`.
- `main.tex:1325-1361`: `nextLogRootCoeff`, `one_le_nextLogRootCoeff`, `log_roots`.
- `main.tex:888-893`, `1363-1407`: `logRootCoeff`, `logRootCoeff_le_four_mul`, `theta_loglog_weak`.
- `main.tex:792-797`: `theta_loglog` (`edgeExpansion`, `isoProfile`, `isoProfileReal`).

## Formalization Notes

None.
-/

universe u

public section

open Finset SimpleGraph

namespace Papers.arxiv_2304_05456

/-! ### 1. Dimension-Independent Bounding Functions and Bootstrapping -/

section Bootstrap

/-- A function `g : ℝ → ℝ` is a *dimension-independent bounding function* (`main.tex:1197-1202`)
if `g s ≥ 0` for `s ≥ 1` and for every weakly dual systolic graph `(G, χ)` of dimension `d` and
every nonempty `U : Finset V`, `d - g |U| ≤ edgeExpansion G U`. -/
def IsDimIndepBoundingFn (g : ℝ → ℝ) : Prop :=
  (∀ s : ℝ, 1 ≤ s → 0 ≤ g s) ∧
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (d : ℕ) (χ : G.EdgeLabeling (Fin d)),
      IsWeaklyDualSystolic G d χ →
        ∀ U : Finset V, U.Nonempty → (d : ℝ) - g (U.card : ℝ) ≤ edgeExpansion G U

/-- Definitional expansion of `IsDimIndepBoundingFn`. -/
theorem isDimIndepBoundingFn_def (g : ℝ → ℝ) :
    IsDimIndepBoundingFn.{u} g ↔
      (∀ s : ℝ, 1 ≤ s → 0 ≤ g s) ∧
        ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
          (d : ℕ) (χ : G.EdgeLabeling (Fin d)),
          IsWeaklyDualSystolic G d χ →
            ∀ U : Finset V, U.Nonempty → (d : ℝ) - g (U.card : ℝ) ≤ edgeExpansion G U := by
  rw [IsDimIndepBoundingFn.eq_1]

/-- Profile lower bound implied by `IsDimIndepBoundingFn` (`main.tex:1199-1201`). -/
theorem isDimIndepBoundingFn_isoProfile {g : ℝ → ℝ} (hg : IsDimIndepBoundingFn.{u} g)
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} {χ : G.EdgeLabeling (Fin d)} (hG : IsWeaklyDualSystolic G d χ)
    {s : ℕ} (hs : 0 < s) :
    ((d : ℝ) - g (s : ℝ) : WithTop ℝ) ≤ isoProfile G s := by
  change (((d : ℝ) - g (s : ℝ) : ℝ) : WithTop ℝ) ≤ isoProfile G s
  rw [le_isoProfile_iff]; rintro U rfl
  exact ((isDimIndepBoundingFn_def g).mp hg).2 G d χ hG U (Finset.card_pos.mp hs)

/-- The bootstrapping operator $\mathcal{F}_\varepsilon(g)(s) = g(2^{4/\varepsilon}) +
\varepsilon \log_2 s$ (`main.tex:1205-1206`). -/
noncomputable def bootstrapOp (ε : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  g ((2 : ℝ) ^ (4 / ε)) + ε * Real.logb 2 s

/-- Definitional expansion of `bootstrapOp`. -/
theorem bootstrapOp_def (ε : ℝ) (g : ℝ → ℝ) :
    bootstrapOp ε g = fun s ↦ g ((2 : ℝ) ^ (4 / ε)) + ε * Real.logb 2 s := by
  funext s; rw [bootstrapOp.eq_1]

/-- Evaluation of `bootstrapOp` at `s`. -/
@[simp]
theorem bootstrapOp_apply (ε : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    bootstrapOp ε g s = g ((2 : ℝ) ^ (4 / ε)) + ε * Real.logb 2 s := by
  rw [bootstrapOp.eq_1]

private lemma logb_two_ge_one {x : ℝ} (hx : 2 ≤ x) : 1 ≤ Real.logb 2 x := by
  rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hx

private lemma logb_two_four : Real.logb 2 (4 : ℝ) = 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]

private lemma edgeExpansion_singleton_of_isWeaklyDualSystolic {V : Type u} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    {χ : G.EdgeLabeling (Fin d)} (hG : IsWeaklyDualSystolic G d χ) {U : Finset V}
    (hcard : U.card = 1) : edgeExpansion G U = (d : ℝ) := by
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
  exact edgeExpansion_singleton_of_regular
    ((isWeakPseudoCube_iff_weakColorIndep G χ).mp hG.isWeakPseudoCube).2.1 v

private lemma bootstrap_base_card_one {g : ℝ → ℝ} (hg : IsDimIndepBoundingFn.{u} g)
    {ε : ℝ} (hε : 0 < ε) {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {χ : G.EdgeLabeling (Fin d)}
    (hG : IsWeaklyDualSystolic G d χ) {U : Finset V} (hcard : U.card = 1) :
    (d : ℝ) - bootstrapOp ε g (U.card : ℝ) ≤ edgeExpansion G U := by
  rw [bootstrapOp_apply, edgeExpansion_singleton_of_isWeaklyDualSystolic hG hcard, hcard,
    Nat.cast_one, Real.logb_one, mul_zero, add_zero]
  have hg_nn : 0 ≤ g ((2 : ℝ) ^ (4 / ε)) :=
    ((isDimIndepBoundingFn_def g).mp hg).1 _ (Real.one_le_rpow (by norm_num) (by positivity))
  linarith

private lemma edgeExpansion_eq_component_add_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} {χ : G.EdgeLabeling (Fin (m + 2))}
    (hreg : G.IsRegularOfDegree (m + 2)) (hprop : G.IsProperEdgeColoring χ)
    (hloop : (contractExceptColor χ (Fin.last (m + 1))).Loopless)
    (C₀ : (deleteColor χ (Fin.last (m + 1))).ConnectedComponent)
    [Fintype C₀] [DecidableEq C₀] [DecidableRel C₀.toSimpleGraph.Adj]
    {U : Finset V} (hU : U.Nonempty) (hsub : ∀ u ∈ U, u ∈ C₀) :
    ∃ U' : Finset C₀, U'.Nonempty ∧ U'.card = U.card ∧
      edgeExpansion G U = edgeExpansion C₀.toSimpleGraph U' + 1 := by
  classical
  let H := deleteColor χ (Fin.last (m + 1))
  let U' : Finset C₀ := U.subtype (· ∈ C₀)
  have hU'_card : U'.card = U.card := by rw [Finset.card_subtype, Finset.filter_eq_self.mpr hsub]
  let cutG : Finset (V × V) := {p : V × V | p.1 ∈ U ∧ p.2 ∉ U ∧ G.Adj p.1 p.2}
  have hcutH : (cutG.filter fun p ↦ H.Adj p.1 p.2).card = C₀.toSimpleGraph.edgeCutCount U' := by
    rw [C₀.toSimpleGraph.edgeCutCount_eq_card_filter]
    refine (Finset.card_bij (fun q _ ↦ (q.1.1, q.2.1)) ?_ ?_ ?_).symm
    · rintro ⟨⟨u, _⟩, ⟨v, _⟩⟩ hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, U', Finset.mem_subtype] at hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hq.1, hq.2.1, deleteColor_le χ (Fin.last (m + 1)) hq.2.2⟩, hq.2.2⟩
    · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h; obtain ⟨ha, hb⟩ := Prod.mk.inj h
      exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
    · rintro ⟨u, v⟩ hp
      simp only [cutG, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(⟨u, hsub u hp.1.1⟩, ⟨v, C₀.mem_supp_of_adj_mem_supp (hsub u hp.1.1) hp.2⟩), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, U', Finset.mem_subtype]
      exact ⟨hp.1.1, hp.1.2.1, hp.2⟩
  have hcol_last : ∀ u v (h : G.Adj u v), ¬ H.Adj u v → χ.get u v h = Fin.last (m + 1) :=
    fun u v h hnH ↦ by_contradiction fun hne ↦ hnH (deleteColor_adj.mpr ⟨h, hne⟩)
  have hcutNotH : (cutG.filter fun p ↦ ¬ H.Adj p.1 p.2).card = U.card := by
    refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ by
      simp only [cutG, Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hp.1.1) ?_ ?_
    · rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ hu_eq; dsimp only at hu_eq; subst hu_eq
      simp only [cutG, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact Prod.ext rfl ((SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hprop)
        u₁ v₁ v₂ hp₁.1.2.2 hp₂.1.2.2
        ((hcol_last _ _ hp₁.1.2.2 hp₁.2).trans (hcol_last _ _ hp₂.1.2.2 hp₂.2).symm))
    · intro u huU
      obtain ⟨v, ⟨hadj, hcol⟩, _⟩ := existsUnique_color_neighbor hreg hprop u (Fin.last (m + 1))
      have hvU : v ∉ U := fun hvU ↦
        (loopless_contractExceptColor_iff χ (Fin.last (m + 1))).mp hloop hadj hcol <|
          ((SimpleGraph.ConnectedComponent.mem_supp_iff C₀ u).mp (hsub u huU)).trans
            ((SimpleGraph.ConnectedComponent.mem_supp_iff C₀ v).mp (hsub v hvU)).symm
      exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, huU, hvU, hadj⟩, fun hH ↦ (deleteColor_adj.mp hH).2
          ((SimpleGraph.EdgeLabeling.get_eq _ _ _ _).trans hcol)⟩, rfl⟩
  have hcutG : G.edgeCutCount U = C₀.toSimpleGraph.edgeCutCount U' + U.card := by
    rw [G.edgeCutCount_eq_card_filter]; change cutG.card = _
    rw [← Finset.card_filter_add_card_filter_not (s := cutG) (p := fun p ↦ H.Adj p.1 p.2),
      ← hcutH, ← hcutNotH]
  refine ⟨U', Finset.card_pos.mp (hU'_card ▸ hU.card_pos), hU'_card, ?_⟩
  rw [edgeExpansion_def, edgeExpansion_def, hcutG, Nat.cast_add, add_div,
    div_self (Nat.cast_pos.mpr hU.card_pos).ne', hU'_card]

private lemma crossEdgeCount_le_card_left {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {χ : G.EdgeLabeling (Fin d)}
    (hprop : G.IsProperEdgeColoring χ) (i : Fin d) {A U : Finset V}
    (C : (deleteColor χ i).ConnectedComponent)
    (hA : ∀ u, u ∈ A ↔ u ∈ U ∧ (deleteColor χ i).connectedComponentMk u = C) :
    crossEdgeCount G A (U \ A) ≤ A.card := by
  have hcol : ∀ u v (h : G.Adj u v), u ∈ A → v ∈ U \ A → χ.get u v h = i := fun u v h hu hv ↦
    by_contradiction fun hne ↦ (Finset.mem_sdiff.mp hv).2 ((hA v).mpr ⟨(Finset.mem_sdiff.mp hv).1,
      (SimpleGraph.ConnectedComponent.sound (deleteColor_adj.mpr ⟨h, hne⟩).reachable).symm.trans
        ((hA u).mp hu).2⟩)
  rw [crossEdgeCount_def]
  refine Finset.card_le_card_of_injOn Prod.fst (fun p hp ↦ by
    rw [Finset.mem_coe, SimpleGraph.mem_interedges_iff] at hp; exact hp.1) ?_
  rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ hu_eq; dsimp only at hu_eq; subst hu_eq
  rw [Finset.mem_coe, SimpleGraph.mem_interedges_iff] at hp₁ hp₂
  exact Prod.ext rfl ((SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hprop) u₁ v₁ v₂
    hp₁.2.2 hp₂.2.2 ((hcol _ _ hp₁.2.2 hp₁.1 hp₁.2.1).trans (hcol _ _ hp₂.2.2 hp₂.1 hp₂.2.1).symm))

private lemma crossEdgeCount_le_card_image {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {χ : G.EdgeLabeling (Fin d)}
    {i : Fin d} (hsimp : (contractExceptColor χ i).Simple)
    [DecidableEq (deleteColor χ i).ConnectedComponent] {A U : Finset V}
    (C : (deleteColor χ i).ConnectedComponent)
    (hA : ∀ u, u ∈ A ↔ u ∈ U ∧ (deleteColor χ i).connectedComponentMk u = C) :
    crossEdgeCount G A (U \ A) ≤ (U.image (deleteColor χ i).connectedComponentMk).card := by
  let H := deleteColor χ i
  have hv_ne : ∀ v ∈ U \ A, H.connectedComponentMk v ≠ C := fun v hv hc ↦
    (Finset.mem_sdiff.mp hv).2 ((hA v).mpr ⟨(Finset.mem_sdiff.mp hv).1, hc⟩)
  have hcol : ∀ u v (h : G.Adj u v), u ∈ A → v ∈ U \ A → χ.get u v h = i := fun u v h hu hv ↦
    by_contradiction fun hne ↦ hv_ne v hv <|
      (SimpleGraph.ConnectedComponent.sound (deleteColor_adj.mpr ⟨h, hne⟩).reachable).symm.trans
        ((hA u).mp hu).2
  rw [crossEdgeCount_def]
  refine Finset.card_le_card_of_injOn (fun p ↦ H.connectedComponentMk p.2) (fun p hp ↦ by
    rw [Finset.mem_coe, SimpleGraph.mem_interedges_iff] at hp
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨p.2, (Finset.mem_sdiff.mp hp.2.1).1, rfl⟩)) ?_
  rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ hv_cc; dsimp only at hv_cc
  rw [Finset.mem_coe, SimpleGraph.mem_interedges_iff] at hp₁ hp₂
  have hu₁C : H.connectedComponentMk u₁ = C := ((hA u₁).mp hp₁.1).2
  have hsym := ((simple_contractExceptColor_iff χ i).mp hsimp).2 hp₁.2.2 hp₂.2.2
    (hcol _ _ hp₁.2.2 hp₁.1 hp₁.2.1) (hcol _ _ hp₂.2.2 hp₂.1 hp₂.2.1)
    (hu₁C.trans ((hA u₂).mp hp₂.1).2.symm) hv_cc
  rw [Sym2.eq_iff] at hsym
  rcases hsym with ⟨hu, hv⟩ | ⟨hu, _⟩
  · exact Prod.ext hu hv
  · exact False.elim (hv_ne v₂ hp₂.2.1 ((congrArg H.connectedComponentMk hu).symm.trans hu₁C))

private lemma binEntropy_div_log_two_ge_mul_logb {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) :
    p * Real.logb 2 p⁻¹ ≤ Real.binEntropy p / Real.log 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : 0 ≤ Real.negMulLog (1 - p) := Real.negMulLog_nonneg (by linarith) (by linarith)
  rw [Real.negMulLog_def] at hterm; dsimp only at hterm
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def, Real.logb,
    Real.log_inv, mul_div_assoc', div_le_div_iff_of_pos_right hlog2_pos]
  dsimp only; linarith

private lemma two_mul_le_mul_binEntropy {x ε : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) (hε : 0 < ε)
    (hle : x ≤ (2 : ℝ) ^ (-(2 / ε))) : 2 * x ≤ ε * (Real.binEntropy x / Real.log 2) := by
  have hinv : (2 : ℝ) ^ (2 / ε) ≤ x⁻¹ := by
    rw [← inv_inv ((2 : ℝ) ^ (2 / ε)), ← Real.rpow_neg (by norm_num)]
    exact inv_anti₀ hx₀ hle
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (Real.rpow_pos_of_pos (by norm_num) _) hinv
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  calc 2 * x = ε * (x * (2 / ε)) := by field_simp
    _ ≤ ε * (x * Real.logb 2 x⁻¹) := by gcongr
    _ ≤ ε * (Real.binEntropy x / Real.log 2) := by
        gcongr; exact binEntropy_div_log_two_ge_mul_logb hx₀ hx₁

private lemma bootstrap_ineq_of_crossEdgeCount_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B U : Finset V}
    (hdisj : Disjoint A B) (hunion : A ∪ B = U) (hA : A.Nonempty) (hB : B.Nonempty) {M ε : ℝ}
    (hboundA : M - ε * Real.logb 2 (A.card : ℝ) ≤ edgeExpansion G A)
    (hboundB : M - ε * Real.logb 2 (B.card : ℝ) ≤ edgeExpansion G B)
    (hcross : 2 * (crossEdgeCount G A B : ℝ) / (U.card : ℝ) ≤
      ε * (Real.binEntropy ((A.card : ℝ) / (U.card : ℝ)) / Real.log 2)) :
    M - ε * Real.logb 2 (U.card : ℝ) ≤ edgeExpansion G U := by
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hU_card : A.card + B.card = U.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hU_pos : (0 : ℝ) < (U.card : ℝ) :=
    Nat.cast_pos.mpr (hU_card ▸ Nat.add_pos_left hA.card_pos _)
  let s : ℝ := (U.card : ℝ); let p : ℝ := (A.card : ℝ) / s; let q : ℝ := (B.card : ℝ) / s
  have hp_pos : 0 < p := div_pos hA_pos hU_pos
  have hq_pos : 0 < q := div_pos hB_pos hU_pos
  have hpq : p + q = 1 := by
    dsimp [p, q, s]; rw [← add_div, div_eq_one_iff_eq hU_pos.ne']; exact_mod_cast hU_card
  have hcutA : (A.card : ℝ) * (M - ε * Real.logb 2 (A.card : ℝ)) ≤ (G.edgeCutCount A : ℝ) := by
    rw [edgeExpansion_def, le_div_iff₀ hA_pos] at hboundA; linarith
  have hcutB : (B.card : ℝ) * (M - ε * Real.logb 2 (B.card : ℝ)) ≤ (G.edgeCutCount B : ℝ) := by
    rw [edgeExpansion_def, le_div_iff₀ hB_pos] at hboundB; linarith
  have hdecomp : (G.edgeCutCount U : ℝ) =
      (G.edgeCutCount A : ℝ) + (G.edgeCutCount B : ℝ) - 2 * (crossEdgeCount G A B : ℝ) := by
    have hnat := edgeCutCount_union_add_two_mul_crossEdgeCount G hdisj; rw [hunion] at hnat
    linarith [show (G.edgeCutCount U : ℝ) + 2 * (crossEdgeCount G A B : ℝ) =
      (G.edgeCutCount A : ℝ) + (G.edgeCutCount B : ℝ) by exact_mod_cast hnat]
  have hent_eq : Real.binEntropy p / Real.log 2 = -(p * Real.logb 2 p + q * Real.logb 2 q) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    dsimp only; rw [show 1 - p = q by linarith, Real.logb, Real.logb]; ring
  have hdiv : M - ε * Real.logb 2 s + ε * (Real.binEntropy p / Real.log 2) ≤
      (G.edgeCutCount A : ℝ) / s + (G.edgeCutCount B : ℝ) / s := by
    rw [← add_div, le_div_iff₀ hU_pos, mul_comm]
    calc s * (M - ε * Real.logb 2 s + ε * (Real.binEntropy p / Real.log 2))
        = (p * s) * (M - ε * (Real.logb 2 p + Real.logb 2 s)) +
            (q * s) * (M - ε * (Real.logb 2 q + Real.logb 2 s)) := by
          rw [hent_eq]; linear_combination s * (M - ε * Real.logb 2 s) * hpq.symm
      _ = (A.card : ℝ) * (M - ε * Real.logb 2 (A.card : ℝ)) +
            (B.card : ℝ) * (M - ε * Real.logb 2 (B.card : ℝ)) := by
          rw [← Real.logb_mul hp_pos.ne' hU_pos.ne', ← Real.logb_mul hq_pos.ne' hU_pos.ne',
            show p * s = (A.card : ℝ) by dsimp [p, s]; exact div_mul_cancel₀ _ hU_pos.ne',
            show q * s = (B.card : ℝ) by dsimp [q, s]; exact div_mul_cancel₀ _ hU_pos.ne']
      _ ≤ (G.edgeCutCount A : ℝ) + (G.edgeCutCount B : ℝ) := add_le_add hcutA hcutB
  rw [edgeExpansion_def]; change _ ≤ (G.edgeCutCount U : ℝ) / s; rw [hdecomp, sub_div, add_div]
  linarith

private lemma bootstrap_mechanism_aux {g : ℝ → ℝ} (hg : IsDimIndepBoundingFn.{u} g)
    (hmono : MonotoneOn g (Set.Ici 1)) (h2 : 1 ≤ g 2) {ε : ℝ} (hε : 0 < ε) :
    ∀ (d : ℕ), ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] (χ : G.EdgeLabeling (Fin d)), IsWeaklyDualSystolic G d χ →
        ∀ U : Finset V, U.Nonempty →
          (d : ℝ) - bootstrapOp ε g (U.card : ℝ) ≤ edgeExpansion G U := by
  intro d
  induction d with
  | zero =>
    intro V _ _ G _ χ hG _ _; exact False.elim ((isWeaklyDualSystolic_zero G χ).mp hG)
  | succ n ih_d =>
    cases n with
    | zero =>
      intro V _ _ G _ χ hG U hU
      by_cases hU1 : U.card = 1
      · exact bootstrap_base_card_one hg hε hG hU1
      · rw [bootstrapOp_apply]
        have hlog_ge : 1 ≤ Real.logb 2 (U.card : ℝ) :=
          logb_two_ge_one (by have := hU.card_pos; exact_mod_cast (by omega : 2 ≤ U.card))
        have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (4 / ε) := Real.one_le_rpow (by norm_num) (by positivity)
        have hg_nn : 0 ≤ g ((2 : ℝ) ^ (4 / ε)) := ((isDimIndepBoundingFn_def g).mp hg).1 _ hpow_ge
        have hrhs : (1 : ℝ) - (g ((2 : ℝ) ^ (4 / ε)) + ε * Real.logb 2 (U.card : ℝ)) ≤ 0 := by
          by_cases hε4 : ε ≤ 4
          · have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (4 / ε) := (Real.rpow_one 2).symm.trans_le
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) ((one_le_div hε).mpr hε4))
            have := h2.trans (hmono (by norm_num) hpow_ge h2pow)
            nlinarith [mul_nonneg hε.le (by linarith : 0 ≤ Real.logb 2 (U.card : ℝ))]
          · nlinarith [lt_of_not_ge hε4]
        exact (by simpa using hrhs : ((0 + 1 : ℕ) : ℝ) - _ ≤ 0).trans (edgeExpansion_nonneg G U)
    | succ m =>
      intro V _ _ G _ χ hG U hU
      suffices hstrong : ∀ (s : ℕ), ∀ {V' : Type u} [Fintype V'] [DecidableEq V']
          (G' : SimpleGraph V') [DecidableRel G'.Adj] (χ' : G'.EdgeLabeling (Fin (m + 2))),
          IsWeaklyDualSystolic G' (m + 2) χ' → ∀ U' : Finset V', U'.Nonempty → U'.card = s →
            ((m + 2 : ℕ) : ℝ) - bootstrapOp ε g (U'.card : ℝ) ≤ edgeExpansion G' U' from
        hstrong U.card G χ hG U hU rfl
      intro s
      induction s using Nat.strong_induction_on with
      | ind s ih_s =>
        intro V' _ _ G' _ χ' hG' U' hU' hU's
        by_cases hU1 : U'.card = 1
        · exact bootstrap_base_card_one hg hε hG' hU1
        · by_cases hlt_pow : (U'.card : ℝ) < (2 : ℝ) ^ (4 / ε)
          · rw [bootstrapOp_apply]
            have hU1_le : (1 : ℝ) ≤ (U'.card : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt hU'.card_pos
            have hg_le := hmono hU1_le (hU1_le.trans hlt_pow.le) hlt_pow.le
            have hlog_nn := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hU1_le
            nlinarith [((isDimIndepBoundingFn_def g).mp hg).2 G' (m + 2) χ' hG' U' hU']
          · have hge_pow : (2 : ℝ) ^ (4 / ε) ≤ (U'.card : ℝ) := le_of_not_gt hlt_pow
            classical
            rcases (isWeaklyDualSystolic_succ_succ G' m χ').mp hG' with ⟨hwp, hsimp, hcomps⟩
            rcases (isWeakPseudoCube_succ_succ G' m χ').mp hwp with ⟨hreg, hprop, hloop, _⟩
            let H := deleteColor χ' (Fin.last (m + 1))
            let K : Finset H.ConnectedComponent := U'.image H.connectedComponentMk
            have hK_ne : K.Nonempty := hU'.image H.connectedComponentMk
            by_cases hK1 : K.card = 1
            · obtain ⟨C₀, hKC⟩ := Finset.card_eq_one.mp hK1
              have hsub : ∀ u ∈ U', u ∈ C₀ := fun u hu ↦
                (SimpleGraph.ConnectedComponent.mem_supp_iff C₀ u).mpr
                  (Finset.mem_singleton.mp (hKC ▸ Finset.mem_image_of_mem _ hu))
              let _ : Fintype C₀ := Fintype.ofFinite C₀
              obtain ⟨W, hW_ne, hW_card, hW_exp⟩ :=
                edgeExpansion_eq_component_add_one hreg hprop hloop C₀ hU' hsub
              have hih_C := ih_d C₀.toSimpleGraph (restrictColoringLast χ' C₀) (hcomps C₀) W hW_ne
              rw [hW_card] at hih_C; rw [hW_exp]; push_cast at hih_C ⊢; linarith
            · have hK2 : 1 < K.card := by have := hK_ne.card_pos; omega
              have hs_pos : (0 : ℝ) < (U'.card : ℝ) := Nat.cast_pos.mpr hU'.card_pos
              let part : H.ConnectedComponent → Finset V' :=
                fun C ↦ U'.filter fun u ↦ H.connectedComponentMk u = C
              have hpart_bounds : ∀ C ∈ K, (part C).Nonempty ∧ (U' \ part C).Nonempty ∧
                  (part C).card < U'.card ∧
                  ((m + 2 : ℕ) : ℝ) - g ((2 : ℝ) ^ (4 / ε)) -
                      ε * Real.logb 2 ((part C).card : ℝ) ≤ edgeExpansion G' (part C) ∧
                  ((m + 2 : ℕ) : ℝ) - g ((2 : ℝ) ^ (4 / ε)) -
                      ε * Real.logb 2 ((U' \ part C).card : ℝ) ≤
                    edgeExpansion G' (U' \ part C) := by
                intro C hCK
                obtain ⟨u₀, hu₀U, hu₀C⟩ := Finset.mem_image.mp hCK
                have hA_ne : (part C).Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨hu₀U, hu₀C⟩⟩
                obtain ⟨C', hC'e⟩ := Finset.card_pos.mp
                  (by rw [Finset.card_erase_of_mem hCK]; omega : 0 < (K.erase C).card)
                obtain ⟨hC'ne, hC'K⟩ := Finset.mem_erase.mp hC'e
                obtain ⟨u₁, hu₁U, hu₁C⟩ := Finset.mem_image.mp hC'K
                have hB_ne : (U' \ part C).Nonempty := ⟨u₁, Finset.mem_sdiff.mpr
                  ⟨hu₁U, fun hmem ↦ hC'ne (hu₁C.symm.trans (Finset.mem_filter.mp hmem).2)⟩⟩
                have hsum : (part C).card + (U' \ part C).card = U'.card := by
                  rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
                    Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
                have hih_A := ih_s (part C).card (by have := hB_ne.card_pos; omega) G' χ' hG'
                  (part C) hA_ne rfl
                have hih_B := ih_s (U' \ part C).card (by have := hA_ne.card_pos; omega) G' χ' hG'
                  (U' \ part C) hB_ne rfl
                rw [bootstrapOp_apply] at hih_A hih_B
                refine ⟨hA_ne, hB_ne, by have := hB_ne.card_pos; omega, by linarith, by linarith⟩
              rw [bootstrapOp_apply]
              by_cases hcase1 : ∃ C ∈ K,
                  ((part C).card : ℝ) / (U'.card : ℝ) ≤ (2 : ℝ) ^ (-(2 / ε))
              · obtain ⟨C, hCK, hp_le⟩ := hcase1
                obtain ⟨hA_ne, hB_ne, hA_lt_U, hboundA, hboundB⟩ := hpart_bounds C hCK
                let p : ℝ := ((part C).card : ℝ) / (U'.card : ℝ)
                have hp_pos : 0 < p := div_pos (Nat.cast_pos.mpr hA_ne.card_pos) hs_pos
                have hp_lt1 : p < 1 := (div_lt_one hs_pos).mpr (by exact_mod_cast hA_lt_U)
                have hcross_real :
                    2 * (crossEdgeCount G' (part C) (U' \ part C) : ℝ) / (U'.card : ℝ) ≤
                      2 * p := by
                  have hcr : (crossEdgeCount G' (part C) (U' \ part C) : ℝ) ≤ ((part C).card : ℝ) :=
                    Nat.cast_le.mpr (crossEdgeCount_le_card_left hprop (Fin.last (m + 1)) C
                      (fun _ ↦ Finset.mem_filter))
                  dsimp [p]; rw [mul_div_assoc', div_le_div_iff_of_pos_right hs_pos]; linarith
                simpa [sub_sub] using bootstrap_ineq_of_crossEdgeCount_bound
                  disjoint_sdiff_self_right
                  (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)) hA_ne hB_ne
                  hboundA hboundB
                  (hcross_real.trans (two_mul_le_mul_binEntropy hp_pos hp_lt1 hε hp_le))
              · push Not at hcase1
                have hsum_probs : ∑ C ∈ K, ((part C).card : ℝ) / (U'.card : ℝ) = 1 := by
                  have hsum : ∑ C ∈ K, (part C).card = U'.card :=
                    (Finset.card_eq_sum_card_fiberwise fun u hu ↦
                      Finset.mem_image_of_mem H.connectedComponentMk hu).symm
                  rw [← Finset.sum_div, ← Nat.cast_sum, hsum, div_self hs_pos.ne']
                have hsum_strict : ∀ c : ℝ,
                    (∀ C ∈ K, c < ((part C).card : ℝ) / (U'.card : ℝ)) →
                      (K.card : ℝ) * c < 1 := fun c hc ↦ by
                  calc (K.card : ℝ) * c = ∑ _C ∈ K, c := by rw [Finset.sum_const, nsmul_eq_mul]
                    _ < ∑ C ∈ K, ((part C).card : ℝ) / (U'.card : ℝ) :=
                        Finset.sum_lt_sum (fun C hCK ↦ (hc C hCK).le)
                          ⟨hK_ne.choose, hK_ne.choose_spec, hc _ hK_ne.choose_spec⟩
                    _ = 1 := hsum_probs
                have hK_le_pow : (K.card : ℝ) ≤ (2 : ℝ) ^ (2 / ε) := by
                  have hlt := (lt_div_iff₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)
                    (-(2 / ε)))).mpr (hsum_strict _ hcase1)
                  rw [one_div, Real.rpow_neg (by norm_num), inv_inv] at hlt; exact hlt.le
                have hexists_half : ∃ C ∈ K, ((part C).card : ℝ) / (U'.card : ℝ) ≤ (2 : ℝ)⁻¹ := by
                  by_contra hno; push Not at hno
                  have hK2R : (2 : ℝ) ≤ (K.card : ℝ) := by exact_mod_cast hK2
                  linarith [hsum_strict _ hno]
                obtain ⟨C, hCK, hp_half⟩ := hexists_half
                obtain ⟨hA_ne, hB_ne, _, hboundA, hboundB⟩ := hpart_bounds C hCK
                let x₀ : ℝ := (2 : ℝ) ^ (-(2 / ε))
                let p : ℝ := ((part C).card : ℝ) / (U'.card : ℝ)
                have hx₀_pos : 0 < x₀ := Real.rpow_pos_of_pos (by norm_num) _
                have hx₀_lt_p : x₀ < p := hcase1 C hCK
                have hent_mono : Real.binEntropy x₀ ≤ Real.binEntropy p :=
                  Real.binEntropy_strictMonoOn.monotoneOn ⟨hx₀_pos.le, hx₀_lt_p.le.trans hp_half⟩
                    ⟨(hx₀_pos.trans hx₀_lt_p).le, hp_half⟩ hx₀_lt_p.le
                have hent_lower : 2 * x₀ ≤ ε * (Real.binEntropy p / Real.log 2) :=
                  (two_mul_le_mul_binEntropy hx₀_pos
                    (lt_of_lt_of_le hx₀_lt_p (hp_half.trans (by norm_num))) hε le_rfl).trans
                      (by gcongr)
                have hcross_real :
                    2 * (crossEdgeCount G' (part C) (U' \ part C) : ℝ) / (U'.card : ℝ) ≤
                      2 * x₀ := by
                  have hcross_le_pow : (crossEdgeCount G' (part C) (U' \ part C) : ℝ) ≤
                      (2 : ℝ) ^ (2 / ε) :=
                    (Nat.cast_le.mpr (crossEdgeCount_le_card_image hsimp C
                      (fun _ ↦ Finset.mem_filter))).trans hK_le_pow
                  calc 2 * (crossEdgeCount G' (part C) (U' \ part C) : ℝ) / (U'.card : ℝ)
                      ≤ 2 * (2 : ℝ) ^ (2 / ε) / (2 : ℝ) ^ (4 / ε) := by gcongr
                    _ = 2 * x₀ := by
                        dsimp [x₀]; rw [mul_div_assoc, ← Real.rpow_sub (by norm_num)]; congr 2; ring
                simpa [sub_sub] using bootstrap_ineq_of_crossEdgeCount_bound
                  disjoint_sdiff_self_right
                  (Finset.union_sdiff_of_subset (Finset.filter_subset _ _))
                  hA_ne hB_ne hboundA hboundB (hcross_real.trans hent_lower)

/-- **Bootstrapping lemma** (`main.tex:1209-1215`, proof `1217-1307`): if `g` is a
dimension-independent bounding function that is monotone non-decreasing on `[1, ∞)` with
`1 ≤ g 2`, then for every `ε > 0`, `bootstrapOp ε g` is also a dimension-independent bounding
function. -/
theorem bootstrap_mechanism {g : ℝ → ℝ} (hg : IsDimIndepBoundingFn.{u} g)
    (hmono : MonotoneOn g (Set.Ici 1)) (h2 : 1 ≤ g 2) {ε : ℝ} (hε : 0 < ε) :
    IsDimIndepBoundingFn.{u} (bootstrapOp ε g) := by
  rw [isDimIndepBoundingFn_def]
  refine ⟨fun s hs ↦ ?_, fun {V} _ _ G _ d χ hG U hU ↦
      bootstrap_mechanism_aux hg hmono h2 hε d G χ hG U hU⟩
  rw [bootstrapOp_apply]
  have hg_nn : 0 ≤ g ((2 : ℝ) ^ (4 / ε)) :=
    ((isDimIndepBoundingFn_def g).mp hg).1 _ (Real.one_le_rpow (by norm_num) (by positivity))
  have hlog_nn : 0 ≤ Real.logb 2 s := Real.logb_nonneg (by norm_num) hs
  positivity

end Bootstrap

/-! ### 2. Logarithmic Roots and the Recursive Coefficient Sequence -/

section LogRoots

/-- Coefficient recurrence `c' = (4 c^ℓ ℓ)^{1/(ℓ+1)} + (4 (c/ℓ)^ℓ)^{1/(ℓ+1)}`
(`main.tex:1333-1335`). -/
noncomputable def nextLogRootCoeff (ℓ : ℕ) (c : ℝ) : ℝ :=
  (4 * c ^ ℓ * (ℓ : ℝ)) ^ (1 / ((ℓ + 1 : ℕ) : ℝ)) +
    (4 * (c / (ℓ : ℝ)) ^ ℓ) ^ (1 / ((ℓ + 1 : ℕ) : ℝ))

/-- Definitional expansion of `nextLogRootCoeff`. -/
theorem nextLogRootCoeff_def (ℓ : ℕ) (c : ℝ) :
    nextLogRootCoeff ℓ c =
      (4 * c ^ ℓ * (ℓ : ℝ)) ^ (1 / ((ℓ + 1 : ℕ) : ℝ)) +
        (4 * (c / (ℓ : ℝ)) ^ ℓ) ^ (1 / ((ℓ + 1 : ℕ) : ℝ)) := by
  rw [nextLogRootCoeff.eq_1]

/-- For `1 ≤ ℓ` and `1 ≤ c`, `1 ≤ nextLogRootCoeff ℓ c` (`main.tex:1334, 1358-1360`). -/
theorem one_le_nextLogRootCoeff {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {c : ℝ} (hc : 1 ≤ c) :
    1 ≤ nextLogRootCoeff ℓ c := by
  rw [nextLogRootCoeff_def]
  have hℓR : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hbase1 : 1 ≤ 4 * c ^ ℓ * (ℓ : ℝ) := by have := one_le_pow₀ hc (n := ℓ); nlinarith
  have h1 := Real.one_le_rpow hbase1 (by positivity : (0 : ℝ) ≤ 1 / ((ℓ + 1 : ℕ) : ℝ))
  have h2 := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 4 * (c / (ℓ : ℝ)) ^ ℓ)
    (1 / ((ℓ + 1 : ℕ) : ℝ))
  linarith

private lemma bootstrapOp_log_root_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {c : ℝ} (hc : 1 ≤ c)
    {s : ℝ} (hs : 2 ≤ s) :
    let a : ℝ := (ℓ : ℝ)
    let b : ℝ := ((ℓ + 1 : ℕ) : ℝ)
    let ε : ℝ := (c * (4 : ℝ) ^ (1 / a) / (a * Real.logb 2 s)) ^ (a / b)
    bootstrapOp ε (fun x ↦ c * (Real.logb 2 x) ^ (1 / a)) s =
      nextLogRootCoeff ℓ c * (Real.logb 2 s) ^ (1 / b) := by
  intro a b ε
  have ha_pos : 0 < a := by dsimp [a]; exact_mod_cast hℓ
  have hb_eq : b = a + 1 := by dsimp [a, b]; push_cast; ring
  have hL_pos : 0 < Real.logb 2 s := by linarith [logb_two_ge_one hs]
  let L : ℝ := Real.logb 2 s; let A : ℝ := c * (4 : ℝ) ^ (1 / a)
  have hA_pos : 0 < A := by positivity
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos (by positivity) _
  have hA_pow : A ^ a = 4 * c ^ ℓ := by
    dsimp [A]; rw [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_mul (by norm_num),
      one_div_mul_cancel ha_pos.ne', Real.rpow_one, Real.rpow_natCast]; ring
  have hterm1 : c * (Real.logb 2 ((2 : ℝ) ^ (4 / ε))) ^ (1 / a) =
      (4 * c ^ ℓ * a) ^ (1 / b) * L ^ (1 / b) := by
    rw [Real.logb_rpow (by norm_num) (by norm_num), Real.div_rpow (by norm_num) hε_pos.le,
      mul_div_assoc']
    have hε_pow : ε ^ (1 / a) = (A / (a * L)) ^ (1 / b) := by
      dsimp [ε]; rw [← Real.rpow_mul (by positivity)]; congr 1; field_simp
    have hdiv_A : A / A ^ (1 / b) = (A ^ a) ^ (1 / b) := by
      rw [← Real.rpow_mul hA_pos.le]; conv_lhs => lhs; rw [← Real.rpow_one A]
      rw [← Real.rpow_sub hA_pos]; congr 1; rw [hb_eq]; field_simp; ring
    rw [show c * (4 : ℝ) ^ (1 / a) = A from rfl, hε_pow,
      Real.div_rpow hA_pos.le (by positivity), div_div_eq_mul_div, mul_div_right_comm,
      hdiv_A, hA_pow, Real.mul_rpow ha_pos.le hL_pos.le, ← mul_assoc,
      ← Real.mul_rpow (by positivity) ha_pos.le]
  have hterm2 : ε * L = (4 * (c / a) ^ ℓ) ^ (1 / b) * L ^ (1 / b) := by
    have hε_split : ε = (A / a) ^ (a / b) / L ^ (a / b) := by
      dsimp [ε]
      rw [show A / (a * L) = (A / a) / L by ring, Real.div_rpow (by positivity) hL_pos.le]
    have hdiv_L : L / L ^ (a / b) = L ^ (1 / b) := by
      conv_lhs => lhs; rw [← Real.rpow_one L]
      rw [← Real.rpow_sub hL_pos]; congr 1; rw [hb_eq]; field_simp; ring
    have hAa_pow : (A / a) ^ (a / b) = (4 * (c / a) ^ ℓ) ^ (1 / b) := by
      rw [show a / b = a * (1 / b) by ring, Real.rpow_mul (by positivity),
        Real.div_rpow hA_pos.le ha_pos.le, hA_pow, Real.rpow_natCast, div_pow, mul_div_assoc]
    rw [hε_split, div_mul_eq_mul_div, mul_div_assoc, hdiv_L, hAa_pow]
  rw [bootstrapOp_apply, hterm1, hterm2, ← add_mul, nextLogRootCoeff_def]

/-- Iterated logarithmic-root lemma (`main.tex:1325-1336`, proof `1337-1361`): if
`s ↦ c * (log₂ s)^{1/ℓ}` is a dimension-independent bounding function with `1 ≤ ℓ` and `1 ≤ c`,
then `s ↦ nextLogRootCoeff ℓ c * (log₂ s)^{1/(ℓ+1)}` is also a dimension-independent bounding
function. -/
theorem log_roots {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {c : ℝ} (hc : 1 ≤ c)
    (hg : IsDimIndepBoundingFn.{u} (fun s ↦ c * (Real.logb 2 s) ^ (1 / (ℓ : ℝ)))) :
    IsDimIndepBoundingFn.{u}
      (fun s ↦ nextLogRootCoeff ℓ c * (Real.logb 2 s) ^ (1 / ((ℓ + 1 : ℕ) : ℝ))) := by
  have hmono : MonotoneOn (fun s ↦ c * (Real.logb 2 s) ^ (1 / (ℓ : ℝ))) (Set.Ici 1) :=
    fun x hx y _ hxy ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (Real.logb_nonneg (by norm_num) hx) (Real.logb_le_logb_of_le (by norm_num)
        (by linarith [Set.mem_Ici.mp hx]) hxy) (by positivity)) (by linarith)
  have h2 : 1 ≤ c * (Real.logb 2 2) ^ (1 / (ℓ : ℝ)) := by
    simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using hc
  rw [isDimIndepBoundingFn_def]
  refine ⟨fun s hs ↦ mul_nonneg (by linarith [one_le_nextLogRootCoeff hℓ hc])
    (Real.rpow_nonneg (Real.logb_nonneg (by norm_num) hs) _), ?_⟩
  intro V _ _ G _ d χ hG U hU
  by_cases hU1 : U.card = 1
  · rw [edgeExpansion_singleton_of_isWeaklyDualSystolic hG hU1, hU1, Nat.cast_one,
      Real.logb_one, Real.zero_rpow (by positivity), mul_zero, sub_zero]
  · have hU2_real : (2 : ℝ) ≤ (U.card : ℝ) := by
      have := hU.card_pos; exact_mod_cast (by omega : 2 ≤ U.card)
    have hL_pos : 0 < Real.logb 2 (U.card : ℝ) := by linarith [logb_two_ge_one hU2_real]
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
    let ε : ℝ := (c * (4 : ℝ) ^ (1 / (ℓ : ℝ)) /
      ((ℓ : ℝ) * Real.logb 2 (U.card : ℝ))) ^ ((ℓ : ℝ) / ((ℓ + 1 : ℕ) : ℝ))
    have hε_pos : 0 < ε := Real.rpow_pos_of_pos (by positivity) _
    have hboot := ((isDimIndepBoundingFn_def _).mp
      (bootstrap_mechanism hg hmono h2 hε_pos)).2 G d χ hG U hU
    rwa [bootstrapOp_log_root_eq hℓ hc hU2_real] at hboot

/-- Recursive coefficient sequence `c_1 = 1`, `c_{ℓ+1} = nextLogRootCoeff ℓ c_ℓ`
(`main.tex:1368-1369`). -/
noncomputable def logRootCoeff : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n + 2 => nextLogRootCoeff (n + 1) (logRootCoeff (n + 1))

@[simp]
theorem logRootCoeff_zero : logRootCoeff 0 = 1 := by rw [logRootCoeff.eq_1]

@[simp]
theorem logRootCoeff_one : logRootCoeff 1 = 1 := by rw [logRootCoeff.eq_2]

/-- Recursive step for `logRootCoeff` at `n + 2`. -/
theorem logRootCoeff_add_two (n : ℕ) :
    logRootCoeff (n + 2) = nextLogRootCoeff (n + 1) (logRootCoeff (n + 1)) := by
  rw [logRootCoeff.eq_3]

/-- Recursive step for `logRootCoeff (ℓ + 1)` when `1 ≤ ℓ`. -/
theorem logRootCoeff_succ {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    logRootCoeff (ℓ + 1) = nextLogRootCoeff ℓ (logRootCoeff ℓ) := by
  cases ℓ with | zero => omega | succ n => exact logRootCoeff_add_two n

/-- Every coefficient `logRootCoeff ℓ` is at least `1`. -/
theorem one_le_logRootCoeff : ∀ ℓ : ℕ, 1 ≤ logRootCoeff ℓ
  | 0 => by rw [logRootCoeff_zero]
  | 1 => by rw [logRootCoeff_one]
  | n + 2 => by
      rw [logRootCoeff_add_two]; exact one_le_nextLogRootCoeff (by omega) (one_le_logRootCoeff _)

/-- Upper bound `c_ℓ ≤ 4 ℓ` for all `ℓ ≥ 1` (`main.tex:1370-1374`). -/
theorem logRootCoeff_le_four_mul : ∀ {ℓ : ℕ}, 1 ≤ ℓ → logRootCoeff ℓ ≤ 4 * (ℓ : ℝ)
  | 0, hℓ => by omega
  | 1, _ => by rw [logRootCoeff_one]; norm_num
  | n + 2, _ => by
      let k : ℕ := n + 1
      have hk : 1 ≤ k := by omega
      have hih := logRootCoeff_le_four_mul hk
      have hck_nn : 0 ≤ logRootCoeff k := by linarith [one_le_logRootCoeff k]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hpow_inv : ∀ x : ℝ, 0 ≤ x → (x ^ (k + 1)) ^ (1 / ((k + 1 : ℕ) : ℝ)) = x :=
        fun x hx ↦ by rw [← Real.rpow_natCast, ← Real.rpow_mul hx,
          mul_one_div_cancel (by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0), Real.rpow_one]
      rw [logRootCoeff_add_two, nextLogRootCoeff_def]
      have hterm1 :
          (4 * (logRootCoeff k) ^ k * (k : ℝ)) ^ (1 / ((k + 1 : ℕ) : ℝ)) ≤ 4 * (k : ℝ) := by
        refine (Real.rpow_le_rpow (by positivity) ?_ (by positivity)).trans_eq
          (hpow_inv _ (by positivity))
        calc 4 * (logRootCoeff k) ^ k * (k : ℝ) ≤ 4 * (4 * (k : ℝ)) ^ k * (k : ℝ) := by gcongr
          _ = (4 * (k : ℝ)) ^ (k + 1) := by rw [pow_succ']; ring
      have hterm2 : (4 * (logRootCoeff k / (k : ℝ)) ^ k) ^ (1 / ((k + 1 : ℕ) : ℝ)) ≤ 4 := by
        refine (Real.rpow_le_rpow (by positivity) ?_ (by positivity)).trans_eq
          (hpow_inv 4 (by norm_num))
        calc 4 * (logRootCoeff k / (k : ℝ)) ^ k ≤ 4 * ((4 * (k : ℝ)) / (k : ℝ)) ^ k := by gcongr
          _ = (4 : ℝ) ^ (k + 1) := by rw [mul_div_cancel_right₀ _ hk_pos.ne', pow_succ]; ring
      have hcast : 4 * (k : ℝ) + 4 = 4 * ((n + 2 : ℕ) : ℝ) := by dsimp [k]; push_cast; ring
      linarith

/-- For every `ℓ ≥ 1`, `s ↦ logRootCoeff ℓ * (log₂ s)^{1/ℓ}` is a dimension-independent
bounding function. -/
theorem isDimIndepBoundingFn_logRootCoeff :
    ∀ {ℓ : ℕ}, 1 ≤ ℓ →
      IsDimIndepBoundingFn.{u} (fun s ↦ logRootCoeff ℓ * (Real.logb 2 s) ^ (1 / (ℓ : ℝ)))
  | 0, hℓ => by omega
  | 1, _ => by
      have hbase : IsDimIndepBoundingFn.{u} (fun s ↦ Real.logb 2 s) := by
        rw [isDimIndepBoundingFn_def]
        refine ⟨fun s hs ↦ Real.logb_nonneg (by norm_num) hs, fun {V} _ _ G _ d χ hG U hU ↦
          edgeExpansion_ge_sub_logb_of_isWeakPseudoCube hG.isWeakPseudoCube hU⟩
      simpa [logRootCoeff_one] using hbase
  | n + 2, _ => by
      have hk : 1 ≤ n + 1 := by omega
      have hnext :=
        log_roots hk (one_le_logRootCoeff (n + 1)) (isDimIndepBoundingFn_logRootCoeff hk)
      have heq : (fun s ↦ logRootCoeff (n + 2) * (Real.logb 2 s) ^ (1 / ((n + 2 : ℕ) : ℝ))) =
          (fun s ↦ nextLogRootCoeff (n + 1) (logRootCoeff (n + 1)) *
            (Real.logb 2 s) ^ (1 / (((n + 1) + 1 : ℕ) : ℝ))) :=
        funext fun s ↦ by rw [logRootCoeff_add_two]
      rwa [heq]

/-- Dimension-independent family `g_ℓ(s) = 4 ℓ (log₂ s)^{1/ℓ}` (`main.tex:1387-1389`). -/
theorem isDimIndepBoundingFn_four_mul_log_root {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    IsDimIndepBoundingFn.{u} (fun s ↦ 4 * (ℓ : ℝ) * (Real.logb 2 s) ^ (1 / (ℓ : ℝ))) := by
  have hlog := (isDimIndepBoundingFn_def _).mp (isDimIndepBoundingFn_logRootCoeff.{u} hℓ)
  rw [isDimIndepBoundingFn_def]
  refine ⟨fun s hs ↦ mul_nonneg (by positivity)
    (Real.rpow_nonneg (Real.logb_nonneg (by norm_num) hs) _), fun {V} _ _ G _ d χ hG U hU ↦ ?_⟩
  have hU1 : (1 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hU.card_pos
  have hmul : logRootCoeff ℓ * (Real.logb 2 (U.card : ℝ)) ^ (1 / (ℓ : ℝ)) ≤
      4 * (ℓ : ℝ) * (Real.logb 2 (U.card : ℝ)) ^ (1 / (ℓ : ℝ)) :=
    mul_le_mul_of_nonneg_right (logRootCoeff_le_four_mul hℓ)
      (Real.rpow_nonneg (Real.logb_nonneg (by norm_num) hU1) _)
  exact le_trans (sub_le_sub_left hmul (d : ℝ)) (hlog.2 G d χ hG U hU)

end LogRoots

/-! ### 3. Main Double-Logarithmic Isoperimetric Theorems -/

section MainTheorems

/-- **Theorem `theta_loglog_weak`** (`main.tex:888-893`, edge-expansion form): for every
`d`-dimensional weakly dual systolic graph `(G, χ)` and every `U : Finset V` with `2 ≤ U.card`,
`d - 8 * (1 + log₂ (log₂ |U|)) ≤ edgeExpansion G U`. -/
theorem edgeExpansion_ge_sub_loglog_of_isWeaklyDualSystolic {V : Type u} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    {χ : G.EdgeLabeling (Fin d)} (h : IsWeaklyDualSystolic G d χ) {U : Finset V}
    (hU : 2 ≤ U.card) :
    (d : ℝ) - 8 * (1 + Real.logb 2 (Real.logb 2 (U.card : ℝ))) ≤ edgeExpansion G U := by
  have hU_ne : U.Nonempty := Finset.card_pos.mp (by omega)
  let s : ℝ := (U.card : ℝ)
  have hL_ge1 : 1 ≤ Real.logb 2 s := logb_two_ge_one (by dsimp [s]; exact_mod_cast hU)
  by_cases hs4 : U.card ≤ 4
  · have hL_le2 : Real.logb 2 s ≤ 2 := (Real.logb_le_logb_of_le (by norm_num)
      (by dsimp [s]; exact_mod_cast hU_ne.card_pos)
      (by dsimp [s]; exact_mod_cast hs4)).trans_eq logb_two_four
    have hLL_nn : 0 ≤ Real.logb 2 (Real.logb 2 s) := Real.logb_nonneg (by norm_num) hL_ge1
    have hg1 := ((isDimIndepBoundingFn_def _).mp
      (isDimIndepBoundingFn_four_mul_log_root.{u} (ℓ := 1) le_rfl)).2 G d χ h U hU_ne
    have h4L : 4 * ((1 : ℕ) : ℝ) * (Real.logb 2 (U.card : ℝ)) ^ (1 / ((1 : ℕ) : ℝ)) ≤
        8 * (1 + Real.logb 2 (Real.logb 2 (U.card : ℝ))) := by
      simpa [s] using (by linarith : 4 * Real.logb 2 s ≤ 8 * (1 + Real.logb 2 (Real.logb 2 s)))
    exact le_trans (sub_le_sub_left h4L (d : ℝ)) hg1
  · have hL_ge2 : 2 ≤ Real.logb 2 s := logb_two_four.symm.trans_le (Real.logb_le_logb_of_le
      (by norm_num) (by norm_num) (by dsimp [s]; exact_mod_cast (by omega : 4 ≤ U.card)))
    let t : ℝ := Real.logb 2 (Real.logb 2 s)
    have ht_pos : 0 < t := by linarith [logb_two_ge_one hL_ge2]
    let ℓ : ℕ := Nat.ceil t
    have hℓ : 1 ≤ ℓ := Nat.one_le_ceil_iff.mpr ht_pos
    have hL_pow : (Real.logb 2 s) ^ (1 / (ℓ : ℝ)) ≤ 2 := by
      calc (Real.logb 2 s) ^ (1 / (ℓ : ℝ))
          ≤ (Real.logb 2 s) ^ (1 / t) := Real.rpow_le_rpow_of_exponent_le hL_ge1
            (one_div_le_one_div_of_le ht_pos (Nat.le_ceil t))
        _ = ((2 : ℝ) ^ t) ^ (1 / t) := by
            rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
        _ = 2 := by
            rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel ht_pos.ne', Real.rpow_one]
    have hgℓ := ((isDimIndepBoundingFn_def _).mp
      (isDimIndepBoundingFn_four_mul_log_root.{u} hℓ)).2 G d χ h U hU_ne
    have hle_rhs : 4 * (ℓ : ℝ) * (Real.logb 2 (U.card : ℝ)) ^ (1 / (ℓ : ℝ)) ≤
        8 * (1 + Real.logb 2 (Real.logb 2 (U.card : ℝ))) := by
      have hℓ_lt : (ℓ : ℝ) < t + 1 := Nat.ceil_lt_add_one ht_pos.le
      change 4 * (ℓ : ℝ) * (Real.logb 2 s) ^ (1 / (ℓ : ℝ)) ≤ 8 * (1 + t)
      calc 4 * (ℓ : ℝ) * (Real.logb 2 s) ^ (1 / (ℓ : ℝ)) ≤ 4 * (1 + t) * 2 := by gcongr; linarith
        _ = 8 * (1 + t) := by ring
    exact le_trans (sub_le_sub_left hle_rhs (d : ℝ)) hgℓ

/-- **Theorem `theta_loglog_weak`** (`main.tex:888-893`, `WithTop ℝ` profile form):
for every `d`-dimensional weakly dual systolic graph `(G, χ)` and every `s > 1`,
`(d - 8 * (1 + log₂ (log₂ s)) : WithTop ℝ) ≤ isoProfile G s`. -/
theorem isoProfile_ge_sub_loglog_of_isWeaklyDualSystolic {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {χ : G.EdgeLabeling (Fin d)}
    (h : IsWeaklyDualSystolic G d χ) {s : ℕ} (hs : 1 < s) :
    ((d : ℝ) - 8 * (1 + Real.logb 2 (Real.logb 2 (s : ℝ))) : WithTop ℝ) ≤ isoProfile G s := by
  change (((d : ℝ) - 8 * (1 + Real.logb 2 (Real.logb 2 (s : ℝ))) : ℝ) : WithTop ℝ) ≤
    isoProfile G s
  rw [le_isoProfile_iff]; rintro U rfl
  exact edgeExpansion_ge_sub_loglog_of_isWeaklyDualSystolic h hs

/-- **Theorem `theta_loglog_weak`** (`main.tex:888-893`, `ℝ` profile form):
for every `d`-dimensional weakly dual systolic graph `(G, χ)` and every `s > 1` realized by some
subset `U`, `d - 8 * (1 + log₂ (log₂ s)) ≤ isoProfileReal G s`. -/
theorem isoProfileReal_ge_sub_loglog_of_isWeaklyDualSystolic {V : Type u} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    {χ : G.EdgeLabeling (Fin d)} (h : IsWeaklyDualSystolic G d χ) {s : ℕ} (hs : 1 < s)
    (hex : ∃ U : Finset V, U.card = s) :
    (d : ℝ) - 8 * (1 + Real.logb 2 (Real.logb 2 (s : ℝ))) ≤ isoProfileReal G s := by
  rw [le_isoProfileReal_iff G hex]; rintro U rfl
  exact edgeExpansion_ge_sub_loglog_of_isWeaklyDualSystolic h hs

/-- **Theorem `theta_loglog`** (`main.tex:792-797`, edge-expansion form, for all `d : ℕ` including
`d = 0`): for every `d`-dimensional dual systolic graph `(G, χ)` and every `U : Finset V` with
`2 ≤ U.card`, `d - 8 * (1 + log₂ (log₂ |U|)) ≤ edgeExpansion G U`. -/
theorem edgeExpansion_ge_sub_loglog_of_isDualSystolic {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {χ : G.EdgeLabeling (Fin d)}
    (h : IsDualSystolic G d χ) {U : Finset V} (hU : 2 ≤ U.card) :
    (d : ℝ) - 8 * (1 + Real.logb 2 (Real.logb 2 (U.card : ℝ))) ≤ edgeExpansion G U := by
  cases d with
  | zero =>
    have hLL_nn : 0 ≤ Real.logb 2 (Real.logb 2 (U.card : ℝ)) :=
      Real.logb_nonneg (by norm_num) (logb_two_ge_one (by exact_mod_cast hU))
    have := edgeExpansion_nonneg G U; simp only [Nat.cast_zero, zero_sub]; linarith
  | succ _ =>
    exact edgeExpansion_ge_sub_loglog_of_isWeaklyDualSystolic
      (h.isWeaklyDualSystolic (by omega)) hU

/-- **Theorem `theta_loglog`** (`main.tex:792-797`, `WithTop ℝ` profile form, for all `d : ℕ`):
for every `d`-dimensional dual systolic graph `(G, χ)` and every `s > 1`,
`(d - 8 * (1 + log₂ (log₂ s)) : WithTop ℝ) ≤ isoProfile G s`. -/
theorem isoProfile_ge_sub_loglog_of_isDualSystolic {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {χ : G.EdgeLabeling (Fin d)}
    (h : IsDualSystolic G d χ) {s : ℕ} (hs : 1 < s) :
    ((d : ℝ) - 8 * (1 + Real.logb 2 (Real.logb 2 (s : ℝ))) : WithTop ℝ) ≤ isoProfile G s := by
  change (((d : ℝ) - 8 * (1 + Real.logb 2 (Real.logb 2 (s : ℝ))) : ℝ) : WithTop ℝ) ≤
    isoProfile G s
  rw [le_isoProfile_iff]; rintro U rfl
  exact edgeExpansion_ge_sub_loglog_of_isDualSystolic h hs

/-- **Theorem `theta_loglog`** (`main.tex:792-797`, `ℝ` profile form, for all `d : ℕ`):
for every `d`-dimensional dual systolic graph `(G, χ)` and every `s > 1` realized by some
subset `U`, `d - 8 * (1 + log₂ (log₂ s)) ≤ isoProfileReal G s`. -/
theorem isoProfileReal_ge_sub_loglog_of_isDualSystolic {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {χ : G.EdgeLabeling (Fin d)}
    (h : IsDualSystolic G d χ) {s : ℕ} (hs : 1 < s) (hex : ∃ U : Finset V, U.card = s) :
    (d : ℝ) - 8 * (1 + Real.logb 2 (Real.logb 2 (s : ℝ))) ≤ isoProfileReal G s := by
  rw [le_isoProfileReal_iff G hex]; rintro U rfl
  exact edgeExpansion_ge_sub_loglog_of_isDualSystolic h hs

end MainTheorems

end Papers.arxiv_2304_05456
