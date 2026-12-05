module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, Huo-Jun Ruan, "Box dimension of
   generalized affine fractal interpolation functions (II)", arXiv:2308.07786 (v2),
   https://arxiv.org/abs/2308.07786, DOI: https://doi.org/10.4171/jfg/165. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07786.Defs

import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Existence and Uniqueness of Generalized Affine Fractal Interpolation Functions

This module constructs the unique continuous generalized affine fractal interpolation function
(FIF) `GenAffineFIF.fif` determined by a system `G : GenAffineFIF` (Section 2.1 of Jiang and
Ruan, `arXiv:2308.07786v2`), using the Banach contraction principle on the Read--Bajraktarević
operator over continuous functions on $I = [x_0, x_N]$ pinned at the boundary knots.

## Main declarations

- `Papers.arxiv_2308_07786.GenAffineFIF.fif`: the unique generalized affine FIF determined
  by `G`.
- `Papers.arxiv_2308_07786.GenAffineFIF.continuousOn_fif`: continuity of `G.fif` on $I$.
- `Papers.arxiv_2308_07786.GenAffineFIF.fif_knot`: interpolation $f(x_k) = y_k$.
- `Papers.arxiv_2308_07786.GenAffineFIF.fif_LMap`: functional equation (4.1),
  $f(L_i(x)) = S_i(x) f(x) + q_i(x)$.
- `Papers.arxiv_2308_07786.GenAffineFIF.eqOn_fif_of_functional_eq`: uniqueness among
  continuous functions on $I$ satisfying (4.1).
- `Papers.arxiv_2308_07786.GenAffineFIF.graphSet_fif_invariant`: planar graph attractor
  invariance (2.1), $\Gamma f = \bigcup_{i=1}^N W_i(\Gamma f)$.
-/

public section

open Set Metric
open scoped ENNReal NNReal

namespace Papers.arxiv_2308_07786

namespace GenAffineFIF

variable (G : GenAffineFIF)

/-- Subinterval index $i \in \mathrm{Fin}\,N$ for $t \in [x_0, x_N]$ via floor division. -/
private noncomputable def branchIdx (t : ℝ) : Fin G.N :=
  ⟨min (G.N - 1) ⌊(t - G.x₀) * G.N / (G.xN - G.x₀)⌋₊, by
    have := G.N_pos; omega⟩

private lemma mem_subIcc_branchIdx {t : ℝ} (ht : t ∈ G.domainI) :
    t ∈ Icc (G.knot (G.branchIdx t).castSucc) (G.knot (G.branchIdx t).succ) := by
  have hlen : 0 < G.xN - G.x₀ := G.length_pos
  have hN : (0 : ℝ) < G.N := G.N_cast_pos
  set u : ℝ := (t - G.x₀) * G.N / (G.xN - G.x₀)
  have hu0 : 0 ≤ u := div_nonneg (mul_nonneg (sub_nonneg.mpr ht.1) hN.le) hlen.le
  have huN : u ≤ G.N := by
    rw [div_le_iff₀ hlen]
    have : t - G.x₀ ≤ G.xN - G.x₀ := sub_le_sub_right ht.2 G.x₀
    nlinarith
  set m : ℕ := min (G.N - 1) ⌊u⌋₊
  have hm_eq : (G.branchIdx t).1 = m := rfl
  constructor
  · rw [knot_def, Fin.val_castSucc, hm_eq]
    have hm_le : (m : ℝ) ≤ u := by
      calc (m : ℝ) ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast Nat.min_le_right _ _
        _ ≤ u := Nat.floor_le hu0
    have hmul : (m : ℝ) * (G.xN - G.x₀) ≤ (t - G.x₀) * G.N := by
      have := (le_div_iff₀ hlen).mp hm_le; linarith
    have hdiv : (m : ℝ) * (G.xN - G.x₀) / G.N ≤ t - G.x₀ := (div_le_iff₀ hN).mpr hmul
    linarith
  · rw [knot_def, Fin.val_succ, hm_eq]
    have hu_le : u ≤ (m : ℝ) + 1 := by
      by_cases h : ⌊u⌋₊ ≤ G.N - 1
      · have hm : m = ⌊u⌋₊ := Nat.min_eq_right h
        rw [hm]; exact (Nat.lt_floor_add_one u).le
      · have hm : m = G.N - 1 := Nat.min_eq_left (by omega)
        rw [hm]
        have hN1 : ((G.N - 1 : ℕ) : ℝ) + 1 = (G.N : ℝ) := by
          have := G.N_pos; exact_mod_cast Nat.sub_add_cancel this
        rw [hN1]; exact huN
    have hmul : (t - G.x₀) * G.N ≤ ((m : ℝ) + 1) * (G.xN - G.x₀) := by
      have := (div_le_iff₀ hlen).mp hu_le; linarith
    have hdiv : t - G.x₀ ≤ ((m : ℝ) + 1) * (G.xN - G.x₀) / G.N := (le_div_iff₀ hN).mpr hmul
    push_cast
    linarith

private lemma iUnion_subIcc_eq_domainI :
    (⋃ i : Fin G.N, Icc (G.knot i.castSucc) (G.knot i.succ)) = G.domainI := by
  refine Subset.antisymm ?_ ?_
  · refine iUnion_subset fun i ↦ ?_
    rw [← G.image_LMap_domainI i]
    rintro _ ⟨x, hx, rfl⟩
    exact G.LMap_mem_domainI i hx
  · intro t ht
    exact mem_iUnion.mpr ⟨G.branchIdx t, G.mem_subIcc_branchIdx ht⟩

/-- Boundary-pinned continuous functions on $I = [x_0, x_N]$. -/
private abbrev PinnedSpace : Type :=
  {g : C(G.domainI, ℝ) //
    g ⟨G.x₀, le_rfl, G.hx.le⟩ = G.y 0 ∧
    g ⟨G.xN, G.hx.le, le_rfl⟩ = G.y (Fin.last G.N)}

private lemma isClosed_pinnedSet :
    IsClosed {g : C(G.domainI, ℝ) |
      g ⟨G.x₀, le_rfl, G.hx.le⟩ = G.y 0 ∧
      g ⟨G.xN, G.hx.le, le_rfl⟩ = G.y (Fin.last G.N)} := by
  have hev : ∀ p : G.domainI, Continuous (fun g : C(G.domainI, ℝ) ↦ g p) := fun p ↦
    (LipschitzWith.of_dist_le_mul (K := 1) fun g₁ g₂ ↦ by
      simpa using ContinuousMap.dist_apply_le_dist p (f := g₁) (g := g₂)).continuous
  have h1 : IsClosed {g : C(G.domainI, ℝ) | g ⟨G.x₀, le_rfl, G.hx.le⟩ = G.y 0} :=
    isClosed_eq (hev _) continuous_const
  have h2 : IsClosed {g : C(G.domainI, ℝ) | g ⟨G.xN, G.hx.le, le_rfl⟩ = G.y (Fin.last G.N)} :=
    isClosed_eq (hev _) continuous_const
  exact h1.inter h2

private lemma completeSpace_pinnedSpace : CompleteSpace G.PinnedSpace :=
  G.isClosed_pinnedSet.completeSpace_coe

/-- Pointwise branch formula $S_i(L_i^{-1}(t)) g(L_i^{-1}(t)) + q_i(L_i^{-1}(t))$. -/
private noncomputable def branchVal (g : G.PinnedSpace) (i : Fin G.N) (t : ℝ) : ℝ :=
  let u := G.LInv i t
  if hu : u ∈ G.domainI then
    G.S i u * g.1 ⟨u, hu⟩ + G.q i u
  else 0

private lemma branchVal_eq_of_mem (g : G.PinnedSpace) (i : Fin G.N) {t : ℝ}
    (ht : t ∈ Icc (G.knot i.castSucc) (G.knot i.succ)) :
    G.branchVal g i t = G.S i (G.LInv i t) * g.1 ⟨G.LInv i t, G.LInv_mem_domainI i ht⟩ +
      G.q i (G.LInv i t) := by
  simp only [branchVal, G.LInv_mem_domainI i ht, ↓reduceDIte]

private lemma branchVal_eq_on_overlap (g : G.PinnedSpace) (i j : Fin G.N) {t : ℝ}
    (hi : t ∈ Icc (G.knot i.castSucc) (G.knot i.succ))
    (hj : t ∈ Icc (G.knot j.castSucc) (G.knot j.succ)) :
    G.branchVal g i t = G.branchVal g j t := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hsucc_le : i.succ ≤ j.castSucc := by
      change i.1 + 1 ≤ j.1; exact hij
    have ht_eq : t = G.knot i.succ :=
      le_antisymm hi.2 ((G.strictMono_knot.monotone hsucc_le).trans hj.1)
    have ht_eq' : t = G.knot j.castSucc :=
      le_antisymm (hi.2.trans (G.strictMono_knot.monotone hsucc_le)) hj.1
    have hidx : i.succ = j.castSucc := G.strictMono_knot.injective (ht_eq.symm.trans ht_eq')
    rw [G.branchVal_eq_of_mem g i hi, G.branchVal_eq_of_mem g j hj]
    have hLi : G.LInv i t = G.xN := by
      rw [ht_eq, ← G.LMap_xN i, G.LInv_LMap]
    have hLj : G.LInv j t = G.x₀ := by
      rw [ht_eq', ← G.LMap_x₀ j, G.LInv_LMap]
    have hgi : g.1 ⟨G.LInv i t, G.LInv_mem_domainI i hi⟩ = G.y (Fin.last G.N) := by
      have : (⟨G.LInv i t, G.LInv_mem_domainI i hi⟩ : G.domainI) = ⟨G.xN, G.hx.le, le_rfl⟩ :=
        Subtype.ext hLi
      rw [this]; exact g.2.2
    have hgj : g.1 ⟨G.LInv j t, G.LInv_mem_domainI j hj⟩ = G.y 0 := by
      have : (⟨G.LInv j t, G.LInv_mem_domainI j hj⟩ : G.domainI) = ⟨G.x₀, le_rfl, G.hx.le⟩ :=
        Subtype.ext hLj
      rw [this]; exact g.2.1
    rw [hgi, hgj, hLi, hLj, G.h_right i, G.h_left j, hidx]
  · rfl
  · have hsucc_le : j.succ ≤ i.castSucc := by
      change j.1 + 1 ≤ i.1; exact hji
    have ht_eq : t = G.knot j.succ :=
      le_antisymm hj.2 ((G.strictMono_knot.monotone hsucc_le).trans hi.1)
    have ht_eq' : t = G.knot i.castSucc :=
      le_antisymm (hj.2.trans (G.strictMono_knot.monotone hsucc_le)) hi.1
    have hidx : j.succ = i.castSucc := G.strictMono_knot.injective (ht_eq.symm.trans ht_eq')
    rw [G.branchVal_eq_of_mem g i hi, G.branchVal_eq_of_mem g j hj]
    have hLj : G.LInv j t = G.xN := by rw [ht_eq, ← G.LMap_xN j, G.LInv_LMap]
    have hLi : G.LInv i t = G.x₀ := by rw [ht_eq', ← G.LMap_x₀ i, G.LInv_LMap]
    have hgj : g.1 ⟨G.LInv j t, G.LInv_mem_domainI j hj⟩ = G.y (Fin.last G.N) := by
      have : (⟨G.LInv j t, G.LInv_mem_domainI j hj⟩ : G.domainI) = ⟨G.xN, G.hx.le, le_rfl⟩ :=
        Subtype.ext hLj
      rw [this]; exact g.2.2
    have hgi : g.1 ⟨G.LInv i t, G.LInv_mem_domainI i hi⟩ = G.y 0 := by
      have : (⟨G.LInv i t, G.LInv_mem_domainI i hi⟩ : G.domainI) = ⟨G.x₀, le_rfl, G.hx.le⟩ :=
        Subtype.ext hLi
      rw [this]; exact g.2.1
    rw [hgi, hgj, hLi, hLj, G.h_left i, G.h_right j, hidx]

/-- Read--Bajraktarević operator value on $I$. -/
private noncomputable def rbFun (g : G.PinnedSpace) (t : ℝ) : ℝ :=
  G.branchVal g (G.branchIdx t) t

private lemma rbFun_eq_branchVal (g : G.PinnedSpace) (i : Fin G.N) {t : ℝ}
    (ht : t ∈ Icc (G.knot i.castSucc) (G.knot i.succ)) :
    G.rbFun g t = G.branchVal g i t := by
  have htI : t ∈ G.domainI := by
    rw [← G.iUnion_subIcc_eq_domainI]; exact mem_iUnion.mpr ⟨i, ht⟩
  exact G.branchVal_eq_on_overlap g (G.branchIdx t) i (G.mem_subIcc_branchIdx htI) ht

private lemma continuousOn_rbFun (g : G.PinnedSpace) : ContinuousOn (G.rbFun g) G.domainI := by
  have hpiece : ∀ i : Fin G.N,
      ContinuousOn (G.rbFun g) (Icc (G.knot i.castSucc) (G.knot i.succ)) := fun i ↦ by
    have hL : Continuous (G.LInv i) := by rw [LInv_def]; fun_prop
    have hmaps : MapsTo (G.LInv i) (Icc (G.knot i.castSucc) (G.knot i.succ)) G.domainI :=
      fun t ht ↦ G.LInv_mem_domainI i ht
    have hS : ContinuousOn (fun t ↦ G.S i (G.LInv i t))
        (Icc (G.knot i.castSucc) (G.knot i.succ)) :=
      (G.continuousOn_S i).comp hL.continuousOn hmaps
    have hq : ContinuousOn (fun t ↦ G.q i (G.LInv i t))
        (Icc (G.knot i.castSucc) (G.knot i.succ)) :=
      (G.hq_cont i).comp hL.continuousOn hmaps
    have hg : ContinuousOn (fun t ↦
        if hu : G.LInv i t ∈ G.domainI then g.1 ⟨G.LInv i t, hu⟩ else 0)
        (Icc (G.knot i.castSucc) (G.knot i.succ)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hsub : Continuous (fun t : Icc (G.knot i.castSucc) (G.knot i.succ) ↦
          g.1 ⟨G.LInv i t.1, G.LInv_mem_domainI i t.2⟩) :=
        g.1.continuous.comp (Continuous.subtype_mk (hL.comp continuous_subtype_val) _)
      refine hsub.congr fun t ↦ ?_
      simp only [domRestrict_apply, G.LInv_mem_domainI i t.2, ↓reduceDIte]
    have hcomb : ContinuousOn (fun t ↦ G.S i (G.LInv i t) *
        (if hu : G.LInv i t ∈ G.domainI then g.1 ⟨G.LInv i t, hu⟩ else 0) +
        G.q i (G.LInv i t)) (Icc (G.knot i.castSucc) (G.knot i.succ)) :=
      (hS.mul hg).add hq
    refine hcomb.congr fun t ht ↦ ?_
    rw [G.rbFun_eq_branchVal g i ht, G.branchVal_eq_of_mem g i ht]
    simp only [G.LInv_mem_domainI i ht, ↓reduceDIte]
  rw [← G.iUnion_subIcc_eq_domainI]
  have hfin : ∀ s : Finset (Fin G.N),
      IsClosed (⋃ i ∈ s, Icc (G.knot i.castSucc) (G.knot i.succ)) ∧
      ContinuousOn (G.rbFun g) (⋃ i ∈ s, Icc (G.knot i.castSucc) (G.knot i.succ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
      exact ⟨isClosed_empty, continuousOn_empty _⟩
    | @insert a s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact ⟨isClosed_Icc.union ih.1,
        ContinuousOn.union_of_isClosed (hpiece a) ih.2 isClosed_Icc ih.1⟩
  simpa using (hfin Finset.univ).2

private noncomputable def rbOp (g : G.PinnedSpace) : G.PinnedSpace :=
  ⟨⟨fun x ↦ G.rbFun g x.1, continuousOn_iff_continuous_domRestrict.mp (G.continuousOn_rbFun g)⟩,
    by
      have h0 : G.x₀ ∈ Icc (G.knot (⟨0, G.N_pos⟩ : Fin G.N).castSucc)
          (G.knot (⟨0, G.N_pos⟩ : Fin G.N).succ) := by
        refine ⟨by simp, ?_⟩
        simpa [knot_zero] using (G.strictMono_knot.monotone (Fin.zero_le _))
      change G.rbFun g G.x₀ = G.y 0
      rw [G.rbFun_eq_branchVal g ⟨0, G.N_pos⟩ h0, G.branchVal_eq_of_mem g ⟨0, G.N_pos⟩ h0]
      have hL : G.LInv ⟨0, G.N_pos⟩ G.x₀ = G.x₀ := by simp [LInv_apply]
      have hg0 :
          g.1 ⟨G.LInv ⟨0, G.N_pos⟩ G.x₀, G.LInv_mem_domainI ⟨0, G.N_pos⟩ h0⟩ = G.y 0 := by
        have : (⟨G.LInv ⟨0, G.N_pos⟩ G.x₀, G.LInv_mem_domainI ⟨0, G.N_pos⟩ h0⟩ : G.domainI) =
            ⟨G.x₀, le_rfl, G.hx.le⟩ := Subtype.ext hL
        rw [this]; exact g.2.1
      rw [hg0, hL, G.h_left ⟨0, G.N_pos⟩]; rfl,
    by
      let iLast : Fin G.N := ⟨G.N - 1, by have := G.N_pos; omega⟩
      have hsucc : iLast.succ = Fin.last G.N := by
        ext; simp [iLast, Fin.last]; have := G.N_pos; omega
      have hN : G.xN ∈ Icc (G.knot iLast.castSucc) (G.knot iLast.succ) := by
        rw [hsucc, knot_last]
        exact ⟨by simpa [knot_last] using G.strictMono_knot.monotone (Fin.le_last _), le_rfl⟩
      change G.rbFun g G.xN = G.y (Fin.last G.N)
      rw [G.rbFun_eq_branchVal g iLast hN, G.branchVal_eq_of_mem g iLast hN]
      have hL : G.LInv iLast G.xN = G.xN := by
        have hxN : G.xN = G.LMap iLast G.xN := by rw [G.LMap_xN, hsucc, knot_last]
        conv_lhs => rw [hxN]
        exact G.LInv_LMap iLast G.xN
      have hgN :
          g.1 ⟨G.LInv iLast G.xN, G.LInv_mem_domainI iLast hN⟩ = G.y (Fin.last G.N) := by
        have : (⟨G.LInv iLast G.xN, G.LInv_mem_domainI iLast hN⟩ : G.domainI) =
            ⟨G.xN, G.hx.le, le_rfl⟩ := Subtype.ext hL
        rw [this]; exact g.2.2
      rw [hgN, hL, G.h_right iLast, hsucc]⟩

private lemma contractingWith_rbOp :
    ContractingWith (Real.toNNReal G.maxAbsS) G.rbOp := by
  refine ⟨?_, ?_⟩
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ G.maxAbsS_nonneg, NNReal.coe_one]
    exact G.maxAbsS_lt_one
  · refine LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_
    rw [Real.coe_toNNReal _ G.maxAbsS_nonneg]
    change dist (G.rbOp g₁).1 (G.rbOp g₂).1 ≤ G.maxAbsS * dist g₁.1 g₂.1
    rw [ContinuousMap.dist_le (mul_nonneg G.maxAbsS_nonneg dist_nonneg)]
    intro x
    let i := G.branchIdx x.1
    have hi : x.1 ∈ Icc (G.knot i.castSucc) (G.knot i.succ) := G.mem_subIcc_branchIdx x.2
    have hu : G.LInv i x.1 ∈ G.domainI := G.LInv_mem_domainI i hi
    change dist (G.rbFun g₁ x.1) (G.rbFun g₂ x.1) ≤ G.maxAbsS * dist g₁.1 g₂.1
    rw [G.rbFun_eq_branchVal g₁ i hi, G.rbFun_eq_branchVal g₂ i hi,
      G.branchVal_eq_of_mem g₁ i hi, G.branchVal_eq_of_mem g₂ i hi, Real.dist_eq]
    have hdiff : G.S i (G.LInv i x.1) * g₁.1 ⟨G.LInv i x.1, hu⟩ + G.q i (G.LInv i x.1) -
        (G.S i (G.LInv i x.1) * g₂.1 ⟨G.LInv i x.1, hu⟩ + G.q i (G.LInv i x.1)) =
        G.S i (G.LInv i x.1) * (g₁.1 ⟨G.LInv i x.1, hu⟩ - g₂.1 ⟨G.LInv i x.1, hu⟩) := by ring
    rw [hdiff, abs_mul]
    have hS := G.abs_S_le_maxAbsS i hu
    have hdg : |g₁.1 ⟨G.LInv i x.1, hu⟩ - g₂.1 ⟨G.LInv i x.1, hu⟩| ≤ dist g₁.1 g₂.1 := by
      rw [← Real.dist_eq]
      exact ContinuousMap.dist_apply_le_dist (⟨G.LInv i x.1, hu⟩ : G.domainI)
    exact mul_le_mul hS hdg (abs_nonneg _) G.maxAbsS_nonneg

private noncomputable def linearInit : G.PinnedSpace :=
  ⟨⟨fun x ↦ G.y 0 + (G.y (Fin.last G.N) - G.y 0) / (G.xN - G.x₀) * (x.1 - G.x₀),
      by fun_prop⟩,
    by simp,
    by
      have hlen : G.xN - G.x₀ ≠ 0 := G.length_pos.ne'
      simp only [ContinuousMap.coe_mk]
      field_simp [hlen]; ring⟩

private noncomputable def fixedPointPinned : G.PinnedSpace :=
  have : CompleteSpace G.PinnedSpace := G.completeSpace_pinnedSpace
  have : Nonempty G.PinnedSpace := ⟨G.linearInit⟩
  G.contractingWith_rbOp.fixedPoint G.rbOp

private lemma rbOp_fixedPointPinned : G.rbOp G.fixedPointPinned = G.fixedPointPinned := by
  have : CompleteSpace G.PinnedSpace := G.completeSpace_pinnedSpace
  have : Nonempty G.PinnedSpace := ⟨G.linearInit⟩
  exact G.contractingWith_rbOp.fixedPoint_isFixedPt

/-- The unique generalized affine fractal interpolation function $f : \mathbb{R} \to \mathbb{R}$
determined by `G` (extended by clamping outside $I = [x_0, x_N]$). -/
noncomputable def fif (x : ℝ) : ℝ :=
  G.fixedPointPinned.1 ⟨min (max x G.x₀) G.xN,
    le_min (le_max_right x G.x₀) G.hx.le, min_le_right _ _⟩

private lemma fif_eq_fixedPoint {x : ℝ} (hx : x ∈ G.domainI) :
    G.fif x = G.fixedPointPinned.1 ⟨x, hx⟩ := by
  dsimp only [fif]
  congr 1; ext; simp [max_eq_left hx.1, min_eq_left hx.2]

/-- `G.fif` is continuous on $\mathbb{R}$ (and in particular on $I = [x_0, x_N]$). -/
theorem continuous_fif : Continuous G.fif := by
  change Continuous (fun x ↦ G.fixedPointPinned.1 ⟨min (max x G.x₀) G.xN,
    le_min (le_max_right x G.x₀) G.hx.le, min_le_right _ _⟩)
  exact G.fixedPointPinned.1.continuous.comp
    (Continuous.subtype_mk ((continuous_id.max continuous_const).min continuous_const) _)

/-- `G.fif` is continuous on $I = [x_0, x_N]$. -/
theorem continuousOn_fif : ContinuousOn G.fif G.domainI :=
  G.continuous_fif.continuousOn

/-- Functional equation (2.6): $f(L_i(x)) = S_i(x) f(x) + q_i(x)$ for all $x \in I$ and $i$. -/
theorem fif_LMap (i : Fin G.N) {x : ℝ} (hx : x ∈ G.domainI) :
    G.fif (G.LMap i x) = G.S i x * G.fif x + G.q i x := by
  have hLxI : G.LMap i x ∈ G.domainI := G.LMap_mem_domainI i hx
  have hLsub : G.LMap i x ∈ Icc (G.knot i.castSucc) (G.knot i.succ) := G.LMap_mem_subIcc i hx
  rw [G.fif_eq_fixedPoint hLxI, G.fif_eq_fixedPoint hx]
  have hfp := congrArg (fun p : G.PinnedSpace ↦ p.1 ⟨G.LMap i x, hLxI⟩) G.rbOp_fixedPointPinned
  rw [← hfp]
  change G.rbFun G.fixedPointPinned (G.LMap i x) = _
  rw [G.rbFun_eq_branchVal G.fixedPointPinned i hLsub,
    G.branchVal_eq_of_mem G.fixedPointPinned i hLsub]
  have hinv : G.LInv i (G.LMap i x) = x := G.LInv_LMap i x
  simp only [hinv]

/-- Interpolation property: $f(x_k) = y_k$ for all $0 \le k \le N$. -/
theorem fif_knot (k : Fin (G.N + 1)) : G.fif (G.knot k) = G.y k := by
  have h0 : G.fif G.x₀ = G.y 0 := by
    rw [G.fif_eq_fixedPoint ⟨le_rfl, G.hx.le⟩]; exact G.fixedPointPinned.2.1
  have hN : G.fif G.xN = G.y (Fin.last G.N) := by
    rw [G.fif_eq_fixedPoint ⟨G.hx.le, le_rfl⟩]; exact G.fixedPointPinned.2.2
  by_cases hk : k.1 < G.N
  · let i : Fin G.N := ⟨k.1, hk⟩
    have hk_eq : k = i.castSucc := by ext; rfl
    rw [hk_eq, ← G.LMap_x₀ i, G.fif_LMap i ⟨le_rfl, G.hx.le⟩, h0, G.h_left i]
  · have hk_eq : k = Fin.last G.N := by ext; simp [Fin.last]; omega
    rw [hk_eq, G.knot_last, hN]

/-- Uniqueness of the generalized affine FIF on $I$: any continuous function $g$ on $I$
satisfying $g(L_i(x)) = S_i(x) g(x) + q_i(x)$ for all $i$ and $x \in I$ agrees with `G.fif`
on $I$. -/
theorem eqOn_fif_of_functional_eq {g : ℝ → ℝ} (hg : ContinuousOn g G.domainI)
    (hfunc : ∀ i : Fin G.N, ∀ x ∈ G.domainI, g (G.LMap i x) = G.S i x * g x + G.q i x) :
    EqOn g G.fif G.domainI := by
  have hdiff_cont : ContinuousOn (fun x ↦ |g x - G.fif x|) G.domainI :=
    (hg.sub G.continuousOn_fif).abs
  obtain ⟨xMax, hxMax, hmax⟩ := G.isCompact_domainI.exists_isMaxOn G.domainI_nonempty hdiff_cont
  set M : ℝ := |g xMax - G.fif xMax|
  have hM_le : M ≤ G.maxAbsS * M := by
    let i := G.branchIdx xMax
    have hi : xMax ∈ Icc (G.knot i.castSucc) (G.knot i.succ) := G.mem_subIcc_branchIdx hxMax
    have hu : G.LInv i xMax ∈ G.domainI := G.LInv_mem_domainI i hi
    have hEq : G.LMap i (G.LInv i xMax) = xMax := G.LMap_LInv i xMax
    have hg1 := hfunc i (G.LInv i xMax) hu
    have hf1 := G.fif_LMap i hu
    rw [hEq] at hg1 hf1
    have hsub : g xMax - G.fif xMax =
        G.S i (G.LInv i xMax) * (g (G.LInv i xMax) - G.fif (G.LInv i xMax)) := by
      linarith
    have hM1 : M = |G.S i (G.LInv i xMax)| * |g (G.LInv i xMax) - G.fif (G.LInv i xMax)| := by
      dsimp [M]; rw [hsub, abs_mul]
    have hleM : |g (G.LInv i xMax) - G.fif (G.LInv i xMax)| ≤ M := hmax hu
    calc M = |G.S i (G.LInv i xMax)| * |g (G.LInv i xMax) - G.fif (G.LInv i xMax)| := hM1
      _ ≤ G.maxAbsS * M :=
          mul_le_mul (G.abs_S_le_maxAbsS i hu) hleM (abs_nonneg _) G.maxAbsS_nonneg
  have hM0 : M = 0 := by nlinarith [G.maxAbsS_lt_one, abs_nonneg (g xMax - G.fif xMax)]
  intro x hx
  have hle : |g x - G.fif x| ≤ 0 := hM0 ▸ hmax hx
  linarith [abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))]

/-- Planar graph attractor invariance (2.5): $\Gamma f = \bigcup_{i=1}^N W_i(\Gamma f)$. -/
theorem graphSet_fif_invariant :
    graphSet G.fif G.x₀ G.xN = ⋃ i : Fin G.N, G.WMap i '' graphSet G.fif G.x₀ G.xN := by
  ext ⟨t, y⟩
  simp only [mem_graphSet_iff, mem_iUnion, mem_image]
  constructor
  · rintro ⟨ht, rfl⟩
    let i := G.branchIdx t
    have hi : t ∈ Icc (G.knot i.castSucc) (G.knot i.succ) := G.mem_subIcc_branchIdx ht
    have hu : G.LInv i t ∈ G.domainI := G.LInv_mem_domainI i hi
    refine ⟨i, (G.LInv i t, G.fif (G.LInv i t)), ⟨hu, rfl⟩, ?_⟩
    rw [WMap_apply, G.LMap_LInv i t]
    have hf := G.fif_LMap i hu
    rw [G.LMap_LInv i t] at hf
    exact Prod.ext rfl hf.symm
  · rintro ⟨i, ⟨x, z⟩, ⟨hx, hz⟩, hW⟩
    rw [WMap_apply, Prod.mk.injEq] at hW
    rcases hW with ⟨rfl, rfl⟩
    dsimp only at hx hz
    rw [← hz]
    exact ⟨G.LMap_mem_domainI i hx, G.fif_LMap i hx⟩

end GenAffineFIF

end Papers.arxiv_2308_07786
