module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.TreeCaseH2PathTrail
import Papers.arxiv_2301_01696.TreeCaseH2PathDefAPI

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.1 (Unbounded `2`-Paths): Forward Embedding Map and Injectivity

This module constructs `twoPathForwardMap`, mapping each pair `⟨σ, φ⟩` (a single-cycle transition
system `σ : SingleCycle m` together with a colour-preserving embedding `φ` of the fractured split
torus `Q ♯ ρ_σ` into `Gc`) to a rainbow copy of `T` inside `twoPathHost`, and proves
`twoPathForwardMap_injective`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Turing.MultiTapeTM

section ForwardMap

/-- The `r`-th arc index in `validArcInsts m x` selected by `⟨σ, φ⟩`. -/
noncomputable def eulerArcIdx {m : ℕ} (hm : 4 ≤ m) {x : CpHomInstance}
    (hx : x.IsValidSurjective) (hpat : x.pattern = splitTorusGraph m)
    (σ : SingleCycle m)
    (φ : ColEmb (canonicalCol (splitTorusGraph m).induced (torusFracture m hm σ))
      (hpat ▸ (x.toQColoured hx) :
        QColouredGraph (splitTorusGraph m).induced {w // w ∈ x.host.vertices}))
    (r : Fin (2 * (m * m) + 1)) : ℕ :=
  (validArcInsts m x).idxOf
    ((φ.toHom (eulerFracVert hm σ r.castSucc)).1, (φ.toHom (eulerFracVert hm σ r.succ)).1)

theorem eulerArcIdx_mem_and_lt {m : ℕ} (hm : 4 ≤ m) {x : CpHomInstance}
    (hx : x.IsValidSurjective) (hpat : x.pattern = splitTorusGraph m)
    (σ : SingleCycle m)
    (φ : ColEmb (canonicalCol (splitTorusGraph m).induced (torusFracture m hm σ))
      (hpat ▸ (x.toQColoured hx) :
        QColouredGraph (splitTorusGraph m).induced {w // w ∈ x.host.vertices}))
    (r : Fin (2 * (m * m) + 1)) :
    let u := (φ.toHom (eulerFracVert hm σ r.castSucc)).1
    let v := (φ.toHom (eulerFracVert hm σ r.succ)).1
    (u, v) ∈ validArcInsts m x ∧
    eulerArcIdx hm hx hpat σ φ r < (validArcInsts m x).length ∧
    (validArcInsts m x).getD (eulerArcIdx hm hx hpat σ φ r) (0, 0) = (u, v) ∧
    (lookupCol x.host x.colList u, lookupCol x.host x.colList v) = eulerArc m σ r := by
  have ⟨hadjF, hcol_arc⟩ := eulerFracVert_adj_and_arc hm σ r
  set uSub := φ.toHom (eulerFracVert hm σ r.castSucc)
  set vSub := φ.toHom (eulerFracVert hm σ r.succ)
  have hgraph_eq : (hpat ▸ (x.toQColoured hx) :
      QColouredGraph (splitTorusGraph m).induced {w // w ∈ x.host.vertices}).graph =
      x.host.induced := by
    have hgen : ∀ {Q₁ Q₂ : Graph} (heq : Q₁ = Q₂)
        (Gc : QColouredGraph Q₁.induced {w // w ∈ x.host.vertices}),
        (heq ▸ Gc : QColouredGraph Q₂.induced {w // w ∈ x.host.vertices}).graph = Gc.graph := by
      rintro Q₁ _ rfl _; rfl
    rw [hgen hpat (x.toQColoured hx)]; rfl
  have hadjG : x.host.toSimpleGraph.Adj uSub.1 vSub.1 := by
    have h : (hpat ▸ (x.toQColoured hx) :
        QColouredGraph (splitTorusGraph m).induced {w // w ∈ x.host.vertices}).graph.Adj
        uSub vSub :=
      φ.toHom.map_rel hadjF
    rw [hgraph_eq] at h; exact h
  have hcu : lookupCol x.host x.colList uSub.1 = (eulerFracVert hm σ r.castSucc).1.1 := by
    rw [lookupCol_eq_toQColoured hx hpat uSub, φ.col_comp]; rfl
  have hcv : lookupCol x.host x.colList vSub.1 = (eulerFracVert hm σ r.succ).1.1 := by
    rw [lookupCol_eq_toQColoured hx hpat vSub, φ.col_comp]; rfl
  have hpair : (lookupCol x.host x.colList uSub.1, lookupCol x.host x.colList vSub.1) =
      eulerArc m σ r := Prod.ext (hcu.trans (congrArg Prod.fst hcol_arc))
        (hcv.trans (congrArg Prod.snd hcol_arc))
  have hmem : (uSub.1, vSub.1) ∈ validArcInsts m x :=
    (mem_validArcInsts_iff uSub.1 vSub.1).mpr
      ⟨uSub.2, vSub.2, hadjG, hpair ▸ eulerArc_mem_splitTorusArcs hm σ r⟩
  have hlt : eulerArcIdx hm hx hpat σ φ r < (validArcInsts m x).length :=
    List.idxOf_lt_length_iff.mpr hmem
  have hget : (validArcInsts m x).getD (eulerArcIdx hm hx hpat σ φ r) (0, 0) =
      (uSub.1, vSub.1) := by
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_idxOf hlt
  exact ⟨hmem, hlt, hget, hpair⟩

theorem eulerArcIdx_injective {m : ℕ} (hm : 4 ≤ m) {x : CpHomInstance}
    (hx : x.IsValidSurjective) (hpat : x.pattern = splitTorusGraph m)
    (σ : SingleCycle m)
    (φ : ColEmb (canonicalCol (splitTorusGraph m).induced (torusFracture m hm σ))
      (hpat ▸ (x.toQColoured hx) :
        QColouredGraph (splitTorusGraph m).induced {w // w ∈ x.host.vertices})) :
    Function.Injective (eulerArcIdx hm hx hpat σ φ) := by
  intro r₁ r₂ heq
  have h1 := eulerArcIdx_mem_and_lt hm hx hpat σ φ r₁
  have h2 := eulerArcIdx_mem_and_lt hm hx hpat σ φ r₂
  have hp_eq : ((φ.toHom (eulerFracVert hm σ r₁.castSucc)).1,
      (φ.toHom (eulerFracVert hm σ r₁.succ)).1) =
    ((φ.toHom (eulerFracVert hm σ r₂.castSucc)).1,
      (φ.toHom (eulerFracVert hm σ r₂.succ)).1) := by
    rw [← h1.2.2.1, heq, h2.2.2.1]
  have harc_eq : eulerArc m σ r₁ = eulerArc m σ r₂ := by
    rw [← h1.2.2.2, ← h2.2.2.2, (Prod.mk.inj hp_eq).1, (Prod.mk.inj hp_eq).2]
  exact eulerArc_injective hm σ harc_eq

/-- Explicit vertex map `ℕ → ℕ` sending `vFixed` to tag `0` and `twoPathInterior` along
the `2 * m^2 + 1` subdivided arcs and `2 * m^2` bridges determined by `⟨σ, φ⟩`. -/
@[expose]
noncomputable def twoPathEmbNat {m : ℕ} (hm : 4 ≤ m) (path : List ℕ)
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = splitTorusGraph m)
    (σ : SingleCycle m)
    (φ : ColEmb (canonicalCol (splitTorusGraph m).induced (torusFracture m hm σ))
      (hpat ▸ (x.toQColoured hx) :
        QColouredGraph (splitTorusGraph m).induced {w // w ∈ x.host.vertices}))
    (v : ℕ) : ℕ :=
  if _ : v ∈ twoPathInterior m path then
    let i := (twoPathInterior m path).idxOf v
    let M := twoPathSubdivLen m
    let r := i / (M + 1)
    let t := i % (M + 1)
    if hr : r < 2 * (m * m) + 1 then
      if t = 0 then
        4 * (φ.toHom (eulerFracVert hm σ ⟨r, by omega⟩)).1 + 2
      else if t = M then
        4 * (φ.toHom (eulerFracVert hm σ ⟨r + 1, by omega⟩)).1 + 1
      else
        4 * (eulerArcIdx hm hx hpat σ φ ⟨r, hr⟩ * (M - 1) + (t - 1)) + 3
    else 4 * v
  else 4 * v

theorem twoPathEmbNat_def {m : ℕ} (hm : 4 ≤ m) (path : List ℕ)
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = splitTorusGraph m)
    (σ : SingleCycle m)
    (φ : ColEmb (canonicalCol (splitTorusGraph m).induced (torusFracture m hm σ))
    (hpat ▸ (x.toQColoured hx) :
    QColouredGraph (splitTorusGraph m).induced {w // w ∈ x.host.vertices}))
    (v : ℕ) :
    twoPathEmbNat hm path hx hpat σ φ v = (
      if _ : v ∈ twoPathInterior m path then
        let i := (twoPathInterior m path).idxOf v
        let M := twoPathSubdivLen m
        let r := i / (M + 1)
        let t := i % (M + 1)
        if hr : r < 2 * (m * m) + 1 then
          if t = 0 then
            4 * (φ.toHom (eulerFracVert hm σ ⟨r, by omega⟩)).1 + 2
          else if t = M then
            4 * (φ.toHom (eulerFracVert hm σ ⟨r + 1, by omega⟩)).1 + 1
          else
            4 * (eulerArcIdx hm hx hpat σ φ ⟨r, hr⟩ * (M - 1) + (t - 1)) + 3
        else 4 * v
      else 4 * v) := rfl

/-- Helper computing `twoPathEmbNat` on the `i`-th interior vertex `path[i + 1]`. -/
theorem twoPathEmbNat_interior {m : ℕ} (hm : 4 ≤ m) {T : Graph} {path : List ℕ}
    (hpath : IsDeg2Path T path (twoPathLen m))
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = splitTorusGraph m)
    (σ : SingleCycle m)
    (φ : ColEmb (canonicalCol (splitTorusGraph m).induced (torusFracture m hm σ))
      (hpat ▸ (x.toQColoured hx) :
        QColouredGraph (splitTorusGraph m).induced {w // w ∈ x.host.vertices}))
    (i : ℕ) (hi : i < twoPathLen m + 1) :
    let M := twoPathSubdivLen m
    let r := i / (M + 1)
    let t := i % (M + 1)
    have hr : r < 2 * (m * m) + 1 := by
      have hL : twoPathLen m + 1 = (2 * (m * m) + 1) * (M + 1) := by
        simp only [twoPathLen_def]; unfold M; ring
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hL]; exact hi)
    twoPathEmbNat hm path hx hpat σ φ (path[i + 1]'(by rw [hpath.1]; omega)) =
      if t = 0 then 4 * (φ.toHom (eulerFracVert hm σ ⟨r, by omega⟩)).1 + 2
      else if t = M then 4 * (φ.toHom (eulerFracVert hm σ ⟨r + 1, by omega⟩)).1 + 1
      else 4 * (eulerArcIdx hm hx hpat σ φ ⟨r, hr⟩ * (M - 1) + (t - 1)) + 3 := by
  have hL : twoPathLen m + 1 = (2 * (m * m) + 1) * (twoPathSubdivLen m + 1) := by
    simp only [twoPathLen_def]; ring
  have hr : i / (twoPathSubdivLen m + 1) < 2 * (m * m) + 1 :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hL]; exact hi)
  have hmem : path[i + 1]'(by rw [hpath.1]; omega) ∈ twoPathInterior m path :=
    (mem_twoPathInterior_iff hpath _).mpr ⟨i, hi, rfl⟩
  have hidx : (twoPathInterior m path).idxOf (path[i + 1]'(by rw [hpath.1]; omega)) = i := by
    have hget := twoPathInterior_getElem hpath i hi
    conv_lhs => rw [← hget]
    exact (twoPathInterior_nodup hpath).idxOf_getElem i
      (by rw [twoPathInterior_length hpath]; exact hi)
  unfold twoPathEmbNat
  simp only [hmem, ↓reduceDIte, hidx, hr]

theorem twoPathEmbNat_mem_verts {k m : ℕ} (hm : 4 ≤ m) {T : Graph} {path : List ℕ}
    (hpath : IsDeg2Path T path (twoPathLen m))
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = splitTorusGraph m)
    (σ : SingleCycle m)
    (φ : ColEmb (canonicalCol (splitTorusGraph m).induced (torusFracture m hm σ))
      (hpat ▸ (x.toQColoured hx) :
        QColouredGraph (splitTorusGraph m).induced {w // w ∈ x.host.vertices}))
    {v : ℕ} (hv : v ∈ T.vertices) :
    twoPathEmbNat hm path hx hpat σ φ v ∈
      (twoPathHost (((k, m), (T, path)), x)).2.toGraph.vertices := by
  have hN : 16 ≤ m * m := by nlinarith
  have hM : 34 ≤ twoPathSubdivLen m := by simp only [twoPathSubdivLen_def]; nlinarith
  have : NeZero (m * m) := ⟨by omega⟩
  simp only [EdgeColHost.toGraph_def, twoPathHost_def]
  simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  by_cases hmem : v ∈ twoPathInterior m path
  · obtain ⟨i, hi, rfl⟩ := (mem_twoPathInterior_iff hpath v).mp hmem
    rw [twoPathEmbNat_interior hm hpath hx hpat σ φ i hi]
    let r := i / (twoPathSubdivLen m + 1)
    let t := i % (twoPathSubdivLen m + 1)
    have hL : twoPathLen m + 1 = (2 * (m * m) + 1) * (twoPathSubdivLen m + 1) := by
      simp only [twoPathLen_def]; ring
    have hr : r < 2 * (m * m) + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hL]; exact hi)
    have ht : t < twoPathSubdivLen m + 1 := Nat.mod_lt i (by omega)
    split_ifs with ht0 htM
    · left; right
      set u := φ.toHom (eulerFracVert hm σ ⟨r, by omega⟩)
      refine ⟨u.1, ⟨Graph.mem_distinctVertices.mpr u.2, ?_⟩, rfl⟩
      rw [lookupCol_eq_toQColoured hx hpat u, φ.col_comp]
      change (eulerFracVert hm σ ⟨r, by omega⟩).1.1 < m * m ∨
        (eulerFracVert hm σ ⟨r, by omega⟩).1.1 = m * m
      simp only [eulerFracVert_def]
      by_cases hr0 : r = 0
      · simp [hr0, eulerStartVert_def]
      · simp only [hr0, show ¬(r = 2 * (m * m) + 1) by omega, ↓reduceDIte, eulerBridgeVert_fst]
        exact Or.inl (ZMod.val_lt _)
    · left; left; right
      set u := φ.toHom (eulerFracVert hm σ ⟨r + 1, by omega⟩)
      refine ⟨u.1, ⟨Graph.mem_distinctVertices.mpr u.2, ?_⟩, rfl⟩
      rw [lookupCol_eq_toQColoured hx hpat u, φ.col_comp]
      change (eulerFracVert hm σ ⟨r + 1, by omega⟩).1.1 < m * m ∨
        (eulerFracVert hm σ ⟨r + 1, by omega⟩).1.1 = m * m + 1
      simp only [eulerFracVert_def]
      by_cases hrL : r + 1 = 2 * (m * m) + 1
      · simp [hrL, eulerEndVert_def]
      · simp only [Nat.succ_ne_zero r, hrL, ↓reduceDIte]
        change (eulerBridgeVert hm σ ⟨r + 1 - 1, by omega⟩).1.1 < m * m ∨ _
        rw [eulerBridgeVert_fst]
        exact Or.inl (ZMod.val_lt _)
    · right
      have hidx_lt := (eulerArcIdx_mem_and_lt hm hx hpat σ φ ⟨r, hr⟩).2.1
      refine ⟨eulerArcIdx hm hx hpat σ φ ⟨r, hr⟩ * (twoPathSubdivLen m - 1) + (t - 1), ?_, rfl⟩
      have h1 : (eulerArcIdx hm hx hpat σ φ ⟨r, hr⟩ + 1) * (twoPathSubdivLen m - 1) ≤
          (validArcInsts m x).length * (twoPathSubdivLen m - 1) := Nat.mul_le_mul_right _ hidx_lt
      have ht_le : t - 1 < twoPathSubdivLen m - 1 := by omega
      nlinarith
  · left; left; left
    unfold twoPathEmbNat
    simp only [hmem, ↓reduceDIte]
    exact ⟨v, ⟨Graph.mem_distinctVertices.mpr hv, hmem⟩, rfl⟩

theorem twoPathEmbNat_injective {m : ℕ} (hm : 4 ≤ m) {T : Graph} {path : List ℕ}
    (hpath : IsDeg2Path T path (twoPathLen m))
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = splitTorusGraph m)
    (σ : SingleCycle m)
    (φ : ColEmb (canonicalCol (splitTorusGraph m).induced (torusFracture m hm σ))
      (hpat ▸ (x.toQColoured hx) :
        QColouredGraph (splitTorusGraph m).induced {w // w ∈ x.host.vertices})) :
    Function.Injective
      (fun v : {w // w ∈ T.vertices} => twoPathEmbNat hm path hx hpat σ φ v.1) := by
  have hM : 34 ≤ twoPathSubdivLen m := by simp only [twoPathSubdivLen_def]; nlinarith
  have hL : twoPathLen m + 1 = (2 * (m * m) + 1) * (twoPathSubdivLen m + 1) := by
    simp only [twoPathLen_def]; ring
  intro v₁ v₂ heq
  dsimp only at heq
  apply Subtype.ext
  by_cases h1 : v₁.1 ∈ twoPathInterior m path <;> by_cases h2 : v₂.1 ∈ twoPathInterior m path
  · obtain ⟨i₁, hi₁, hv₁⟩ := (mem_twoPathInterior_iff hpath v₁.1).mp h1
    obtain ⟨i₂, hi₂, hv₂⟩ := (mem_twoPathInterior_iff hpath v₂.1).mp h2
    rw [← hv₁, ← hv₂] at heq ⊢
    rw [twoPathEmbNat_interior hm hpath hx hpat σ φ i₁ hi₁,
      twoPathEmbNat_interior hm hpath hx hpat σ φ i₂ hi₂] at heq
    set r₁ := i₁ / (twoPathSubdivLen m + 1); set t₁ := i₁ % (twoPathSubdivLen m + 1)
    set r₂ := i₂ / (twoPathSubdivLen m + 1); set t₂ := i₂ % (twoPathSubdivLen m + 1)
    have hr₁ : r₁ < 2 * (m * m) + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hL]; exact hi₁)
    have hr₂ : r₂ < 2 * (m * m) + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hL]; exact hi₂)
    have ht₁ : t₁ < twoPathSubdivLen m + 1 := Nat.mod_lt i₁ (by omega)
    have ht₂ : t₂ < twoPathSubdivLen m + 1 := Nat.mod_lt i₂ (by omega)
    have hi1_eq : i₁ = r₁ * (twoPathSubdivLen m + 1) + t₁ := by rw [Nat.mul_comm, Nat.div_add_mod]
    have hi2_eq : i₂ = r₂ * (twoPathSubdivLen m + 1) + t₂ := by rw [Nat.mul_comm, Nat.div_add_mod]
    have hi_eq : i₁ = i₂ := by
      split_ifs at heq with h10 h20 h2M h1M h20' h2M' h20'' h2M''
      · change 4 * (φ.toHom (eulerFracVert hm σ ⟨r₁, by omega⟩)).1 + 2 =
            4 * (φ.toHom (eulerFracVert hm σ ⟨r₂, by omega⟩)).1 + 2 at heq
        have hu : φ.toHom (eulerFracVert hm σ ⟨r₁, by omega⟩) =
            φ.toHom (eulerFracVert hm σ ⟨r₂, by omega⟩) := Subtype.ext (by omega)
        have hf := (eulerFracVert_bijective hm σ).1 (φ.injective hu)
        have hr_eq : r₁ = r₂ := congrArg Fin.val hf
        rw [hi1_eq, hi2_eq, hr_eq, h10, h20]
      · omega
      · omega
      · omega
      · change 4 * (φ.toHom (eulerFracVert hm σ ⟨r₁ + 1, by omega⟩)).1 + 1 =
            4 * (φ.toHom (eulerFracVert hm σ ⟨r₂ + 1, by omega⟩)).1 + 1 at heq
        have hu : φ.toHom (eulerFracVert hm σ ⟨r₁ + 1, by omega⟩) =
            φ.toHom (eulerFracVert hm σ ⟨r₂ + 1, by omega⟩) := Subtype.ext (by omega)
        have hf := (eulerFracVert_bijective hm σ).1 (φ.injective hu)
        have hr_eq : r₁ + 1 = r₂ + 1 := congrArg Fin.val hf
        rw [hi1_eq, hi2_eq, show r₁ = r₂ by omega, h1M, h2M']
      · omega
      · omega
      · omega
      · change 4 * (eulerArcIdx hm hx hpat σ φ ⟨r₁, hr₁⟩ * (twoPathSubdivLen m - 1) +
            (t₁ - 1)) + 3 =
            4 * (eulerArcIdx hm hx hpat σ φ ⟨r₂, hr₂⟩ * (twoPathSubdivLen m - 1) +
            (t₂ - 1)) + 3 at heq
        have hmul : eulerArcIdx hm hx hpat σ φ ⟨r₁, hr₁⟩ * (twoPathSubdivLen m - 1) + (t₁ - 1) =
            eulerArcIdx hm hx hpat σ φ ⟨r₂, hr₂⟩ * (twoPathSubdivLen m - 1) + (t₂ - 1) := by omega
        have hpair := pair_coord_inj (k := twoPathSubdivLen m - 1) (by omega) (by omega) hmul
        have hr_eq : r₁ = r₂ := congrArg Fin.val (eulerArcIdx_injective hm hx hpat σ φ hpair.1)
        have ht_eq : t₁ = t₂ := by omega
        rw [hi1_eq, hi2_eq, hr_eq, ht_eq]
    congr 1; omega
  · exfalso
    obtain ⟨i₁, hi₁, hv₁⟩ := (mem_twoPathInterior_iff hpath v₁.1).mp h1
    rw [← hv₁, twoPathEmbNat_interior hm hpath hx hpat σ φ i₁ hi₁] at heq
    have h2' : twoPathEmbNat hm path hx hpat σ φ v₂.1 = 4 * v₂.1 := by
      unfold twoPathEmbNat; simp [h2]
    rw [h2'] at heq
    split_ifs at heq <;> omega
  · exfalso
    obtain ⟨i₂, hi₂, hv₂⟩ := (mem_twoPathInterior_iff hpath v₂.1).mp h2
    rw [← hv₂, twoPathEmbNat_interior hm hpath hx hpat σ φ i₂ hi₂] at heq
    have h1' : twoPathEmbNat hm path hx hpat σ φ v₁.1 = 4 * v₁.1 := by
      unfold twoPathEmbNat; simp [h1]
    rw [h1'] at heq
    split_ifs at heq <;> omega
  · have h1' : twoPathEmbNat hm path hx hpat σ φ v₁.1 = 4 * v₁.1 := by
      unfold twoPathEmbNat; simp [h1]
    have h2' : twoPathEmbNat hm path hx hpat σ φ v₂.1 = 4 * v₂.1 := by
      unfold twoPathEmbNat; simp [h2]
    rw [h1', h2'] at heq; omega

/-- Adjacency preservation of `twoPathEmbNat`. -/
theorem twoPathEmbNat_map_rel {k m : ℕ} (hm : 4 ≤ m) {T : Graph} {path : List ℕ}
    (hpath : IsDeg2Path T path (twoPathLen m))
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = splitTorusGraph m)
    (σ : SingleCycle m)
    (φ : ColEmb (canonicalCol (splitTorusGraph m).induced (torusFracture m hm σ))
      (hpat ▸ (x.toQColoured hx) :
        QColouredGraph (splitTorusGraph m).induced {w // w ∈ x.host.vertices}))
    {v₁ v₂ : {w // w ∈ T.vertices}} (hadj : T.induced.Adj v₁ v₂) :
    (twoPathHost (((k, m), (T, path)), x)).2.toGraph.toSimpleGraph.Adj
      (twoPathEmbNat hm path hx hpat σ φ v₁.1) (twoPathEmbNat hm path hx hpat σ φ v₂.1) := by
  have hM : 34 ≤ twoPathSubdivLen m := by simp only [twoPathSubdivLen_def]; nlinarith
  have hL : twoPathLen m + 1 = (2 * (m * m) + 1) * (twoPathSubdivLen m + 1) := by
    simp only [twoPathLen_def]; ring
  have : NeZero (m * m) := ⟨by nlinarith⟩
  have hne : twoPathEmbNat hm path hx hpat σ φ v₁.1 ≠ twoPathEmbNat hm path hx hpat σ φ v₂.1 :=
    fun h => hadj.ne (twoPathEmbNat_injective hm hpath hx hpat σ φ h)
  refine ⟨hne, ?_⟩
  by_cases h1 : v₁.1 ∈ twoPathInterior m path <;> by_cases h2 : v₂.1 ∈ twoPathInterior m path
  · obtain ⟨i₁, hi₁, hv₁⟩ := (mem_twoPathInterior_iff hpath v₁.1).mp h1
    obtain ⟨i₂, hi₂, hv₂⟩ := (mem_twoPathInterior_iff hpath v₂.1).mp h2
    have hnbrs := neighborFinset_interior hpath i₁ hi₁
    have hv2_in : v₂ ∈ T.induced.neighborFinset
        ⟨path[i₁ + 1]'(by rw [hpath.1]; omega), hpath.2.2.1 _ (List.getElem_mem _)⟩ := by
      rw [SimpleGraph.mem_neighborFinset]
      change T.toSimpleGraph.Adj (path[i₁ + 1]'(by rw [hpath.1]; omega)) v₂.1
      rw [hv₁]; exact hadj
    rw [hnbrs, Finset.mem_insert, Finset.mem_singleton] at hv2_in
    have hstep_adj : ∀ (i : ℕ) (hi : i + 1 < twoPathLen m + 1),
        (twoPathEmbNat hm path hx hpat σ φ (path[i + 1]'(by rw [hpath.1]; omega)),
         twoPathEmbNat hm path hx hpat σ φ (path[i + 2]'(by rw [hpath.1]; omega))) ∈
        (twoPathHost (((k, m), (T, path)), x)).2.toGraph.edges := by
      intro i hi
      rw [twoPathEmbNat_interior hm hpath hx hpat σ φ i (by omega),
        twoPathEmbNat_interior hm hpath hx hpat σ φ (i + 1) hi]
      set r := i / (twoPathSubdivLen m + 1); set t := i % (twoPathSubdivLen m + 1)
      have hr : r < 2 * (m * m) + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hL]; omega)
      have ht : t < twoPathSubdivLen m + 1 := Nat.mod_lt i (by omega)
      have hi_eq : i = r * (twoPathSubdivLen m + 1) + t := by rw [Nat.mul_comm, Nat.div_add_mod]
      simp only [EdgeColHost.toGraph_def, twoPathHost_def]
      simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range, List.mem_filter,
        List.mem_singleton, decide_eq_true_eq, Prod.mk.injEq]
      by_cases htM : t = twoPathSubdivLen m
      · have hr_lt : r < 2 * (m * m) := by nlinarith
        have hdiv1 : (i + 1) / (twoPathSubdivLen m + 1) = r + 1 := by
          have : i + 1 = (r + 1) * (twoPathSubdivLen m + 1) + 0 := by rw [hi_eq, htM]; ring
          rw [this, coord_div (by omega)]
        have hmod1 : (i + 1) % (twoPathSubdivLen m + 1) = 0 := by
          have : i + 1 = (r + 1) * (twoPathSubdivLen m + 1) + 0 := by rw [hi_eq, htM]; ring
          rw [this, coord_mod (by omega)]
        simp only [htM, show ¬(twoPathSubdivLen m = 0) by omega, hmod1, ↓reduceIte]
        left; left
        set u := φ.toHom (eulerFracVert hm σ ⟨r + 1, by omega⟩)
        refine ⟨u.1, ⟨Graph.mem_distinctVertices.mpr u.2, ?_⟩, rfl, ?_⟩
        · rw [lookupCol_eq_toQColoured hx hpat u, φ.col_comp]
          change (eulerFracVert hm σ ⟨r + 1, by omega⟩).1.1 < m * m
          simp only [eulerFracVert_def]
          simp only [Nat.succ_ne_zero r, show ¬(r + 1 = 2 * (m * m) + 1) by omega,
            ↓reduceDIte]
          change (eulerBridgeVert hm σ ⟨r, hr_lt⟩).1.1 < m * m
          rw [eulerBridgeVert_fst]
          exact ZMod.val_lt _
        · rw [show (⟨(i + 1) / (twoPathSubdivLen m + 1), by rw [hdiv1]; omega⟩ :
              Fin (2 * (m * m) + 2)) = ⟨r + 1, by omega⟩ from Fin.ext hdiv1]
      · have hdiv1 : (i + 1) / (twoPathSubdivLen m + 1) = r := by
          have : i + 1 = r * (twoPathSubdivLen m + 1) + (t + 1) := by rw [hi_eq]; ring
          rw [this, coord_div (by omega)]
        have hmod1 : (i + 1) % (twoPathSubdivLen m + 1) = t + 1 := by
          have : i + 1 = r * (twoPathSubdivLen m + 1) + (t + 1) := by rw [hi_eq]; ring
          rw [this, coord_mod (by omega)]
        have hspec := eulerArcIdx_mem_and_lt hm hx hpat σ φ ⟨r, hr⟩
        by_cases ht0 : t = 0
        · simp only [ht0, hmod1, show ¬(0 + 1 = 0) by omega,
            show ¬(0 + 1 = twoPathSubdivLen m) by omega, ↓reduceIte, Nat.add_sub_cancel, add_zero]
          right
          refine ⟨_, Or.inr ⟨eulerArcIdx hm hx hpat σ φ ⟨r, hr⟩, hspec.2.1, rfl⟩, ?_⟩
          rw [hspec.2.2.1]
          have hidx_eq : eulerArcIdx hm hx hpat σ φ ⟨(i + 1) / (twoPathSubdivLen m + 1),
              by omega⟩ = eulerArcIdx hm hx hpat σ φ ⟨r, hr⟩ := by congr 1; exact Fin.ext hdiv1
          rw [hidx_eq]
          rfl
        · by_cases htM1 : t + 1 = twoPathSubdivLen m
          · simp only [ht0, htM, hmod1, htM1, show ¬(twoPathSubdivLen m = 0) by omega, ↓reduceIte]
            left; right
            refine ⟨eulerArcIdx hm hx hpat σ φ ⟨r, hr⟩, hspec.2.1, Or.inr ?_⟩
            rw [hspec.2.2.1]
            refine ⟨?_, ?_⟩
            · congr 2; congr 1; omega
            · rw [show (⟨(i + 1) / (twoPathSubdivLen m + 1) + 1, by rw [hdiv1]; omega⟩ :
                Fin (2 * (m * m) + 2)) = ⟨r + 1, by omega⟩ from
                Fin.ext (by dsimp only; rw [hdiv1])]
              rfl
          · simp only [ht0, htM, hmod1, show ¬(t + 1 = 0) by omega, htM1, ↓reduceIte]
            left; right
            refine ⟨eulerArcIdx hm hx hpat σ φ ⟨r, hr⟩, hspec.2.1, Or.inl ?_⟩
            refine ⟨t - 1, by omega, rfl, ?_⟩
            have hidx_eq : eulerArcIdx hm hx hpat σ φ ⟨(i + 1) / (twoPathSubdivLen m + 1),
                by omega⟩ = eulerArcIdx hm hx hpat σ φ ⟨r, hr⟩ := by congr 1; exact Fin.ext hdiv1
            rw [hidx_eq]
            congr 1; congr 1; omega
    rcases hv2_in with h | h
    · have h2eq : path[i₂ + 1]'(by rw [hpath.1]; omega) = path[i₁]'(by rw [hpath.1]; omega) :=
        hv₂.trans (congrArg Subtype.val h)
      have hi_rel : i₂ + 1 = i₁ := hpath.2.1.getElem_inj_iff.mp h2eq
      have hv1_eq : v₁.1 = path[i₂ + 2]'(by rw [hpath.1]; omega) := by
        rw [← hv₁]; congr 1; omega
      right
      rw [hv1_eq, ← hv₂]
      exact hstep_adj i₂ (by omega)
    · have h2eq : path[i₂ + 1]'(by rw [hpath.1]; omega) = path[i₁ + 2]'(by rw [hpath.1]; omega) :=
        hv₂.trans (congrArg Subtype.val h)
      have hi_rel : i₂ = i₁ + 1 := by have := hpath.2.1.getElem_inj_iff.mp h2eq; omega
      have hv2_eq : v₂.1 = path[i₁ + 2]'(by rw [hpath.1]; omega) := hv₂.symm.trans h2eq
      left
      rw [← hv₁, hv2_eq]
      exact hstep_adj i₁ (by omega)
  · have hq := adj_vFixed_interior_iff hpath v₂.2 h2 h1 hadj.symm
    have h2' : twoPathEmbNat hm path hx hpat σ φ v₂.1 = 4 * v₂.1 := by
      unfold twoPathEmbNat; simp [h2]
    right; rw [h2']
    rcases hq with ⟨hv2q, hv1p⟩ | ⟨hv2q, hv1p⟩
    · rw [hv1p, twoPathEmbNat_interior hm hpath hx hpat σ φ 0 (by omega)]
      simp only [Nat.zero_div, Nat.zero_mod, ↓reduceIte]
      simp only [EdgeColHost.toGraph_def, twoPathHost_def]
      simp only [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
      right
      set u := φ.toHom (eulerFracVert hm σ ⟨0, by omega⟩)
      refine ⟨_, Or.inl (Or.inl (Or.inr ⟨u.1, ⟨Graph.mem_distinctVertices.mpr u.2, ?_⟩, rfl⟩)), ?_⟩
      · rw [lookupCol_eq_toQColoured hx hpat u, φ.col_comp]
        change (eulerFracVert hm σ ⟨0, by omega⟩).1.1 = m * m
        simp [eulerFracVert_def, eulerStartVert_def]
      · simp [hv2q]
    · have hLL : twoPathLen m / (twoPathSubdivLen m + 1) = 2 * (m * m) ∧
          twoPathLen m % (twoPathSubdivLen m + 1) = twoPathSubdivLen m := by
        have : twoPathLen m = 2 * (m * m) * (twoPathSubdivLen m + 1) + twoPathSubdivLen m := by
          simp only [twoPathLen_def]; ring
        exact ⟨by rw [this, coord_div (by omega)], by rw [this, coord_mod (by omega)]⟩
      rw [hv1p, twoPathEmbNat_interior hm hpath hx hpat σ φ (twoPathLen m) (by omega)]
      simp only [hLL.2, show ¬(twoPathSubdivLen m = 0) by omega, ↓reduceIte]
      simp only [EdgeColHost.toGraph_def, twoPathHost_def]
      simp only [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
      right
      set u := φ.toHom (eulerFracVert hm σ ⟨2 * (m * m) + 1, by omega⟩)
      refine ⟨_, Or.inl (Or.inr ⟨u.1, ⟨Graph.mem_distinctVertices.mpr u.2, ?_⟩, rfl⟩), ?_⟩
      · rw [lookupCol_eq_toQColoured hx hpat u, φ.col_comp]
        change (eulerFracVert hm σ ⟨2 * (m * m) + 1, by omega⟩).1.1 = m * m + 1
        simp [eulerFracVert_def, eulerEndVert_def]
      · dsimp only
        rw [hv2q, show (⟨twoPathLen m / (twoPathSubdivLen m + 1) + 1, by omega⟩ :
            Fin (2 * (m * m) + 2)) = ⟨2 * (m * m) + 1, by omega⟩ from
            Fin.ext (by dsimp only; rw [hLL.1])]
  · have hq := adj_vFixed_interior_iff hpath v₁.2 h1 h2 hadj
    have h1' : twoPathEmbNat hm path hx hpat σ φ v₁.1 = 4 * v₁.1 := by
      unfold twoPathEmbNat; simp [h1]
    left; rw [h1']
    rcases hq with ⟨hv1q, hv2p⟩ | ⟨hv1q, hv2p⟩
    · rw [hv2p, twoPathEmbNat_interior hm hpath hx hpat σ φ 0 (by omega)]
      simp only [Nat.zero_div, Nat.zero_mod, ↓reduceIte]
      simp only [EdgeColHost.toGraph_def, twoPathHost_def]
      simp only [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
      right
      set u := φ.toHom (eulerFracVert hm σ ⟨0, by omega⟩)
      refine ⟨_, Or.inl (Or.inl (Or.inr ⟨u.1, ⟨Graph.mem_distinctVertices.mpr u.2, ?_⟩, rfl⟩)), ?_⟩
      · rw [lookupCol_eq_toQColoured hx hpat u, φ.col_comp]
        change (eulerFracVert hm σ ⟨0, by omega⟩).1.1 = m * m
        simp [eulerFracVert_def, eulerStartVert_def]
      · simp [hv1q]
    · have hLL : twoPathLen m / (twoPathSubdivLen m + 1) = 2 * (m * m) ∧
          twoPathLen m % (twoPathSubdivLen m + 1) = twoPathSubdivLen m := by
        have : twoPathLen m = 2 * (m * m) * (twoPathSubdivLen m + 1) + twoPathSubdivLen m := by
          simp only [twoPathLen_def]; ring
        exact ⟨by rw [this, coord_div (by omega)], by rw [this, coord_mod (by omega)]⟩
      rw [hv2p, twoPathEmbNat_interior hm hpath hx hpat σ φ (twoPathLen m) (by omega)]
      simp only [hLL.2, show ¬(twoPathSubdivLen m = 0) by omega, ↓reduceIte]
      simp only [EdgeColHost.toGraph_def, twoPathHost_def]
      simp only [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
      right
      set u := φ.toHom (eulerFracVert hm σ ⟨2 * (m * m) + 1, by omega⟩)
      refine ⟨_, Or.inl (Or.inr ⟨u.1, ⟨Graph.mem_distinctVertices.mpr u.2, ?_⟩, rfl⟩), ?_⟩
      · rw [lookupCol_eq_toQColoured hx hpat u, φ.col_comp]
        change (eulerFracVert hm σ ⟨2 * (m * m) + 1, by omega⟩).1.1 = m * m + 1
        simp [eulerFracVert_def, eulerEndVert_def]
      · dsimp only
        rw [hv1q, show (⟨twoPathLen m / (twoPathSubdivLen m + 1) + 1, by omega⟩ :
            Fin (2 * (m * m) + 2)) = ⟨2 * (m * m) + 1, by omega⟩ from
            Fin.ext (by dsimp only; rw [hLL.1])]
  · have h1' : twoPathEmbNat hm path hx hpat σ φ v₁.1 = 4 * v₁.1 := by
      unfold twoPathEmbNat; simp [h1]
    have h2' : twoPathEmbNat hm path hx hpat σ φ v₂.1 = 4 * v₂.1 := by
      unfold twoPathEmbNat; simp [h2]
    rw [h1', h2']
    set eInt := T.edgeList.filter fun e =>
      decide (e.1 ∉ twoPathInterior m path ∧ e.2 ∉ twoPathInterior m path)
    rcases T.exists_mem_edgeList hadj with h12 | h21
    · left
      have hin : (v₁.1, v₂.1) ∈ eInt := List.mem_filter.mpr ⟨h12, decide_eq_true ⟨h1, h2⟩⟩
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hin
      simp only [EdgeColHost.toGraph_def, twoPathHost_def]
      simp only [List.mem_append, List.mem_map, List.mem_range]
      right
      refine ⟨((4 * v₁.1, 4 * v₂.1), j), Or.inl (Or.inl (Or.inl ⟨j, hj, ?_⟩)), rfl⟩
      rw [List.getD_eq_getElem _ _ hj, hjeq]
    · right
      have hin : (v₂.1, v₁.1) ∈ eInt := List.mem_filter.mpr ⟨h21, decide_eq_true ⟨h2, h1⟩⟩
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hin
      simp only [EdgeColHost.toGraph_def, twoPathHost_def]
      simp only [List.mem_append, List.mem_map, List.mem_range]
      right
      refine ⟨((4 * v₂.1, 4 * v₁.1), j), Or.inl (Or.inl (Or.inl ⟨j, hj, ?_⟩)), rfl⟩
      rw [List.getD_eq_getElem _ _ hj, hjeq]

/-- Graph homomorphism `T.induced →g H.toGraph.induced` underlying `twoPathForwardMap`. -/
@[expose]
noncomputable def twoPathEmbHom {k m : ℕ} (hm : 4 ≤ m) {T : Graph} {path : List ℕ}
    (hpath : IsDeg2Path T path (twoPathLen m))
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = splitTorusGraph m)
    (σ : SingleCycle m)
    (φ : ColEmb (canonicalCol (splitTorusGraph m).induced (torusFracture m hm σ))
      (hpat ▸ (x.toQColoured hx) :
        QColouredGraph (splitTorusGraph m).induced {w // w ∈ x.host.vertices})) :
    T.induced →g (twoPathHost (((k, m), (T, path)), x)).2.toGraph.induced where
  toFun v := ⟨twoPathEmbNat hm path hx hpat σ φ v.1,
    twoPathEmbNat_mem_verts hm hpath hx hpat σ φ v.2⟩
  map_rel' hadj := twoPathEmbNat_map_rel hm hpath hx hpat σ φ hadj

/-- The forward map sending `⟨σ, φ⟩` to the rainbow subgraph copy of `T` in `twoPathHost`. -/
@[expose]
noncomputable def twoPathForwardMap {k m : ℕ} (hm : 4 ≤ m) {T : Graph} {path : List ℕ}
    (hpath : IsDeg2Path T path (twoPathLen m))
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = splitTorusGraph m)
    (p : Σ σ : SingleCycle m,
      ColEmb (canonicalCol (splitTorusGraph m).induced (torusFracture m hm σ))
        (hpat ▸ (x.toQColoured hx) :
          QColouredGraph (splitTorusGraph m).induced {w // w ∈ x.host.vertices})) :
    {S : (twoPathHost (((k, m), (T, path)), x)).2.toGraph.induced.Subgraph //
      Nonempty (S.coe ≃g T.induced) ∧ (twoPathHost (((k, m), (T, path)), x)).2.IsRainbow S} :=
  ⟨SimpleGraph.Subgraph.map (twoPathEmbHom (k := k) hm hpath hx hpat p.1 p.2) ⊤, by
    rcases p with ⟨σ, φ⟩
    set H := (twoPathHost (((k, m), (T, path)), x)).2
    let f := twoPathEmbHom (k := k) hm hpath hx hpat σ φ
    have hfinj : Function.Injective f := fun v₁ v₂ h =>
      twoPathEmbNat_injective hm hpath hx hpat σ φ (congrArg Subtype.val h)
    let S : H.toGraph.induced.Subgraph := SimpleGraph.Subgraph.map f ⊤
    refine ⟨⟨?_⟩, ?_⟩
    · refine
        { toFun := fun w => (w.2).choose
          invFun := fun v => ⟨f v, ⟨v, trivial, rfl⟩⟩
          left_inv := fun ⟨w, hw⟩ => Subtype.ext hw.choose_spec.2
          right_inv := fun v => hfinj (⟨v, trivial, rfl⟩ : f v ∈ S.verts).choose_spec.2
          map_rel_iff' := by
            intro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
            set v₁ := hw₁.choose; set v₂ := hw₂.choose
            have hv1 : f v₁ = w₁ := hw₁.choose_spec.2
            have hv2 : f v₂ = w₂ := hw₂.choose_spec.2
            constructor
            · intro h; exact ⟨v₁, v₂, h, hv1, hv2⟩
            · rintro ⟨a, b, hab, ha, hb⟩
              have ha1 : a = v₁ := hfinj (ha.trans hv1.symm)
              have hb2 : b = v₂ := hfinj (hb.trans hv2.symm)
              subst ha1; subst hb2; exact hab }
    · have hM : 34 ≤ twoPathSubdivLen m := by simp only [twoPathSubdivLen_def]; nlinarith
      set eInt := T.edgeList.filter fun e =>
        decide (e.1 ∉ twoPathInterior m path ∧ e.2 ∉ twoPathInterior m path)
      set nInt := eInt.length
      intro ⟨c, hc⟩
      change c < nInt + 2 + (splitTorusArcs m).length at hc
      by_cases hc1 : c < nInt
      · have hmem_e : eInt[c]'hc1 ∈ eInt := List.getElem_mem hc1
        have ⟨heL, hnot⟩ := List.mem_filter.mp hmem_e
        have ⟨hnot1, hnot2⟩ := of_decide_eq_true hnot
        have hmT := T.of_mem_edgeList heL
        set u1 : {w // w ∈ T.vertices} := ⟨(eInt[c]'hc1).1, hmT.2.2.1⟩
        set u2 : {w // w ∈ T.vertices} := ⟨(eInt[c]'hc1).2, hmT.2.2.2⟩
        have hadj12 : T.induced.Adj u1 u2 := ⟨hmT.2.1, Or.inl hmT.1⟩
        refine ⟨f u1, f u2, ⟨u1, u2, hadj12, rfl, rfl⟩, Or.inl ?_⟩
        have hf1 : (f u1).1 = 4 * u1.1 := by
          change twoPathEmbNat hm path hx hpat σ φ u1.1 = 4 * u1.1
          unfold twoPathEmbNat; simp [u1, hnot1]
        have hf2 : (f u2).1 = 4 * u2.1 := by
          change twoPathEmbNat hm path hx hpat σ φ u2.1 = 4 * u2.1
          unfold twoPathEmbNat; simp [u2, hnot2]
        rw [hf1, hf2]
        simp only [twoPathHost_def]
        simp only [List.mem_append, List.mem_map, List.mem_range]
        left; left; left
        refine ⟨c, hc1, ?_⟩
        rw [List.getD_eq_getElem _ _ hc1]
      · by_cases hc2 : c = nInt
        · subst hc2
          set u1 : {w // w ∈ T.vertices} :=
            ⟨path[0]'(by rw [hpath.1]; omega), hpath.2.2.1 _ (List.getElem_mem _)⟩
          set u2 : {w // w ∈ T.vertices} :=
            ⟨path[1]'(by rw [hpath.1]; omega), hpath.2.2.1 _ (List.getElem_mem _)⟩
          have hadj12 : T.induced.Adj u1 u2 := hpath.2.2.2.1 0 (by rw [hpath.1]; omega)
          refine ⟨f u1, f u2, ⟨u1, u2, hadj12, rfl, rfl⟩, Or.inl ?_⟩
          have hf1 : (f u1).1 = 4 * path.getD 0 0 := by
            change twoPathEmbNat hm path hx hpat σ φ u1.1 = 4 * path.getD 0 0
            unfold twoPathEmbNat
            simp only [u1, q0_not_mem_twoPathInterior hpath, ↓reduceDIte]
            rw [List.getD_eq_getElem _ _ (by rw [hpath.1]; omega)]
          have hf2 : (f u2).1 = 4 * (φ.toHom (eulerFracVert hm σ ⟨0, by omega⟩)).1 + 2 := by
            change twoPathEmbNat hm path hx hpat σ φ (path[0 + 1]'(by rw [hpath.1]; omega)) = _
            rw [twoPathEmbNat_interior hm hpath hx hpat σ φ 0 (by omega)]; simp
          rw [hf1, hf2]
          simp only [twoPathHost_def]
          simp only [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
          left; left; right
          set u := φ.toHom (eulerFracVert hm σ ⟨0, by omega⟩)
          refine ⟨u.1, ⟨Graph.mem_distinctVertices.mpr u.2, ?_⟩, rfl⟩
          rw [lookupCol_eq_toQColoured hx hpat u, φ.col_comp]
          change (eulerFracVert hm σ ⟨0, by omega⟩).1.1 = m * m
          simp [eulerFracVert_def, eulerStartVert_def]
        · by_cases hc3 : c = nInt + 1
          · subst hc3
            set u1 : {w // w ∈ T.vertices} :=
              ⟨path[twoPathLen m + 2]'(by rw [hpath.1]; omega), hpath.2.2.1 _ (List.getElem_mem _)⟩
            set u2 : {w // w ∈ T.vertices} :=
              ⟨path[twoPathLen m + 1]'(by rw [hpath.1]; omega), hpath.2.2.1 _ (List.getElem_mem _)⟩
            have hadj12 : T.induced.Adj u1 u2 :=
              (hpath.2.2.2.1 (twoPathLen m + 1) (by rw [hpath.1]; omega)).symm
            refine ⟨f u1, f u2, ⟨u1, u2, hadj12, rfl, rfl⟩, Or.inl ?_⟩
            have hf1 : (f u1).1 = 4 * path.getD (twoPathLen m + 2) 0 := by
              change twoPathEmbNat hm path hx hpat σ φ u1.1 = _
              unfold twoPathEmbNat
              simp only [u1, qL_not_mem_twoPathInterior hpath, ↓reduceDIte]
              rw [List.getD_eq_getElem _ _ (by rw [hpath.1]; omega)]
            have hLL : twoPathLen m / (twoPathSubdivLen m + 1) = 2 * (m * m) ∧
                twoPathLen m % (twoPathSubdivLen m + 1) = twoPathSubdivLen m := by
              have : twoPathLen m =
                  2 * (m * m) * (twoPathSubdivLen m + 1) + twoPathSubdivLen m := by
                simp only [twoPathLen_def]; ring
              exact ⟨by rw [this, coord_div (by omega)], by rw [this, coord_mod (by omega)]⟩
            have hf2 : (f u2).1 =
                4 * (φ.toHom (eulerFracVert hm σ ⟨2 * (m * m) + 1, by omega⟩)).1 + 1 := by
              change twoPathEmbNat hm path hx hpat σ φ
                (path[twoPathLen m + 1]'(by rw [hpath.1]; omega)) = _
              rw [twoPathEmbNat_interior hm hpath hx hpat σ φ (twoPathLen m) (by omega)]
              simp only [hLL.2, show ¬(twoPathSubdivLen m = 0) by omega, ↓reduceIte]
              rw [show (⟨twoPathLen m / (twoPathSubdivLen m + 1) + 1, by omega⟩ :
                  Fin (2 * (m * m) + 2)) = ⟨2 * (m * m) + 1, by omega⟩ from
                Fin.ext (by dsimp only; rw [hLL.1])]
            rw [hf1, hf2]
            simp only [twoPathHost_def]
            simp only [List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
            left; right
            set u := φ.toHom (eulerFracVert hm σ ⟨2 * (m * m) + 1, by omega⟩)
            refine ⟨u.1, ⟨Graph.mem_distinctVertices.mpr u.2, ?_⟩, rfl⟩
            rw [lookupCol_eq_toQColoured hx hpat u, φ.col_comp]
            change (eulerFracVert hm σ ⟨2 * (m * m) + 1, by omega⟩).1.1 = m * m + 1
            simp [eulerFracVert_def, eulerEndVert_def]
          · set aIdx := c - (nInt + 2)
            have haIdx : aIdx < (splitTorusArcs m).length := by omega
            obtain ⟨r, hr⟩ := eulerArc_surjective hm σ ((splitTorusArcs m)[aIdx]'haIdx)
              (List.getElem_mem haIdx)
            have hL_eq : twoPathLen m + 1 = (2 * (m * m) + 1) * (twoPathSubdivLen m + 1) := by
              simp only [twoPathLen_def]; ring
            set i0 := r.1 * (twoPathSubdivLen m + 1)
            have hi0 : i0 + 1 < twoPathLen m + 1 := by
              have h1 : (r.1 + 1) * (twoPathSubdivLen m + 1) ≤
                  (2 * (m * m) + 1) * (twoPathSubdivLen m + 1) :=
                Nat.mul_le_mul_right _ r.2
              have h2 : i0 + (twoPathSubdivLen m + 1) = (r.1 + 1) * (twoPathSubdivLen m + 1) := by
                dsimp only [i0]; ring
              omega
            set u1 : {w // w ∈ T.vertices} :=
              ⟨path[i0 + 1]'(by rw [hpath.1]; omega), hpath.2.2.1 _ (List.getElem_mem _)⟩
            set u2 : {w // w ∈ T.vertices} :=
              ⟨path[i0 + 2]'(by rw [hpath.1]; omega), hpath.2.2.1 _ (List.getElem_mem _)⟩
            have hadj12 : T.induced.Adj u1 u2 := hpath.2.2.2.1 (i0 + 1) (by rw [hpath.1]; omega)
            refine ⟨f u1, f u2, ⟨u1, u2, hadj12, rfl, rfl⟩, Or.inl ?_⟩
            have hd0 : i0 / (twoPathSubdivLen m + 1) = r.1 := by
              dsimp only [i0]
              rw [show r.1 * (twoPathSubdivLen m + 1) = r.1 * (twoPathSubdivLen m + 1) + 0 by ring]
              exact coord_div (by omega)
            have hm0 : i0 % (twoPathSubdivLen m + 1) = 0 := by
              dsimp only [i0]
              rw [show r.1 * (twoPathSubdivLen m + 1) = r.1 * (twoPathSubdivLen m + 1) + 0 by ring]
              exact coord_mod (by omega)
            have hf1 : (f u1).1 = 4 * (φ.toHom (eulerFracVert hm σ r.castSucc)).1 + 2 := by
              change twoPathEmbNat hm path hx hpat σ φ (path[i0 + 1]'(by rw [hpath.1]; omega)) = _
              rw [twoPathEmbNat_interior hm hpath hx hpat σ φ i0 (by omega)]
              simp only [hm0, ↓reduceIte]
              rw [show (⟨i0 / (twoPathSubdivLen m + 1), by omega⟩ : Fin (2 * (m * m) + 2)) =
                  r.castSucc from Fin.ext hd0]
            have hf2 : (f u2).1 =
                4 * (eulerArcIdx hm hx hpat σ φ r * (twoPathSubdivLen m - 1)) + 3 := by
              change twoPathEmbNat hm path hx hpat σ φ
                (path[(i0 + 1) + 1]'(by rw [hpath.1]; omega)) = _
              rw [twoPathEmbNat_interior hm hpath hx hpat σ φ (i0 + 1) hi0]
              have hd : (i0 + 1) / (twoPathSubdivLen m + 1) = r.1 :=
                coord_div (by omega : 1 < twoPathSubdivLen m + 1)
              have hmd : (i0 + 1) % (twoPathSubdivLen m + 1) = 1 :=
                coord_mod (by omega : 1 < twoPathSubdivLen m + 1)
              simp only [hmd, show ¬(1 = 0) by omega, show ¬(1 = twoPathSubdivLen m) by omega,
                ↓reduceIte, Nat.sub_self, add_zero]
              have hidx_eq : eulerArcIdx hm hx hpat σ φ ⟨(i0 + 1) / (twoPathSubdivLen m + 1),
                  by omega⟩ = eulerArcIdx hm hx hpat σ φ r := by congr 1; exact Fin.ext hd
              rw [hidx_eq]
            rw [hf1, hf2]
            simp only [twoPathHost_def]
            simp only [List.mem_append, List.mem_map, List.mem_range]
            right
            have hspec := eulerArcIdx_mem_and_lt hm hx hpat σ φ r
            refine ⟨eulerArcIdx hm hx hpat σ φ r, hspec.2.1, ?_⟩
            rw [hspec.2.2.1, hspec.2.2.2, hr]
            have hidx_eq : (splitTorusArcs m).idxOf ((splitTorusArcs m)[aIdx]'haIdx) = aIdx :=
              (splitTorusArcs_nodup hm).idxOf_getElem aIdx haIdx
            rw [hidx_eq]
            exact Prod.ext rfl (by change nInt + 2 + aIdx = c; omega)⟩

theorem twoPathForwardMap_val {k m : ℕ} (hm : 4 ≤ m) {T : Graph} {path : List ℕ}
    (hpath : IsDeg2Path T path (twoPathLen m))
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = splitTorusGraph m)
    (σ : SingleCycle m)
    (φ : ColEmb (canonicalCol (splitTorusGraph m).induced (torusFracture m hm σ))
      (hpat ▸ (x.toQColoured hx) :
        QColouredGraph (splitTorusGraph m).induced {w // w ∈ x.host.vertices})) :
    (twoPathForwardMap (k := k) hm hpath hx hpat ⟨σ, φ⟩).1 =
      SimpleGraph.Subgraph.map (twoPathEmbHom (k := k) hm hpath hx hpat σ φ) ⊤ := rfl

/-- Injectivity of `twoPathForwardMap`. -/
theorem twoPathForwardMap_injective {k m : ℕ} (hm : 4 ≤ m) {T : Graph} {path : List ℕ}
    (hpath : IsDeg2Path T path (twoPathLen m))
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = splitTorusGraph m) :
    Function.Injective (twoPathForwardMap (k := k) hm hpath hx hpat) := by
  have hN : 16 ≤ m * m := by nlinarith
  have hM : 34 ≤ twoPathSubdivLen m := by simp only [twoPathSubdivLen_def]; nlinarith
  have : NeZero (m * m) := ⟨by omega⟩
  set H := (twoPathHost (((k, m), (T, path)), x)).2
  intro ⟨σ₁, φ₁⟩ ⟨σ₂, φ₂⟩ heq
  have hSeq : (twoPathForwardMap (k := k) hm hpath hx hpat ⟨σ₁, φ₁⟩).1 =
      (twoPathForwardMap (k := k) hm hpath hx hpat ⟨σ₂, φ₂⟩).1 := congrArg Subtype.val heq
  have hstep_of_adj : ∀ (σ : SingleCycle m)
      (φ : ColEmb (canonicalCol (splitTorusGraph m).induced (torusFracture m hm σ))
        (hpat ▸ (x.toQColoured hx) :
          QColouredGraph (splitTorusGraph m).induced {w // w ∈ x.host.vertices}))
      {a b : {w // w ∈ H.toGraph.vertices}},
      (twoPathForwardMap (k := k) hm hpath hx hpat ⟨σ, φ⟩).1.Adj a b →
      a.1 % 4 = 2 → b.1 % 4 = 3 →
      ∃ r : Fin (2 * (m * m) + 1),
        a.1 = 4 * (φ.toHom (eulerFracVert hm σ r.castSucc)).1 + 2 ∧
        b.1 = 4 * (eulerArcIdx hm hx hpat σ φ r * (twoPathSubdivLen m - 1)) + 3 := by
    intro σ φ a b hab ha2 hb3
    rw [twoPathForwardMap_val] at hab
    rcases hab with ⟨v₁, v₂, hv12, rfl, rfl⟩
    have hv1_int : v₁.1 ∈ twoPathInterior m path := by
      by_contra hn
      have h0 : twoPathEmbNat hm path hx hpat σ φ v₁.1 = 4 * v₁.1 := by
        unfold twoPathEmbNat; simp [hn]
      change (twoPathEmbNat hm path hx hpat σ φ v₁.1) % 4 = 2 at ha2; omega
    have hv2_int : v₂.1 ∈ twoPathInterior m path := by
      by_contra hn
      have h0 : twoPathEmbNat hm path hx hpat σ φ v₂.1 = 4 * v₂.1 := by
        unfold twoPathEmbNat; simp [hn]
      change (twoPathEmbNat hm path hx hpat σ φ v₂.1) % 4 = 3 at hb3; omega
    obtain ⟨i₁, hi₁, h1⟩ := (mem_twoPathInterior_iff hpath v₁.1).mp hv1_int
    obtain ⟨i₂, hi₂, h2⟩ := (mem_twoPathInterior_iff hpath v₂.1).mp hv2_int
    have hnbrs := neighborFinset_interior hpath i₁ hi₁
    have hv2_in : v₂ ∈ T.induced.neighborFinset
        ⟨path[i₁ + 1]'(by rw [hpath.1]; omega), hpath.2.2.1 _ (List.getElem_mem _)⟩ := by
      rw [SimpleGraph.mem_neighborFinset]
      change T.toSimpleGraph.Adj (path[i₁ + 1]'(by rw [hpath.1]; omega)) v₂.1
      rw [h1]; exact hv12
    rw [hnbrs, Finset.mem_insert, Finset.mem_singleton] at hv2_in
    have hL : twoPathLen m + 1 = (2 * (m * m) + 1) * (twoPathSubdivLen m + 1) := by
      simp only [twoPathLen_def]; ring
    have he1 := twoPathEmbNat_interior hm hpath hx hpat σ φ i₁ hi₁
    have he2 := twoPathEmbNat_interior hm hpath hx hpat σ φ i₂ hi₂
    change (twoPathEmbNat hm path hx hpat σ φ v₁.1) % 4 = 2 at ha2
    change (twoPathEmbNat hm path hx hpat σ φ v₂.1) % 4 = 3 at hb3
    rw [← h1, he1] at ha2
    rw [← h2, he2] at hb3
    have ht1 : i₁ % (twoPathSubdivLen m + 1) = 0 := by
      split_ifs at ha2 with h0 _ <;> [exact h0; omega; omega]
    have ht2_ne : i₂ % (twoPathSubdivLen m + 1) ≠ 0 ∧
        i₂ % (twoPathSubdivLen m + 1) ≠ twoPathSubdivLen m := by
      split_ifs at hb3 with h0 hM' <;> [omega; omega; exact ⟨h0, hM'⟩]
    rcases hv2_in with h | h
    · have hi_rel : i₂ + 1 = i₁ := hpath.2.1.getElem_inj_iff.mp (h2.trans (congrArg Subtype.val h))
      have : i₂ % (twoPathSubdivLen m + 1) = twoPathSubdivLen m := by
        have hq : i₁ = (i₁ / (twoPathSubdivLen m + 1)) * (twoPathSubdivLen m + 1) := by
          have hdm := Nat.div_add_mod i₁ (twoPathSubdivLen m + 1)
          rw [ht1, add_zero, Nat.mul_comm] at hdm; exact hdm.symm
        have hpos : 1 ≤ i₁ / (twoPathSubdivLen m + 1) := by
          by_contra h0
          have hz : i₁ / (twoPathSubdivLen m + 1) = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
          rw [hz, zero_mul] at hq; omega
        have hi2_eq : i₂ = (i₁ / (twoPathSubdivLen m + 1) - 1) * (twoPathSubdivLen m + 1) +
            twoPathSubdivLen m := by
          have : (i₁ / (twoPathSubdivLen m + 1) - 1) * (twoPathSubdivLen m + 1) +
              (twoPathSubdivLen m + 1) =
              i₁ / (twoPathSubdivLen m + 1) * (twoPathSubdivLen m + 1) := by
            have := Nat.sub_add_cancel hpos
            calc (i₁ / (twoPathSubdivLen m + 1) - 1) * (twoPathSubdivLen m + 1) +
                  (twoPathSubdivLen m + 1)
                = (i₁ / (twoPathSubdivLen m + 1) - 1 + 1) * (twoPathSubdivLen m + 1) := by ring
              _ = i₁ / (twoPathSubdivLen m + 1) * (twoPathSubdivLen m + 1) := by rw [this]
          omega
        rw [hi2_eq, coord_mod (by omega)]
      exact absurd this ht2_ne.2
    · have hi_rel : i₂ = i₁ + 1 := by
        have := hpath.2.1.getElem_inj_iff.mp (h2.trans (congrArg Subtype.val h)); omega
      set r := i₁ / (twoPathSubdivLen m + 1)
      have hr : r < 2 * (m * m) + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hL]; exact hi₁)
      have hi1_eq : i₁ = r * (twoPathSubdivLen m + 1) := by
        have hdm := Nat.div_add_mod i₁ (twoPathSubdivLen m + 1)
        rw [ht1, add_zero, Nat.mul_comm] at hdm; exact hdm.symm
      have hd2 : i₂ / (twoPathSubdivLen m + 1) = r := by
        rw [hi_rel, hi1_eq]; exact coord_div (by omega)
      have hm2 : i₂ % (twoPathSubdivLen m + 1) = 1 := by
        rw [hi_rel, hi1_eq]; exact coord_mod (by omega)
      refine ⟨⟨r, hr⟩, ?_, ?_⟩
      · change twoPathEmbNat hm path hx hpat σ φ v₁.1 = _
        rw [← h1, he1]; simp only [ht1, ↓reduceIte]
        rfl
      · change twoPathEmbNat hm path hx hpat σ φ v₂.1 = _
        rw [← h2, he2]
        simp only [hm2, show ¬(1 = 0) by omega, show ¬(1 = twoPathSubdivLen m) by omega,
          ↓reduceIte, Nat.sub_self, add_zero]
        have hidx_eq : eulerArcIdx hm hx hpat σ φ ⟨i₂ / (twoPathSubdivLen m + 1), by omega⟩ =
            eulerArcIdx hm hx hpat σ φ ⟨r, hr⟩ := by congr 1; exact Fin.ext hd2
        rw [hidx_eq]
  have harc_match : ∀ r₁ : Fin (2 * (m * m) + 1), ∃ r₂ : Fin (2 * (m * m) + 1),
      φ₁.toHom (eulerFracVert hm σ₁ r₁.castSucc) = φ₂.toHom (eulerFracVert hm σ₂ r₂.castSucc) ∧
      φ₁.toHom (eulerFracVert hm σ₁ r₁.succ) = φ₂.toHom (eulerFracVert hm σ₂ r₂.succ) ∧
      eulerArc m σ₁ r₁ = eulerArc m σ₂ r₂ := by
    intro r₁
    have hL : twoPathLen m + 1 = (2 * (m * m) + 1) * (twoPathSubdivLen m + 1) := by
      simp only [twoPathLen_def]; ring
    set i0 := r₁.1 * (twoPathSubdivLen m + 1)
    have hi0 : i0 + 1 < twoPathLen m + 1 := by
      have h1 : (r₁.1 + 1) * (twoPathSubdivLen m + 1) ≤
          (2 * (m * m) + 1) * (twoPathSubdivLen m + 1) := Nat.mul_le_mul_right _ r₁.2
      have : i0 + (twoPathSubdivLen m + 1) = (r₁.1 + 1) * (twoPathSubdivLen m + 1) := by
        dsimp only [i0]; ring
      omega
    set v1 : {w // w ∈ T.vertices} :=
      ⟨path[i0 + 1]'(by rw [hpath.1]; omega), hpath.2.2.1 _ (List.getElem_mem _)⟩
    set v2 : {w // w ∈ T.vertices} :=
      ⟨path[i0 + 2]'(by rw [hpath.1]; omega), hpath.2.2.1 _ (List.getElem_mem _)⟩
    have hadj1 : (twoPathForwardMap (k := k) hm hpath hx hpat ⟨σ₁, φ₁⟩).1.Adj
        (twoPathEmbHom (k := k) hm hpath hx hpat σ₁ φ₁ v1)
        (twoPathEmbHom (k := k) hm hpath hx hpat σ₁ φ₁ v2) := by
      rw [twoPathForwardMap_val]
      exact ⟨v1, v2, hpath.2.2.2.1 (i0 + 1) (by rw [hpath.1]; omega), rfl, rfl⟩
    have hd0 : i0 / (twoPathSubdivLen m + 1) = r₁.1 := by
      dsimp only [i0]
      rw [show r₁.1 * (twoPathSubdivLen m + 1) = r₁.1 * (twoPathSubdivLen m + 1) + 0 by ring]
      exact coord_div (by omega)
    have hm0 : i0 % (twoPathSubdivLen m + 1) = 0 := by
      dsimp only [i0]
      rw [show r₁.1 * (twoPathSubdivLen m + 1) = r₁.1 * (twoPathSubdivLen m + 1) + 0 by ring]
      exact coord_mod (by omega)
    have ha1 : (twoPathEmbHom (k := k) hm hpath hx hpat σ₁ φ₁ v1).1 =
        4 * (φ₁.toHom (eulerFracVert hm σ₁ r₁.castSucc)).1 + 2 := by
      change twoPathEmbNat hm path hx hpat σ₁ φ₁ (path[i0 + 1]'(by rw [hpath.1]; omega)) = _
      rw [twoPathEmbNat_interior hm hpath hx hpat σ₁ φ₁ i0 (by omega)]
      simp only [hm0, ↓reduceIte]
      rw [show (⟨i0 / (twoPathSubdivLen m + 1), by omega⟩ : Fin (2 * (m * m) + 2)) =
          r₁.castSucc from Fin.ext hd0]
    have hb1 : (twoPathEmbHom (k := k) hm hpath hx hpat σ₁ φ₁ v2).1 =
        4 * (eulerArcIdx hm hx hpat σ₁ φ₁ r₁ * (twoPathSubdivLen m - 1)) + 3 := by
      change twoPathEmbNat hm path hx hpat σ₁ φ₁ (path[(i0 + 1) + 1]'(by rw [hpath.1]; omega)) = _
      rw [twoPathEmbNat_interior hm hpath hx hpat σ₁ φ₁ (i0 + 1) hi0]
      have hd : (i0 + 1) / (twoPathSubdivLen m + 1) = r₁.1 :=
        coord_div (by omega : 1 < twoPathSubdivLen m + 1)
      have hmd : (i0 + 1) % (twoPathSubdivLen m + 1) = 1 :=
        coord_mod (by omega : 1 < twoPathSubdivLen m + 1)
      simp only [hmd, show ¬(1 = 0) by omega, show ¬(1 = twoPathSubdivLen m) by omega,
        ↓reduceIte, Nat.sub_self, add_zero]
      have hidx_eq : eulerArcIdx hm hx hpat σ₁ φ₁ ⟨(i0 + 1) / (twoPathSubdivLen m + 1),
          by omega⟩ = eulerArcIdx hm hx hpat σ₁ φ₁ r₁ := by congr 1; exact Fin.ext hd
      rw [hidx_eq]
    rw [hSeq] at hadj1
    obtain ⟨r₂, ha2, hb2⟩ := hstep_of_adj σ₂ φ₂ hadj1 (by rw [ha1]; omega) (by rw [hb1]; omega)
    rw [ha1] at ha2; rw [hb1] at hb2
    have hidx_eq : eulerArcIdx hm hx hpat σ₁ φ₁ r₁ = eulerArcIdx hm hx hpat σ₂ φ₂ r₂ := by
      have hmul : eulerArcIdx hm hx hpat σ₁ φ₁ r₁ * (twoPathSubdivLen m - 1) =
          eulerArcIdx hm hx hpat σ₂ φ₂ r₂ * (twoPathSubdivLen m - 1) := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
    have hs1 := eulerArcIdx_mem_and_lt hm hx hpat σ₁ φ₁ r₁
    have hs2 := eulerArcIdx_mem_and_lt hm hx hpat σ₂ φ₂ r₂
    have hpair_eq : ((φ₁.toHom (eulerFracVert hm σ₁ r₁.castSucc)).1,
        (φ₁.toHom (eulerFracVert hm σ₁ r₁.succ)).1) =
      ((φ₂.toHom (eulerFracVert hm σ₂ r₂.castSucc)).1,
        (φ₂.toHom (eulerFracVert hm σ₂ r₂.succ)).1) := by
      rw [← hs1.2.2.1, hidx_eq, hs2.2.2.1]
    refine ⟨r₂, Subtype.ext (Prod.mk.inj hpair_eq).1, Subtype.ext (Prod.mk.inj hpair_eq).2, ?_⟩
    rw [← hs1.2.2.2, ← hs2.2.2.2, (Prod.mk.inj hpair_eq).1, (Prod.mk.inj hpair_eq).2]
  have hmatch_ind : ∀ r : ℕ, (hr : r < 2 * (m * m) + 1) →
      φ₁.toHom (eulerFracVert hm σ₁ ⟨r, by omega⟩) = φ₂.toHom (eulerFracVert hm σ₂ ⟨r, by omega⟩) ∧
      φ₁.toHom (eulerFracVert hm σ₁ ⟨r + 1, by omega⟩) =
        φ₂.toHom (eulerFracVert hm σ₂ ⟨r + 1, by omega⟩) ∧
      eulerArc m σ₁ ⟨r, hr⟩ = eulerArc m σ₂ ⟨r, hr⟩ := by
    intro r
    induction r with
    | zero =>
      intro hr
      obtain ⟨r₂, h1, h2, ha⟩ := harc_match ⟨0, hr⟩
      have hr2_0 : r₂ = ⟨0, hr⟩ := by
        apply eulerArc_injective hm σ₂; rw [← ha]; rfl
      subst hr2_0; exact ⟨h1, h2, ha⟩
    | succ r ih =>
      intro hr
      obtain ⟨_, hprev_end, _⟩ := ih (by omega)
      obtain ⟨r₂, h1, h2, ha⟩ := harc_match ⟨r + 1, hr⟩
      have hsame_v : φ₂.toHom (eulerFracVert hm σ₂ ⟨r + 1, by omega⟩) =
          φ₂.toHom (eulerFracVert hm σ₂ r₂.castSucc) := hprev_end.symm.trans h1
      have hfv := (eulerFracVert_bijective hm σ₂).1 (φ₂.injective hsame_v)
      have hr2_eq : r₂ = ⟨r + 1, hr⟩ := Fin.ext (congrArg Fin.val hfv).symm
      subst hr2_eq; exact ⟨h1, h2, ha⟩
  have hσ_eq : σ₁ = σ₂ := by
    apply Subtype.ext; funext z
    have hst_eq : ∀ r : ℕ, r < 2 * (m * m) → torusState m σ₁ r = torusState m σ₂ r := by
      intro r hr
      by_cases hr0 : r = 0
      · subst hr0; rfl
      · have ha := (hmatch_ind r (by omega)).2.2
        simp only [eulerArc_def] at ha
        simp only [hr0, show ¬(r = 2 * (m * m)) by omega, ↓reduceIte] at ha
        rcases Prod.mk.inj ha with ⟨hfst, hsnd⟩
        have h1 : (torusState m σ₁ r).1 = (torusState m σ₂ r).1 := by
          rw [← ZMod.natCast_zmod_val (torusState m σ₁ r).1,
            ← ZMod.natCast_zmod_val (torusState m σ₂ r).1, hfst]
        have h2 : (torusState m σ₁ r).2 = (torusState m σ₂ r).2 := by
          by_contra hne
          simp only [torusArcTarget_def] at hsnd
          rw [hfst] at hsnd
          have hne_mod := torus_mod_add_m_ne_add_one (x := (torusState m σ₂ r).1.val) hm
          cases hb1 : (torusState m σ₁ r).2 <;> cases hb2 : (torusState m σ₂ r).2
          · exact hne (hb1.trans hb2.symm)
          · rw [hb1, hb2] at hsnd; simp only [Bool.false_eq_true, ↓reduceIte] at hsnd
            exact hne_mod hsnd.symm
          · rw [hb1, hb2] at hsnd; simp only [Bool.false_eq_true, ↓reduceIte] at hsnd
            exact hne_mod hsnd
          · exact hne (hb1.trans hb2.symm)
        exact Prod.ext h1 h2
    obtain ⟨r, hr⟩ := (torusState_bijective hm σ₁).2 ((torusStep m σ₁.1).symm (z, false))
    dsimp only at hr
    have hstep1 : torusState m σ₁ (r.1 + 1) = (z, false) := by
      rw [torusState_succ, hr, Equiv.apply_symm_apply]
    have hstep2 : torusState m σ₂ (r.1 + 1) = (z, false) := by
      by_cases hlast : r.1 + 1 = 2 * (m * m)
      · rw [hlast, torusState_period hm σ₂]
        rw [hlast, torusState_period hm σ₁] at hstep1; exact hstep1
      · rw [← hst_eq (r.1 + 1) (by omega)]; exact hstep1
    have hst_r := hst_eq r.1 r.2
    have hb1 : (torusState m σ₁ (r.1 + 1)).2 = xor (torusState m σ₁ r.1).2 (σ₁.1 z) := by
      have hz1 : (torusState m σ₁ (r.1 + 1)).1 = z := congrArg Prod.fst hstep1
      rw [← hz1, torusState_succ]; rfl
    have hb2 : (torusState m σ₂ (r.1 + 1)).2 = xor (torusState m σ₂ r.1).2 (σ₂.1 z) := by
      have hz2 : (torusState m σ₂ (r.1 + 1)).1 = z := congrArg Prod.fst hstep2
      rw [← hz2, torusState_succ]; rfl
    rw [hstep1] at hb1; rw [hstep2] at hb2
    rw [hst_r] at hb1
    have hxor : xor (torusState m σ₂ r.1).2 (σ₁.1 z) = xor (torusState m σ₂ r.1).2 (σ₂.1 z) :=
      hb1.symm.trans hb2
    cases (torusState m σ₂ r.1).2 <;> cases h1 : σ₁.1 z <;> cases h2 : σ₂.1 z <;> simp_all
  subst hσ_eq
  refine Sigma.ext rfl (heq_of_eq ?_)
  apply ColEmb.ext; ext v
  obtain ⟨r, rfl⟩ := (eulerFracVert_bijective hm σ₁).2 v
  by_cases hlast : r.1 = 2 * (m * m) + 1
  · have h := (hmatch_ind (2 * (m * m)) (by omega)).2.1
    have hr_eq : r = ⟨2 * (m * m) + 1, by omega⟩ := Fin.ext hlast
    rw [hr_eq]; exact congrArg Subtype.val h
  · exact congrArg Subtype.val (hmatch_ind r.1 (by omega)).1

end ForwardMap

end Papers.arxiv_2301_01696
