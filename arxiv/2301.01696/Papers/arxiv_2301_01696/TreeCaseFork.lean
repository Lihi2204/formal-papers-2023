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


public import Papers.arxiv_2301_01696.TreeCaseForkOrient
public import Papers.arxiv_2301_01696.TreeCaseForkPrimrec
import Papers.arxiv_2301_01696.TreeCaseForkDefAPI

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Case 3 (Forks): Valid Rainbow Rigidity, Parity Equivalence (`lem:main_forks`) & `⊕W[1]`-Hardness

This module completes Section 4.3 of `arXiv:2301.01696` (`main.tex:2220-2265`):
1. `fork_valid_rainbow_rigid`: using `fork_valid_orientation_zero` (Claim 7), every valid
   (`¬ForkInvalid`) rainbow `T`-copy `S` induces `coreFracture hspec` and satisfies exact
   cross-target equality.
2. `lem_main_forks`: when every colour class of `x.host` has odd cardinality, combining
   `fork_valid_rainbow_rigid`, `quotientForwardMap_not_ForkInvalid`, and `lem_blah` yields
   exact mod-2 parity equality between rainbow `T`-copies in `quotientHost` and
   `colEmbCount (Q ♯ τ, c_τ) (G, c)`.
3. `lem_TreeHardnessCaseFork`: for every recursively enumerable class `𝒯` of trees of unbounded
   fork number, `ParitySub 𝒯` is `⊕W[1]`-hard (unconditionally under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib.Complexity

/-! ### 1. Valid Rainbow Rigidity -/

section ForkRigidity

/-- **Valid Rainbow Rigidity**: Every valid (`¬ForkInvalid`) rainbow `T`-copy `S` in
`quotientHost ((T, forkCoreMap ...), x)` induces the target fracture `coreFracture hspec` and
satisfies exact cross-target equality, hence lies in `Set.range (quotientForwardMap ...)`. -/
theorem fork_valid_rainbow_rigid {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hspec : QuotientCoreSpec T (forkQ k a b) (forkCoreMap k a b sources raysA raysB))
    (hcross_src : ∀ z y, z ∈ T.vertices →
      z ∉ coreVerts (forkCoreMap k a b sources raysA raysB) →
      y ∈ coreVerts (forkCoreMap k a b sources raysA raysB) →
      T.toSimpleGraph.Adj z y → y ∈ sources)
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = forkQ k a b)
    {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.toGraph.induced.Subgraph}
    (hIso : Nonempty (S.coe ≃g T.induced))
    (hRain : (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.IsRainbow S)
    (hValid : ¬ForkInvalid hT hw S) :
    rainbow_inducedFracture hspec hIso hRain = coreFracture hspec ∧
    (∀ {z y y' : ℕ} (hz : z ∈ T.vertices)
      (hzn : z ∉ coreVerts (forkCoreMap k a b sources raysA raysB))
      (hy : y ∈ coreVerts (forkCoreMap k a b sources raysA raysB))
      (hy' : y' ∈ coreVerts (forkCoreMap k a b sources raysA raysB))
      (hzy : T.toSimpleGraph.Adj z y) (hyy' : T.toSimpleGraph.Adj y y'),
      rainbow_crossTarget hspec hIso hRain hz hzn hy hzy =
        rainbow_coreEndpt hspec hIso hRain hy hy' hyy') := by
  classical
  let N := 2 * k * (2 * k)
  let Q := forkQ k a b
  let coreMap := forkCoreMap k a b sources raysA raysB
  let C := coreVerts coreMap
  let col (u : S.verts) := lookupCol x.host x.colList (u.1.1 / 2)
  have hk := hw.hk
  have ha := hw.ha
  have hab := hw.hab
  have hb : 1 ≤ b := by omega
  have hN4 : 4 ≤ N := by dsimp only [N]; nlinarith
  have h2a : 2 * (2 * k * (2 * k)) * (a - 1) =
      (2 * k * (2 * k)) * (a - 1) + (2 * k * (2 * k)) * (a - 1) := by ring
  have h2b : 2 * (2 * k * (2 * k)) * (b - 1) =
      (2 * k * (2 * k)) * (b - 1) + (2 * k * (2 * k)) * (b - 1) := by ring
  obtain ⟨eIso⟩ := hIso
  obtain ⟨z, xB, leafS, leafM, leafL, hz_sp, _heven_src, hxB_sub,
      hS_inj, hM_inj, hL_inj, hR_all, huniv_nonCore, hB_unbroken, _hxB_deg1, horient0⟩ :=
    fork_valid_orientation_zero hT hw hspec hcross_src hx hpat ⟨eIso⟩ hRain hValid
  obtain ⟨hodd_all, _⟩ := fork_odd_emb_spec hT hw hspec ⟨eIso⟩ hRain
  let embOdd : {w : {v // v ∈ T.vertices} // w.1 ∉ C} → S.verts := fun w =>
    ⟨⟨2 * w.1.1 + 1, (hodd_all w.1 w.2).choose⟩, (hodd_all w.1 w.2).choose_spec⟩
  -- **Fracture equality (`rainbow_inducedFracture = coreFracture`) + cross-target equality!**
  -- Lift `rainbow_coreEndpt` into `S.verts` cleanly.
  let liftE {u w : ℕ} (hu : u ∈ C) (hw' : w ∈ C) (huw : T.toSimpleGraph.Adj u w) : S.verts :=
    let sp := (rainbow_coreEndpt_spec hspec ⟨eIso⟩ hRain hu hw' huw).2.2
    ⟨⟨2 * (rainbow_coreEndpt hspec ⟨eIso⟩ hRain hu hw' huw).1, sp.choose⟩,
      S.edge_vert sp.choose_spec.choose_spec⟩
  have hliftE_ev : ∀ {u w : ℕ} (hu : u ∈ C) (hw' : w ∈ C) (huw : T.toSimpleGraph.Adj u w),
      (liftE hu hw' huw).1.1 % 2 = 0 := fun _ _ _ => by dsimp only [liftE]; omega
  have hliftE_col : ∀ {u w : ℕ} (hu : u ∈ C) (hw' : w ∈ C) (huw : T.toSimpleGraph.Adj u w),
      col (liftE hu hw' huw) = coreVal coreMap u := fun hu hw' huw => by
    dsimp only [col, liftE]
    rw [Nat.mul_div_right _ (by omega : 0 < 2)]
    exact (rainbow_coreEndpt_spec hspec ⟨eIso⟩ hRain hu hw' huw).1
  have hliftE_adj : ∀ {u w : ℕ} (hu : u ∈ C) (hw' : w ∈ C) (huw : T.toSimpleGraph.Adj u w),
      S.coe.Adj (liftE hu hw' huw) (liftE hw' hu huw.symm) := fun hu hw' huw => by
    have sp := (rainbow_coreEndpt_spec hspec ⟨eIso⟩ hRain hu hw' huw).2.2
    change S.Adj (liftE hu hw' huw).1 (liftE hw' hu huw.symm).1
    convert sp.choose_spec.choose_spec
  have hliftE_eq_iff : ∀ {u₁ w₁ u₂ w₂ : ℕ} (hu₁ : u₁ ∈ C) (hw₁ : w₁ ∈ C)
      (hu₂ : u₂ ∈ C) (hw₂ : w₂ ∈ C) (h1 : T.toSimpleGraph.Adj u₁ w₁)
      (h2 : T.toSimpleGraph.Adj u₂ w₂),
      liftE hu₁ hw₁ h1 = liftE hu₂ hw₂ h2 ↔
        rainbow_coreEndpt hspec ⟨eIso⟩ hRain hu₁ hw₁ h1 =
          rainbow_coreEndpt hspec ⟨eIso⟩ hRain hu₂ hw₂ h2 := by
    intro u₁ w₁ u₂ w₂ hu₁ hw₁ hu₂ hw₂ h1 h2
    constructor
    · intro h; have := congrArg (fun q : S.verts => q.1.1) h; dsimp only [liftE] at this
      exact Subtype.ext (by omega)
    · intro h; exact Subtype.ext (Subtype.ext (by dsimp only [liftE]; rw [h]))
  -- Helper: classify `(u, q) ∈ coreMap` using `forkCoreMap`!
  have hcoreVal_mem : ∀ {u : ℕ} (hu : u ∈ C), (u, coreVal coreMap u) ∈ coreMap := fun hu => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
    rwa [coreVal_eq_of_mem hspec.nodup_fst hp]
  -- Prove `rainbow_inducedFracture = coreFracture`.
  have hfrac : rainbow_inducedFracture hspec ⟨eIso⟩ hRain = coreFracture hspec := by
    rw [rainbow_inducedFracture_eq_coreFracture_iff]
    intro u₁ w₁ u₂ w₂ hu₁ hw₁ hu₂ hw₂ h1 h2 hcol_eq
    rw [← hliftE_eq_iff hu₁ hw₁ hu₂ hw₂ h1 h2]
    set q := coreVal coreMap u₁
    have hq_mem : q ∈ Q.vertices := hspec.val_mem_Q u₁ hu₁
    -- Helper: if `coreVal u₁ = coreVal u₂` has a UNIQUE preimage in `coreMap`, AND in `S` both
    -- `liftE` edges hit the same vertex, then both sides of the iff are True!
    -- Even better: for EVERY `q ∈ forkQ.vertices`, identify `liftE hu hw huw` explicitly!
    rcases (forkQ_mem_vertices_iff hk).mp hq_mem with
      ⟨v0, hv0, hq12⟩ | ⟨v, hv, t, ht1, ht2, hq_eq⟩ | ⟨v, hv, t, ht1, ht2, hq_eq⟩ |
      ⟨v, hv, t, ht1, ht2, hq_eq⟩ | ⟨v, hv, t, ht1, ht2, hq_eq⟩ | ⟨v, hv, c, hc, hq_eq⟩
    · -- Case 1: `q = forkV1 v0` or `q = forkV2 v0`!
      let v : Fin N := ⟨v0, hv0⟩
      rcases hq12 with hqV1 | hqV2
      · -- `q = forkV1 v`: `u ∈ {sources[2v], (raysA[2v+1])[a]}`!
        have hpreV1 : ∀ {u w : ℕ} (hu : u ∈ C) (hw' : w ∈ C) (huw : T.toSimpleGraph.Adj u w),
            coreVal coreMap u = forkV1 v.1 →
            (u = sources.getD (2 * v.1) 0 ∧ liftE hu hw' huw = z ⟨2 * v.1, by omega⟩) ∨
            (u = (raysA.getD (2 * v.1 + 1) []).getD a 0 ∧
              liftE hu hw' huw = xB ⟨2 * v.1, by omega⟩) := by
          intro u w hu hw' huw hcu
          have hmem := hcoreVal_mem hu; rw [hcu] at hmem
          have hqadj : Q.toSimpleGraph.Adj (forkV1 v.1) (coreVal coreMap w) :=
            hcu ▸ hspec.edge_maps u w hu hw' huw
          have hpair_uniq : ∀ (u' w' : S.verts), u'.1.1 % 2 = 0 → w'.1.1 % 2 = 0 →
              col u' = forkV1 v.1 → col w' = coreVal coreMap w → S.coe.Adj u' w' →
              liftE hu hw' huw = u' := by
            intro u' w' hu' hw'' hcu' hcw' hadj'
            obtain ⟨_, _, huniq⟩ := fork_even_edge_exists_unique hspec ⟨eIso⟩ hRain
              ((forkQ_mem_vertices_iff hk).mpr (Or.inl ⟨v.1, v.2, Or.inl rfl⟩))
              (hspec.val_mem_Q w hw') hqadj
            have h1' := huniq (liftE hu hw' huw, liftE hw' hu huw.symm)
              ⟨hliftE_ev hu hw' huw, hliftE_ev hw' hu huw.symm,
                (hliftE_col hu hw' huw).trans hcu, hliftE_col hw' hu huw.symm,
                hliftE_adj hu hw' huw⟩
            have h2' := huniq (u', w') ⟨hu', hw'', hcu', hcw', hadj'⟩
            exact congrArg Prod.fst (h1'.trans h2'.symm)
          -- Unpack `(u, forkV1 v.1) ∈ coreMap`: either `u = sources[2v]` or `u = (raysA[2v+1])[a]`!
          have hu_cases : u = sources.getD (2 * v.1) 0 ∨
              u = (raysA.getD (2 * v.1 + 1) []).getD a 0 := by
            dsimp only [coreMap] at hmem; simp only [forkCoreMap_def] at hmem
            rw [List.mem_flatMap] at hmem
            rcases hmem with ⟨v', hv', hmem'⟩
            rw [List.mem_range] at hv'
            have hV1 := forkV1_lt v.2
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              List.mem_map, List.mem_range, Prod.mk.injEq] at hmem'
            rcases hmem' with (((((⟨rfl, hc⟩ | ⟨j, hj, rfl, hc⟩) | ⟨j, hj, rfl, hc⟩) |
                ⟨rfl, hc⟩) | ⟨j, hj, rfl, hc⟩) | ⟨j, hj, rfl, hc⟩)
            · left; have : v' = v.1 := by simp only [forkV1_def] at hc; omega
              rw [this]
            · exfalso; split_ifs at hc with hlt
              · have := (forkSInt_bounds hv' (by omega) hlt).1; omega
              · have := forkMid_ge (k := k) (a := a) (b := b) (c := 0) (v := v'); omega
            · exfalso; split_ifs at hc with hlt
              · have := (forkMInt_bounds (a := a) hv' (by omega) hlt).1; omega
              · have := forkMid_ge (k := k) (a := a) (b := b) (c := 1) (v := v'); omega
            · exfalso; exact forkV1_ne_forkV2 v.1 v' hc
            · split_ifs at hc with hlt
              · exfalso; have := (forkBInt_bounds (b := b) hv' (by omega) hlt).1; omega
              · right; have hv_eq : v' = v.1 := by simp only [forkV1_def] at hc; omega
                have hj_eq : j + 1 = a := by omega
                rw [hv_eq, hj_eq]
            · exfalso; split_ifs at hc with hlt
              · have := (forkLInt_bounds (a := a) hv' (by omega) hlt).1; omega
              · have := forkMid_ge (k := k) (a := a) (b := b) (c := 2) (v := v'); omega
          rcases forkQ_adj_forkV1 ha hb v.2 hqadj with hqS | hqM | hqB
          · -- `coreVal w = S-start`: `liftE = z (2v)` and `u = sources[2v]`!
            obtain ⟨RS, hRS, hRScol⟩ := (hR_all v).1
            have hRS0 : col (z ⟨2 * v.1, by omega⟩) = forkV1 v.1 := by
              rw [← RS.getVert_zero]; exact (hRScol 0 (Nat.zero_le _)).2
            have hRS1 : col (RS.getVert 1) = coreVal coreMap w := by
              rw [hqS]; have := (hRScol 1 ha).2
              by_cases ha1 : a = 1
              · simp only [ha1, show ¬(1 = 0) by omega, lt_irrefl, ↓reduceIte] at this ⊢; exact this
              · simp only [ha1, show ¬(1 = 0) by omega, show 1 < a by omega, ↓reduceIte] at this ⊢
                exact this
            have hlift_z := hpair_uniq (z ⟨2 * v.1, by omega⟩) (RS.getVert 1) (hz_sp _).1
              (hRScol 1 ha).1 hRS0 hRS1 (by
                have := RS.adj_getVert_succ (i := 0) (by have := hRS.1.2.1; omega)
                rwa [RS.getVert_zero] at this)
            rcases hu_cases with hu_s | hu_leaf
            · exact Or.inl ⟨hu_s, hlift_z⟩
            · exfalso
              -- `u = (raysA[2v+1])[a]` is a leaf whose unique neighbour has `coreVal = B-end`!
              obtain ⟨w₀, hw₀, hr, hlen⟩ := hw.hrayA_at (2 * v.1 + 1) (by omega)
              have hw₀V := ((mem_treeNbrs_iff T _ _).mp hw₀).1
              rw [List.getD_eq_getElem _ 0 (by omega)] at hu_leaf
              rcases rayEndLen_tail_nbr_cases hT (forkSource_mem_T hw (by omega)) hw₀V hr
                  (t := a) ha (by omega) (hspec.core_sub_T w hw') (hu_leaf ▸ huw) with
                  hback | ⟨hlt, _⟩
              · have hw_col_B : coreVal coreMap w =
                    (if a = 1 then forkV2 v.1 else forkBInt k a b v.1 (a - 1)) := by
                  refine coreVal_eq_of_mem hspec.nodup_fst ?_
                  simp only [forkCoreMap_def]; rw [List.mem_flatMap]
                  refine ⟨v.1, List.mem_range.mpr v.2, ?_⟩
                  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
                  by_cases ha1 : a = 1
                  · subst ha1
                    have hpr := rayEndLen_eq_some_props hT (forkSource_mem_T hw (by omega)) hw₀V hr
                    have h0 := hpr.2.2.2.2.1; rw [List.getElem?_eq_getElem (by omega)] at h0
                    have hw_s : w = sources.getD (2 * v.1 + 1) 0 := hback.trans (Option.some.inj h0)
                    rw [hw_s]; simp only [↓reduceIte]; left; left; right; left; trivial
                  · simp only [ha1, ↓reduceIte]; left; right
                    refine ⟨a - 2, by omega, ?_⟩
                    simp only [show a - 2 + 1 = a - 1 by omega, show a - 1 < a by omega,
                      ↓reduceIte, Prod.mk.injEq, and_true]
                    rw [List.getD_eq_getElem _ 0 (by omega)]; exact hback.symm
                rw [hw_col_B] at hqS
                have hV2 := forkV2_lt v.2
                split_ifs at hqS with ha1
                · have := forkMid_ge (k := k) (a := a) (b := b) (c := 0) (v := v.1); omega
                · have := (forkBInt_bounds (b := b) v.2 (by omega : 1 ≤ a - 1)
                    (by omega : a - 1 < a)).1
                  have := (forkSInt_bounds v.2 le_rfl (by omega : 1 < a)).2; omega
              · omega
          · -- `coreVal w = M-start`: `liftE = z (2v)` and `u = sources[2v]`!
            obtain ⟨RM, hRM, hRMcol⟩ := (hR_all v).2.1
            have hRM0 : col (z ⟨2 * v.1, by omega⟩) = forkV1 v.1 := by
              rw [← RM.getVert_zero]; exact (hRMcol 0 (Nat.zero_le _)).2
            have hRM1 : col (RM.getVert 1) = coreVal coreMap w := by
              rw [hqM]; have := (hRMcol 1 hb).2
              by_cases hb1 : b = 1
              · simp only [hb1, show ¬(1 = 0) by omega, lt_irrefl, ↓reduceIte] at this ⊢; exact this
              · simp only [hb1, show ¬(1 = 0) by omega, show 1 < b by omega, ↓reduceIte] at this ⊢
                exact this
            have hlift_z := hpair_uniq (z ⟨2 * v.1, by omega⟩) (RM.getVert 1) (hz_sp _).1
              (hRMcol 1 hb).1 hRM0 hRM1 (by
                have := RM.adj_getVert_succ (i := 0) (by have := hRM.1.2.1; omega)
                rwa [RM.getVert_zero] at this)
            rcases hu_cases with hu_s | hu_leaf
            · exact Or.inl ⟨hu_s, hlift_z⟩
            · exfalso
              obtain ⟨w₀, hw₀, hr, hlen⟩ := hw.hrayA_at (2 * v.1 + 1) (by omega)
              have hw₀V := ((mem_treeNbrs_iff T _ _).mp hw₀).1
              rw [List.getD_eq_getElem _ 0 (by omega)] at hu_leaf
              rcases rayEndLen_tail_nbr_cases hT (forkSource_mem_T hw (by omega)) hw₀V hr
                  (t := a) ha (by omega) (hspec.core_sub_T w hw') (hu_leaf ▸ huw) with
                  hback | ⟨hlt, _⟩
              · have hw_col_B : coreVal coreMap w =
                    (if a = 1 then forkV2 v.1 else forkBInt k a b v.1 (a - 1)) := by
                  refine coreVal_eq_of_mem hspec.nodup_fst ?_
                  simp only [forkCoreMap_def]; rw [List.mem_flatMap]
                  refine ⟨v.1, List.mem_range.mpr v.2, ?_⟩
                  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
                  by_cases ha1 : a = 1
                  · subst ha1
                    have hpr := rayEndLen_eq_some_props hT (forkSource_mem_T hw (by omega)) hw₀V hr
                    have h0 := hpr.2.2.2.2.1; rw [List.getElem?_eq_getElem (by omega)] at h0
                    have hw_s : w = sources.getD (2 * v.1 + 1) 0 := hback.trans (Option.some.inj h0)
                    rw [hw_s]; simp only [↓reduceIte]; left; left; right; left; trivial
                  · simp only [ha1, ↓reduceIte]; left; right
                    refine ⟨a - 2, by omega, ?_⟩
                    simp only [show a - 2 + 1 = a - 1 by omega, show a - 1 < a by omega,
                      ↓reduceIte, Prod.mk.injEq, and_true]
                    rw [List.getD_eq_getElem _ 0 (by omega)]; exact hback.symm
                rw [hw_col_B] at hqM
                have hV2 := forkV2_lt v.2
                split_ifs at hqM with ha1 hb1 hb1
                · have := forkMid_ge (k := k) (a := a) (b := b) (c := 1) (v := v.1); omega
                · have := (forkMInt_bounds (a := a) v.2 le_rfl (by omega : 1 < b)).1; omega
                · have := (forkBInt_bounds (b := b) v.2 (by omega : 1 ≤ a - 1)
                    (by omega : a - 1 < a)).2
                  have := forkMid_ge (k := k) (a := a) (b := b) (c := 1) (v := v.1); omega
                · have := (forkBInt_bounds (b := b) v.2 (by omega : 1 ≤ a - 1)
                    (by omega : a - 1 < a)).1
                  have := (forkMInt_bounds (a := a) v.2 le_rfl (by omega : 1 < b)).2; omega
              · omega
          · -- `coreVal w = B-end`: `liftE = xB (2v)` and `u = (raysA[2v+1])[a]`!
            obtain ⟨W, _, hWlen, hWcol, _⟩ := hB_unbroken v
            have hW_end : W.getVert a = xB ⟨2 * v.1, by omega⟩ := by
              simpa [hWlen] using W.getVert_length
            have hWx_col : col (xB ⟨2 * v.1, by omega⟩) = forkV1 v.1 := by
              rw [← hW_end]; have := (hWcol a le_rfl).2
              simp only [show a ≠ 0 by omega, lt_irrefl, ↓reduceIte] at this; exact this
            have hWp_col : col (W.getVert (a - 1)) = coreVal coreMap w := by
              rw [hqB]; have := (hWcol (a - 1) (by omega)).2
              by_cases ha1 : a = 1
              · simp only [ha1, Nat.sub_self, ↓reduceIte] at this ⊢; exact this
              · simp only [ha1, show a - 1 ≠ 0 by omega, show a - 1 < a by omega,
                  ↓reduceIte] at this ⊢; exact this
            have hlift_xB := hpair_uniq (xB ⟨2 * v.1, by omega⟩) (W.getVert (a - 1)) (hxB_sub _).1
              (hWcol (a - 1) (by omega)).1 hWx_col hWp_col (by
                have := (W.adj_getVert_succ (i := a - 1) (by omega)).symm
                rwa [show a - 1 + 1 = a by omega, hW_end] at this)
            rcases hu_cases with hu_s | hu_leaf
            · exfalso
              -- `sources[2v]` CANNOT be adjacent to a `B-end` vertex in `T`!
              have hw_mem := hcoreVal_mem hw'; rw [hqB] at hw_mem
              by_cases ha1 : a = 1
              · simp only [ha1, ↓reduceIte] at hw_mem
                -- `w` has colour `forkV2 v.1`, so `w = sources[2v+1]`, contradicting
                -- `obs_sources_nonadjacent`!
                have hw_eq : w = sources.getD (2 * v.1 + 1) 0 := by
                  dsimp only [coreMap] at hw_mem; simp only [forkCoreMap_def] at hw_mem
                  rw [List.mem_flatMap] at hw_mem
                  rcases hw_mem with ⟨v', hv', hm'⟩; rw [List.mem_range] at hv'
                  have hV2 := forkV2_lt v.2
                  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                    List.mem_map, List.mem_range, Prod.mk.injEq] at hm'
                  rcases hm' with (((((⟨rfl, hc⟩ | ⟨j, hj, rfl, hc⟩) | ⟨j, hj, rfl, hc⟩) |
                      ⟨rfl, hc⟩) | ⟨j, hj, rfl, hc⟩) | ⟨j, hj, rfl, hc⟩)
                  · exfalso; exact forkV1_ne_forkV2 v' v.1 hc.symm
                  · exfalso; split_ifs at hc with hlt
                    · have := (forkSInt_bounds hv' (by omega) hlt).1; omega
                    · have := forkMid_ge (k := k) (a := a) (b := b) (c := 0) (v := v'); omega
                  · exfalso; split_ifs at hc with hlt
                    · have := (forkMInt_bounds (a := a) hv' (by omega) hlt).1; omega
                    · have := forkMid_ge (k := k) (a := a) (b := b) (c := 1) (v := v'); omega
                  · have : v' = v.1 := by simp only [forkV2_def] at hc; omega
                    rw [this]
                  · exfalso; split_ifs at hc with hlt
                    · have := (forkBInt_bounds (b := b) hv' (by omega) hlt).1; omega
                    · exact forkV1_ne_forkV2 v' v.1 hc
                  · exfalso; split_ifs at hc with hlt
                    · have := (forkLInt_bounds (a := a) hv' (by omega) hlt).1; omega
                    · have := forkMid_ge (k := k) (a := a) (b := b) (c := 2) (v := v'); omega
                -- Three forks exist (`2 * N ≥ 8 ≥ 3`), so `sources[2v]` and `sources[2v+1]` are
                -- nonadjacent by `obs_sources_nonadjacent`!
                have h2v_m : sources.getD (2 * v.1) 0 ∈ sources := by
                  rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)]
                  exact List.getElem_mem _
                have h2v1_m : sources.getD (2 * v.1 + 1) 0 ∈ sources := by
                  rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)]
                  exact List.getElem_mem _
                have h3 : ∃ a₃ : {q // q ∈ T.vertices},
                    a₃ ≠ ⟨sources.getD (2 * v.1) 0, forkSource_mem_T hw (by omega)⟩ ∧
                    a₃ ≠ ⟨sources.getD (2 * v.1 + 1) 0, forkSource_mem_T hw (by omega)⟩ ∧
                    IsFork T.induced a₃ := by
                  let i₃ := if 2 * v.1 = 0 then 2 else 0
                  have hi₃ : i₃ < 2 * N := by dsimp only [i₃]; split_ifs <;> omega
                  have hm₃ : sources.getD i₃ 0 ∈ sources := by
                    rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; exact hi₃)]
                    exact List.getElem_mem _
                  refine ⟨⟨sources.getD i₃ 0, forkSource_mem_T hw hi₃⟩, fun h => ?_, fun h => ?_,
                    ⟨(hw.hsrc_fork _ hm₃).2.2.1, (hw.hsrc_fork _ hm₃).2.2.2.1⟩⟩
                  · have hv := congrArg Subtype.val h; dsimp only at hv
                    rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; exact hi₃),
                      List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)] at hv
                    have := hw.hsrc_nodup.getElem_inj_iff.mp hv
                    dsimp only [i₃] at this; split_ifs at this <;> omega
                  · have hv := congrArg Subtype.val h; dsimp only at hv
                    rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; exact hi₃),
                      List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)] at hv
                    have := hw.hsrc_nodup.getElem_inj_iff.mp hv
                    dsimp only [i₃] at this; split_ifs at this; omega
                rcases h3 with ⟨a₃, hne1, hne2, hf3⟩
                have h12 : (⟨sources.getD (2 * v.1) 0, forkSource_mem_T hw (by omega)⟩ :
                    {q // q ∈ T.vertices}) ≠
                    ⟨sources.getD (2 * v.1 + 1) 0, forkSource_mem_T hw (by omega)⟩ := fun h => by
                  have hv := congrArg Subtype.val h; dsimp only at hv
                  rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega),
                    List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)] at hv
                  have := hw.hsrc_nodup.getElem_inj_iff.mp hv; omega
                exact obs_sources_nonadjacent hT
                  ⟨(hw.hsrc_fork _ h2v_m).2.2.1, (hw.hsrc_fork _ h2v_m).2.2.2.1⟩
                  ⟨(hw.hsrc_fork _ h2v1_m).2.2.1, (hw.hsrc_fork _ h2v1_m).2.2.2.1⟩
                  hf3 h12 hne1.symm hne2.symm (by
                    change T.toSimpleGraph.Adj (sources.getD (2 * v.1) 0)
                      (sources.getD (2 * v.1 + 1) 0)
                    rw [← hu_s, ← hw_eq]; exact huw)
              · simp only [ha1, ↓reduceIte] at hw_mem
                -- `w` has colour `forkBInt k a b v.1 (a - 1)` -> `w = (raysA[2v+1])[a - 1]`!
                have hw_eq : w = (raysA.getD (2 * v.1 + 1) []).getD (a - 1) 0 := by
                  dsimp only [coreMap] at hw_mem; simp only [forkCoreMap_def] at hw_mem
                  rw [List.mem_flatMap] at hw_mem
                  rcases hw_mem with ⟨v', hv', hm'⟩; rw [List.mem_range] at hv'
                  have hBb :=
                    forkBInt_bounds (b := b) v.2 (by omega : 1 ≤ a - 1) (by omega : a - 1 < a)
                  have hV1 := forkV1_lt hv'; have hV2 := forkV2_lt hv'
                  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
                    List.mem_map, List.mem_range, Prod.mk.injEq] at hm'
                  rcases hm' with (((((⟨rfl, hc⟩ | ⟨j, hj, rfl, hc⟩) | ⟨j, hj, rfl, hc⟩) |
                      ⟨rfl, hc⟩) | ⟨j, hj, rfl, hc⟩) | ⟨j, hj, rfl, hc⟩)
                  · omega
                  · exfalso; split_ifs at hc with hlt
                    · have := (forkSInt_bounds hv' (by omega) hlt).2; omega
                    · have := forkMid_ge (k := k) (a := a) (b := b) (c := 0) (v := v'); omega
                  · exfalso; split_ifs at hc with hlt
                    · have := (forkMInt_bounds (a := a) hv' (by omega) hlt).2; omega
                    · have := forkMid_ge (k := k) (a := a) (b := b) (c := 1) (v := v'); omega
                  · omega
                  · split_ifs at hc with hlt
                    · obtain ⟨hv_eq, hj_eq⟩ := forkBInt_inj (by omega) hlt
                        (by omega : 1 ≤ a - 1) (by omega) hc
                      rw [hv_eq, hj_eq]
                    · omega
                  · exfalso; split_ifs at hc with hlt
                    · have := (forkLInt_bounds (a := a) hv' (by omega) hlt).1; omega
                    · have := forkMid_ge (k := k) (a := a) (b := b) (c := 2) (v := v'); omega
                obtain ⟨w₀, hw₀, hr, hlen⟩ := hw.hrayA_at (2 * v.1 + 1) (by omega)
                have hw₀V := ((mem_treeNbrs_iff T _ _).mp hw₀).1
                rw [List.getD_eq_getElem _ 0 (by omega)] at hw_eq
                have hu_deg3 : 3 ≤ T.induced.degree ⟨u, hspec.core_sub_T u hu⟩ := by
                  rw [forkCoreVerts_deg_ge3_iff hT hw hu]; dsimp only
                  rw [hu_s, List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)]
                  exact List.getElem_mem _
                rcases rayEndLen_tail_nbr_cases hT (forkSource_mem_T hw (by omega)) hw₀V hr
                    (t := a - 1) (by omega) (by omega) (hspec.core_sub_T u hu)
                    (hw_eq ▸ huw.symm) with hback | ⟨_, hfwd⟩
                · by_cases ha2 : a - 1 = 1
                  · have hpr := rayEndLen_eq_some_props hT (forkSource_mem_T hw (by omega)) hw₀V hr
                    have h0 := hpr.2.2.2.2.1; rw [List.getElem?_eq_getElem (by omega)] at h0
                    have h0' : (raysA.getD (2 * v.1 + 1) [])[a - 1 - 1]'(by omega) =
                        sources.getD (2 * v.1 + 1) 0 := by
                      convert Option.some.inj h0 using 2; omega
                    have hs_eq : sources.getD (2 * v.1) 0 = sources.getD (2 * v.1 + 1) 0 :=
                      hu_s.symm.trans (hback.trans h0')
                    rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega),
                      List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)] at hs_eq
                    have := hw.hsrc_nodup.getElem_inj_iff.mp hs_eq; omega
                  · exact rayEndLen_tail_ne_source hT (forkSource_mem_T hw (by omega)) hw₀V
                      (hspec.core_sub_T u hu) hr hu_deg3 (by omega) (by omega) hback.symm
                · exact rayEndLen_tail_ne_source hT (forkSource_mem_T hw (by omega)) hw₀V
                    (hspec.core_sub_T u hu) hr hu_deg3 (by omega) (by omega) hfwd.symm
            · exact Or.inr ⟨hu_leaf, hlift_xB⟩
        have h1' := hpreV1 hu₁ hw₁ h1 (hqV1 ▸ rfl)
        have h2' := hpreV1 hu₂ hw₂ h2 (hcol_eq.symm.trans hqV1)
        have hne_zx : z ⟨2 * v.1, by omega⟩ ≠ xB ⟨2 * v.1, by omega⟩ := (horient0 v).2.symm
        have hne_sl : sources.getD (2 * v.1) 0 ≠ (raysA.getD (2 * v.1 + 1) []).getD a 0 := by
          intro h
          have hdeg_s :
              3 ≤ T.induced.degree ⟨sources.getD (2 * v.1) 0, forkSource_mem_T hw (by omega)⟩ := by
            have hm : sources.getD (2 * v.1) 0 ∈ sources := by
              rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; omega)]
              exact List.getElem_mem _
            exact (hw.hsrc_fork _ hm).2.2.1
          obtain ⟨w₀, hw₀, hr, hlen⟩ := hw.hrayA_at (2 * v.1 + 1) (by omega)
          have hw₀V := ((mem_treeNbrs_iff T _ _).mp hw₀).1
          rw [List.getD_eq_getElem (raysA.getD (2 * v.1 + 1) []) 0 (by omega)] at h
          exact rayEndLen_tail_ne_source hT (forkSource_mem_T hw (by omega)) hw₀V
            (forkSource_mem_T hw (by omega)) hr hdeg_s ha (by omega) h.symm
        rcases h1' with ⟨h1u, h1l⟩ | ⟨h1u, h1l⟩ <;> rcases h2' with ⟨h2u, h2l⟩ | ⟨h2u, h2l⟩
        · rw [h1l, h2l, h1u, h2u]; simp
        · rw [h1l, h2l, h1u, h2u]; simp only [hne_zx, hne_sl]
        · rw [h1l, h2l, h1u, h2u]; simp only [hne_zx.symm, hne_sl.symm]
        · rw [h1l, h2l, h1u, h2u]; simp
      · -- Case 1b: `q = forkV2 v`: UNIQUE preimage `sources[2v+1]` AND `V_{2v+1} ∩ S = {z (2v+1)}`!
        have hcol2v1 : forkSourceColor (2 * v.1 + 1) = forkV2 v.1 := by
          simp only [forkSourceColor_def]
          simp only [show ¬(2 * v.1 + 1) % 2 = 0 by omega, ↓reduceIte,
            show (2 * v.1 + 1) / 2 = v.1 by omega]
        have huniq_V2 : ∀ {u : ℕ} (hu : u ∈ C), coreVal coreMap u = forkV2 v.1 →
            u = sources.getD (2 * v.1 + 1) 0 := by
          intro u hu hcu
          have hm := hcoreVal_mem hu; rw [hcu] at hm
          dsimp only [coreMap] at hm; simp only [forkCoreMap_def] at hm; rw [List.mem_flatMap] at hm
          rcases hm with ⟨v', hv', hm'⟩; rw [List.mem_range] at hv'
          have hV2 := forkV2_lt v.2
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map, List.mem_range, Prod.mk.injEq] at hm'
          rcases hm' with (((((⟨rfl, hc⟩ | ⟨j, hj, rfl, hc⟩) | ⟨j, hj, rfl, hc⟩) |
              ⟨rfl, hc⟩) | ⟨j, hj, rfl, hc⟩) | ⟨j, hj, rfl, hc⟩)
          · exfalso; exact forkV1_ne_forkV2 v' v.1 hc.symm
          · exfalso; split_ifs at hc with hlt
            · have := (forkSInt_bounds hv' (by omega) hlt).1; omega
            · have := forkMid_ge (k := k) (a := a) (b := b) (c := 0) (v := v'); omega
          · exfalso; split_ifs at hc with hlt
            · have := (forkMInt_bounds (a := a) hv' (by omega) hlt).1; omega
            · have := forkMid_ge (k := k) (a := a) (b := b) (c := 1) (v := v'); omega
          · have : v' = v.1 := by simp only [forkV2_def] at hc; omega
            rw [this]
          · exfalso; split_ifs at hc with hlt
            · have := (forkBInt_bounds (b := b) hv' (by omega) hlt).1; omega
            · exact forkV1_ne_forkV2 v' v.1 hc
          · exfalso; split_ifs at hc with hlt
            · have := (forkLInt_bounds (a := a) hv' (by omega) hlt).1; omega
            · have := forkMid_ge (k := k) (a := a) (b := b) (c := 2) (v := v'); omega
        have hu_eq : u₁ = u₂ :=
          (huniq_V2 hu₁ hqV2).trans (huniq_V2 hu₂ (hcol_eq.symm.trans hqV2)).symm
        have hl1 : liftE hu₁ hw₁ h1 = z ⟨2 * v.1 + 1, by omega⟩ := by
          rcases (hxB_sub ⟨2 * v.1 + 1, by omega⟩).2.2 _ (hliftE_ev hu₁ hw₁ h1)
              ((hliftE_col hu₁ hw₁ h1).trans (hqV2.trans hcol2v1.symm)) with h | h
          · exact h
          · exact h.trans (horient0 v).1
        have hl2 : liftE hu₂ hw₂ h2 = z ⟨2 * v.1 + 1, by omega⟩ := by
          rcases (hxB_sub ⟨2 * v.1 + 1, by omega⟩).2.2 _ (hliftE_ev hu₂ hw₂ h2)
              ((hliftE_col hu₂ hw₂ h2).trans
                ((hcol_eq.symm.trans hqV2).trans hcol2v1.symm)) with h | h
          · exact h
          · exact h.trans (horient0 v).1
        rw [hl1, hl2, hu_eq]; simp
    · -- Case 2: `q = forkSInt k a v t` (`1 ≤ t < a`): unique preimage and unsplit `RS v`.
      have huniq_S : ∀ {u : ℕ} (hu : u ∈ C), coreVal coreMap u = forkSInt k a v t →
          u = (raysA.getD (2 * v) []).getD t 0 := by
        intro u hu hcu
        have hm := hcoreVal_mem hu; rw [hcu] at hm
        dsimp only [coreMap] at hm; simp only [forkCoreMap_def] at hm; rw [List.mem_flatMap] at hm
        rcases hm with ⟨v', hv', hm'⟩; rw [List.mem_range] at hv'
        have hSb := forkSInt_bounds hv ht1 ht2
        have hV1 := forkV1_lt hv'; have hV2 := forkV2_lt hv'
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_range, Prod.mk.injEq] at hm'
        rcases hm' with (((((⟨rfl, hc⟩ | ⟨j, hj, rfl, hc⟩) | ⟨j, hj, rfl, hc⟩) |
            ⟨rfl, hc⟩) | ⟨j, hj, rfl, hc⟩) | ⟨j, hj, rfl, hc⟩)
        · omega
        · split_ifs at hc with hlt
          · obtain ⟨hv_eq, hj_eq⟩ := forkSInt_inj (by omega) hlt ht1 ht2 hc
            rw [hv_eq, hj_eq]
          · have := forkMid_ge (k := k) (a := a) (b := b) (c := 0) (v := v'); omega
        · exfalso; split_ifs at hc with hlt
          · have := (forkMInt_bounds (a := a) hv' (by omega) hlt).1; omega
          · have := forkMid_ge (k := k) (a := a) (b := b) (c := 1) (v := v'); omega
        · omega
        · exfalso; split_ifs at hc with hlt
          · have := (forkBInt_bounds (b := b) hv' (by omega) hlt).1; omega
          · omega
        · exfalso; split_ifs at hc with hlt
          · have := (forkLInt_bounds (a := a) hv' (by omega) hlt).1; omega
          · have := forkMid_ge (k := k) (a := a) (b := b) (c := 2) (v := v'); omega
      have hu_eq : u₁ = u₂ :=
        (huniq_S hu₁ hq_eq).trans (huniq_S hu₂ (hcol_eq.symm.trans hq_eq)).symm
      obtain ⟨RS, hRS, hRScol⟩ := (hR_all ⟨v, hv⟩).1
      have hRS_t : ∀ {u w : ℕ} (hu : u ∈ C) (hw' : w ∈ C) (huw : T.toSimpleGraph.Adj u w),
          coreVal coreMap u = forkSInt k a v t → liftE hu hw' huw = RS.getVert t := by
        intro u w hu hw' huw hcu
        have hqadj : Q.toSimpleGraph.Adj (forkSInt k a v t) (coreVal coreMap w) :=
          hcu ▸ hspec.edge_maps u w hu hw' huw
        obtain ⟨_, _, huniq⟩ := fork_even_edge_exists_unique hspec ⟨eIso⟩ hRain
          (hcu ▸ hspec.val_mem_Q u hu) (hspec.val_mem_Q w hw') hqadj
        have hct : col (RS.getVert t) = forkSInt k a v t := by
          have := (hRScol t (by omega)).2
          simp only [show ¬(t = 0) by omega, ht2, ↓reduceIte] at this; exact this
        have h1' := huniq (liftE hu hw' huw, liftE hw' hu huw.symm)
          ⟨hliftE_ev hu hw' huw, hliftE_ev hw' hu huw.symm,
            (hliftE_col hu hw' huw).trans hcu, hliftE_col hw' hu huw.symm, hliftE_adj hu hw' huw⟩
        rcases forkQ_adj_forkSInt hv ht1 ht2 hb hqadj with hprev | hnext
        · have hcp : col (RS.getVert (t - 1)) = coreVal coreMap w := by
            rw [hprev]; have := (hRScol (t - 1) (by omega)).2
            by_cases ht1' : t = 1
            · simp only [ht1', Nat.sub_self, ↓reduceIte] at this ⊢; exact this
            · simp only [ht1', show t - 1 ≠ 0 by omega, show t - 1 < a by omega,
                ↓reduceIte] at this ⊢; exact this
          have h2' := huniq (RS.getVert t, RS.getVert (t - 1))
            ⟨(hRScol t (by omega)).1, (hRScol (t - 1) (by omega)).1, hct, hcp, by
              have := (RS.adj_getVert_succ (i := t - 1) (by have := hRS.1.2.1; omega)).symm
              rwa [show t - 1 + 1 = t by omega] at this⟩
          exact congrArg Prod.fst (h1'.trans h2'.symm)
        · have hcn : col (RS.getVert (t + 1)) = coreVal coreMap w := by
            rw [hnext]; have := (hRScol (t + 1) (by omega)).2
            by_cases hta : t + 1 < a
            · simp only [show ¬(t + 1 = 0) by omega, hta, ↓reduceIte] at this ⊢; exact this
            · simp only [show ¬(t + 1 = 0) by omega, hta, ↓reduceIte] at this ⊢; exact this
          have h2' := huniq (RS.getVert t, RS.getVert (t + 1))
            ⟨(hRScol t (by omega)).1, (hRScol (t + 1) (by omega)).1, hct, hcn,
              RS.adj_getVert_succ (by have := hRS.1.2.1; omega)⟩
          exact congrArg Prod.fst (h1'.trans h2'.symm)
      rw [hRS_t hu₁ hw₁ h1 hq_eq, hRS_t hu₂ hw₂ h2 (hcol_eq.symm.trans hq_eq), hu_eq]; simp
    · -- Case 3: `q = forkMInt k a b v t` (`1 ≤ t < b`): unique preimage AND unsplit `RM v`!
      have huniq_M : ∀ {u : ℕ} (hu : u ∈ C), coreVal coreMap u = forkMInt k a b v t →
          u = (raysB.getD (2 * v) []).getD t 0 := by
        intro u hu hcu
        have hm := hcoreVal_mem hu; rw [hcu] at hm
        dsimp only [coreMap] at hm; simp only [forkCoreMap_def] at hm; rw [List.mem_flatMap] at hm
        rcases hm with ⟨v', hv', hm'⟩; rw [List.mem_range] at hv'
        have hMb := forkMInt_bounds (a := a) hv ht1 ht2
        have hV1 := forkV1_lt hv'; have hV2 := forkV2_lt hv'
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_range, Prod.mk.injEq] at hm'
        rcases hm' with (((((⟨rfl, hc⟩ | ⟨j, hj, rfl, hc⟩) | ⟨j, hj, rfl, hc⟩) |
            ⟨rfl, hc⟩) | ⟨j, hj, rfl, hc⟩) | ⟨j, hj, rfl, hc⟩)
        · omega
        · exfalso; split_ifs at hc with hlt
          · have := (forkSInt_bounds hv' (by omega) hlt).2; omega
          · have := forkMid_ge (k := k) (a := a) (b := b) (c := 0) (v := v'); omega
        · split_ifs at hc with hlt
          · obtain ⟨hv_eq, hj_eq⟩ := forkMInt_inj (by omega) hlt ht1 ht2 hc
            rw [hv_eq, hj_eq]
          · have := forkMid_ge (k := k) (a := a) (b := b) (c := 1) (v := v'); omega
        · omega
        · exfalso; split_ifs at hc with hlt
          · have := (forkBInt_bounds (b := b) hv' (by omega) hlt).1; omega
          · omega
        · exfalso; split_ifs at hc with hlt
          · have := (forkLInt_bounds (a := a) hv' (by omega) hlt).1; omega
          · have := forkMid_ge (k := k) (a := a) (b := b) (c := 2) (v := v'); omega
      have hu_eq : u₁ = u₂ :=
        (huniq_M hu₁ hq_eq).trans (huniq_M hu₂ (hcol_eq.symm.trans hq_eq)).symm
      obtain ⟨RM, hRM, hRMcol⟩ := (hR_all ⟨v, hv⟩).2.1
      have hRM_t : ∀ {u w : ℕ} (hu : u ∈ C) (hw' : w ∈ C) (huw : T.toSimpleGraph.Adj u w),
          coreVal coreMap u = forkMInt k a b v t → liftE hu hw' huw = RM.getVert t := by
        intro u w hu hw' huw hcu
        have hqadj : Q.toSimpleGraph.Adj (forkMInt k a b v t) (coreVal coreMap w) :=
          hcu ▸ hspec.edge_maps u w hu hw' huw
        obtain ⟨_, _, huniq⟩ := fork_even_edge_exists_unique hspec ⟨eIso⟩ hRain
          (hcu ▸ hspec.val_mem_Q u hu) (hspec.val_mem_Q w hw') hqadj
        have hct : col (RM.getVert t) = forkMInt k a b v t := by
          have := (hRMcol t (by omega)).2
          simp only [show ¬(t = 0) by omega, ht2, ↓reduceIte] at this; exact this
        have h1' := huniq (liftE hu hw' huw, liftE hw' hu huw.symm)
          ⟨hliftE_ev hu hw' huw, hliftE_ev hw' hu huw.symm,
            (hliftE_col hu hw' huw).trans hcu, hliftE_col hw' hu huw.symm, hliftE_adj hu hw' huw⟩
        rcases forkQ_adj_forkMInt hv ha ht1 ht2 hqadj with hprev | hnext
        · have hcp : col (RM.getVert (t - 1)) = coreVal coreMap w := by
            rw [hprev]; have := (hRMcol (t - 1) (by omega)).2
            by_cases ht1' : t = 1
            · simp only [ht1', Nat.sub_self, ↓reduceIte] at this ⊢; exact this
            · simp only [ht1', show t - 1 ≠ 0 by omega, show t - 1 < b by omega,
                ↓reduceIte] at this ⊢; exact this
          have h2' := huniq (RM.getVert t, RM.getVert (t - 1))
            ⟨(hRMcol t (by omega)).1, (hRMcol (t - 1) (by omega)).1, hct, hcp, by
              have := (RM.adj_getVert_succ (i := t - 1) (by have := hRM.1.2.1; omega)).symm
              rwa [show t - 1 + 1 = t by omega] at this⟩
          exact congrArg Prod.fst (h1'.trans h2'.symm)
        · have hcn : col (RM.getVert (t + 1)) = coreVal coreMap w := by
            rw [hnext]; have := (hRMcol (t + 1) (by omega)).2
            by_cases htb : t + 1 < b
            · simp only [show ¬(t + 1 = 0) by omega, htb, ↓reduceIte] at this ⊢; exact this
            · simp only [show ¬(t + 1 = 0) by omega, htb, ↓reduceIte] at this ⊢; exact this
          have h2' := huniq (RM.getVert t, RM.getVert (t + 1))
            ⟨(hRMcol t (by omega)).1, (hRMcol (t + 1) (by omega)).1, hct, hcn,
              RM.adj_getVert_succ (by have := hRM.1.2.1; omega)⟩
          exact congrArg Prod.fst (h1'.trans h2'.symm)
      rw [hRM_t hu₁ hw₁ h1 hq_eq, hRM_t hu₂ hw₂ h2 (hcol_eq.symm.trans hq_eq), hu_eq]; simp
    · -- Case 4: `q = forkBInt k a b v t` (`1 ≤ t < a`): unique preimage AND unbroken `E_v^a`!
      have huniq_B : ∀ {u : ℕ} (hu : u ∈ C), coreVal coreMap u = forkBInt k a b v t →
          u = (raysA.getD (2 * v + 1) []).getD t 0 := by
        intro u hu hcu
        have hm := hcoreVal_mem hu; rw [hcu] at hm
        dsimp only [coreMap] at hm; simp only [forkCoreMap_def] at hm; rw [List.mem_flatMap] at hm
        rcases hm with ⟨v', hv', hm'⟩; rw [List.mem_range] at hv'
        have hBb := forkBInt_bounds (b := b) hv ht1 ht2
        have hV1 := forkV1_lt hv'; have hV2 := forkV2_lt hv'
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_range, Prod.mk.injEq] at hm'
        rcases hm' with (((((⟨rfl, hc⟩ | ⟨j, hj, rfl, hc⟩) | ⟨j, hj, rfl, hc⟩) |
            ⟨rfl, hc⟩) | ⟨j, hj, rfl, hc⟩) | ⟨j, hj, rfl, hc⟩)
        · omega
        · exfalso; split_ifs at hc with hlt
          · have := (forkSInt_bounds hv' (by omega) hlt).2; omega
          · have := forkMid_ge (k := k) (a := a) (b := b) (c := 0) (v := v'); omega
        · exfalso; split_ifs at hc with hlt
          · have := (forkMInt_bounds (a := a) hv' (by omega) hlt).2; omega
          · have := forkMid_ge (k := k) (a := a) (b := b) (c := 1) (v := v'); omega
        · omega
        · split_ifs at hc with hlt
          · obtain ⟨hv_eq, hj_eq⟩ := forkBInt_inj (by omega) hlt ht1 ht2 hc
            rw [hv_eq, hj_eq]
          · omega
        · exfalso; split_ifs at hc with hlt
          · have := (forkLInt_bounds (a := a) hv' (by omega) hlt).1; omega
          · have := forkMid_ge (k := k) (a := a) (b := b) (c := 2) (v := v'); omega
      have hu_eq : u₁ = u₂ :=
        (huniq_B hu₁ hq_eq).trans (huniq_B hu₂ (hcol_eq.symm.trans hq_eq)).symm
      obtain ⟨W, _, hWlen, hWcol, _⟩ := hB_unbroken ⟨v, hv⟩
      have hW_t : ∀ {u w : ℕ} (hu : u ∈ C) (hw' : w ∈ C) (huw : T.toSimpleGraph.Adj u w),
          coreVal coreMap u = forkBInt k a b v t → liftE hu hw' huw = W.getVert t := by
        intro u w hu hw' huw hcu
        have hqadj : Q.toSimpleGraph.Adj (forkBInt k a b v t) (coreVal coreMap w) :=
          hcu ▸ hspec.edge_maps u w hu hw' huw
        obtain ⟨_, _, huniq⟩ := fork_even_edge_exists_unique hspec ⟨eIso⟩ hRain
          (hcu ▸ hspec.val_mem_Q u hu) (hspec.val_mem_Q w hw') hqadj
        have hct : col (W.getVert t) = forkBInt k a b v t := by
          have := (hWcol t (by omega)).2
          simp only [show ¬(t = 0) by omega, ht2, ↓reduceIte] at this; exact this
        have h1' := huniq (liftE hu hw' huw, liftE hw' hu huw.symm)
          ⟨hliftE_ev hu hw' huw, hliftE_ev hw' hu huw.symm,
            (hliftE_col hu hw' huw).trans hcu, hliftE_col hw' hu huw.symm, hliftE_adj hu hw' huw⟩
        rcases forkQ_adj_forkBInt hv ht1 ht2 hb hqadj with hprev | hnext
        · have hcp : col (W.getVert (t - 1)) = coreVal coreMap w := by
            rw [hprev]; have := (hWcol (t - 1) (by omega)).2
            by_cases ht1' : t = 1
            · simp only [ht1', Nat.sub_self, ↓reduceIte] at this ⊢; exact this
            · simp only [ht1', show t - 1 ≠ 0 by omega, show t - 1 < a by omega,
                ↓reduceIte] at this ⊢; exact this
          have h2' := huniq (W.getVert t, W.getVert (t - 1))
            ⟨(hWcol t (by omega)).1, (hWcol (t - 1) (by omega)).1, hct, hcp, by
              have := (W.adj_getVert_succ (i := t - 1) (by omega)).symm
              rwa [show t - 1 + 1 = t by omega] at this⟩
          exact congrArg Prod.fst (h1'.trans h2'.symm)
        · have hcn : col (W.getVert (t + 1)) = coreVal coreMap w := by
            rw [hnext]; have := (hWcol (t + 1) (by omega)).2
            by_cases hta : t + 1 < a
            · simp only [show ¬(t + 1 = 0) by omega, hta, ↓reduceIte] at this ⊢; exact this
            · simp only [show ¬(t + 1 = 0) by omega, hta, ↓reduceIte] at this ⊢; exact this
          have h2' := huniq (W.getVert t, W.getVert (t + 1))
            ⟨(hWcol t (by omega)).1, (hWcol (t + 1) (by omega)).1, hct, hcn,
              W.adj_getVert_succ (by omega)⟩
          exact congrArg Prod.fst (h1'.trans h2'.symm)
      rw [hW_t hu₁ hw₁ h1 hq_eq, hW_t hu₂ hw₂ h2 (hcol_eq.symm.trans hq_eq), hu_eq]; simp
    · -- Case 5: `q = forkLInt k a b v t` (`1 ≤ t < b`): unique preimage AND unsplit `RL v`!
      have huniq_L : ∀ {u : ℕ} (hu : u ∈ C), coreVal coreMap u = forkLInt k a b v t →
          u = (raysB.getD (2 * v + 1) []).getD t 0 := by
        intro u hu hcu
        have hm := hcoreVal_mem hu; rw [hcu] at hm
        dsimp only [coreMap] at hm; simp only [forkCoreMap_def] at hm; rw [List.mem_flatMap] at hm
        rcases hm with ⟨v', hv', hm'⟩; rw [List.mem_range] at hv'
        have hLb := forkLInt_bounds (a := a) hv ht1 ht2
        have hV1 := forkV1_lt hv'; have hV2 := forkV2_lt hv'
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_range, Prod.mk.injEq] at hm'
        rcases hm' with (((((⟨rfl, hc⟩ | ⟨j, hj, rfl, hc⟩) | ⟨j, hj, rfl, hc⟩) |
            ⟨rfl, hc⟩) | ⟨j, hj, rfl, hc⟩) | ⟨j, hj, rfl, hc⟩)
        · omega
        · exfalso; split_ifs at hc with hlt
          · have := (forkSInt_bounds hv' (by omega) hlt).2; omega
          · have := forkMid_ge (k := k) (a := a) (b := b) (c := 0) (v := v'); omega
        · exfalso; split_ifs at hc with hlt
          · have := (forkMInt_bounds (a := a) hv' (by omega) hlt).2; omega
          · have := forkMid_ge (k := k) (a := a) (b := b) (c := 1) (v := v'); omega
        · omega
        · exfalso; split_ifs at hc with hlt
          · have := (forkBInt_bounds (b := b) hv' (by omega) hlt).2; omega
          · omega
        · split_ifs at hc with hlt
          · obtain ⟨hv_eq, hj_eq⟩ := forkLInt_inj (by omega) hlt ht1 ht2 hc
            rw [hv_eq, hj_eq]
          · have := forkMid_ge (k := k) (a := a) (b := b) (c := 2) (v := v'); omega
      have hu_eq : u₁ = u₂ :=
        (huniq_L hu₁ hq_eq).trans (huniq_L hu₂ (hcol_eq.symm.trans hq_eq)).symm
      obtain ⟨RL, hRL, hRLcol⟩ := (hR_all ⟨v, hv⟩).2.2
      have hRL_t : ∀ {u w : ℕ} (hu : u ∈ C) (hw' : w ∈ C) (huw : T.toSimpleGraph.Adj u w),
          coreVal coreMap u = forkLInt k a b v t → liftE hu hw' huw = RL.getVert t := by
        intro u w hu hw' huw hcu
        have hqadj : Q.toSimpleGraph.Adj (forkLInt k a b v t) (coreVal coreMap w) :=
          hcu ▸ hspec.edge_maps u w hu hw' huw
        obtain ⟨_, _, huniq⟩ := fork_even_edge_exists_unique hspec ⟨eIso⟩ hRain
          (hcu ▸ hspec.val_mem_Q u hu) (hspec.val_mem_Q w hw') hqadj
        have hct : col (RL.getVert t) = forkLInt k a b v t := by
          have := (hRLcol t (by omega)).2
          simp only [show ¬(t = 0) by omega, ht2, ↓reduceIte] at this; exact this
        have h1' := huniq (liftE hu hw' huw, liftE hw' hu huw.symm)
          ⟨hliftE_ev hu hw' huw, hliftE_ev hw' hu huw.symm,
            (hliftE_col hu hw' huw).trans hcu, hliftE_col hw' hu huw.symm, hliftE_adj hu hw' huw⟩
        rcases forkQ_adj_forkLInt hv ha ht1 ht2 hqadj with hprev | hnext
        · have hcp : col (RL.getVert (t - 1)) = coreVal coreMap w := by
            rw [hprev]; have := (hRLcol (t - 1) (by omega)).2
            by_cases ht1' : t = 1
            · simp only [ht1', Nat.sub_self, ↓reduceIte] at this ⊢; exact this
            · simp only [ht1', show t - 1 ≠ 0 by omega, show t - 1 < b by omega,
                ↓reduceIte] at this ⊢; exact this
          have h2' := huniq (RL.getVert t, RL.getVert (t - 1))
            ⟨(hRLcol t (by omega)).1, (hRLcol (t - 1) (by omega)).1, hct, hcp, by
              have := (RL.adj_getVert_succ (i := t - 1) (by have := hRL.1.2.1; omega)).symm
              rwa [show t - 1 + 1 = t by omega] at this⟩
          exact congrArg Prod.fst (h1'.trans h2'.symm)
        · have hcn : col (RL.getVert (t + 1)) = coreVal coreMap w := by
            rw [hnext]; have := (hRLcol (t + 1) (by omega)).2
            by_cases htb : t + 1 < b
            · simp only [show ¬(t + 1 = 0) by omega, htb, ↓reduceIte] at this ⊢; exact this
            · simp only [show ¬(t + 1 = 0) by omega, htb, ↓reduceIte] at this ⊢; exact this
          have h2' := huniq (RL.getVert t, RL.getVert (t + 1))
            ⟨(hRLcol t (by omega)).1, (hRLcol (t + 1) (by omega)).1, hct, hcn,
              RL.adj_getVert_succ (by have := hRL.1.2.1; omega)⟩
          exact congrArg Prod.fst (h1'.trans h2'.symm)
      rw [hRL_t hu₁ hw₁ h1 hq_eq, hRL_t hu₂ hw₂ h2 (hcol_eq.symm.trans hq_eq), hu_eq]; simp
    · -- Case 6: `q = forkMid k a b c v` (`c < 3`): match `u` with its unique ray index `v'`,
      -- and `liftE` with `leaf_c v'` via `fork_even_edge_exists_unique` + leaf injectivity.
      have hmid_pre : ∀ {u w : ℕ} (hu : u ∈ C) (hw' : w ∈ C) (huw : T.toSimpleGraph.Adj u w),
          coreVal coreMap u = forkMid k a b c v →
          ∃ v' : Fin N, forkMid k a b c v'.1 = forkMid k a b c v ∧
            (c = 0 → u = (raysA.getD (2 * v'.1) []).getD a 0 ∧ liftE hu hw' huw = leafS v') ∧
            (c = 1 → u = (raysB.getD (2 * v'.1) []).getD b 0 ∧ liftE hu hw' huw = leafM v') ∧
            (c = 2 → u = (raysB.getD (2 * v'.1 + 1) []).getD b 0 ∧
              liftE hu hw' huw = leafL v') := by
        intro u w hu hw' huw hcu
        have hm := hcoreVal_mem hu; rw [hcu] at hm
        dsimp only [coreMap] at hm; simp only [forkCoreMap_def] at hm; rw [List.mem_flatMap] at hm
        rcases hm with ⟨v', hv', hm'⟩; rw [List.mem_range] at hv'
        have hMd := forkMid_ge (k := k) (a := a) (b := b) (c := c) (v := v)
        have hV1 := forkV1_lt hv'; have hV2 := forkV2_lt hv'
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_range, Prod.mk.injEq] at hm'
        have hqadj : Q.toSimpleGraph.Adj (forkMid k a b c v) (coreVal coreMap w) :=
          hcu ▸ hspec.edge_maps u w hu hw' huw
        obtain ⟨_, _, huniq⟩ := fork_even_edge_exists_unique hspec ⟨eIso⟩ hRain
          (hcu ▸ hspec.val_mem_Q u hu) (hspec.val_mem_Q w hw') hqadj
        have h1' := huniq (liftE hu hw' huw, liftE hw' hu huw.symm)
          ⟨hliftE_ev hu hw' huw, hliftE_ev hw' hu huw.symm,
            (hliftE_col hu hw' huw).trans hcu, hliftE_col hw' hu huw.symm, hliftE_adj hu hw' huw⟩
        rcases hm' with (((((⟨rfl, hc'⟩ | ⟨j, hj, rfl, hc'⟩) | ⟨j, hj, rfl, hc'⟩) |
            ⟨rfl, hc'⟩) | ⟨j, hj, rfl, hc'⟩) | ⟨j, hj, rfl, hc'⟩)
        · omega
        · split_ifs at hc' with hlt
          · have := (forkSInt_bounds hv' (by omega) hlt).2; omega
          · have hc0 := ((forkMid_eq_iff hk hv' hv (by omega) hc).mp hc').1
            subst hc0
            have hja : j + 1 = a := by omega
            -- `w` must be `(raysA[2v'])[a-1]`, whose `coreVal` is `prev_S v'`!
            obtain ⟨w₀, hw₀, hr, hlen⟩ := hw.hrayA_at (2 * v') (by omega)
            have hw₀V := ((mem_treeNbrs_iff T _ _).mp hw₀).1
            have hback : w = (raysA.getD (2 * v') [])[a - 1]'(by omega) := by
              have hu' : (raysA.getD (2 * v') []).getD (j + 1) 0 =
                  (raysA.getD (2 * v') [])[a]'(by omega) := by
                rw [hja]; exact List.getD_eq_getElem _ 0 (by omega)
              rcases rayEndLen_tail_nbr_cases hT (forkSource_mem_T hw (by omega)) hw₀V hr
                  (t := a) ha (by omega) (hspec.core_sub_T w hw') (hu' ▸ huw) with hb' | ⟨hlt', _⟩
              · exact hb'
              · omega
            have hcw : coreVal coreMap w =
                (if a = 1 then forkV1 v' else forkSInt k a v' (a - 1)) := by
              refine coreVal_eq_of_mem hspec.nodup_fst ?_
              simp only [forkCoreMap_def]; rw [List.mem_flatMap]
              refine ⟨v', List.mem_range.mpr hv', ?_⟩
              simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
              by_cases ha1 : a = 1
              · subst ha1
                have hpr := rayEndLen_eq_some_props hT (forkSource_mem_T hw (by omega)) hw₀V hr
                have h0 := hpr.2.2.2.2.1; rw [List.getElem?_eq_getElem (by omega)] at h0
                have hws : w = sources.getD (2 * v') 0 := hback.trans (Option.some.inj h0)
                rw [hws]; simp only [↓reduceIte]; left; left; left; left; left; left; trivial
              · simp only [ha1, ↓reduceIte]; left; left; left; left; right
                refine ⟨a - 2, by omega, ?_⟩
                simp only [show a - 2 + 1 = a - 1 by omega, show a - 1 < a by omega,
                  ↓reduceIte, Prod.mk.injEq, and_true]
                rw [List.getD_eq_getElem _ 0 (by omega)]; exact hback.symm
            obtain ⟨RS, hRS, hRScol⟩ := (hR_all ⟨v', hv'⟩).1
            have hRSlen := hRS.1.2.1
            have hleaf_eq : RS.getVert a = leafS ⟨v', hv'⟩ := by
              simpa [hRSlen] using RS.getVert_length
            have hcol_leaf : col (leafS ⟨v', hv'⟩) = forkMid k a b 0 v := by
              rw [← hleaf_eq, ← hc']; have := (hRScol a le_rfl).2
              simp only [show a ≠ 0 by omega, lt_irrefl, ↓reduceIte] at this; exact this
            have hcol_prev : col (RS.getVert (a - 1)) = coreVal coreMap w := by
              rw [hcw]; have := (hRScol (a - 1) (by omega)).2
              by_cases ha1 : a = 1
              · simp only [ha1, Nat.sub_self, ↓reduceIte] at this ⊢; exact this
              · simp only [ha1, show a - 1 ≠ 0 by omega, show a - 1 < a by omega,
                  ↓reduceIte] at this ⊢; exact this
            have h2' := huniq (leafS ⟨v', hv'⟩, RS.getVert (a - 1))
              ⟨by dsimp only; rw [← hleaf_eq]; exact (hRScol a le_rfl).1,
                (hRScol (a - 1) (by omega)).1, hcol_leaf, hcol_prev, by
                  have := (RS.adj_getVert_succ (i := a - 1) (by omega)).symm
                  rwa [show a - 1 + 1 = a by omega, hleaf_eq] at this⟩
            exact ⟨⟨v', hv'⟩, hc',
              fun _ => ⟨by rw [hja], congrArg Prod.fst (h1'.trans h2'.symm)⟩,
              fun h => by omega, fun h => by omega⟩
        · split_ifs at hc' with hlt
          · have := (forkMInt_bounds (a := a) hv' (by omega) hlt).2; omega
          · have hc1 := ((forkMid_eq_iff hk hv' hv (by omega) hc).mp hc').1
            subst hc1
            have hjb : j + 1 = b := by omega
            obtain ⟨w₀, hw₀, hr, hlen, _⟩ := hw.hrayB_at (2 * v') (by omega)
            have hw₀V := ((mem_treeNbrs_iff T _ _).mp hw₀).1
            have hback : w = (raysB.getD (2 * v') [])[b - 1]'(by omega) := by
              have hu' : (raysB.getD (2 * v') []).getD (j + 1) 0 =
                  (raysB.getD (2 * v') [])[b]'(by omega) := by
                rw [hjb]; exact List.getD_eq_getElem _ 0 (by omega)
              rcases rayEndLen_tail_nbr_cases hT (forkSource_mem_T hw (by omega)) hw₀V hr
                  (t := b) hb (by omega) (hspec.core_sub_T w hw') (hu' ▸ huw) with hb' | ⟨hlt', _⟩
              · exact hb'
              · omega
            have hcw : coreVal coreMap w =
                (if b = 1 then forkV1 v' else forkMInt k a b v' (b - 1)) := by
              refine coreVal_eq_of_mem hspec.nodup_fst ?_
              simp only [forkCoreMap_def]; rw [List.mem_flatMap]
              refine ⟨v', List.mem_range.mpr hv', ?_⟩
              simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
              by_cases hb1 : b = 1
              · subst hb1
                have hpr := rayEndLen_eq_some_props hT (forkSource_mem_T hw (by omega)) hw₀V hr
                have h0 := hpr.2.2.2.2.1; rw [List.getElem?_eq_getElem (by omega)] at h0
                have hws : w = sources.getD (2 * v') 0 := hback.trans (Option.some.inj h0)
                rw [hws]; simp only [↓reduceIte]; left; left; left; left; left; left; trivial
              · simp only [hb1, ↓reduceIte]; left; left; left; right
                refine ⟨b - 2, by omega, ?_⟩
                simp only [show b - 2 + 1 = b - 1 by omega, show b - 1 < b by omega,
                  ↓reduceIte, Prod.mk.injEq, and_true]
                rw [List.getD_eq_getElem _ 0 (by omega)]; exact hback.symm
            obtain ⟨RM, hRM, hRMcol⟩ := (hR_all ⟨v', hv'⟩).2.1
            have hRMlen := hRM.1.2.1
            have hleaf_eq : RM.getVert b = leafM ⟨v', hv'⟩ := by
              simpa [hRMlen] using RM.getVert_length
            have hcol_leaf : col (leafM ⟨v', hv'⟩) = forkMid k a b 1 v := by
              rw [← hleaf_eq, ← hc']; have := (hRMcol b le_rfl).2
              simp only [show b ≠ 0 by omega, lt_irrefl, ↓reduceIte] at this; exact this
            have hcol_prev : col (RM.getVert (b - 1)) = coreVal coreMap w := by
              rw [hcw]; have := (hRMcol (b - 1) (by omega)).2
              by_cases hb1 : b = 1
              · simp only [hb1, Nat.sub_self, ↓reduceIte] at this ⊢; exact this
              · simp only [hb1, show b - 1 ≠ 0 by omega, show b - 1 < b by omega,
                  ↓reduceIte] at this ⊢; exact this
            have h2' := huniq (leafM ⟨v', hv'⟩, RM.getVert (b - 1))
              ⟨by dsimp only; rw [← hleaf_eq]; exact (hRMcol b le_rfl).1,
                (hRMcol (b - 1) (by omega)).1, hcol_leaf, hcol_prev, by
                  have := (RM.adj_getVert_succ (i := b - 1) (by omega)).symm
                  rwa [show b - 1 + 1 = b by omega, hleaf_eq] at this⟩
            exact ⟨⟨v', hv'⟩, hc', fun h => by omega,
              fun _ => ⟨by rw [hjb], congrArg Prod.fst (h1'.trans h2'.symm)⟩, fun h => by omega⟩
        · omega
        · split_ifs at hc' with hlt
          · have := (forkBInt_bounds (b := b) hv' (by omega) hlt).2; omega
          · omega
        · split_ifs at hc' with hlt
          · have := (forkLInt_bounds (a := a) hv' (by omega) hlt).2; omega
          · have hc2 := ((forkMid_eq_iff hk hv' hv (by omega) hc).mp hc').1
            subst hc2
            have hjb : j + 1 = b := by omega
            obtain ⟨w₀, hw₀, hr, hlen, _⟩ := hw.hrayB_at (2 * v' + 1) (by omega)
            have hw₀V := ((mem_treeNbrs_iff T _ _).mp hw₀).1
            have hback : w = (raysB.getD (2 * v' + 1) [])[b - 1]'(by omega) := by
              have hu' : (raysB.getD (2 * v' + 1) []).getD (j + 1) 0 =
                  (raysB.getD (2 * v' + 1) [])[b]'(by omega) := by
                rw [hjb]; exact List.getD_eq_getElem _ 0 (by omega)
              rcases rayEndLen_tail_nbr_cases hT (forkSource_mem_T hw (by omega)) hw₀V hr
                  (t := b) hb (by omega) (hspec.core_sub_T w hw') (hu' ▸ huw) with hb' | ⟨hlt', _⟩
              · exact hb'
              · omega
            have hcw : coreVal coreMap w =
                (if b = 1 then forkV2 v' else forkLInt k a b v' (b - 1)) := by
              refine coreVal_eq_of_mem hspec.nodup_fst ?_
              simp only [forkCoreMap_def]; rw [List.mem_flatMap]
              refine ⟨v', List.mem_range.mpr hv', ?_⟩
              simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
              by_cases hb1 : b = 1
              · subst hb1
                have hpr := rayEndLen_eq_some_props hT (forkSource_mem_T hw (by omega)) hw₀V hr
                have h0 := hpr.2.2.2.2.1; rw [List.getElem?_eq_getElem (by omega)] at h0
                have hws : w = sources.getD (2 * v' + 1) 0 := hback.trans (Option.some.inj h0)
                rw [hws]; simp only [↓reduceIte]; left; left; right; left; trivial
              · simp only [hb1, ↓reduceIte]; right
                refine ⟨b - 2, by omega, ?_⟩
                simp only [show b - 2 + 1 = b - 1 by omega, show b - 1 < b by omega,
                  ↓reduceIte, Prod.mk.injEq, and_true]
                rw [List.getD_eq_getElem _ 0 (by omega)]; exact hback.symm
            obtain ⟨RL, hRL, hRLcol⟩ := (hR_all ⟨v', hv'⟩).2.2
            have hRLlen := hRL.1.2.1
            have hleaf_eq : RL.getVert b = leafL ⟨v', hv'⟩ := by
              simpa [hRLlen] using RL.getVert_length
            have hcol_leaf : col (leafL ⟨v', hv'⟩) = forkMid k a b 2 v := by
              rw [← hleaf_eq, ← hc']; have := (hRLcol b le_rfl).2
              simp only [show b ≠ 0 by omega, lt_irrefl, ↓reduceIte] at this; exact this
            have hcol_prev : col (RL.getVert (b - 1)) = coreVal coreMap w := by
              rw [hcw]; have := (hRLcol (b - 1) (by omega)).2
              by_cases hb1 : b = 1
              · simp only [hb1, Nat.sub_self, ↓reduceIte] at this ⊢; exact this
              · simp only [hb1, show b - 1 ≠ 0 by omega, show b - 1 < b by omega,
                  ↓reduceIte] at this ⊢; exact this
            have h2' := huniq (leafL ⟨v', hv'⟩, RL.getVert (b - 1))
              ⟨by dsimp only; rw [← hleaf_eq]; exact (hRLcol b le_rfl).1,
                (hRLcol (b - 1) (by omega)).1, hcol_leaf, hcol_prev, by
                  have := (RL.adj_getVert_succ (i := b - 1) (by omega)).symm
                  rwa [show b - 1 + 1 = b by omega, hleaf_eq] at this⟩
            exact ⟨⟨v', hv'⟩, hc', fun h => by omega, fun h => by omega,
              fun _ => ⟨by rw [hjb], congrArg Prod.fst (h1'.trans h2'.symm)⟩⟩
      obtain ⟨v₁, _, h1c0, h1c1, h1c2⟩ := hmid_pre hu₁ hw₁ h1 hq_eq
      obtain ⟨v₂, _, h2c0, h2c1, h2c2⟩ := hmid_pre hu₂ hw₂ h2 (hcol_eq.symm.trans hq_eq)
      -- Helper: injectivity of chosen leaves on `Fin N` (via `tree_ray_unique_of_leaf`)!
      have hleafT_inj : ∀ (m : ℕ) (rList : List (List ℕ)) (fIdx : Fin N → Fin (2 * N)),
          Function.Injective fIdx →
          (∀ v' : Fin N, ∃ w₀ ∈ treeNbrs T (sources.getD (fIdx v').1 0),
            rayEndLen T (sources.getD (fIdx v').1 0) w₀ = some (rList.getD (fIdx v').1 []) ∧
            (rList.getD (fIdx v').1 []).length = m + 1) →
          1 ≤ m →
          Function.Injective (fun v' : Fin N => (rList.getD (fIdx v').1 []).getD m 0) := by
        intro m rList fIdx hf_inj hr_at hm1 a₁ a₂ heq
        obtain ⟨w₁', hw₁', hr₁', hl₁'⟩ := hr_at a₁
        obtain ⟨w₂', hw₂', hr₂', hl₂'⟩ := hr_at a₂
        have hpr1 := rayEndLen_eq_some_props hT (forkSource_mem_T hw (fIdx a₁).2)
          ((mem_treeNbrs_iff T _ _).mp hw₁').1 hr₁'
        have hpr2 := rayEndLen_eq_some_props hT (forkSource_mem_T hw (fIdx a₂).2)
          ((mem_treeNbrs_iff T _ _).mp hw₂').1 hr₂'
        rcases hpr1.1.2 with ⟨ℓ₁, q₁, hq₁, hq1_1⟩
        rcases hpr2.1.2 with ⟨ℓ₂, q₂, hq₂, hq2_1⟩
        have hlast : ∀ {s w : ℕ} (hs : s ∈ T.vertices) (hwV : w ∈ T.vertices) {r : List ℕ}
            (hr : rayEndLen T s w = some r) (hl : r.length = m + 1)
            {ℓ : {q // q ∈ T.vertices}} (q : T.induced.Walk ⟨s, hs⟩ ℓ)
            (hq : IsRay T.induced (r.length - 1) q) (hq1 : q.getVert 1 = ⟨w, hwV⟩),
            ℓ.1 = r.getD m 0 := by
          intro s w hs hwV r hr hl ℓ q hq hq1
          have hpr := rayEndLen_eq_some_props hT hs hwV hr
          have hwalk : ∀ d (hd : d ≤ m), (q.getVert d).1 = r[d]'(by omega) := by
            intro d; induction d using Nat.strongRecOn with
            | ind d ihd =>
              intro hd; match d with
              | 0 => rw [q.getVert_zero]; have h0 := hpr.2.2.2.2.1
                     rw [List.getElem?_eq_getElem (by omega)] at h0; exact (Option.some.inj h0).symm
              | 1 => rw [hq1]; have h1 := hpr.2.2.2.2.2.1
                     rw [List.getElem?_eq_getElem (by omega)] at h1; exact (Option.some.inj h1).symm
              | d' + 2 =>
                have hc' := ihd (d' + 1) (by omega) (by omega)
                have hp' := ihd d' (by omega) (by omega)
                have ha' : T.toSimpleGraph.Adj (r[d' + 1]'(by omega)) (q.getVert (d' + 2)).1 := by
                  rw [← hc']; exact q.adj_getVert_succ (by have := hq.1.2.1; omega)
                rcases rayEndLen_tail_nbr_cases hT hs hwV hr (t := d' + 1) (by omega) (by omega)
                    (q.getVert (d' + 2)).2 ha' with hb' | ⟨_, hf'⟩
                · exfalso
                  have hne' : q.getVert d' ≠ q.getVert (d' + 2) := fun h => by
                    rw [SimpleGraph.Walk.getVert_eq_support_getElem q (by have := hq.1.2.1; omega),
                      SimpleGraph.Walk.getVert_eq_support_getElem q (by have := hq.1.2.1; omega)]
                      at h
                    have := hq.1.1.support_nodup.getElem_inj_iff.mp h; omega
                  exact hne' (Subtype.ext (hp'.trans hb'.symm))
                · exact hf'
          have hlb := hwalk m le_rfl
          have hq_end : q.getVert m = ℓ := by
            simpa [show q.length = m by have := hq.1.2.1; omega] using q.getVert_length
          rw [hq_end] at hlb
          rw [hlb, List.getD_eq_getElem r 0 (by omega)]
        have hℓ1 := hlast (forkSource_mem_T hw (fIdx a₁).2)
          ((mem_treeNbrs_iff T _ _).mp hw₁').1 hr₁' hl₁' q₁ hq₁ hq1_1
        have hℓ2 := hlast (forkSource_mem_T hw (fIdx a₂).2)
          ((mem_treeNbrs_iff T _ _).mp hw₂').1 hr₂' hl₂' q₂ hq₂ hq2_1
        have hℓ_same : ℓ₁ = ℓ₂ := Subtype.ext (hℓ1.trans (heq.trans hℓ2.symm))
        subst hℓ_same
        have hq₁' : IsRay T.induced m q₁ := by rwa [hl₁', Nat.add_sub_cancel] at hq₁
        have hq₂' : IsRay T.induced m q₂ := by rwa [hl₂', Nat.add_sub_cancel] at hq₂
        obtain ⟨_, hs_eq⟩ := tree_ray_unique_of_leaf hq₁' hq₂'
        have hv' := congrArg Subtype.val hs_eq; dsimp only at hv'
        rw [List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; exact (fIdx a₁).2),
          List.getD_eq_getElem sources 0 (by rw [hw.hsrc_len]; exact (fIdx a₂).2)] at hv'
        exact hf_inj (Fin.ext (hw.hsrc_nodup.getElem_inj_iff.mp hv'))
      have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      rcases hc_cases with rfl | rfl | rfl
      · rcases h1c0 rfl with ⟨hu1e, hl1e⟩; rcases h2c0 rfl with ⟨hu2e, hl2e⟩
        rw [hl1e, hl2e, hu1e, hu2e]
        have hinjT := hleafT_inj a raysA (fun v' => ⟨2 * v'.1, by omega⟩)
          (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun v' => hw.hrayA_at (2 * v'.1) (by omega)) ha
        exact ⟨fun h => by rw [hS_inj h], fun h => by rw [hinjT h]⟩
      · rcases h1c1 rfl with ⟨hu1e, hl1e⟩; rcases h2c1 rfl with ⟨hu2e, hl2e⟩
        rw [hl1e, hl2e, hu1e, hu2e]
        have hinjT := hleafT_inj b raysB (fun v' => ⟨2 * v'.1, by omega⟩)
          (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun v' => by obtain ⟨w₀, h1', h2', h3', _⟩ := hw.hrayB_at (2 * v'.1) (by omega)
                        exact ⟨w₀, h1', h2', h3'⟩) hb
        exact ⟨fun h => by rw [hM_inj h], fun h => by rw [hinjT h]⟩
      · rcases h1c2 rfl with ⟨hu1e, hl1e⟩; rcases h2c2 rfl with ⟨hu2e, hl2e⟩
        rw [hl1e, hl2e, hu1e, hu2e]
        have hinjT := hleafT_inj b raysB (fun v' => ⟨2 * v'.1 + 1, by omega⟩)
          (fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun v' => by obtain ⟨w₀, h1', h2', h3', _⟩ := hw.hrayB_at (2 * v'.1 + 1) (by omega)
                        exact ⟨w₀, h1', h2', h3'⟩) hb
        exact ⟨fun h => by rw [hL_inj h], fun h => by rw [hinjT h]⟩
  -- **Cross-target equality**: every cross-edge `(z_T, y)` (`z_T ∉ C`, `y ∈ C`) hits `z idx`,
  -- which equals `liftE hy hy' hyy'` for every core edge `(y, y')`!
  refine ⟨hfrac, ?_⟩
  intro zT y y' hz hzn hy hy' hzy hyy'
  have hyS : y ∈ sources := hcross_src zT y hz hzn hy hzy
  obtain ⟨idx, hidx, hy_eq⟩ := List.getElem_of_mem hyS
  have hidx' : idx < 2 * N := by rw [← hw.hsrc_len]; exact hidx
  have hy_getD : y = sources.getD idx 0 := by
    rw [List.getD_eq_getElem sources 0 hidx]; exact hy_eq.symm
  -- First show `2 * rainbow_crossTarget = (z ⟨idx, hidx'⟩).1.1` via `huniv_nonCore`!
  have hct_sp := rainbow_crossTarget_spec hspec ⟨eIso⟩ hRain hz hzn hy hzy
  let g := rainbow_crossTarget hspec ⟨eIso⟩ hRain hz hzn hy hzy
  let u_ct : S.verts := ⟨⟨2 * g.1, hct_sp.2.choose_spec.choose⟩,
    S.edge_vert hct_sp.2.choose_spec.choose_spec.symm⟩
  have hu_ct_adj : S.coe.Adj u_ct (embOdd ⟨⟨zT, hz⟩, hzn⟩) := by
    change S.Adj u_ct.1 (embOdd ⟨⟨zT, hz⟩, hzn⟩).1
    convert hct_sp.2.choose_spec.choose_spec.symm
  have hu_ct_col : col u_ct = forkSourceColor idx := by
    dsimp only [col, u_ct]
    rw [Nat.mul_div_right g.1 (by omega), hct_sp.1, hy_getD, forkSource_coreVal hw hspec hidx']
  have hu_ct_eq : u_ct = z ⟨idx, hidx'⟩ := huniv_nonCore ⟨idx, hidx'⟩ ⟨zT, hz⟩ hzn
    (hy_getD ▸ hzy) u_ct (by dsimp only [u_ct]; omega) hu_ct_col
    ⟨embOdd ⟨⟨zT, hz⟩, hzn⟩, rfl, hu_ct_adj⟩
  -- Next show `liftE hy hy' hyy' = z ⟨idx, hidx'⟩`!
  have hlift_eq_z : liftE hy hy' hyy' = z ⟨idx, hidx'⟩ := by
    let v : Fin N := ⟨idx / 2, by omega⟩
    have hcol_y : coreVal coreMap y = forkSourceColor idx := by
      rw [hy_getD]; exact forkSource_coreVal hw hspec hidx'
    rcases (hxB_sub ⟨idx, hidx'⟩).2.2 (liftE hy hy' hyy') (hliftE_ev hy hy' hyy')
        ((hliftE_col hy hy' hyy').trans hcol_y) with hEq | hEq
    · exact hEq
    · by_cases hev : idx % 2 = 0
      · -- `idx = 2v`: `liftE = xB (2v)` would mean `deg (liftE) = 1`, wait: even simpler,
        -- `y = sources[2v]` is mapped to `forkV1 v`, and `hfrac` says `(y, y')` has `coreEndpt`
        -- matching `RS v` (whose endpoint is `z (2v)`)!
        have hidx_eq : (⟨idx, hidx'⟩ : Fin (2 * N)) = ⟨2 * v.1, by omega⟩ :=
          Fin.ext (by dsimp only [v]; omega)
        obtain ⟨w₀, hw₀, hrA, hlenA⟩ := hw.hrayA_at (2 * v.1) (by omega)
        have hw₀V := ((mem_treeNbrs_iff T _ _).mp hw₀).1
        have hprA := rayEndLen_eq_some_props hT (forkSource_mem_T hw (by omega)) hw₀V hrA
        have hw₀C : w₀ ∈ C := by
          have h1 := hprA.2.2.2.2.2.1; rw [List.getElem?_eq_getElem (by omega)] at h1
          have hget : (raysA.getD (2 * v.1) []).getD 1 0 = w₀ := by
            rw [List.getD_eq_getElem _ 0 (by omega), Option.some.inj h1]
          rw [← hget, forkWitness_mem_coreVerts_iff hw]
          exact ⟨v.1, v.2, Or.inr (Or.inl ⟨0, ha, rfl⟩)⟩
        have hy_s2v : y = sources.getD (2 * v.1) 0 := by
          rw [hy_getD, show idx = 2 * v.1 by dsimp only [v]; omega]
        have hyw₀ : T.toSimpleGraph.Adj y w₀ := by
          rw [hy_s2v]; exact ((mem_treeNbrs_iff T _ _).mp hw₀).2
        have hsame := ((rainbow_inducedFracture_eq_coreFracture_iff hspec ⟨eIso⟩ hRain).mp hfrac
          hy hy' hy hw₀C hyy' hyw₀ rfl).mpr rfl
        rw [← hliftE_eq_iff hy hy' hy hw₀C hyy' hyw₀] at hsame
        -- Show `liftE hy hw₀C hyw₀ = z (2v)` via `RS v`!
        obtain ⟨RS, hRS, hRScol⟩ := (hR_all v).1
        have hcol_w₀ : coreVal coreMap w₀ = (if a = 1 then forkMid k a b 0 v.1
            else forkSInt k a v.1 1) := by
          refine coreVal_eq_of_mem hspec.nodup_fst ?_
          simp only [forkCoreMap_def]; rw [List.mem_flatMap]
          refine ⟨v.1, List.mem_range.mpr v.2, ?_⟩
          simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
          left; left; left; left; right
          refine ⟨0, by omega, ?_⟩
          have h1 := hprA.2.2.2.2.2.1; rw [List.getElem?_eq_getElem (by omega)] at h1
          have hget : (raysA.getD (2 * v.1) []).getD 1 0 = w₀ := by
            rw [List.getD_eq_getElem _ 0 (by omega), Option.some.inj h1]
          rw [hget]
          by_cases ha1 : a = 1
          · simp [ha1]
          · simp [ha1, show 1 < a by omega]
        have hqadj : Q.toSimpleGraph.Adj (coreVal coreMap y) (coreVal coreMap w₀) :=
          hspec.edge_maps y w₀ hy hw₀C hyw₀
        obtain ⟨_, _, huniq⟩ := fork_even_edge_exists_unique hspec ⟨eIso⟩ hRain
          (hspec.val_mem_Q y hy) (hspec.val_mem_Q w₀ hw₀C) hqadj
        have h1' := huniq (liftE hy hw₀C hyw₀, liftE hw₀C hy hyw₀.symm)
          ⟨hliftE_ev hy hw₀C hyw₀, hliftE_ev hw₀C hy hyw₀.symm,
            hliftE_col hy hw₀C hyw₀, hliftE_col hw₀C hy hyw₀.symm, hliftE_adj hy hw₀C hyw₀⟩
        have hRS0 : col (z ⟨2 * v.1, by omega⟩) = coreVal coreMap y := by
          have h0 := (hRScol 0 (Nat.zero_le _)).2
          dsimp only at h0; rw [RS.getVert_zero] at h0
          rw [hcol_y]; dsimp only [col]; rw [h0]
          simp only [forkSourceColor_def]; simp only [hev, ↓reduceIte]; rfl
        have hRS1 : col (RS.getVert 1) = coreVal coreMap w₀ := by
          rw [hcol_w₀]; have := (hRScol 1 ha).2
          by_cases ha1 : a = 1
          · simp only [ha1, show ¬(1 = 0) by omega, lt_irrefl, ↓reduceIte] at this ⊢; exact this
          · simp only [ha1, show ¬(1 = 0) by omega, show 1 < a by omega, ↓reduceIte] at this ⊢
            exact this
        have h2' := huniq (z ⟨2 * v.1, by omega⟩, RS.getVert 1)
          ⟨(hz_sp _).1, (hRScol 1 ha).1, hRS0, hRS1, by
            have := RS.adj_getVert_succ (i := 0) (by have := hRS.1.2.1; omega)
            rwa [RS.getVert_zero] at this⟩
        exact hsame.trans ((congrArg Prod.fst (h1'.trans h2'.symm)).trans
          (congrArg z hidx_eq.symm))
      · have hidx_eq : (⟨idx, hidx'⟩ : Fin (2 * N)) = ⟨2 * v.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp only [v]; omega)
        rw [hEq, hidx_eq, (horient0 v).1]
  have heq_vert : u_ct = liftE hy hy' hyy' := hu_ct_eq.trans hlift_eq_z.symm
  have hval := congrArg (fun q : S.verts => q.1.1) heq_vert
  dsimp only [u_ct, liftE, g] at hval
  exact Subtype.ext (by omega)

end ForkRigidity

/-! ### 2. Parity Equivalence (`lem:main_forks`) & `⊕W[1]`-Hardness (`lem:TreeHardnessCaseFork`) -/

section ForkHardness

/-- **Lemma `lem:main_forks`** (`arXiv:2301.01696`, Section 4.3, `main.tex:1661`):
When every colour class in `x.host` has ODD cardinality, the number of rainbow `T`-copies in
`quotientHost ((T, forkCoreMap ...), x)` has the same parity as
`colEmbCount (canonicalCol (forkQ k a b).induced (coreFracture hspec)) (x.toQColoured hx)`. -/
theorem lem_main_forks {T : Graph} (hT : T.induced.IsTree)
    {k a b : ℕ} {sources : List ℕ} {raysA raysB : List (List ℕ)}
    (hw : ForkWitness T k a b sources raysA raysB)
    (hspec : QuotientCoreSpec T (forkQ k a b) (forkCoreMap k a b sources raysA raysB))
    (hcross_src : ∀ z y, z ∈ T.vertices →
      z ∉ coreVerts (forkCoreMap k a b sources raysA raysB) →
      y ∈ coreVerts (forkCoreMap k a b sources raysA raysB) →
      T.toSimpleGraph.Adj z y → y ∈ sources)
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = forkQ k a b)
    (hodd : ∀ c ∈ (forkQ k a b).vertices,
      Odd ((x.host.distinctVertices.filter
        (fun g => decide (lookupCol x.host x.colList g = c))).length)) :
    Odd (Nat.card {S : (quotientHost ((T, forkCoreMap k a b sources raysA raysB),
      x)).2.toGraph.induced.Subgraph //
        Nonempty (S.coe ≃g T.induced) ∧
        (quotientHost ((T, forkCoreMap k a b sources raysA raysB), x)).2.IsRainbow S}) ↔
      Odd (colEmbCount (canonicalCol (forkQ k a b).induced (coreFracture hspec))
        (hpat ▸ x.toQColoured hx :
          QColouredGraph (forkQ k a b).induced {v // v ∈ x.host.vertices})) := by
  classical
  let coreMap := forkCoreMap k a b sources raysA raysB
  let H := (quotientHost ((T, coreMap), x)).2
  let Rain := {S : H.toGraph.induced.Subgraph // Nonempty (S.coe ≃g T.induced) ∧ H.IsRainbow S}
  -- Exact equivalence: `S ∉ Set.range (quotientForwardMap ...)` ↔ `ForkInvalid hT hw S.1`!
  have hinv_iff : ∀ S : Rain,
      S ∉ Set.range (quotientForwardMap hspec hx hpat) ↔ ForkInvalid hT hw S.1 := fun S => by
    constructor
    · intro hnot
      by_contra hvalid
      have hrig := fork_valid_rainbow_rigid hT hw hspec hcross_src hx hpat S.2.1 S.2.2 hvalid
      exact hnot ((quotientRainbow_mem_range_iff hspec hx hpat S).mpr hrig)
    · rintro hinv ⟨φ, hφ⟩
      rw [← hφ] at hinv
      exact quotientForwardMap_not_ForkInvalid hT hw hspec hx hpat φ hinv
  obtain ⟨ι₀, hι₀_inv, hι₀_fp⟩ := lem_blah hT hw hspec hodd
  let e : {S : Rain // S ∉ Set.range (quotientForwardMap hspec hx hpat)} ≃
      {S : Rain // ForkInvalid hT hw S.1} :=
    Equiv.subtypeEquivRight hinv_iff
  let ι := fun Z => e.symm (ι₀ (e Z))
  have hι_inv : Function.Involutive ι := fun Z => by
    dsimp only [ι]; rw [e.apply_symm_apply, hι₀_inv, e.symm_apply_apply]
  have hι_fp : ∀ Z, ι Z ≠ Z := fun Z h =>
    hι₀_fp (e Z) (by have := congrArg e h; dsimp only [ι] at this; rwa [e.apply_symm_apply] at this)
  exact quotientHost_rainbow_odd_iff_of_involution hspec hx hpat ι hι_inv hι_fp

/-- **Lemma `lem:TreeHardnessCaseFork`** (`arXiv:2301.01696`, Section 4.3, `main.tex:1497`):
For every recursively enumerable class `𝒯` of trees of unbounded fork number, `ParitySub 𝒯` is
`⊕W[1]`-hard (unconditionally under standard Lean axioms). -/
theorem lem_TreeHardnessCaseFork {𝒯 : Set Graph}
    (hRE : IsRecursivelyEnumerable 𝒯)
    (hTree : ∀ T ∈ 𝒯, T.induced.IsTree)
    (hUnb : UnboundedForkNumber 𝒯) :
    ParityW1Hard (encSubInstanceOn 𝒯) (paramSub 𝒯) (ParitySub 𝒯) := by
  classical
  refine parityW1Hard_paritySub_of_computableQuotientCheck hRE (some true) computable_findCaseFork
    (fun k hk => ?_) (fun k _ T hT c coreMap hfind => ?_)
  · obtain ⟨a, b, ha, hb, T, hT, hfk⟩ := hUnb (2 * (2 * k * (2 * k))) (by nlinarith)
    exact ⟨T, hT, findCaseFork_complete (hTree T hT) hk ha hb hfk⟩
  · obtain ⟨a, b, sources, raysA, raysB, hw, rfl, rfl⟩ := findCaseFork_sound (hTree T hT) hfind
    obtain ⟨hspec, hblk, hcross_src⟩ := forkCoreSpec_and_blocks (hTree T hT) hw
    have hb : 1 ≤ b := le_trans hw.ha hw.hab
    refine ⟨forkQCert_valid hw.hk hw.ha hb, rfl, forkQ_noIso hw.hk hw.ha hb, hspec, hblk, ?_⟩
    intro x hx hpat
    simp only [applyPadMode_def]
    let xp := padColorClasses true x
    have hxp_valid : xp.IsValidSurjective := padColorClasses_validSurjective true hx
    have hxp_pat : xp.pattern = forkQ k a b := hpat
    have hodd : ∀ q ∈ (forkQ k a b).vertices,
        Odd ((xp.host.distinctVertices.filter
          (fun g => decide (lookupCol xp.host xp.colList g = q))).length) := by
      intro q hq
      have hmod := padColorClasses_class_card_mod_two true hx ⟨q, hpat ▸ hq⟩
      simp only [↓reduceIte] at hmod
      have hcard_eq : (xp.host.distinctVertices.filter
          (fun g => decide (lookupCol xp.host xp.colList g = q))).length =
          Nat.card {u : {v // v ∈ xp.host.vertices} //
            (xp.toQColoured hxp_valid).col u = ⟨q, hpat ▸ hq⟩} := by
        rw [Nat.card_eq_fintype_card]
        have hnd_dv : xp.host.distinctVertices.Nodup := Graph.nodup_distinctVertices _
        have hndF : (xp.host.distinctVertices.filter
            (fun g => decide (lookupCol xp.host xp.colList g = q))).Nodup := hnd_dv.filter _
        rw [← List.toFinset_card_of_nodup hndF, ← Fintype.card_coe]
        refine Fintype.card_of_bijective (f := fun g =>
          ⟨⟨g.1, by
            have hm := List.mem_filter.mp (List.mem_toFinset.mp g.2)
            exact Graph.mem_distinctVertices.mp hm.1⟩, by
            have hm := List.mem_filter.mp (List.mem_toFinset.mp g.2)
            exact Subtype.ext (decide_eq_true_eq.mp hm.2)⟩) ⟨fun a₁ a₂ h =>
              Subtype.ext (congrArg (fun z => z.1.1) h), fun u =>
                ⟨⟨u.1.1, List.mem_toFinset.mpr (List.mem_filter.mpr
                  ⟨Graph.mem_distinctVertices.mpr u.1.2,
                   decide_eq_true_eq.mpr (congrArg Subtype.val u.2)⟩)⟩,
                  Subtype.ext (Subtype.ext rfl)⟩⟩
      rw [hcard_eq, Nat.odd_iff]
      exact hmod
    have hpad_eq :
        colEmbCount (canonicalCol (forkQ k a b).induced (coreFracture hspec))
          (hxp_pat ▸ xp.toQColoured hxp_valid) =
        colEmbCount (canonicalCol (forkQ k a b).induced (coreFracture hspec))
          (hpat ▸ x.toQColoured hx) := by
      have hgen : ∀ (P : Graph) (hp : x.pattern = P) {U : Type}
          (A : QColouredGraph P.induced U), NoIsolated A.graph →
          colEmbCount A (hp ▸ xp.toQColoured hxp_valid) =
          colEmbCount A (hp ▸ x.toQColoured hx) := by
        intro P hp U A hA; subst hp
        exact padColorClasses_colEmbCount_eq true hx A hA
      exact hgen (forkQ k a b) hpat
        (canonicalCol (forkQ k a b).induced (coreFracture hspec))
        (fractureGraph_noIsolated (coreFracture hspec))
    have hmain := lem_main_forks (hTree T hT) hw hspec hcross_src hxp_valid hxp_pat hodd
    rwa [hpad_eq] at hmain

end ForkHardness

end Papers.arxiv_2301_01696
