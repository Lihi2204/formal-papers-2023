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

public import Papers.arxiv_2301_01696.TreeCaseH2PathDecomp
import Papers.arxiv_2301_01696.TreeCaseH2PathDefAPI

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.1 (Unbounded `2`-Paths): Surjectivity, Exact Bijection, and `⊕W[1]`-Hardness

This module completes the unbounded `2`-path subcase of Lemma `lem:TreeHardnessCaseH`
(`arXiv:2301.01696`, Section 4.1, `main.tex:1270–1280`):
1. `twoPath_recover_sigma_phi`: recovery of `σ : SingleCycle m` and `φ : ColEmb` from the
   decomposed arc sequence.
2. `twoPathForwardMap_surjective` & `twoPathHost_rainbow_card_eq`: `1:1` bijection between
   rainbow copies of `T` in `twoPathHost` and pairs `⟨σ, φ⟩`.
3. `lem_TreeHardnessCaseH_unboundedTwoPaths`: unconditional `⊕W[1]`-hardness of `ParitySub 𝒯`
   for any recursively enumerable class `𝒯` of trees with unbounded `2`-paths.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### 2. Recovering `σ : SingleCycle m` and `φ : ColEmb` from the Decomposed Trail -/

section RecoverSigmaPhi

/-- **Part 3b of Surjectivity**: Given an injective trail `u : Fin (2 * m^2 + 2) → V(G)` whose
`2 * m^2 + 1` consecutive steps realize every directed arc of `splitTorusArcs m`, recover
`σ : SingleCycle m` and a colour-preserving embedding `φ` of the fractured split torus
`(Q ♯ ρ_σ, c_{ρ_σ})` into `(G, c)` such that `φ (eulerFracVert hm σ j) = u j` for all `j`. -/
theorem twoPath_recover_sigma_phi {m : ℕ} (hm : 4 ≤ m)
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = splitTorusGraph m)
    (u : Fin (2 * (m * m) + 2) → {w // w ∈ x.host.vertices})
    (hu_inj : Function.Injective u)
    (hstep_valid : ∀ r : Fin (2 * (m * m) + 1),
      ((u r.castSucc).1, (u r.succ).1) ∈ validArcInsts m x)
    (harc_surj : ∀ a ∈ splitTorusArcs m, ∃ r : Fin (2 * (m * m) + 1),
      (lookupCol x.host x.colList (u r.castSucc).1,
       lookupCol x.host x.colList (u r.succ).1) = a) :
    ∃ (σ : SingleCycle m)
      (φ : ColEmb (canonicalCol (splitTorusGraph m).induced (torusFracture m hm σ))
        (hpat ▸ (x.toQColoured hx) :
          QColouredGraph (splitTorusGraph m).induced {w // w ∈ x.host.vertices})),
      ∀ j : Fin (2 * (m * m) + 2), φ.toHom (eulerFracVert hm σ j) = u j := by
  classical
  have hN : 16 ≤ m * m := by nlinarith
  have : NeZero (m * m) := ⟨by omega⟩
  let c (j : Fin (2 * (m * m) + 2)) : ℕ := lookupCol x.host x.colList (u j).1
  let arc (r : Fin (2 * (m * m) + 1)) : ℕ × ℕ := (c r.castSucc, c r.succ)
  have harc_mem : ∀ r, arc r ∈ splitTorusArcs m := fun r =>
    ((mem_validArcInsts_iff _ _).mp (hstep_valid r)).2.2.2
  -- `arc` is injective (hence bijective onto `splitTorusArcs m`).
  have harc_inj : Function.Injective arc := by
    have hcard_eq : Fintype.card (Fin (2 * (m * m) + 1)) =
        Fintype.card {a // a ∈ splitTorusArcs m} := by
      rw [Fintype.card_fin,
        Fintype.card_of_subtype (splitTorusArcs m).toFinset (fun _ => List.mem_toFinset),
        List.toFinset_card_of_nodup (splitTorusArcs_nodup hm),
        splitTorusArcs_length (by omega)]
    have hsurj : Function.Surjective (fun r : Fin (2 * (m * m) + 1) =>
        (⟨arc r, harc_mem r⟩ : {a // a ∈ splitTorusArcs m})) := by
      rintro ⟨a, ha⟩
      obtain ⟨r, hr⟩ := harc_surj a ha
      exact ⟨r, Subtype.ext hr⟩
    have hbij := (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, hcard_eq⟩
    intro r₁ r₂ heq
    exact hbij.1 (Subtype.ext heq)
  -- Identify `c 0 = m^2`, `c 1 = 1`, `c (2*m^2) = 0`, `c (2*m^2 + 1) = m^2 + 1`,
  -- and `c j < m^2` for all `1 ≤ j ≤ 2 * m^2`.
  have hc_lt : ∀ (j : Fin (2 * (m * m) + 2)), 0 < j.1 → j.1 < 2 * (m * m) + 1 → c j < m * m := by
    intro j hj0 hjL
    -- `c j` is both the target of `arc ⟨j-1⟩` and the source of `arc ⟨j⟩`.
    have hsrc := (mem_splitTorusArcs_iff (by omega) _ _).mp (harc_mem ⟨j.1, hjL⟩)
    have htgt := (mem_splitTorusArcs_iff (by omega) _ _).mp (harc_mem ⟨j.1 - 1, by omega⟩)
    have heq_src : c (⟨j.1, hjL⟩ : Fin (2 * (m * m) + 1)).castSucc = c j := rfl
    have heq_tgt : c (⟨j.1 - 1, by omega⟩ : Fin (2 * (m * m) + 1)).succ = c j := by
      congr 1; exact Fin.ext (by dsimp; omega)
    rw [heq_src] at hsrc; rw [heq_tgt] at htgt
    rcases hsrc with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
    · rcases htgt with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩
      · omega
      · omega
      · have : c j < m * m := by rw [h2]; exact Nat.mod_lt _ (by omega)
        omega
      · have : c j < m * m := by rw [h2]; exact Nat.mod_lt _ (by omega)
        omega
    · omega
    · exact h1
    · exact h1
  have hc0 : c ⟨0, by omega⟩ = m * m := by
    obtain ⟨r, hr⟩ := harc_surj (m * m, 1)
      ((mem_splitTorusArcs_iff (by omega) _ _).mpr (Or.inl ⟨rfl, rfl⟩))
    have hr0 : r.1 = 0 := by
      by_contra hne
      have := hc_lt r.castSucc (by dsimp; omega) (by dsimp; omega)
      have h1 : c r.castSucc = m * m := congrArg Prod.fst hr
      omega
    have h1 : c r.castSucc = m * m := congrArg Prod.fst hr
    rwa [show r.castSucc = ⟨0, by omega⟩ from Fin.ext hr0] at h1
  have hc_last : c ⟨2 * (m * m) + 1, by omega⟩ = m * m + 1 := by
    obtain ⟨r, hr⟩ := harc_surj (0, m * m + 1)
      ((mem_splitTorusArcs_iff (by omega) _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have hrL : r.1 = 2 * (m * m) := by
      by_contra hne
      have := hc_lt r.succ (by dsimp; omega) (by dsimp; omega)
      have h2 : c r.succ = m * m + 1 := congrArg Prod.snd hr
      omega
    have h2 : c r.succ = m * m + 1 := congrArg Prod.snd hr
    rwa [show r.succ = ⟨2 * (m * m) + 1, by omega⟩ from Fin.ext (by dsimp; omega)] at h2
  have hc1 : c ⟨1, by omega⟩ = 1 := by
    have h0 := (mem_splitTorusArcs_iff (by omega) _ _).mp (harc_mem ⟨0, by omega⟩)
    have hs : c (⟨0, by omega⟩ : Fin (2 * (m * m) + 1)).castSucc = m * m := hc0
    rw [hs] at h0
    rcases h0 with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
    · exact h2
    · omega
    · omega
    · omega
  have hc_2N : c ⟨2 * (m * m), by omega⟩ = 0 := by
    have hL := (mem_splitTorusArcs_iff (by omega) _ _).mp (harc_mem ⟨2 * (m * m), by omega⟩)
    have ht : c (⟨2 * (m * m), by omega⟩ : Fin (2 * (m * m) + 1)).succ = m * m + 1 := hc_last
    rw [ht] at hL
    rcases hL with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩
    · omega
    · exact h1
    · have : m * m + 1 < m * m := by rw [h2]; exact Nat.mod_lt _ (by omega)
      omega
    · have : m * m + 1 < m * m := by rw [h2]; exact Nat.mod_lt _ (by omega)
      omega
  -- Define `inDir` and `outDir` on `j : Fin (2 * m^2)` (representing trail index `j.1 + 1 ∈
  -- 1..2*m^2`).
  let midVert (j : Fin (2 * (m * m))) : Fin (2 * (m * m) + 2) := ⟨j.1 + 1, by omega⟩
  have hmid_lt : ∀ j : Fin (2 * (m * m)), c (midVert j) < m * m := fun j =>
    hc_lt (midVert j) (by dsimp [midVert]; omega) (by dsimp [midVert]; omega)
  let inDir (j : Fin (2 * (m * m))) : Bool :=
    if j.1 = 0 then false
    else decide (c (midVert j) = (c ⟨j.1, by omega⟩ + m) % (m * m))
  let outDir (j : Fin (2 * (m * m))) : Bool :=
    if j.1 + 1 = 2 * (m * m) then false
    else decide (c ⟨j.1 + 2, by omega⟩ = (c (midVert j) + m) % (m * m))
  -- For `j.1 + 1 < 2 * m^2`, `outDir j = inDir ⟨j.1 + 1, _⟩`.
  have hout_eq_in : ∀ (j : Fin (2 * (m * m))) (hj : j.1 + 1 < 2 * (m * m)),
      outDir j = inDir ⟨j.1 + 1, hj⟩ := by
    intro j hj
    simp only [outDir, inDir, show ¬(j.1 + 1 = 2 * (m * m)) by omega,
      show ¬(j.1 + 1 = 0) by omega, ↓reduceIte, midVert]
  -- Exact arc relation for `outDir j`.
  have hout_target : ∀ (j : Fin (2 * (m * m))) (hj : j.1 + 1 < 2 * (m * m)),
      c ⟨j.1 + 2, by omega⟩ =
        torusArcTarget m ((c (midVert j) : ZMod (m * m)), outDir j) := by
    intro j hj
    have hmem := (mem_splitTorusArcs_iff (by omega) _ _).mp (harc_mem ⟨j.1 + 1, by omega⟩)
    have hlt := hmid_lt j
    have hnext_lt : c ⟨j.1 + 2, by omega⟩ < m * m :=
      hc_lt ⟨j.1 + 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have hzval : ((c (midVert j) : ZMod (m * m))).val = c (midVert j) := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have hcs : c (⟨j.1 + 1, by omega⟩ : Fin (2 * (m * m) + 1)).castSucc = c (midVert j) := rfl
    have hsc : c (⟨j.1 + 1, by omega⟩ : Fin (2 * (m * m) + 1)).succ = c ⟨j.1 + 2, by omega⟩ := rfl
    rw [hcs, hsc] at hmem
    rcases hmem with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, h2⟩
    · omega
    · omega
    · have hne := torus_mod_add_m_ne_add_one (x := c (midVert j)) hm
      have houtF : outDir j = false := by
        simp only [outDir, show ¬(j.1 + 1 =
          2 * (m * m)) by omega, ↓reduceIte, decide_eq_false_iff_not]
        rw [h2]; exact hne.symm
      simp only [torusArcTarget_def, houtF, Bool.false_eq_true, ↓reduceIte, hzval, h2]
    · have houtT : outDir j = true := by
        simp only [outDir, show ¬(j.1 + 1 = 2 * (m * m)) by omega, ↓reduceIte, decide_eq_true_eq]
        exact h2
      simp only [torusArcTarget_def, houtT, ↓reduceIte, hzval, h2]
  -- `j ↦ ((c (midVert j) : ZMod (m*m)), outDir j)` is bijective!
  have hout_bij : Function.Bijective (fun j : Fin (2 * (m * m)) =>
      ((c (midVert j) : ZMod (m * m)), outDir j)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun j₁ j₂ heq => ?_, by rw [Fintype.card_fin, card_torusState_domain]⟩
    have hc_eq : c (midVert j₁) = c (midVert j₂) := by
      have hz := congrArg Prod.fst heq
      dsimp only at hz
      have h1 : ((c (midVert j₁) : ZMod (m * m))).val = c (midVert j₁) := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hmid_lt j₁)]
      have h2 : ((c (midVert j₂) : ZMod (m * m))).val = c (midVert j₂) := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hmid_lt j₂)]
      rw [← h1, ← h2, hz]
    have hb_eq : outDir j₁ = outDir j₂ := congrArg Prod.snd heq
    -- Show `arc ⟨j₁.1 + 1⟩ = arc ⟨j₂.1 + 1⟩`.
    by_cases hL1 : j₁.1 + 1 = 2 * (m * m) <;> by_cases hL2 : j₂.1 + 1 = 2 * (m * m)
    · exact Fin.ext (by omega)
    · exfalso
      have hc0_j1 : c (midVert j₁) = 0 := by
        convert hc_2N using 2; exact Fin.ext hL1
      have hc0_j2 : c (midVert j₂) = 0 := hc_eq.symm.trans hc0_j1
      have hb1 : outDir j₁ = false := by simp [outDir, hL1]
      have hb2 : outDir j₂ = false := hb_eq.symm.trans hb1
      have ht2 := hout_target j₂ (by omega)
      rw [hb2, hc0_j2] at ht2
      have hmem2 := (mem_splitTorusArcs_iff (by omega) _ _).mp (harc_mem ⟨j₂.1 + 1, by omega⟩)
      have hnext_lt : c ⟨j₂.1 + 2, by omega⟩ < m * m :=
        hc_lt ⟨j₂.1 + 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have hcs2 : c (⟨j₂.1 + 1, by omega⟩ : Fin (2 * (m * m) + 1)).castSucc = c (midVert j₂) := rfl
      have hsc2 : c (⟨j₂.1 + 1, by omega⟩ : Fin (2 * (m * m) + 1)).succ = c ⟨j₂.1 + 2, by omega⟩ :=
        rfl
      rw [hcs2, hsc2, hc0_j2] at hmem2
      rcases hmem2 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _, _⟩ | ⟨_, h⟩
      · omega
      · omega
      · omega
      · simp only [torusArcTarget_def, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero,
        ZMod.val_zero] at ht2
        have hne := torus_mod_add_m_ne_add_one (x := 0) hm
        exact hne (h.symm.trans ht2)
    · exfalso
      have hc0_j2 : c (midVert j₂) = 0 := by
        convert hc_2N using 2; exact Fin.ext hL2
      have hc0_j1 : c (midVert j₁) = 0 := hc_eq.trans hc0_j2
      have hb2 : outDir j₂ = false := by simp [outDir, hL2]
      have hb1 : outDir j₁ = false := hb_eq.trans hb2
      have ht1 := hout_target j₁ (by omega)
      rw [hb1, hc0_j1] at ht1
      have hmem1 := (mem_splitTorusArcs_iff (by omega) _ _).mp (harc_mem ⟨j₁.1 + 1, by omega⟩)
      have hnext_lt : c ⟨j₁.1 + 2, by omega⟩ < m * m :=
        hc_lt ⟨j₁.1 + 2, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have hcs1 : c (⟨j₁.1 + 1, by omega⟩ : Fin (2 * (m * m) + 1)).castSucc = c (midVert j₁) := rfl
      have hsc1 : c (⟨j₁.1 + 1, by omega⟩ : Fin (2 * (m * m) + 1)).succ = c ⟨j₁.1 + 2, by omega⟩ :=
        rfl
      rw [hcs1, hsc1, hc0_j1] at hmem1
      rcases hmem1 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _, _⟩ | ⟨_, h⟩
      · omega
      · omega
      · omega
      · simp only [torusArcTarget_def, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero,
        ZMod.val_zero] at ht1
        have hne := torus_mod_add_m_ne_add_one (x := 0) hm
        exact hne (h.symm.trans ht1)
    · have harc_eq : arc ⟨j₁.1 + 1, by omega⟩ = arc ⟨j₂.1 + 1, by omega⟩ := by
        apply Prod.ext
        · exact hc_eq
        · change c ⟨j₁.1 + 2, by omega⟩ = c ⟨j₂.1 + 2, by omega⟩
          rw [hout_target j₁ (by omega), hout_target j₂ (by omega), hc_eq, hb_eq]
      have := congrArg Fin.val (harc_inj harc_eq)
      exact Fin.ext (by dsimp at this; omega)
  -- `j ↦ ((c (midVert j) : ZMod (m*m)), inDir j)` is ALSO bijective!
  have hin_bij : Function.Bijective (fun j : Fin (2 * (m * m)) =>
      ((c (midVert j) : ZMod (m * m)), inDir j)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun j₁ j₂ heq => ?_, by rw [Fintype.card_fin, card_torusState_domain]⟩
    have hc_eq : c (midVert j₁) = c (midVert j₂) := by
      have hz := congrArg Prod.fst heq
      dsimp only at hz
      have h1 : ((c (midVert j₁) : ZMod (m * m))).val = c (midVert j₁) := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hmid_lt j₁)]
      have h2 : ((c (midVert j₂) : ZMod (m * m))).val = c (midVert j₂) := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hmid_lt j₂)]
      rw [← h1, ← h2, hz]
    have hb_eq : inDir j₁ = inDir j₂ := congrArg Prod.snd heq
    -- Show `arc ⟨j₁.1⟩ = arc ⟨j₂.1⟩`.
    by_cases h01 : j₁.1 = 0 <;> by_cases h02 : j₂.1 = 0
    · exact Fin.ext (by omega)
    · exfalso
      have hc1_j1 : c (midVert j₁) = 1 := by
        have hm1 : midVert j₁ = ⟨1, by omega⟩ := Fin.ext (by change j₁.1 + 1 = 1; omega)
        rw [hm1]; exact hc1
      have hc1_j2 : c (midVert j₂) = 1 := hc_eq.symm.trans hc1_j1
      have hb1 : inDir j₁ = false := by simp only [inDir, h01, ↓reduceIte]
      have hb2 : inDir j₂ = false := hb_eq.symm.trans hb1
      have hprev_lt : c ⟨j₂.1, by omega⟩ < m * m :=
        hc_lt ⟨j₂.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have hmem2 := (mem_splitTorusArcs_iff (by omega) _ _).mp (harc_mem ⟨j₂.1, by omega⟩)
      have hcs2 : c (⟨j₂.1, by omega⟩ : Fin (2 * (m * m) + 1)).castSucc = c ⟨j₂.1, by omega⟩ := rfl
      have hsc2 : c (⟨j₂.1, by omega⟩ : Fin (2 * (m * m) + 1)).succ = c (midVert j₂) := rfl
      rw [hcs2, hsc2] at hmem2
      rcases hmem2 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨hge1, _, h2⟩ | ⟨_, h2⟩
      · omega
      · omega
      · rw [hc1_j2] at h2
        have hZ : ((c ⟨j₂.1, by omega⟩ + 1 : ℕ) : ZMod (m * m)) = (1 : ZMod (m * m)) := by
          rw [← ZMod.natCast_mod, ← h2]; norm_num
        rw [Nat.cast_add, Nat.cast_one] at hZ
        have h0Z : ((c ⟨j₂.1, by omega⟩ : ℕ) : ZMod (m * m)) = 0 :=
          add_right_cancel (hZ.trans (zero_add _).symm)
        have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp h0Z
        have := Nat.eq_zero_of_dvd_of_lt hdvd hprev_lt
        omega
      · simp only [inDir, h02, ↓reduceIte, decide_eq_false_iff_not] at hb2
        exact hb2 h2
    · exfalso
      have hc1_j2 : c (midVert j₂) = 1 := by
        have hm2 : midVert j₂ = ⟨1, by omega⟩ := Fin.ext (by change j₂.1 + 1 = 1; omega)
        rw [hm2]; exact hc1
      have hc1_j1 : c (midVert j₁) = 1 := hc_eq.trans hc1_j2
      have hb2 : inDir j₂ = false := by simp only [inDir, h02, ↓reduceIte]
      have hb1 : inDir j₁ = false := hb_eq.trans hb2
      have hprev_lt : c ⟨j₁.1, by omega⟩ < m * m :=
        hc_lt ⟨j₁.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      have hmem1 := (mem_splitTorusArcs_iff (by omega) _ _).mp (harc_mem ⟨j₁.1, by omega⟩)
      have hcs1 : c (⟨j₁.1, by omega⟩ : Fin (2 * (m * m) + 1)).castSucc = c ⟨j₁.1, by omega⟩ := rfl
      have hsc1 : c (⟨j₁.1, by omega⟩ : Fin (2 * (m * m) + 1)).succ = c (midVert j₁) := rfl
      rw [hcs1, hsc1] at hmem1
      rcases hmem1 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨hge1, _, h2⟩ | ⟨_, h2⟩
      · omega
      · omega
      · rw [hc1_j1] at h2
        have hZ : ((c ⟨j₁.1, by omega⟩ + 1 : ℕ) : ZMod (m * m)) = (1 : ZMod (m * m)) := by
          rw [← ZMod.natCast_mod, ← h2]; norm_num
        rw [Nat.cast_add, Nat.cast_one] at hZ
        have h0Z : ((c ⟨j₁.1, by omega⟩ : ℕ) : ZMod (m * m)) = 0 :=
          add_right_cancel (hZ.trans (zero_add _).symm)
        have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp h0Z
        have := Nat.eq_zero_of_dvd_of_lt hdvd hprev_lt
        omega
      · simp only [inDir, h01, ↓reduceIte, decide_eq_false_iff_not] at hb1
        exact hb1 h2
    · -- Both `j₁.1 > 0` and `j₂.1 > 0`: `c (midVert j)` and `inDir j` determine `c ⟨j.1⟩` uniquely!
      have hprev_eq : c ⟨j₁.1, by omega⟩ = c ⟨j₂.1, by omega⟩ := by
        have h1 := hout_target ⟨j₁.1 - 1, by omega⟩ (by dsimp; omega)
        have h2 := hout_target ⟨j₂.1 - 1, by omega⟩ (by dsimp; omega)
        have ho1 : outDir ⟨j₁.1 - 1, by omega⟩ = inDir j₁ := by
          have := hout_eq_in ⟨j₁.1 - 1, by omega⟩ (by dsimp; omega)
          convert this using 2; exact Fin.ext (by dsimp; omega)
        have ho2 : outDir ⟨j₂.1 - 1, by omega⟩ = inDir j₂ := by
          have := hout_eq_in ⟨j₂.1 - 1, by omega⟩ (by dsimp; omega)
          convert this using 2; exact Fin.ext (by dsimp; omega)
        rw [ho1] at h1; rw [ho2, ← hb_eq] at h2
        have he1 : c ⟨j₁.1 - 1 + 2, by omega⟩ = c (midVert j₁) := by
          congr 1; exact Fin.ext (by dsimp [midVert]; omega)
        have he2 : c ⟨j₂.1 - 1 + 2, by omega⟩ = c (midVert j₂) := by
          congr 1; exact Fin.ext (by dsimp [midVert]; omega)
        rw [he1] at h1; rw [he2, ← hc_eq] at h2
        have hlt1 : c ⟨j₁.1, by omega⟩ < m * m :=
          hc_lt ⟨j₁.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        have hlt2 : c ⟨j₂.1, by omega⟩ < m * m :=
          hc_lt ⟨j₂.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        have hm1 : midVert ⟨j₁.1 - 1, by omega⟩ = ⟨j₁.1, by omega⟩ :=
          Fin.ext (by dsimp [midVert]; omega)
        have hm2 : midVert ⟨j₂.1 - 1, by omega⟩ = ⟨j₂.1, by omega⟩ :=
          Fin.ext (by dsimp [midVert]; omega)
        rw [hm1] at h1; rw [hm2] at h2
        have hz1 : ((c ⟨j₁.1, by omega⟩ : ZMod (m * m))).val = c ⟨j₁.1, by omega⟩ := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1]
        have hz2 : ((c ⟨j₂.1, by omega⟩ : ZMod (m * m))).val = c ⟨j₂.1, by omega⟩ := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt2]
        cases hb : inDir j₁ <;>
          simp only [torusArcTarget_def, hb, Bool.false_eq_true, ↓reduceIte, hz1, hz2] at h1 h2
        · have hZ : ((c ⟨j₁.1, by omega⟩ + 1 : ℕ) : ZMod (m * m)) =
              ((c ⟨j₂.1, by omega⟩ + 1 : ℕ) : ZMod (m * m)) := by
            rw [← ZMod.natCast_mod (c ⟨j₁.1, by omega⟩ + 1),
              ← ZMod.natCast_mod (c ⟨j₂.1, by omega⟩ + 1), ← h1, ← h2]
          rw [Nat.cast_add, Nat.cast_add] at hZ
          have hZ' : ((c ⟨j₁.1, by omega⟩ : ℕ) : ZMod (m * m)) =
              ((c ⟨j₂.1, by omega⟩ : ℕ) : ZMod (m * m)) := add_right_cancel hZ
          rw [← hz1, ← hz2, hZ']
        · have hZ : ((c ⟨j₁.1, by omega⟩ + m : ℕ) : ZMod (m * m)) =
              ((c ⟨j₂.1, by omega⟩ + m : ℕ) : ZMod (m * m)) := by
            rw [← ZMod.natCast_mod (c ⟨j₁.1, by omega⟩ + m),
              ← ZMod.natCast_mod (c ⟨j₂.1, by omega⟩ + m), ← h1, ← h2]
          rw [Nat.cast_add, Nat.cast_add] at hZ
          have hZ' : ((c ⟨j₁.1, by omega⟩ : ℕ) : ZMod (m * m)) =
              ((c ⟨j₂.1, by omega⟩ : ℕ) : ZMod (m * m)) := add_right_cancel hZ
          rw [← hz1, ← hz2, hZ']
      have harc_eq : arc ⟨j₁.1, by omega⟩ = arc ⟨j₂.1, by omega⟩ := Prod.ext hprev_eq hc_eq
      exact Fin.ext (congrArg (fun r : Fin (2 * (m * m) + 1) => r.1) (harc_inj harc_eq))
  -- Construct `σ_fun : ZMod (m * m) → Bool` and prove `outDir j = xor (inDir j) (σ_fun c_j)`.
  let inEquiv : Fin (2 * (m * m)) ≃ ZMod (m * m) × Bool := Equiv.ofBijective _ hin_bij
  let σ_fun (y : ZMod (m * m)) : Bool := outDir (inEquiv.symm (y, false))
  have hσ_rule : ∀ j : Fin (2 * (m * m)),
      outDir j = xor (inDir j) (σ_fun (c (midVert j) : ZMod (m * m))) := by
    intro j
    set y : ZMod (m * m) := (c (midVert j) : ZMod (m * m))
    set jF := inEquiv.symm (y, false)
    have hjF_eq : ((c (midVert jF) : ZMod (m * m)), inDir jF) = (y, false) :=
      inEquiv.apply_symm_apply (y, false)
    cases hbi : inDir j
    · have hj_eq : j = jF := hin_bij.1 (Prod.ext (congrArg Prod.fst hjF_eq).symm
        (hbi.trans (congrArg Prod.snd hjF_eq).symm))
      rw [hj_eq]; simp [σ_fun, jF]
    · have hj_ne : j ≠ jF := fun h => by
        have := congrArg Prod.snd hjF_eq; rw [← h, hbi] at this; exact Bool.noConfusion this
      have hout_ne : outDir j ≠ outDir jF := fun h =>
        hj_ne (hout_bij.1 (Prod.ext (congrArg Prod.fst hjF_eq).symm h))
      change outDir j = xor true (outDir jF)
      cases ho1 : outDir j <;> cases ho2 : outDir jF <;> simp_all
  -- Show `((torusStep m σ_fun)^[r]) (0, false) = ((c ⟨r⟩ : ZMod (m*m)), outDir ⟨r - 1⟩)` for `1 ≤ r
  -- ≤ 2*m^2`.
  have hstep_iter : ∀ r (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * (m * m)),
      ((torusStep m σ_fun)^[r]) (0, false) =
        ((c (midVert ⟨r - 1, by omega⟩) : ZMod (m * m)), outDir ⟨r - 1, by omega⟩) := by
    intro r hr1 hr2
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0
        rw [Function.iterate_one]
        simp only [torusStep_apply, Bool.false_eq_true, ↓reduceIte, zero_add]
        have hc1' : (c (midVert ⟨0, by omega⟩) : ZMod (m * m)) = (1 : ZMod (m * m)) := by
          have : c (midVert ⟨0, by omega⟩) = 1 := hc1
          rw [this]; norm_num
        have hin0 : inDir ⟨0, by omega⟩ = false := by simp [inDir]
        have hr0' := hσ_rule ⟨0, by omega⟩
        rw [hin0, hc1'] at hr0'
        exact Prod.ext hc1'.symm hr0'.symm
      · rw [Function.iterate_succ_apply', ih (by omega) (by omega)]
        simp only [torusStep_apply]
        have ht := hout_target ⟨r - 1, by omega⟩ (by dsimp; omega)
        have hmid_eq : (⟨(r - 1) + 2, by omega⟩ : Fin (2 * (m * m) + 2)) =
            midVert ⟨r, by omega⟩ := Fin.ext (by dsimp [midVert]; omega)
        rw [hmid_eq] at ht
        have hy_eq : (c (midVert ⟨r - 1, by omega⟩) : ZMod (m * m)) +
            (if outDir ⟨r - 1, by omega⟩ then (m : ZMod (m * m)) else 1) =
            (c (midVert ⟨r, by omega⟩) : ZMod (m * m)) := by
          rw [ht]
          have hlt := hmid_lt ⟨r - 1, by omega⟩
          have hzval : ((c (midVert ⟨r - 1, by omega⟩) : ZMod (m * m))).val =
              c (midVert ⟨r - 1, by omega⟩) := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          cases hb : outDir ⟨r - 1, by omega⟩
          · simp only [torusArcTarget_def, Bool.false_eq_true, ↓reduceIte, hzval]
            rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
          · simp only [torusArcTarget_def, ↓reduceIte, hzval]
            rw [ZMod.natCast_mod, Nat.cast_add]
        have hdir_eq : xor (outDir ⟨r -
          1, by omega⟩) (σ_fun (c (midVert ⟨r, by omega⟩) : ZMod (m * m))) =
            outDir ⟨r, by omega⟩ := by
          have hoi := hout_eq_in ⟨r - 1, by omega⟩ (by dsimp; omega)
          have hfin : (⟨r - 1 + 1, by omega⟩ : Fin (2 * (m * m))) = ⟨r, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hfin] at hoi
          rw [hoi, ← hσ_rule ⟨r, by omega⟩]
        exact Prod.ext hy_eq (by rw [hy_eq]; exact hdir_eq)
  -- Prove `IsSingleCycle (torusStep m σ_fun)`!
  have hcyc : IsSingleCycle (torusStep m σ_fun) := by
    have hper : ((torusStep m σ_fun)^[2 * (m * m)]) (0, false) = (0, false) := by
      rw [hstep_iter (2 * (m * m)) (by omega) le_rfl]
      have h0 : c (midVert ⟨2 * (m * m) - 1, by omega⟩) = 0 := by
        convert hc_2N using 2; exact Fin.ext (by dsimp [midVert]; omega)
      have hb : outDir ⟨2 * (m * m) - 1, by omega⟩ = false := by
        simp [outDir, show 2 * (m * m) - 1 + 1 = 2 * (m * m) by omega]
      rw [h0, hb]; simp
    have hreach_from0 : ∀ q : ZMod (m * m) × Bool, ∃ r ≤ 2 * (m * m),
        ((torusStep m σ_fun)^[r]) (0, false) = q := by
      intro q
      obtain ⟨j, hj⟩ := hout_bij.2 q
      exact ⟨j.1 + 1, by omega, by rw [hstep_iter (j.1 + 1) (by omega) (by omega)]; simpa using hj⟩
    intro a b
    obtain ⟨r₁, hr₁, ha⟩ := hreach_from0 a
    obtain ⟨r₂, hr₂, hb⟩ := hreach_from0 b
    refine ⟨(2 * (m * m) - r₁) + r₂, ?_⟩
    rw [← ha, ← Function.iterate_add_apply,
      show (2 * (m * m) - r₁) + r₂ + r₁ = r₂ + 2 * (m * m) by omega,
      Function.iterate_add_apply, hper, hb]
  let σ : SingleCycle m := ⟨σ_fun, hcyc⟩
  -- Check `(eulerFracVert hm σ j).1.1 = c j` for ALL `j : Fin (2 * m^2 + 2)`.
  have heuler_col : ∀ j : Fin (2 * (m * m) + 2), (eulerFracVert hm σ j).1.1 = c j := by
    intro j
    by_cases h0 : j.1 = 0
    · have hj : j = ⟨0, by omega⟩ := Fin.ext h0
      rw [hj, hc0]; simp [eulerFracVert_def, eulerStartVert_def]
    · by_cases hL : j.1 = 2 * (m * m) + 1
      · have hj : j = ⟨2 * (m * m) + 1, by omega⟩ := Fin.ext hL
        rw [hj, hc_last]; simp [eulerFracVert_def, eulerEndVert_def]
      · simp only [eulerFracVert_def]
        simp only [h0, hL, ↓reduceDIte]
        rw [eulerBridgeVert_fst, show j.1 - 1 + 1 = j.1 by omega]
        have hst : torusState m σ j.1 =
            ((c (midVert ⟨j.1 - 1, by omega⟩) : ZMod (m * m)), outDir ⟨j.1 - 1, by omega⟩) :=
          hstep_iter j.1 (by omega) (by omega)
        rw [hst]
        have hmj : midVert ⟨j.1 - 1, by omega⟩ = j := Fin.ext (by dsimp [midVert]; omega)
        rw [hmj, ZMod.val_natCast, Nat.mod_eq_of_lt (hc_lt j (by omega) (by omega))]
  -- Check `eulerArc m σ r = arc r` for ALL `r : Fin (2 * m^2 + 1)`.
  have heuler_arc : ∀ r : Fin (2 * (m * m) + 1), eulerArc m σ r = arc r := by
    intro r
    rw [← (eulerFracVert_adj_and_arc hm σ r).2, heuler_col r.castSucc, heuler_col r.succ]
  -- Define `φ` via `(Equiv.ofBijective _ (eulerFracVert_bijective hm σ)).symm` composed with `u`.
  let eFrac : Fin (2 * (m * m) + 2) ≃
      FractureVert (splitTorusGraph m).induced (torusFracture m hm σ) :=
    Equiv.ofBijective (eulerFracVert hm σ) (eulerFracVert_bijective hm σ)
  let φ_fun : FractureVert (splitTorusGraph m).induced (torusFracture m hm σ) →
      {w // w ∈ x.host.vertices} := fun w => u (eFrac.symm w)
  have hφ_on : ∀ j : Fin (2 * (m * m) + 2), φ_fun (eulerFracVert hm σ j) = u j := fun j => by
    dsimp only [φ_fun]
    have : eFrac.symm (eulerFracVert hm σ j) = j := eFrac.symm_apply_apply j
    rw [this]
  -- Adjacency preservation: every edge of `fractureGraph` is `{eulerFracVert r.castSucc,
  -- eulerFracVert r.succ}`.
  have hφ_adj : ∀ {w₁ w₂},
      (fractureGraph (splitTorusGraph m).induced (torusFracture m hm σ)).Adj w₁ w₂ →
      (hpat ▸ (x.toQColoured hx) :
        QColouredGraph (splitTorusGraph m).induced {w // w ∈ x.host.vertices}).graph.Adj
          (φ_fun w₁) (φ_fun w₂) := by
    have hgraph_eq : (hpat ▸ (x.toQColoured hx) :
        QColouredGraph (splitTorusGraph m).induced {w // w ∈ x.host.vertices}).graph =
        x.host.induced := by
      have hgen : ∀ (Q₁ Q₂ : Graph) (heq : Q₁ =
        Q₂) (Gc : QColouredGraph Q₁.induced {w // w ∈ x.host.vertices}),
          (heq ▸ Gc : QColouredGraph Q₂.induced {w // w ∈ x.host.vertices}).graph = Gc.graph := by
        rintro Q₁ _ rfl _; rfl
      exact hgen x.pattern (splitTorusGraph m) hpat (x.toQColoured hx)
    intro w₁ w₂ hadj
    rw [hgraph_eq]
    obtain ⟨hQadj, hb1, hb2⟩ := hadj
    -- Find `r` with `eulerArc m σ r = (w₁.1.1, w₂.1.1)` or `(w₂.1.1, w₁.1.1)`.
    have hQarc := (splitTorusGraph_adj_iff hm w₁.1 w₂.1).mp hQadj
    rcases hQarc with h12 | h21
    · obtain ⟨r, hr⟩ := eulerArc_surjective hm σ (w₁.1.1, w₂.1.1) h12
      have hradj := eulerFracVert_adj_and_arc hm σ r
      rw [hr] at hradj
      obtain ⟨hQadj', hb1', hb2'⟩ := hradj.1
      have hw1_fst : (eulerFracVert hm σ r.castSucc).1 = w₁.1 :=
        Subtype.ext (congrArg Prod.fst hradj.2)
      have hw2_fst : (eulerFracVert hm σ r.succ).1 = w₂.1 :=
        Subtype.ext (congrArg Prod.snd hradj.2)
      -- Since `w₁.1 = (eulerFracVert r.castSucc).1` and `w₂.1 = (eulerFracVert r.succ).1`,
      -- their incident edge blocks MUST coincide!
      have hsub_eq : ∀ {a b a' b' : FractureVert (splitTorusGraph m).induced (torusFracture m hm σ)}
          (ha : a.1 = a'.1) (hb : b.1 = b'.1)
          (h1 : (splitTorusGraph m).induced.Adj a.1 b.1)
          (h1' : (splitTorusGraph m).induced.Adj a'.1 b'.1),
          a.2 = Quotient.mk _ (incidentEdgeOfAdj h1) →
          a'.2 = Quotient.mk _ (incidentEdgeOfAdj h1') → a = a' := by
        intro a b a' b' ha hb h1 h1' hq1 hq1'
        cases a with | mk va ba =>
        cases a' with | mk va' ba' =>
        dsimp only at ha; subst ha
        cases b with | mk vb bb =>
        cases b' with | mk vb' bb' =>
        dsimp only at hb; subst hb
        congr 1; exact hq1.trans hq1'.symm
      have heq1 : eulerFracVert hm σ r.castSucc = w₁ :=
        hsub_eq hw1_fst hw2_fst hQadj' hQadj hb1' hb1
      have heq2 : eulerFracVert hm σ r.succ = w₂ :=
        hsub_eq hw2_fst hw1_fst hQadj'.symm hQadj.symm hb2' hb2
      rw [← heq1, ← heq2, hφ_on, hφ_on]
      exact ((mem_validArcInsts_iff _ _).mp (hstep_valid r)).2.2.1
    · obtain ⟨r, hr⟩ := eulerArc_surjective hm σ (w₂.1.1, w₁.1.1) h21
      have hradj := eulerFracVert_adj_and_arc hm σ r
      rw [hr] at hradj
      obtain ⟨hQadj', hb1', hb2'⟩ := hradj.1
      have hw1_fst : (eulerFracVert hm σ r.castSucc).1 = w₂.1 :=
        Subtype.ext (congrArg Prod.fst hradj.2)
      have hw2_fst : (eulerFracVert hm σ r.succ).1 = w₁.1 :=
        Subtype.ext (congrArg Prod.snd hradj.2)
      have hsub_eq : ∀ {a b a' b' : FractureVert (splitTorusGraph m).induced (torusFracture m hm σ)}
          (ha : a.1 = a'.1) (hb : b.1 = b'.1)
          (h1 : (splitTorusGraph m).induced.Adj a.1 b.1)
          (h1' : (splitTorusGraph m).induced.Adj a'.1 b'.1),
          a.2 = Quotient.mk _ (incidentEdgeOfAdj h1) →
          a'.2 = Quotient.mk _ (incidentEdgeOfAdj h1') → a = a' := by
        intro a b a' b' ha hb h1 h1' hq1 hq1'
        cases a with | mk va ba =>
        cases a' with | mk va' ba' =>
        dsimp only at ha; subst ha
        cases b with | mk vb bb =>
        cases b' with | mk vb' bb' =>
        dsimp only at hb; subst hb
        congr 1; exact hq1.trans hq1'.symm
      have heq1 : eulerFracVert hm σ r.castSucc = w₂ :=
        hsub_eq hw1_fst hw2_fst hQadj' hQadj.symm hb1' hb2
      have heq2 : eulerFracVert hm σ r.succ = w₁ :=
        hsub_eq hw2_fst hw1_fst hQadj'.symm hQadj hb2' hb1
      rw [← heq2, ← heq1, hφ_on, hφ_on]
      exact (((mem_validArcInsts_iff _ _).mp (hstep_valid r)).2.2.1).symm
  let φ : ColEmb (canonicalCol (splitTorusGraph m).induced (torusFracture m hm σ))
      (hpat ▸ (x.toQColoured hx) :
        QColouredGraph (splitTorusGraph m).induced {w // w ∈ x.host.vertices}) :=
    { toHom := ⟨φ_fun, fun hadj => hφ_adj hadj⟩
      injective := fun w₁ w₂ heq => eFrac.symm.injective (hu_inj heq)
      col_comp := fun w => by
        obtain ⟨j, rfl⟩ := eFrac.surjective w
        change ((hpat ▸ (x.toQColoured hx) :
          QColouredGraph (splitTorusGraph m).induced {w // w ∈ x.host.vertices}).col
          (φ_fun (eulerFracVert hm σ j))) = (eulerFracVert hm σ j).1
        rw [hφ_on]
        apply Subtype.ext
        rw [← lookupCol_eq_toQColoured hx hpat (u j)]
        exact (heuler_col j).symm }
  exact ⟨σ, φ, hφ_on⟩

end RecoverSigmaPhi

/-! ### 3. Surjectivity, Exact Cardinality Bijection, and `⊕W[1]`-Hardness -/

section MainTwoPathHardness

private theorem subgraph_eq_of_le_of_iso {V W : Type} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} {S' S : G.Subgraph}
    (hverts : S'.verts = S.verts)
    (hadj : ∀ a b, S'.Adj a b → S.Adj a b)
    (e' : S'.coe ≃g H) (e : S.coe ≃g H) : S' = S := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  let _ : Fintype S'.verts := Fintype.ofFinite _
  let _ : Fintype S.verts := Fintype.ofFinite _
  let nbrs {A : Type} [Fintype A] (G₁ : SimpleGraph A) (x : A) : Finset A :=
    Finset.univ.filter fun y => G₁.Adj x y
  have hdeg_le : ∀ w : S'.verts,
      (nbrs S'.coe w).card ≤ (nbrs S.coe ⟨w.1, hverts ▸ w.2⟩).card := by
    intro w
    refine Finset.card_le_card_of_injOn (fun z : S'.verts => (⟨z.1, hverts ▸ z.2⟩ : S.verts))
      (fun z hz => by
        rw [Finset.mem_coe, Finset.mem_filter] at hz ⊢
        exact ⟨Finset.mem_univ _, hadj _ _ hz.2⟩)
      (fun _ _ _ _ heq => Subtype.ext (congrArg (fun x : S.verts => x.1) heq))
  have hdeg_iso : ∀ {A B : Type} [Fintype A] [Fintype B] {G₁ : SimpleGraph A}
      {G₂ : SimpleGraph B} (iso : G₁ ≃g G₂),
      ∑ x : A, (nbrs G₁ x).card = ∑ y : B, (nbrs G₂ y).card := fun iso => by
    refine Fintype.sum_equiv iso.toEquiv _ _ fun x => ?_
    refine Finset.card_bij (fun z _ => iso z)
      (fun z hz => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, iso.map_rel_iff.mpr (Finset.mem_filter.mp hz).2⟩)
      (fun _ _ _ _ h => iso.injective h)
      (fun z hz => ⟨iso.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using iso.symm.map_rel_iff.mpr (Finset.mem_filter.mp hz).2⟩, by simp⟩)
  have hsum_eq : ∑ w : S'.verts, (nbrs S'.coe w).card =
      ∑ w : S'.verts, (nbrs S.coe ⟨w.1, hverts ▸ w.2⟩).card := by
    have h1 := hdeg_iso e'
    have h2 := hdeg_iso e
    have h3 : ∑ w : S'.verts, (nbrs S.coe ⟨w.1, hverts ▸ w.2⟩).card =
        ∑ w : S.verts, (nbrs S.coe w).card := by
      let eqV : S'.verts ≃ S.verts :=
        { toFun := fun w => ⟨w.1, hverts ▸ w.2⟩
          invFun := fun w => ⟨w.1, hverts.symm ▸ w.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact Fintype.sum_equiv eqV _ _ fun _ => rfl
    rw [h1, ← h2, h3]
  have hdeg_eq : ∀ w : S'.verts,
      (nbrs S'.coe w).card = (nbrs S.coe ⟨w.1, hverts ▸ w.2⟩).card := by
    intro w
    by_contra hne
    have hlt : ∑ z : S'.verts, (nbrs S'.coe z).card <
        ∑ z : S'.verts, (nbrs S.coe ⟨z.1, hverts ▸ z.2⟩).card :=
      Finset.sum_lt_sum (fun z _ => hdeg_le z) ⟨w, Finset.mem_univ _, by have := hdeg_le w; omega⟩
    omega
  refine SimpleGraph.Subgraph.ext hverts ?_
  ext a b
  refine ⟨hadj a b, fun hab => ?_⟩
  have haS : a ∈ S.verts := S.edge_vert hab
  have hbS : b ∈ S.verts := S.edge_vert hab.symm
  have ha' : a ∈ S'.verts := hverts.symm ▸ haS
  set wa : S'.verts := ⟨a, ha'⟩
  let toS : S'.verts → S.verts := fun z => ⟨z.1, hverts ▸ z.2⟩
  have htoS_inj : Function.Injective toS := fun _ _ h =>
    Subtype.ext (congrArg (fun x : S.verts => x.1) h)
  have hsub : (nbrs S'.coe wa).image toS = nbrs S.coe ⟨a, haS⟩ := by
    refine Finset.eq_of_subset_of_card_le
      (fun z hz => by
        obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj _ _ (Finset.mem_filter.mp hz').2⟩)
      (by
        rw [Finset.card_image_of_injective _ htoS_inj]
        exact (hdeg_eq wa).ge)
  have hb_in : (⟨b, hbS⟩ : S.verts) ∈ (nbrs S'.coe wa).image toS := by
    rw [hsub]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
  obtain ⟨zb, hzb, heqb⟩ := Finset.mem_image.mp hb_in
  have hzb_val : zb.1 = b := congrArg (fun x : S.verts => x.1) heqb
  have hzb_adj := (Finset.mem_filter.mp hzb).2
  rw [← hzb_val]; exact hzb_adj

/-- Surjectivity of `twoPathForwardMap`. -/
theorem twoPathForwardMap_surjective {k m : ℕ} (hm : 4 ≤ m) {T : Graph} (hT : T.induced.IsTree)
    {path : List ℕ} (hpath : IsDeg2Path T path (twoPathLen m))
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = splitTorusGraph m) :
    Function.Surjective (twoPathForwardMap (k := k) hm hpath hx hpat) := by
  classical
  set H := (twoPathHost (((k, m), (T, path)), x)).2
  have hM : 34 ≤ twoPathSubdivLen m := by simp only [twoPathSubdivLen_def]; nlinarith
  have hL : twoPathLen m + 1 = (2 * (m * m) + 1) * (twoPathSubdivLen m + 1) := by
    simp only [twoPathLen_def]; ring
  rintro ⟨S, ⟨⟨e⟩, hRain⟩⟩
  obtain ⟨hvFixed_in_S, hvFixed_adj_S, u0, uL, hw0, hwL, h0S, hLS, P',
    hcu0, hcuL, ⟨hq0V, hq0Adj⟩, ⟨hqLV, hqLAdj⟩, hP'path, hP'len, hV1_iff⟩ :=
    twoPath_rainbow_structure hm hT hpath S e hRain
  obtain ⟨u, idxAt, hu0_eq, huL_eq, hr_spec, hu_inj, harc_surj⟩ :=
    twoPath_arc_bridge_decomp hm S hRain P' hcu0 hcuL hP'path hP'len hV1_iff
  have hstep_valid : ∀ r : Fin (2 * (m * m) + 1),
      ((u r.castSucc).1, (u r.succ).1) ∈ validArcInsts m x := fun r => by
    have h1 := (hr_spec r).1
    have h2 := (hr_spec r).2.1
    rw [← h2, List.getD_eq_getElem _ _ h1]
    exact List.getElem_mem h1
  obtain ⟨σ, φ, hφ_on⟩ := twoPath_recover_sigma_phi hm hx hpat u hu_inj hstep_valid harc_surj
  refine ⟨⟨σ, φ⟩, Subtype.ext ?_⟩
  -- Let `S' := (twoPathForwardMap ... ⟨σ, φ⟩).1`. Show `S' = S` via `S' ≤ S` and equal degrees!
  set S' := (twoPathForwardMap (k := k) hm hpath hx hpat ⟨σ, φ⟩).1
  have hS'_val : S' = SimpleGraph.Subgraph.map (twoPathEmbHom (k := k) hm hpath hx hpat σ φ) ⊤ :=
    twoPathForwardMap_val (k := k) hm hpath hx hpat σ φ
  -- First prove `eulerArcIdx hm hx hpat σ φ r = idxAt r` for all `r`.
  have hidx_eq : ∀ r : Fin (2 * (m * m) + 1),
      eulerArcIdx hm hx hpat σ φ r = idxAt r := by
    intro r
    have hspec := eulerArcIdx_mem_and_lt hm hx hpat σ φ r
    have h1 := hspec.2.2.1
    rw [hφ_on r.castSucc, hφ_on r.succ] at h1
    have h2 := (hr_spec r).2.1
    rw [List.getD_eq_getElem _ _ hspec.2.1] at h1
    rw [List.getD_eq_getElem _ _ (hr_spec r).1] at h2
    exact (validArcInsts_nodup m x).getElem_inj_iff.mp (h1.trans h2.symm)
  -- Show `twoPathEmbNat (path[i + 1]) = (P'.getVert i).1.1` for every `i < twoPathLen m + 1`.
  have hemb_int : ∀ (i : ℕ) (hi : i < twoPathLen m + 1),
      twoPathEmbNat hm path hx hpat σ φ (path[i + 1]'(by rw [hpath.1]; omega)) =
        (P'.getVert i).1.1 := by
    intro i hi
    rw [twoPathEmbNat_interior hm hpath hx hpat σ φ i hi]
    set r := i / (twoPathSubdivLen m + 1)
    set t := i % (twoPathSubdivLen m + 1)
    have hr : r < 2 * (m * m) + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hL]; exact hi)
    have ht : t < twoPathSubdivLen m + 1 := Nat.mod_lt _ (by omega)
    have hi_eq : i = r * (twoPathSubdivLen m + 1) + t := by rw [Nat.mul_comm, Nat.div_add_mod]
    have hrs := hr_spec ⟨r, hr⟩
    split_ifs with ht0 htM
    · rw [hφ_on]
      have h1 := hrs.2.2.1
      rw [show (⟨r, hr⟩ : Fin (2 * (m * m) + 1)).1 * (twoPathSubdivLen m + 1) = i by
        dsimp only; omega] at h1
      exact h1.symm
    · rw [hφ_on]
      have h2 := hrs.2.2.2.2
      rw [show (⟨r, hr⟩ : Fin (2 * (m * m) + 1)).1 * (twoPathSubdivLen m + 1) +
        twoPathSubdivLen m = i by dsimp only; omega] at h2
      exact h2.symm
    · rw [hidx_eq ⟨r, hr⟩]
      have hmid := hrs.2.2.2.1 (t - 1) (by omega)
      rw [show r * (twoPathSubdivLen m + 1) + 1 + (t - 1) = i by omega] at hmid
      exact hmid.symm
  -- Show `S'.verts = S.verts`.
  have hverts_eq : S'.verts = S.verts := by
    ext w
    rw [hS'_val, SimpleGraph.Subgraph.map_verts, SimpleGraph.Subgraph.verts_top]
    simp only [Set.mem_image, Set.mem_univ, true_and]
    constructor
    · rintro ⟨v, rfl⟩
      by_cases hint : v.1 ∈ twoPathInterior m path
      · obtain ⟨i, hi, hveq⟩ := (mem_twoPathInterior_iff hpath v.1).mp hint
        have hval : (twoPathEmbHom (k := k) hm hpath hx hpat σ φ v).1 = (P'.getVert i).1.1 := by
          change twoPathEmbNat hm path hx hpat σ φ v.1 = _
          rw [← hveq]; exact hemb_int i hi
        have heq_sub : twoPathEmbHom (k := k) hm hpath hx hpat σ φ v = (P'.getVert i).1 :=
          Subtype.ext hval
        rw [heq_sub]; exact (P'.getVert i).2
      · have hval : (twoPathEmbHom (k := k) hm hpath hx hpat σ φ v).1 = 4 * v.1 := by
          change twoPathEmbNat hm path hx hpat σ φ v.1 = 4 * v.1
          simp only [twoPathEmbNat_def]; simp [hint]
        obtain ⟨hH, hS⟩ := hvFixed_in_S v.1 v.2 hint
        have heq_sub : twoPathEmbHom (k := k) hm hpath hx hpat σ φ v = ⟨4 * v.1, hH⟩ :=
          Subtype.ext hval
        rw [heq_sub]; exact hS
    · intro hwS
      by_cases hmod : w.1 % 4 = 0
      · have hw := twoPathHost_mem_verts_iff.mp w.2
        rcases hw with ⟨v, hv, hnot, hweq⟩ | ⟨_, _, _, hweq⟩ | ⟨_, _, _, hweq⟩ | ⟨_, _, hweq⟩
        · refine ⟨⟨v, hv⟩, Subtype.ext ?_⟩
          change twoPathEmbNat hm path hx hpat σ φ v = w.1
          simp only [twoPathEmbNat_def]; simp [hnot, hweq]
        · omega
        · omega
        · omega
      · have hwP : ⟨w, hwS⟩ ∈ P'.support := (hV1_iff ⟨w, hwS⟩).mp hmod
        obtain ⟨i, hi, hiw⟩ := (mem_support_iff_exists_getVert P' ⟨w, hwS⟩).mp hwP
        refine ⟨⟨path[i + 1]'(by rw [hpath.1]; omega), hpath.2.2.1 _ (List.getElem_mem _)⟩,
          Subtype.ext ?_⟩
        change twoPathEmbNat hm path hx hpat σ φ (path[i + 1]'(by rw [hpath.1]; omega)) = w.1
        rw [hemb_int i (by omega), hiw]
  -- Show `∀ a b, S'.Adj a b → S.Adj a b`.
  have hadj_le : ∀ a b, S'.Adj a b → S.Adj a b := by
    intro a b hadj'
    rw [hS'_val] at hadj'
    rcases hadj' with ⟨v₁, v₂, hv_adj, rfl, rfl⟩
    by_cases h1 : v₁.1 ∈ twoPathInterior m path <;> by_cases h2 : v₂.1 ∈ twoPathInterior m path
    · obtain ⟨i₁, hi₁, hv₁⟩ := (mem_twoPathInterior_iff hpath v₁.1).mp h1
      obtain ⟨i₂, hi₂, hv₂⟩ := (mem_twoPathInterior_iff hpath v₂.1).mp h2
      have hnbrs := neighborFinset_interior hpath i₁ hi₁
      have hv2_in : v₂ ∈ T.induced.neighborFinset
          ⟨path[i₁ + 1]'(by rw [hpath.1]; omega), hpath.2.2.1 _ (List.getElem_mem _)⟩ := by
        rw [SimpleGraph.mem_neighborFinset]
        change T.toSimpleGraph.Adj (path[i₁ + 1]'(by rw [hpath.1]; omega)) v₂.1
        rw [hv₁]; exact hv_adj
      rw [hnbrs, Finset.mem_insert, Finset.mem_singleton] at hv2_in
      have he1 : twoPathEmbHom (k := k) hm hpath hx hpat σ φ v₁ = (P'.getVert i₁).1 := by
        apply Subtype.ext
        change twoPathEmbNat hm path hx hpat σ φ v₁.1 = _
        rw [← hv₁]; exact hemb_int i₁ hi₁
      have he2 : twoPathEmbHom (k := k) hm hpath hx hpat σ φ v₂ = (P'.getVert i₂).1 := by
        apply Subtype.ext
        change twoPathEmbNat hm path hx hpat σ φ v₂.1 = _
        rw [← hv₂]; exact hemb_int i₂ hi₂
      rw [he1, he2]
      rcases hv2_in with h | h
      · have hrel : i₂ + 1 = i₁ := hpath.2.1.getElem_inj_iff.mp (hv₂.trans (congrArg Subtype.val h))
        have hs := walk_adj_getVert_succ P' (i := i₂) (by omega)
        rw [hrel] at hs; exact hs.symm
      · have hrel : i₂ = i₁ + 1 := by
          have := hpath.2.1.getElem_inj_iff.mp (hv₂.trans (congrArg Subtype.val h)); omega
        rw [hrel]; exact walk_adj_getVert_succ P' (i := i₁) (by omega)
    · have hq := adj_vFixed_interior_iff hpath v₂.2 h2 h1 hv_adj.symm
      have he2 : (twoPathEmbHom (k := k) hm hpath hx hpat σ φ v₂).1 = 4 * v₂.1 := by
        change twoPathEmbNat hm path hx hpat σ φ v₂.1 = 4 * v₂.1
        simp only [twoPathEmbNat_def]; simp [h2]
      rcases hq with ⟨hv2q, hv1p⟩ | ⟨hv2q, hv1p⟩
      · have he1 : twoPathEmbHom (k := k) hm hpath hx hpat σ φ v₁ = ⟨4 * u0.1 + 2, hw0⟩ := by
          apply Subtype.ext
          change twoPathEmbNat hm path hx hpat σ φ v₁.1 = _
          rw [hv1p, hemb_int 0 (by omega)]; simp
        rw [he1]
        have he2' : twoPathEmbHom (k := k) hm hpath hx hpat σ φ v₂ =
            ⟨4 * path.getD 0 0, hq0V⟩ := Subtype.ext (by rw [he2, hv2q])
        rw [he2']; exact hq0Adj.symm
      · have he1 : twoPathEmbHom (k := k) hm hpath hx hpat σ φ v₁ = ⟨4 * uL.1 + 1, hwL⟩ := by
          apply Subtype.ext
          change twoPathEmbNat hm path hx hpat σ φ v₁.1 = _
          rw [hv1p, hemb_int (twoPathLen m) (by omega), ← hP'len, SimpleGraph.Walk.getVert_length]
        rw [he1]
        have he2' : twoPathEmbHom (k := k) hm hpath hx hpat σ φ v₂ =
            ⟨4 * path.getD (twoPathLen m + 2) 0, hqLV⟩ := Subtype.ext (by rw [he2, hv2q])
        rw [he2']; exact hqLAdj.symm
    · have hq := adj_vFixed_interior_iff hpath v₁.2 h1 h2 hv_adj
      have he1 : (twoPathEmbHom (k := k) hm hpath hx hpat σ φ v₁).1 = 4 * v₁.1 := by
        change twoPathEmbNat hm path hx hpat σ φ v₁.1 = 4 * v₁.1
        simp only [twoPathEmbNat_def]; simp [h1]
      rcases hq with ⟨hv1q, hv2p⟩ | ⟨hv1q, hv2p⟩
      · have he2 : twoPathEmbHom (k := k) hm hpath hx hpat σ φ v₂ = ⟨4 * u0.1 + 2, hw0⟩ := by
          apply Subtype.ext
          change twoPathEmbNat hm path hx hpat σ φ v₂.1 = _
          rw [hv2p, hemb_int 0 (by omega)]; simp
        rw [he2]
        have he1' : twoPathEmbHom (k := k) hm hpath hx hpat σ φ v₁ =
            ⟨4 * path.getD 0 0, hq0V⟩ := Subtype.ext (by rw [he1, hv1q])
        rw [he1']; exact hq0Adj
      · have he2 : twoPathEmbHom (k := k) hm hpath hx hpat σ φ v₂ = ⟨4 * uL.1 + 1, hwL⟩ := by
          apply Subtype.ext
          change twoPathEmbNat hm path hx hpat σ φ v₂.1 = _
          rw [hv2p, hemb_int (twoPathLen m) (by omega), ← hP'len, SimpleGraph.Walk.getVert_length]
        rw [he2]
        have he1' : twoPathEmbHom (k := k) hm hpath hx hpat σ φ v₁ =
            ⟨4 * path.getD (twoPathLen m + 2) 0, hqLV⟩ := Subtype.ext (by rw [he1, hv1q])
        rw [he1']; exact hqLAdj
    · obtain ⟨h1H, h2H, hSadj⟩ := hvFixed_adj_S v₁ v₂ h1 h2 hv_adj
      have he1 : twoPathEmbHom (k := k) hm hpath hx hpat σ φ v₁ = ⟨4 * v₁.1, h1H⟩ := by
        apply Subtype.ext
        change twoPathEmbNat hm path hx hpat σ φ v₁.1 = 4 * v₁.1
        simp only [twoPathEmbNat_def]; simp [h1]
      have he2 : twoPathEmbHom (k := k) hm hpath hx hpat σ φ v₂ = ⟨4 * v₂.1, h2H⟩ := by
        apply Subtype.ext
        change twoPathEmbNat hm path hx hpat σ φ v₂.1 = 4 * v₂.1
        simp only [twoPathEmbNat_def]; simp [h2]
      rw [he1, he2]; exact hSadj
  -- Since `S'.verts = S.verts`, `S'.Adj ≤ S.Adj`, and both `S'.coe` and `S.coe` are isomorphic to
  -- `T.induced`, their degree sums are equal, forcing `S'.Adj = S.Adj` and hence `S' = S`!
  obtain ⟨e'⟩ := (twoPathForwardMap (k := k) hm hpath hx hpat ⟨σ, φ⟩).2.1
  exact subgraph_eq_of_le_of_iso hverts_eq hadj_le e' e

/-- **Exact Rainbow-Subgraph Bijection**: the number of rainbow copies of `T` in `twoPathHost`
equals `∑ σ : SingleCycle m, colEmbCount (Q ♯ ρ_σ) Gc`. -/
theorem twoPathHost_rainbow_card_eq {k m : ℕ} (hm : 4 ≤ m) {T : Graph} (hT : T.induced.IsTree)
    {path : List ℕ} (hpath : IsDeg2Path T path (twoPathLen m))
    {x : CpHomInstance} (hx : x.IsValidSurjective) (hpat : x.pattern = splitTorusGraph m) :
    Nat.card {S : (twoPathHost (((k, m), (T, path)), x)).2.toGraph.induced.Subgraph //
      Nonempty (S.coe ≃g T.induced) ∧ (twoPathHost (((k, m), (T, path)), x)).2.IsRainbow S} =
    have : NeZero (m * m) := ⟨by nlinarith⟩
    ∑ σ : SingleCycle m,
      colEmbCount (canonicalCol (splitTorusGraph m).induced (torusFracture m hm σ))
        (hpat ▸ (x.toQColoured hx) :
          QColouredGraph (splitTorusGraph m).induced {w // w ∈ x.host.vertices}) := by
  classical
  have : NeZero (m * m) := ⟨by nlinarith⟩
  have hfin : ∀ σ : SingleCycle m,
      Finite (ColEmb (canonicalCol (splitTorusGraph m).induced (torusFracture m hm σ))
        (hpat ▸ (x.toQColoured hx) :
          QColouredGraph (splitTorusGraph m).induced {w // w ∈ x.host.vertices})) := fun σ =>
    Finite.of_injective
      (fun φ => (φ.toHom :
        FractureVert (splitTorusGraph m).induced (torusFracture m hm σ) →
          {w // w ∈ x.host.vertices}))
      (fun φ₁ φ₂ h => by ext v; exact congrArg Subtype.val (congrFun h v))
  let _ : ∀ σ : SingleCycle m,
      Fintype (ColEmb (canonicalCol (splitTorusGraph m).induced (torusFracture m hm σ))
        (hpat ▸ (x.toQColoured hx) :
          QColouredGraph (splitTorusGraph m).induced {w // w ∈ x.host.vertices})) :=
    fun σ => @Fintype.ofFinite _ (hfin σ)
  have hbij : Function.Bijective (twoPathForwardMap (k := k) hm hpath hx hpat) :=
    ⟨twoPathForwardMap_injective (k := k) hm hpath hx hpat,
     twoPathForwardMap_surjective (k := k) hm hT hpath hx hpat⟩
  have hcard := Nat.card_congr (Equiv.ofBijective _ hbij).symm
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [colEmbCount_def, Nat.card_eq_fintype_card]

/-- **Lemma `lem:TreeHardnessCaseH` (Unbounded `2`-Paths Case)** (`arXiv:2301.01696`,
Section 4.1, `main.tex:1270–1280`):
If `𝒯` is a recursively enumerable class of trees that does not have bounded `2`-path lengths,
then `ParitySub 𝒯` is `⊕W[1]`-hard (unconditionally under standard Lean axioms). -/
theorem lem_TreeHardnessCaseH_unboundedTwoPaths {𝒯 : Set Graph}
    (hRE : IsRecursivelyEnumerable 𝒯)
    (hTree : ∀ T ∈ 𝒯, T.induced.IsTree)
    (hUnb : ¬HasBoundedTwoPaths 𝒯) :
    ParityW1Hard (encSubInstanceOn 𝒯) (paramSub 𝒯) (ParitySub 𝒯) := by
  classical
  -- Step 1: For every `k ≥ 2`, some `T ∈ 𝒯` has `(findDeg2Path (k, T)).isSome = true`.
  have hex : ∀ k ≥ 2, ∃ T ∈ 𝒯, (findDeg2Path (k, T)).isSome = true := by
    intro k _
    by_contra hnone
    push Not at hnone
    apply hUnb
    refine ⟨twoPathLen (torusSide k) + 3, by omega, fun T hT u v a p hp => ?_⟩
    by_contra hgt
    have ha : twoPathLen (torusSide k) + 4 ≤ a := by omega
    obtain ⟨path, hpath⟩ := exists_isDeg2Path_of_isTwoPath p hp ha
    have hsome := findDeg2Path_complete hpath
    exact hnone T hT hsome
  -- Step 2: Apply `re_find_computable` to obtain a computable family `k ↦ (T_k, path_k)`.
  obtain ⟨fam0, hfam0_comp, hfam0_spec⟩ :=
    re_find_computable (Gad := List ℕ) hRE isComputable_findDeg2Path hex
  -- Package as `fam : ℕ → TwoPathFam` sending `k ↦ ((k, torusSide k), fam0 k)`.
  let fam : ℕ → TwoPathFam := fun k => ((k, torusSide k), fam0 k)
  have hfam_comp : IsComputable fam encUnary encTwoPathFam := by
    have hid : IsComputable (fun k : ℕ => k) encUnary encUnary :=
      ComputableInPolyTime.id'.isComputable
    have hside : IsComputable torusSide encUnary encUnary :=
      computableInPolyTime_torusSide.isComputable
    have hpair1 : IsComputable (fun k : ℕ => (k, torusSide k)) encUnary
        (encPair encUnary encUnary) := hid.prod hside
    change IsComputable fam encUnary
      (encPair (encPair encUnary encUnary) (encPair encGraph (encList encNat)))
    exact hpair1.prod hfam0_comp
  -- Grid-minor certificate extractor `cert : TwoPathFam → GridMinorCert`.
  let cert : TwoPathFam → GridMinorCert := fun w => splitTorusCert w.1.1 w.1.2
  have hcert_poly : ComputableInPolyTime cert encTwoPathFam encGridMinorCert :=
    computableInPolyTime_splitTorusCert.comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary)
        (encPair encGraph (encList encNat)))
  have hcert_valid : ∀ k ≥ 2,
      (cert (fam k)).IsValid ∧ (cert (fam k)).k = k ∧
      NoIsolated (cert (fam k)).pattern.induced := by
    intro k hk
    have hm4 : 4 ≤ torusSide k := four_le_torusSide k
    have hkm : k + 1 ≤ torusSide k := succ_le_torusSide k
    exact ⟨splitTorusCert_valid hk hm4 hkm, rfl, splitTorusGraph_noIsolated hm4⟩
  -- Fracture weight function `aAt k ρ = 1` iff `ρ = torusFracture (torusSide k) _ σ` for some `σ`.
  let aAt (k : ℕ) (ρ : Fracture (cert (fam k)).pattern.induced) : ℕ :=
    if ∃ σ : SingleCycle (torusSide k),
        torusFracture (torusSide k) (four_le_torusSide k) σ = ρ then 1 else 0
  have hodd : ∀ k ≥ 2,
      Odd (∑ ρ : Fracture (cert (fam k)).pattern.induced,
        if ∀ v, ρ.numBlocks v ≤ 2 then aAt k ρ else 0) := by
    intro k _
    have hm4 := four_le_torusSide k
    have : NeZero (torusSide k * torusSide k) := ⟨by nlinarith⟩
    have hsum : (∑ ρ : Fracture (splitTorusGraph (torusSide k)).induced,
        if ∀ v, ρ.numBlocks v ≤ 2 then aAt k ρ else 0) =
        Fintype.card (SingleCycle (torusSide k)) := by
      have hfilt : (∑ ρ : Fracture (splitTorusGraph (torusSide k)).induced,
          if ∀ v, ρ.numBlocks v ≤ 2 then aAt k ρ else 0) =
          (Finset.univ.filter fun ρ : Fracture (splitTorusGraph (torusSide k)).induced =>
            ∃ σ : SingleCycle (torusSide k), torusFracture (torusSide k) hm4 σ = ρ).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        by_cases hexσ : ∃ σ : SingleCycle (torusSide k), torusFracture (torusSide k) hm4 σ = ρ
        · rcases hexσ with ⟨σ, rfl⟩
          have h2 : ∀ v, (torusFracture (torusSide k) hm4 σ).numBlocks v ≤ 2 :=
            torusFracture_numBlocks_le_two hm4 σ
          simp [aAt, h2]
        · simp [aAt, hexσ]
      rw [hfilt]
      refine Finset.card_bij (fun ρ hρ => (Finset.mem_filter.mp hρ).2.choose)
        (fun _ _ => Finset.mem_univ _)
        (fun ρ₁ hρ₁ ρ₂ hρ₂ heq => by
          have h1 := (Finset.mem_filter.mp hρ₁).2.choose_spec
          have h2 := (Finset.mem_filter.mp hρ₂).2.choose_spec
          rw [← h1, ← h2, heq])
        (fun σ _ => by
          have hin : torusFracture (torusSide k) hm4 σ ∈ Finset.univ.filter
              (fun ρ => ∃ σ' : SingleCycle (torusSide k), torusFracture (torusSide k) hm4 σ' = ρ) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨σ, rfl⟩⟩
          exact ⟨torusFracture (torusSide k) hm4 σ, hin,
            torusFracture_injective hm4 (Finset.mem_filter.mp hin).2.choose_spec⟩)
    change Odd (∑ ρ : Fracture (splitTorusGraph (torusSide k)).induced,
      if ∀ v, ρ.numBlocks v ≤ 2 then aAt k ρ else 0)
    rw [hsum]
    exact odd_card_singleCycle (two_le_clog_torusSide k)
  -- Apply `parityW1Hard_paritySub_of_computableOddLinComb` with `padMode := none`.
  refine parityW1Hard_paritySub_of_computableOddLinComb decTwoPathFam hfam_comp cert hcert_poly
    hcert_valid aAt hodd none twoPathHost computableInPolyTime_twoPathHost
    twoPathBoundC computableInPolyTime_twoPathBoundC
    (fun k hk _ => (hfam0_spec k hk).1)
    (fun _ _ _ => le_rfl)
    (fun k hk x hx hpat => ?_)
  have hm4 := four_le_torusSide k
  have : NeZero (torusSide k * torusSide k) := ⟨by nlinarith⟩
  have hT_mem : (fam0 k).1 ∈ 𝒯 := (hfam0_spec k hk).1
  have hT_tree : (fam0 k).1.induced.IsTree := hTree _ hT_mem
  have hpath : IsDeg2Path (fam0 k).1 (fam0 k).2 (twoPathLen (torusSide k)) :=
    findDeg2Path_sound (hfam0_spec k hk).2
  refine ⟨twoPathHost_isColorDisjoint (w := fam k) hm4 x,
    twoPathHost_numColors_le (fam k) x, ?_⟩
  have hpat' : x.pattern = splitTorusGraph (torusSide k) := hpat
  change Odd (Nat.card {S : (twoPathHost (fam k, x)).2.toGraph.induced.Subgraph //
      Nonempty (S.coe ≃g (fam0 k).1.induced) ∧ (twoPathHost (fam k, x)).2.IsRainbow S}) ↔
    Odd (∑ ρ : Fracture (splitTorusGraph (torusSide k)).induced,
      if ∀ v, ρ.numBlocks v ≤ 2 then
        aAt k ρ * colEmbCount (canonicalCol (splitTorusGraph (torusSide k)).induced ρ)
          (hpat' ▸ (x.toQColoured hx) :
            QColouredGraph (splitTorusGraph (torusSide k)).induced {v // v ∈ x.host.vertices})
      else 0)
  rw [twoPathHost_rainbow_card_eq (k := k) hm4 hT_tree hpath hx hpat']
  -- Match `∑ σ, colEmbCount (ρ_σ)` with `∑ ρ, if numBlocks ≤ 2 then aAt k ρ * colEmbCount ρ else
  -- 0`.
  have hsum_match :
      (∑ σ : SingleCycle (torusSide k),
        colEmbCount (canonicalCol (splitTorusGraph (torusSide k)).induced
          (torusFracture (torusSide k) hm4 σ))
          (hpat' ▸ (x.toQColoured hx) :
            QColouredGraph (splitTorusGraph (torusSide k)).induced {v // v ∈ x.host.vertices})) =
      ∑ ρ : Fracture (splitTorusGraph (torusSide k)).induced,
        if ∀ v, ρ.numBlocks v ≤ 2 then
          aAt k ρ * colEmbCount (canonicalCol (splitTorusGraph (torusSide k)).induced ρ)
            (hpat' ▸ (x.toQColoured hx) :
              QColouredGraph (splitTorusGraph (torusSide k)).induced {v // v ∈ x.host.vertices})
        else 0 := by
    let S_img : Finset (Fracture (splitTorusGraph (torusSide k)).induced) :=
      Finset.univ.filter fun ρ =>
        ∃ σ : SingleCycle (torusSide k), torusFracture (torusSide k) hm4 σ = ρ
    have hsplit_sum :
        (∑ ρ : Fracture (splitTorusGraph (torusSide k)).induced,
          if ∀ v, ρ.numBlocks v ≤ 2 then
            aAt k ρ * colEmbCount (canonicalCol (splitTorusGraph (torusSide k)).induced ρ)
              (hpat' ▸ (x.toQColoured hx) :
                QColouredGraph (splitTorusGraph (torusSide k)).induced {v // v ∈ x.host.vertices})
          else 0) =
        ∑ ρ ∈ S_img,
          colEmbCount (canonicalCol (splitTorusGraph (torusSide k)).induced ρ)
            (hpat' ▸ (x.toQColoured hx) :
              QColouredGraph (splitTorusGraph (torusSide k)).induced {v // v ∈ x.host.vertices})
                := by
      rw [← Finset.sum_subset (Finset.subset_univ S_img)]
      · refine Finset.sum_congr rfl fun ρ hρ => ?_
        obtain ⟨σ, rfl⟩ := (Finset.mem_filter.mp hρ).2
        have h2 := torusFracture_numBlocks_le_two hm4 σ
        simp [aAt, h2]
      · intro ρ _ hnot
        have hno : ¬∃ σ : SingleCycle (torusSide k), torusFracture (torusSide k) hm4 σ = ρ := by
          intro h; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [aAt, hno]
    rw [hsplit_sum]
    refine Finset.sum_bij (fun σ _ => torusFracture (torusSide k) hm4 σ)
      (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨σ, rfl⟩⟩)
      (fun _ _ _ _ h => torusFracture_injective hm4 h)
      (fun ρ hρ => by
        obtain ⟨σ, rfl⟩ := (Finset.mem_filter.mp hρ).2
        exact ⟨σ, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hsum_match]

end MainTwoPathHardness

end Papers.arxiv_2301_01696
