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

public import Papers.arxiv_2301_01696.TreeCaseH2PathDef
import Papers.arxiv_2301_01696.TreeCaseH2PathDefAPI

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.1 (Unbounded `2`-Paths): Eulerian Trail and Structural Host Helpers

This module establishes the directed-torus Eulerian trail bijection (`eulerArc`, `eulerFracVert`,
`eulerFracVert_bijective`, `eulerFracVert_adj_and_arc`, `card_torusState_domain`) and the
structural lemmas on `validArcInsts` and `twoPathInterior` used by `TreeCaseH2PathFwd` and
`TreeCaseH2Path`.
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Directed Torus Eulerian Trail Helpers -/

section EulerTrail

private theorem incOtherVert_incidentEdgeOfAdj' {V : Type*} {Q : SimpleGraph V} {u w : V}
    (h : Q.Adj u w) : (incOtherVert (incidentEdgeOfAdj h)).1 = w := by
  have hs : s(u, (incOtherVert (incidentEdgeOfAdj h)).1) = s(u, w) :=
    Sym2.other_spec (incidentEdgeOfAdj h).2
  rcases Sym2.eq_iff.mp hs with ⟨_, heq⟩ | ⟨huw, _⟩
  · exact heq
  · exact (h.ne huw).elim

/-- Given a finite permutation `π` that is a single cycle (`IsSingleCycle π`), iterating `π` from
any starting element `a₀` gives a bijection `Fin (Fintype.card α) → α`. -/
theorem isSingleCycle_iterate_bijective {α : Type*} [Fintype α]
    {π : Equiv.Perm α} (hπ : IsSingleCycle π) (a₀ : α) :
    Function.Bijective (fun r : Fin (Fintype.card α) => (π^[r.1]) a₀) := by
  classical
  have hsurj : Function.Surjective (fun r : Fin (Fintype.card α) => (π^[r.1]) a₀) := by
    intro b
    have hex : ∃ n : ℕ, (π^[n]) a₀ = b := hπ a₀ b
    set n₀ := Nat.find hex
    have hn₀ : (π^[n₀]) a₀ = b := Nat.find_spec hex
    have hn₀_lt : n₀ < Fintype.card α := by
      by_contra hge
      push Not at hge
      have hne : Fintype.card α < n₀ + 1 := by omega
      obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (f := fun t : Fin (n₀ + 1) => (π^[t.1]) a₀) (by simpa using hne)
      wlog hlt : i.1 < j.1 generalizing i j
      · exact this j i hij.symm heq.symm (by omega)
      have hinj : Function.Injective (π^[i.1]) := π.injective.iterate i.1
      have hcyc : (π^[j.1 - i.1]) a₀ = a₀ := by
        apply hinj
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt)]
        exact heq.symm
      have hsmall : (π^[n₀ - (j.1 - i.1)]) a₀ = b := by
        have hsum : (n₀ - (j.1 - i.1)) + (j.1 - i.1) = n₀ := by omega
        calc (π^[n₀ - (j.1 - i.1)]) a₀
            = (π^[n₀ - (j.1 - i.1)]) ((π^[j.1 - i.1]) a₀) := by rw [hcyc]
          _ = (π^[n₀]) a₀ := by rw [← Function.iterate_add_apply, hsum]
          _ = b := hn₀
      exact Nat.find_min hex (by omega) hsmall
    exact ⟨⟨n₀, hn₀_lt⟩, hn₀⟩
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, Fintype.card_fin _⟩

/-- For a single-cycle permutation `π` on a finite type `α`, `π^[Fintype.card α] a₀ = a₀`. -/
theorem isSingleCycle_iterate_card {α : Type*} [Fintype α]
    {π : Equiv.Perm α} (hπ : IsSingleCycle π) (a₀ : α) :
    (π^[Fintype.card α]) a₀ = a₀ := by
  have hbij := isSingleCycle_iterate_bijective hπ a₀
  obtain ⟨r, hr⟩ := hbij.2 ((π^[Fintype.card α]) a₀)
  change (π^[r.1]) a₀ = (π^[Fintype.card α]) a₀ at hr
  by_cases hr0 : r.1 = 0
  · rw [← hr, hr0]; rfl
  · exfalso
    have hinj : Function.Injective (π^[r.1]) := π.injective.iterate r.1
    have h0 : (π^[Fintype.card α - r.1]) a₀ = a₀ := by
      apply hinj
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt r.2)]
      exact hr.symm
    have hlt : Fintype.card α - r.1 < Fintype.card α := by omega
    have h0eq : (⟨Fintype.card α - r.1, hlt⟩ : Fin (Fintype.card α)) = ⟨0, by omega⟩ :=
      hbij.1 h0
    have := congrArg Fin.val h0eq
    dsimp only at this; omega

/-- The `r`-th state `(x_r, b_r) ∈ ZMod (m^2) × Bool` along the single cycle of `torusStep m σ`
starting from `(0, false)`. -/
@[expose]
def torusState (m : ℕ) (σ : SingleCycle m) (r : ℕ) : ZMod (m * m) × Bool :=
  ((torusStep m σ.1)^[r]) (0, false)

theorem torusState_succ (m : ℕ) (σ : SingleCycle m) (r : ℕ) :
    torusState m σ (r + 1) = torusStep m σ.1 (torusState m σ r) :=
  Function.iterate_succ_apply' (torusStep m σ.1) r (0, false)

theorem card_torusState_domain (m : ℕ) [NeZero (m * m)] :
    Fintype.card (ZMod (m * m) × Bool) = 2 * (m * m) := by
  rw [Fintype.card_prod, ZMod.card, Fintype.card_bool]; ring

theorem torusState_bijective {m : ℕ} (hm : 4 ≤ m) (σ : SingleCycle m) :
    Function.Bijective (fun r : Fin (2 * (m * m)) => torusState m σ r.1) := by
  have : NeZero (m * m) := ⟨by nlinarith⟩
  have hcard := card_torusState_domain m
  have hbij := isSingleCycle_iterate_bijective σ.2 (0, false)
  let e : Fin (2 * (m * m)) ≃ Fin (Fintype.card (ZMod (m * m) × Bool)) :=
    Fin.castOrderIso hcard.symm |>.toEquiv
  exact hbij.comp e.bijective

theorem torusState_period {m : ℕ} (hm : 4 ≤ m) (σ : SingleCycle m) :
    torusState m σ (2 * (m * m)) = (0, false) := by
  have : NeZero (m * m) := ⟨by nlinarith⟩
  have hcard := card_torusState_domain m
  have h := isSingleCycle_iterate_card σ.2 (0, false)
  rwa [hcard] at h

/-- Target vertex in `{0, ..., m^2 - 1}` of the directed torus arc `(x, b)`. -/
@[expose]
def torusArcTarget (m : ℕ) (p : ZMod (m * m) × Bool) : ℕ :=
  if p.2 then (p.1.val + m) % (m * m) else (p.1.val + 1) % (m * m)

theorem torusArcTarget_def (m : ℕ) (p : ZMod (m * m) × Bool) :
    torusArcTarget m p = (if p.2 then (p.1.val + m) % (m * m) else (p.1.val + 1) % (m * m)) := rfl

theorem torusState_succ_fst_val {m : ℕ} (hm : 4 ≤ m) (σ : SingleCycle m) (r : ℕ) :
    (torusState m σ (r + 1)).1.val = torusArcTarget m (torusState m σ r) := by
  have hN : 16 ≤ m * m := by nlinarith
  have : NeZero (m * m) := ⟨by omega⟩
  rw [torusState_succ]
  simp only [torusStep_apply, torusArcTarget]
  cases h : (torusState m σ r).2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : (1 : ZMod (m * m)) = ((1 : ℕ) : ZMod (m * m)) := by norm_num
    conv_lhs =>
      rw [h1, ← ZMod.natCast_zmod_val (torusState m σ r).1, ← Nat.cast_add, ZMod.val_natCast]
  · simp only [↓reduceIte]
    conv_lhs =>
      rw [← ZMod.natCast_zmod_val (torusState m σ r).1, ← Nat.cast_add, ZMod.val_natCast]

theorem torus_mod_add_m_ne_add_one {m x : ℕ} (hm : 4 ≤ m) :
    (x + m) % (m * m) ≠ (x + 1) % (m * m) := by
  have hN : 16 ≤ m * m := by nlinarith
  have : NeZero (m * m) := ⟨by omega⟩
  intro hmod
  have hZ : ((x + m : ℕ) : ZMod (m * m)) = ((x + 1 : ℕ) : ZMod (m * m)) := by
    rw [← ZMod.natCast_mod (x + m) (m * m), ← ZMod.natCast_mod (x + 1) (m * m), hmod]
  have hm1 : ((m - 1 : ℕ) : ZMod (m * m)) = 0 := by
    have : ((x + 1 + (m - 1) : ℕ) : ZMod (m * m)) = ((x + 1 : ℕ) : ZMod (m * m)) := by
      rw [show x + 1 + (m - 1) = x + m by omega]; exact hZ
    rw [Nat.cast_add] at this
    exact add_left_cancel (this.trans (add_zero _).symm)
  have hdvd : m * m ∣ m - 1 := (ZMod.natCast_eq_zero_iff (m - 1) (m * m)).mp hm1
  have hle : m * m ≤ m - 1 := Nat.le_of_dvd (by omega) hdvd
  have hle' : m * m ≤ m := by omega
  nlinarith

/-- The `r`-th directed arc (`r < 2 * m^2 + 1`) along the split-torus Eulerian trail determined by
`σ : SingleCycle m`. -/
@[expose]
def eulerArc (m : ℕ) (σ : SingleCycle m) (r : Fin (2 * (m * m) + 1)) : ℕ × ℕ :=
  if r.1 = 0 then (m * m, 1)
  else if r.1 = 2 * (m * m) then (0, m * m + 1)
  else
    let p := torusState m σ r.1
    (p.1.val, torusArcTarget m p)

theorem eulerArc_def (m : ℕ) (σ : SingleCycle m) (r : Fin (2 * (m * m) + 1)) :
    eulerArc m σ r = (
      if r.1 = 0 then (m * m, 1)
      else if r.1 = 2 * (m * m) then (0, m * m + 1)
      else
        let p := torusState m σ r.1
        (p.1.val, torusArcTarget m p)) := rfl

theorem eulerArc_mem_splitTorusArcs {m : ℕ} (hm : 4 ≤ m) (σ : SingleCycle m)
    (r : Fin (2 * (m * m) + 1)) : eulerArc m σ r ∈ splitTorusArcs m := by
  have hN : 16 ≤ m * m := by nlinarith
  have : NeZero (m * m) := ⟨by omega⟩
  rw [mem_splitTorusArcs_iff (by omega)]
  unfold eulerArc
  split_ifs with h0 hlast
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · set p := torusState m σ r.1
    have hp_lt : p.1.val < m * m := ZMod.val_lt p.1
    cases hb : p.2 with
    | true =>
      exact Or.inr (Or.inr (Or.inr ⟨hp_lt, by simp [torusArcTarget, hb]⟩))
    | false =>
      have hp_ne0 : p.1.val ≠ 0 := by
        intro hval0
        have hp_eq : p = (0, false) := Prod.ext (by
          rw [← ZMod.natCast_zmod_val p.1, hval0]; simp) hb
        have hbij := torusState_bijective hm σ
        have hr_lt : r.1 < 2 * (m * m) := by omega
        have heq : (⟨r.1, hr_lt⟩ : Fin (2 * (m * m))) = ⟨0, by omega⟩ := hbij.1 hp_eq
        exact h0 (congrArg Fin.val heq)
      have hp_pos : 1 ≤ p.1.val := Nat.pos_of_ne_zero hp_ne0
      exact Or.inr (Or.inr (Or.inl ⟨hp_pos, hp_lt, by simp [torusArcTarget, hb]⟩))

theorem eulerArc_injective {m : ℕ} (hm : 4 ≤ m) (σ : SingleCycle m) :
    Function.Injective (eulerArc m σ) := by
  have hN : 16 ≤ m * m := by nlinarith
  have : NeZero (m * m) := ⟨by omega⟩
  have hbij := torusState_bijective hm σ
  intro r₁ r₂ heq
  unfold eulerArc at heq
  split_ifs at heq with h10 h20 h2L h1L h20' h2L' h20'' h2L''
  · exact Fin.ext (by omega)
  · have := (Prod.mk.inj heq).1; omega
  · have hlt := ZMod.val_lt (torusState m σ r₂.1).1
    have := (Prod.mk.inj heq).1; omega
  · have := (Prod.mk.inj heq).1; omega
  · exact Fin.ext (by omega)
  · have h2 := (Prod.mk.inj heq).2
    have hlt : torusArcTarget m (torusState m σ r₂.1) < m * m := by
      unfold torusArcTarget; split_ifs <;> exact Nat.mod_lt _ (by omega)
    omega
  · have hlt := ZMod.val_lt (torusState m σ r₁.1).1
    have := (Prod.mk.inj heq).1; omega
  · have h2 := (Prod.mk.inj heq).2
    have hlt : torusArcTarget m (torusState m σ r₁.1) < m * m := by
      unfold torusArcTarget; split_ifs <;> exact Nat.mod_lt _ (by omega)
    omega
  · rcases Prod.mk.inj heq with ⟨hfst, hsnd⟩
    have hp1 : (torusState m σ r₁.1).1 = (torusState m σ r₂.1).1 := by
      rw [← ZMod.natCast_zmod_val (torusState m σ r₁.1).1,
        ← ZMod.natCast_zmod_val (torusState m σ r₂.1).1, hfst]
    have hp2 : (torusState m σ r₁.1).2 = (torusState m σ r₂.1).2 := by
      by_contra hne
      unfold torusArcTarget at hsnd
      rw [hfst] at hsnd
      have hne_mod := torus_mod_add_m_ne_add_one (x := (torusState m σ r₂.1).1.val) hm
      cases hb1 : (torusState m σ r₁.1).2 <;> cases hb2 : (torusState m σ r₂.1).2
      · exact hne (hb1.trans hb2.symm)
      · rw [hb1, hb2] at hsnd; simp only [Bool.false_eq_true, ↓reduceIte] at hsnd
        exact hne_mod hsnd.symm
      · rw [hb1, hb2] at hsnd; simp only [Bool.false_eq_true, ↓reduceIte] at hsnd
        exact hne_mod hsnd
      · exact hne (hb1.trans hb2.symm)
    have hst : torusState m σ r₁.1 = torusState m σ r₂.1 := Prod.ext hp1 hp2
    have hfin : (⟨r₁.1, by omega⟩ : Fin (2 * (m * m))) = ⟨r₂.1, by omega⟩ := hbij.1 hst
    exact Fin.ext (Fin.mk.inj hfin)

/-- Every arc in `splitTorusArcs m` appears as `eulerArc m σ r` for a unique `r`. -/
theorem eulerArc_surjective {m : ℕ} (hm : 4 ≤ m) (σ : SingleCycle m) :
    ∀ a ∈ splitTorusArcs m, ∃ r : Fin (2 * (m * m) + 1), eulerArc m σ r = a := by
  classical
  let f : Fin (2 * (m * m) + 1) → {a // a ∈ splitTorusArcs m} :=
    fun r => ⟨eulerArc m σ r, eulerArc_mem_splitTorusArcs hm σ r⟩
  have hinj : Function.Injective f := fun r₁ r₂ h =>
    eulerArc_injective hm σ (congrArg Subtype.val h)
  have hcard : Fintype.card {a // a ∈ splitTorusArcs m} = 2 * (m * m) + 1 := by
    have h1 : Fintype.card {a // a ∈ splitTorusArcs m} = (splitTorusArcs m).toFinset.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => List.mem_toFinset.symm)
    rw [h1, List.toFinset_card_of_nodup (splitTorusArcs_nodup hm), splitTorusArcs_length (by omega)]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by rw [Fintype.card_fin, hcard]⟩
  intro a ha
  obtain ⟨r, hr⟩ := hbij.2 ⟨a, ha⟩
  exact ⟨r, congrArg Subtype.val hr⟩

/-- The `j`-th bridge vertex (`j : Fin (2 * m^2)`) in
`fractureGraph (splitTorusGraph m).induced (torusFracture m hm σ)`. -/
@[expose]
noncomputable def eulerBridgeVert {m : ℕ} (hm : 4 ≤ m) (σ : SingleCycle m)
    (j : Fin (2 * (m * m))) :
    FractureVert (splitTorusGraph m).induced (torusFracture m hm σ) :=
  have : NeZero (m * m) := ⟨by nlinarith⟩
  let st := torusState m σ (j.1 + 1)
  let x := st.1.val
  have hx : x < m * m := ZMod.val_lt st.1
  let v : {w // w ∈ (splitTorusGraph m).vertices} := ⟨x, by simp [splitTorusGraph_def]; omega⟩
  let d : Fin 4 := if st.2 then 3 else 2
  ⟨v, Quotient.mk ((torusFracture m hm σ).rel v) (incidentEdgeOfAdj (torusNbr_adj hm hx d))⟩

theorem eulerBridgeVert_fst {m : ℕ} (hm : 4 ≤ m) (σ : SingleCycle m)
    (j : Fin (2 * (m * m))) :
    (eulerBridgeVert hm σ j).1.1 = (torusState m σ (j.1 + 1)).1.val := rfl

theorem eulerBridgeVert_injective {m : ℕ} (hm : 4 ≤ m) (σ : SingleCycle m) :
    Function.Injective (eulerBridgeVert hm σ) := by
  have hN : 16 ≤ m * m := by nlinarith
  have : NeZero (m * m) := ⟨by omega⟩
  intro j₁ j₂ heq
  have hv_eq : (torusState m σ (j₁.1 + 1)).1.val = (torusState m σ (j₂.1 + 1)).1.val :=
    congrArg (fun z => z.1.1) heq
  have hx_eq : (torusState m σ (j₁.1 + 1)).1 = (torusState m σ (j₂.1 + 1)).1 := by
    rw [← ZMod.natCast_zmod_val (torusState m σ (j₁.1 + 1)).1,
      ← ZMod.natCast_zmod_val (torusState m σ (j₂.1 + 1)).1, hv_eq]
  set x := (torusState m σ (j₁.1 + 1)).1.val
  have hx : x < m * m := ZMod.val_lt _
  have hblock_eq :
      torusBlockOfDir (σ.1 (x : ZMod (m * m)))
          (if (torusState m σ (j₁.1 + 1)).2 then 3 else 2) =
      torusBlockOfDir (σ.1 (x : ZMod (m * m)))
          (if (torusState m σ (j₂.1 + 1)).2 then 3 else 2) := by
    have hq : Quotient.mk ((torusFracture m hm σ).rel ⟨x, by simp [splitTorusGraph_def]; omega⟩)
        (incidentEdgeOfAdj (torusNbr_adj hm hx (if (torusState m σ (j₁.1 + 1)).2 then 3 else 2))) =
      Quotient.mk ((torusFracture m hm σ).rel ⟨x, by simp [splitTorusGraph_def]; omega⟩)
        (incidentEdgeOfAdj (torusNbr_adj hm hx
          (if (torusState m σ (j₂.1 + 1)).2 then 3 else 2))) := by
      have h2 := Sigma.ext_iff.mp heq
      have hcast : ∀ {v₁ v₂ : {w // w ∈ (splitTorusGraph m).vertices}}
          (hv : v₁ = v₂)
          (b₁ : Quotient ((torusFracture m hm σ).rel v₁))
          (b₂ : Quotient ((torusFracture m hm σ).rel v₂)),
          HEq b₁ b₂ →
          (∀ (d₁ d₂ : Fin 4) (hv₁ : v₁.1 < m * m) (hv₂ : v₂.1 < m * m),
            b₁ = Quotient.mk _ (incidentEdgeOfAdj (torusNbr_adj hm hv₁ d₁)) →
            b₂ = Quotient.mk _ (incidentEdgeOfAdj (torusNbr_adj hm hv₂ d₂)) →
            Quotient.mk ((torusFracture m hm σ).rel v₁)
              (incidentEdgeOfAdj (torusNbr_adj hm hv₁ d₁)) =
            Quotient.mk ((torusFracture m hm σ).rel v₁)
              (incidentEdgeOfAdj (torusNbr_adj hm hv₁ d₂))) := by
        rintro v₁ _ rfl b₁ b₂ hheq' d₁ d₂ hv₁ _ rfl rfl
        exact eq_of_heq hheq'
      exact hcast h2.1 _ _ h2.2 _ _ hx (ZMod.val_lt _) rfl rfl
    have hrel := Quotient.exact hq
    have hrel_eq : (torusFracture m hm σ).rel ⟨x, by simp [splitTorusGraph_def]; omega⟩ =
        { r := fun e₁ e₂ =>
            torusBlockOfDir (σ.1 (x : ZMod (m * m))) (torusDirOfInc hm hx e₁) =
            torusBlockOfDir (σ.1 (x : ZMod (m * m))) (torusDirOfInc hm hx e₂)
          iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ } :=
      dite_eq_left_of_eq_true (eq_true hx)
    change ((torusFracture m hm σ).rel ⟨x, by simp [splitTorusGraph_def]; omega⟩).r _ _ at hrel
    rw [hrel_eq] at hrel; dsimp only at hrel
    rwa [torusDirOfInc_eq_of_adj hm hx, torusDirOfInc_eq_of_adj hm hx] at hrel
  have hb_eq : (torusState m σ (j₁.1 + 1)).2 = (torusState m σ (j₂.1 + 1)).2 := by
    cases hb1 : (torusState m σ (j₁.1 + 1)).2 <;> cases hb2 : (torusState m σ (j₂.1 + 1)).2
    · rfl
    · rw [hb1, hb2] at hblock_eq
      simp only [Bool.false_eq_true, ↓reduceIte, torusBlockOfDir_2, torusBlockOfDir_3] at hblock_eq
      cases σ.1 (x : ZMod (m * m)) <;> simp at hblock_eq
    · rw [hb1, hb2] at hblock_eq
      simp only [Bool.false_eq_true, ↓reduceIte, torusBlockOfDir_2, torusBlockOfDir_3] at hblock_eq
      cases σ.1 (x : ZMod (m * m)) <;> simp at hblock_eq
    · rfl
  have hst_eq : torusState m σ (j₁.1 + 1) = torusState m σ (j₂.1 + 1) := Prod.ext hx_eq hb_eq
  rw [torusState_succ, torusState_succ] at hst_eq
  have hst0 : torusState m σ j₁.1 = torusState m σ j₂.1 := (torusStep m σ.1).injective hst_eq
  exact (torusState_bijective hm σ).1 hst0

/-- Start vertex `⟨m^2, block⟩` in the fractured split torus `Q ♯ ρ_σ`. -/
@[expose]
noncomputable def eulerStartVert {m : ℕ} (hm : 4 ≤ m) (σ : SingleCycle m) :
    FractureVert (splitTorusGraph m).induced (torusFracture m hm σ) :=
  let v : {w // w ∈ (splitTorusGraph m).vertices} := ⟨m * m, by simp [splitTorusGraph_def]⟩
  let u : {w // w ∈ (splitTorusGraph m).vertices} := ⟨1, by simp [splitTorusGraph_def]⟩
  have hadj : (splitTorusGraph m).induced.Adj v u := by
    rw [splitTorusGraph_adj_iff hm]; left
    exact (mem_splitTorusArcs_iff (by omega) _ _).mpr (Or.inl ⟨rfl, rfl⟩)
  ⟨v, Quotient.mk ((torusFracture m hm σ).rel v) (incidentEdgeOfAdj hadj)⟩

theorem eulerStartVert_def {m : ℕ} (hm : 4 ≤ m) (σ : SingleCycle m) :
    eulerStartVert hm σ = (
      let v : {w // w ∈ (splitTorusGraph m).vertices} := ⟨m * m, by simp [splitTorusGraph]⟩
      let u : {w // w ∈ (splitTorusGraph m).vertices} := ⟨1, by simp [splitTorusGraph]⟩
      have hadj : (splitTorusGraph m).induced.Adj v u := by
        rw [splitTorusGraph_adj_iff hm]; left
        exact (mem_splitTorusArcs_iff (by omega) _ _).mpr (Or.inl ⟨rfl, rfl⟩)
      ⟨v, Quotient.mk ((torusFracture m hm σ).rel v) (incidentEdgeOfAdj hadj)⟩) := rfl

/-- End vertex `⟨m^2 + 1, block⟩` in the fractured split torus `Q ♯ ρ_σ`. -/
@[expose]
noncomputable def eulerEndVert {m : ℕ} (hm : 4 ≤ m) (σ : SingleCycle m) :
    FractureVert (splitTorusGraph m).induced (torusFracture m hm σ) :=
  let v : {w // w ∈ (splitTorusGraph m).vertices} := ⟨m * m + 1, by simp [splitTorusGraph_def]⟩
  let u : {w // w ∈ (splitTorusGraph m).vertices} := ⟨0, by simp [splitTorusGraph_def]⟩
  have hadj : (splitTorusGraph m).induced.Adj v u := by
    rw [splitTorusGraph_adj_iff hm]; right
    exact (mem_splitTorusArcs_iff (by omega) _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  ⟨v, Quotient.mk ((torusFracture m hm σ).rel v) (incidentEdgeOfAdj hadj)⟩

theorem eulerEndVert_def {m : ℕ} (hm : 4 ≤ m) (σ : SingleCycle m) :
    eulerEndVert hm σ = (
      let v : {w // w ∈ (splitTorusGraph m).vertices} := ⟨m * m + 1, by simp [splitTorusGraph]⟩
      let u : {w // w ∈ (splitTorusGraph m).vertices} := ⟨0, by simp [splitTorusGraph]⟩
      have hadj : (splitTorusGraph m).induced.Adj v u := by
        rw [splitTorusGraph_adj_iff hm]; right
        exact (mem_splitTorusArcs_iff (by omega) _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      ⟨v, Quotient.mk ((torusFracture m hm σ).rel v) (incidentEdgeOfAdj hadj)⟩) := rfl

/-- The `r`-th fractured vertex (`0 ≤ r ≤ 2 * m^2 + 1`) along the Eulerian trail. -/
@[expose]
noncomputable def eulerFracVert {m : ℕ} (hm : 4 ≤ m) (σ : SingleCycle m)
    (r : Fin (2 * (m * m) + 2)) :
    FractureVert (splitTorusGraph m).induced (torusFracture m hm σ) :=
  if h0 : r.1 = 0 then eulerStartVert hm σ
  else if hL : r.1 = 2 * (m * m) + 1 then eulerEndVert hm σ
  else eulerBridgeVert hm σ ⟨r.1 - 1, by omega⟩

theorem eulerFracVert_def {m : ℕ} (hm : 4 ≤ m) (σ : SingleCycle m)
    (r : Fin (2 * (m * m) + 2)) :
    eulerFracVert hm σ r = (
      if h0 : r.1 = 0 then eulerStartVert hm σ
      else if hL : r.1 = 2 * (m * m) + 1 then eulerEndVert hm σ
      else eulerBridgeVert hm σ ⟨r.1 - 1, by omega⟩) := rfl

theorem eulerFracVert_bijective {m : ℕ} (hm : 4 ≤ m) (σ : SingleCycle m) :
    Function.Bijective (eulerFracVert hm σ) := by
  have hN : 16 ≤ m * m := by nlinarith
  have : NeZero (m * m) := ⟨by omega⟩
  have hinj : Function.Injective (eulerFracVert hm σ) := by
    intro r₁ r₂ heq
    unfold eulerFracVert at heq
    split_ifs at heq with h10 h20 h2L h1L h20' h2L' h20'' h2L''
    · exact Fin.ext (by omega)
    · have h1 := congrArg (fun z => z.1.1) heq; dsimp only [eulerStartVert, eulerEndVert] at h1
      omega
    · have h1 := congrArg (fun z => z.1.1) heq
      rw [eulerBridgeVert_fst] at h1
      have hlt := ZMod.val_lt (torusState m σ (r₂.1 - 1 + 1)).1
      dsimp only [eulerStartVert] at h1; omega
    · have h1 := congrArg (fun z => z.1.1) heq; dsimp only [eulerStartVert, eulerEndVert] at h1
      omega
    · exact Fin.ext (by omega)
    · have h1 := congrArg (fun z => z.1.1) heq
      rw [eulerBridgeVert_fst] at h1
      have hlt := ZMod.val_lt (torusState m σ (r₂.1 - 1 + 1)).1
      dsimp only [eulerEndVert] at h1; omega
    · have h1 := congrArg (fun z => z.1.1) heq
      rw [eulerBridgeVert_fst] at h1
      have hlt := ZMod.val_lt (torusState m σ (r₁.1 - 1 + 1)).1
      dsimp only [eulerStartVert] at h1; omega
    · have h1 := congrArg (fun z => z.1.1) heq
      rw [eulerBridgeVert_fst] at h1
      have hlt := ZMod.val_lt (torusState m σ (r₁.1 - 1 + 1)).1
      dsimp only [eulerEndVert] at h1; omega
    · have hj := eulerBridgeVert_injective hm σ heq
      have h1 := congrArg Fin.val hj; dsimp only at h1
      exact Fin.ext (by omega)
  refine ⟨hinj, ?_⟩
  intro ⟨v, b⟩
  have hv_lt : v.1 < m * m + 2 := List.mem_range.mp v.2
  by_cases hlt : v.1 < m * m
  · induction b using Quotient.inductionOn with
    | _ e =>
      set d := torusDirOfInc hm hlt e
      set bl := torusBlockOfDir (σ.1 (v.1 : ZMod (m * m))) d
      let bOut : Bool := xor bl (σ.1 (v.1 : ZMod (m * m)))
      have hblock_out :
          torusBlockOfDir (σ.1 (v.1 : ZMod (m * m))) (if bOut then 3 else 2) = bl := by
        have hbool : ∀ a s : Bool, torusBlockOfDir s (if xor a s then 3 else 2) = a := by decide
        exact hbool bl (σ.1 (v.1 : ZMod (m * m)))
      obtain ⟨j, hj⟩ := (torusState_bijective hm σ).2
        ((torusStep m σ.1).symm ((v.1 : ZMod (m * m)), bOut))
      dsimp only at hj
      refine ⟨⟨j.1 + 1, by omega⟩, ?_⟩
      have hst : torusState m σ (j.1 + 1) = ((v.1 : ZMod (m * m)), bOut) := by
        rw [torusState_succ, hj, Equiv.apply_symm_apply]
      unfold eulerFracVert
      have hne0 : ¬(j.1 + 1 = 0) := by omega
      have hneL : ¬(j.1 + 1 = 2 * (m * m) + 1) := by omega
      simp only [hne0, hneL, ↓reduceDIte]
      unfold eulerBridgeVert
      have hval : (torusState m σ (j.1 + 1 - 1 + 1)).1.val = v.1 := by
        rw [show j.1 + 1 - 1 + 1 = j.1 + 1 by omega, hst, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hv_eq : (⟨(torusState m σ (j.1 + 1 - 1 + 1)).1.val,
          by simp [splitTorusGraph_def]; have := ZMod.val_lt (torusState m σ (j.1 + 1)).1; omega⟩ :
          {w // w ∈ (splitTorusGraph m).vertices}) = v :=
        Subtype.ext hval
      refine Sigma.ext hv_eq ?_
      have haux : ∀ (v' : {w // w ∈ (splitTorusGraph m).vertices}) (hv' : v' = v)
          (hx' : v'.1 < m * m) (d' : Fin 4),
          torusBlockOfDir (σ.1 (v'.1 : ZMod (m * m))) d' = bl →
          HEq (Quotient.mk ((torusFracture m hm σ).rel v')
              (incidentEdgeOfAdj (torusNbr_adj hm hx' d')))
            (Quotient.mk ((torusFracture m hm σ).rel v) e) := by
        intro v' hv' hx' d' hbd
        subst v'
        apply heq_of_eq; apply Quotient.sound
        have hrel_eq : (torusFracture m hm σ).rel v =
            { r := fun e₁ e₂ =>
                torusBlockOfDir (σ.1 (v.1 : ZMod (m * m))) (torusDirOfInc hm hx' e₁) =
                torusBlockOfDir (σ.1 (v.1 : ZMod (m * m))) (torusDirOfInc hm hx' e₂)
              iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ } :=
          dite_eq_left_of_eq_true (eq_true hx')
        change ((torusFracture m hm σ).rel v).r _ _
        rw [hrel_eq]; dsimp only
        rw [torusDirOfInc_eq_of_adj hm hx' d']
        exact hbd
      refine haux _ hv_eq (ZMod.val_lt _) _ ?_
      dsimp only
      rw [hval]
      have hb2 : (torusState m σ (j.1 + 1 - 1 + 1)).2 = bOut := by
        rw [show j.1 + 1 - 1 + 1 = j.1 + 1 by omega, hst]
      rw [hb2]; exact hblock_out
  · by_cases hvN : v.1 = m * m
    · refine ⟨⟨0, by omega⟩, ?_⟩
      unfold eulerFracVert eulerStartVert
      simp only [↓reduceDIte]
      have hv_eq : (⟨m * m, by simp [splitTorusGraph_def]⟩ :
          {w // w ∈ (splitTorusGraph m).vertices}) = v := Subtype.ext hvN.symm
      refine Sigma.ext hv_eq ?_
      have haux : ∀ (v' : {w // w ∈ (splitTorusGraph m).vertices}) (hv' : v' = v)
          (b₁ : Quotient ((torusFracture m hm σ).rel v'))
          (b₂ : Quotient ((torusFracture m hm σ).rel v)), HEq b₁ b₂ := by
        intro v' hv' b₁ b₂
        subst v'
        apply heq_of_eq
        refine Quotient.inductionOn₂ b₁ b₂ fun e₁ e₂ => Quotient.sound ?_
        have hrel_eq : (torusFracture m hm σ).rel v =
            { r := fun _ _ => True
              iseqv := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩ } :=
          dite_eq_right_of_eq_false (eq_false hlt)
        change ((torusFracture m hm σ).rel v).r e₁ e₂
        rw [hrel_eq]; trivial
      exact haux _ hv_eq _ _
    · have hvN1 : v.1 = m * m + 1 := by omega
      refine ⟨⟨2 * (m * m) + 1, by omega⟩, ?_⟩
      unfold eulerFracVert eulerEndVert
      have hne0 : ¬(2 * (m * m) + 1 = 0) := by omega
      simp only [hne0, ↓reduceDIte]
      have hv_eq : (⟨m * m + 1, by simp [splitTorusGraph_def]⟩ :
          {w // w ∈ (splitTorusGraph m).vertices}) = v := Subtype.ext hvN1.symm
      refine Sigma.ext hv_eq ?_
      have haux : ∀ (v' : {w // w ∈ (splitTorusGraph m).vertices}) (hv' : v' = v)
          (b₁ : Quotient ((torusFracture m hm σ).rel v'))
          (b₂ : Quotient ((torusFracture m hm σ).rel v)), HEq b₁ b₂ := by
        intro v' hv' b₁ b₂
        subst v'
        apply heq_of_eq
        refine Quotient.inductionOn₂ b₁ b₂ fun e₁ e₂ => Quotient.sound ?_
        have hrel_eq : (torusFracture m hm σ).rel v =
            { r := fun _ _ => True
              iseqv := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩ } :=
          dite_eq_right_of_eq_false (eq_false hlt)
        change ((torusFracture m hm σ).rel v).r e₁ e₂
        rw [hrel_eq]; trivial
      exact haux _ hv_eq _ _

theorem eulerFracVert_adj_and_arc {m : ℕ} (hm : 4 ≤ m) (σ : SingleCycle m)
    (r : Fin (2 * (m * m) + 1)) :
    (fractureGraph (splitTorusGraph m).induced (torusFracture m hm σ)).Adj
      (eulerFracVert hm σ r.castSucc) (eulerFracVert hm σ r.succ) ∧
    ((eulerFracVert hm σ r.castSucc).1.1, (eulerFracVert hm σ r.succ).1.1) = eulerArc m σ r := by
  have hN : 16 ≤ m * m := by nlinarith
  have : NeZero (m * m) := ⟨by omega⟩
  have harc_mem := eulerArc_mem_splitTorusArcs hm σ r
  have hcol : ((eulerFracVert hm σ r.castSucc).1.1, (eulerFracVert hm σ r.succ).1.1) =
      eulerArc m σ r := by
    by_cases h0 : r.1 = 0
    · have h1 : torusState m σ 1 = (1, σ.1 1) := by
        rw [torusState_succ]; simp [torusState, torusStep_apply]
      have h1val : (1 : ZMod (m * m)).val = 1 := by
        have : (1 : ZMod (m * m)) = ((1 : ℕ) : ZMod (m * m)) := by norm_num
        rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      unfold eulerFracVert eulerArc
      simp only [Fin.val_castSucc, Fin.val_succ, h0, show ¬(0 + 1 = 0) by omega,
        show ¬(0 + 1 = 2 * (m * m) + 1) by omega, ↓reduceDIte, ↓reduceIte,
        eulerStartVert, eulerBridgeVert_fst, show 0 + 1 - 1 + 1 = 1 by omega, h1, h1val]
    · by_cases hL : r.1 = 2 * (m * m)
      · have hst := torusState_period hm σ
        unfold eulerFracVert eulerArc
        simp only [Fin.val_castSucc, Fin.val_succ, hL,
          show ¬(2 * (m * m) = 0) by omega,
          show ¬(2 * (m * m) = 2 * (m * m) + 1) by omega,
          show ¬(2 * (m * m) + 1 = 0) by omega, ↓reduceDIte, ↓reduceIte,
          eulerBridgeVert_fst, eulerEndVert]
        have hr_eq : 2 * (m * m) - 1 + 1 = 2 * (m * m) := by omega
        rw [hr_eq, hst]; simp
      · unfold eulerFracVert eulerArc
        simp only [Fin.val_castSucc, Fin.val_succ, h0, hL,
          show ¬(r.1 = 2 * (m * m) + 1) by omega, show ¬(r.1 + 1 = 0) by omega,
          show ¬(r.1 + 1 = 2 * (m * m) + 1) by omega, ↓reduceDIte, ↓reduceIte,
          eulerBridgeVert_fst]
        have hr1 : r.1 - 1 + 1 = r.1 := by omega
        have hr2 : r.1 + 1 - 1 + 1 = r.1 + 1 := by omega
        rw [hr1, hr2, torusState_succ_fst_val hm σ r.1]
  refine ⟨?_, hcol⟩
  have hadjQ : (splitTorusGraph m).induced.Adj
      (eulerFracVert hm σ r.castSucc).1 (eulerFracVert hm σ r.succ).1 := by
    rw [splitTorusGraph_adj_iff hm]; left; rw [hcol]; exact harc_mem
  refine ⟨hadjQ, ?_, ?_⟩
  · by_cases h0 : r.1 = 0
    · have hnotlt : ¬((eulerFracVert hm σ r.castSucc).1.1 < m * m) := by
        unfold eulerFracVert eulerStartVert
        simp only [Fin.val_castSucc, h0, ↓reduceDIte]; omega
      have hsub : ∀ b₁ b₂ : Quotient ((torusFracture m hm σ).rel (eulerFracVert hm σ r.castSucc).1),
          b₁ = b₂ := fun b₁ b₂ => Quotient.inductionOn₂ b₁ b₂ fun _ _ => Quotient.sound (by
        have hrel_eq : (torusFracture m hm σ).rel (eulerFracVert hm σ r.castSucc).1 =
            { r := fun _ _ => True
              iseqv := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩ } :=
          dite_eq_right_of_eq_false (eq_false hnotlt)
        change ((torusFracture m hm σ).rel _).r _ _
        rw [hrel_eq]; trivial)
      exact hsub _ _
    · have hlt : (eulerFracVert hm σ r.castSucc).1.1 < m * m := by
        unfold eulerFracVert
        simp only [Fin.val_castSucc, h0, show ¬(r.1 = 2 * (m * m) + 1) by omega, ↓reduceDIte,
          eulerBridgeVert_fst]
        exact ZMod.val_lt _
      have heq_vert : eulerFracVert hm σ r.castSucc =
          eulerBridgeVert hm σ ⟨r.1 - 1, by omega⟩ := by
        unfold eulerFracVert
        simp only [Fin.val_castSucc, h0, show ¬(r.1 = 2 * (m * m) + 1) by omega, ↓reduceDIte]
      have hdir_match : torusNbr m (eulerFracVert hm σ r.castSucc).1.1
          (if (torusState m σ r.1).2 then 3 else 2) = (eulerFracVert hm σ r.succ).1.1 := by
        have hst1 : (eulerFracVert hm σ r.castSucc).1.1 = (torusState m σ r.1).1.val := by
          rw [heq_vert, eulerBridgeVert_fst, show r.1 - 1 + 1 = r.1 by omega]
        rw [hst1]
        by_cases hL : r.1 = 2 * (m * m)
        · have hp : torusState m σ r.1 = (0, false) := by rw [hL, torusState_period hm σ]
          have hsnd : (eulerFracVert hm σ r.succ).1.1 = m * m + 1 := by
            unfold eulerFracVert; simp [hL, eulerEndVert]
          rw [hp, hsnd]; simp [torusNbr_2]
        · have hsnd : (eulerFracVert hm σ r.succ).1.1 = torusArcTarget m (torusState m σ r.1) := by
            have h2 := congrArg Prod.snd hcol
            dsimp only at h2
            rw [h2]; unfold eulerArc; simp [h0, hL]
          rw [hsnd]
          cases hb : (torusState m σ r.1).2 with
          | true => simp [torusNbr_3, torusArcTarget, hb]
          | false =>
            have hne0 : (torusState m σ r.1).1.val ≠ 0 := by
              intro hv0
              have hp0 : torusState m σ r.1 = (0, false) := Prod.ext
                (by rw [← ZMod.natCast_zmod_val (torusState m σ r.1).1, hv0]; simp) hb
              have hfin := (torusState_bijective hm σ).1
                (a₁ := ⟨r.1, by omega⟩) (a₂ := ⟨0, by omega⟩) hp0
              exact h0 (congrArg Fin.val hfin)
            simp [torusNbr_2, torusArcTarget, hb, hne0]
      have haux : ∀ (v₁ : {w // w ∈ (splitTorusGraph m).vertices})
          (hv₁ : v₁.1 < m * m) (d₁ : Fin 4) (hadj' : (splitTorusGraph m).induced.Adj v₁
            (eulerFracVert hm σ r.succ).1),
          torusNbr m v₁.1 d₁ = (eulerFracVert hm σ r.succ).1.1 →
          Quotient.mk ((torusFracture m hm σ).rel v₁)
            (incidentEdgeOfAdj (torusNbr_adj hm hv₁ d₁)) =
          Quotient.mk ((torusFracture m hm σ).rel v₁) (incidentEdgeOfAdj hadj') := by
        intro v₁ hv₁ d₁ hadj' hnb
        apply Quotient.sound
        have hrel_eq : (torusFracture m hm σ).rel v₁ =
            { r := fun e₁ e₂ =>
                torusBlockOfDir (σ.1 (v₁.1 : ZMod (m * m))) (torusDirOfInc hm hv₁ e₁) =
                torusBlockOfDir (σ.1 (v₁.1 : ZMod (m * m))) (torusDirOfInc hm hv₁ e₂)
              iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ } :=
          dite_eq_left_of_eq_true (eq_true hv₁)
        change ((torusFracture m hm σ).rel v₁).r _ _
        rw [hrel_eq]; dsimp only
        rw [torusDirOfInc_eq_of_adj hm hv₁ d₁]
        congr 1; apply torusNbr_inj hm hv₁
        rw [hnb, torusNbr_torusDirOfInc, incOtherVert_incidentEdgeOfAdj']
      have hb_eq : (eulerFracVert hm σ r.castSucc).2 =
          Quotient.mk ((torusFracture m hm σ).rel (eulerFracVert hm σ r.castSucc).1)
            (incidentEdgeOfAdj (torusNbr_adj hm hlt
              (if (torusState m σ r.1).2 then 3 else 2))) := by
        have hcast : ∀ (a b : FractureVert (splitTorusGraph m).induced (torusFracture m hm σ))
            (hab : a = b) (ha : a.1.1 < m * m) (hb' : b.1.1 < m * m) (d : Fin 4),
            b.2 = Quotient.mk ((torusFracture m hm σ).rel b.1)
              (incidentEdgeOfAdj (torusNbr_adj hm hb' d)) →
            a.2 = Quotient.mk ((torusFracture m hm σ).rel a.1)
              (incidentEdgeOfAdj (torusNbr_adj hm ha d)) := by
          rintro _ _ rfl _ _ _ h; exact h
        refine hcast _ _ heq_vert hlt (ZMod.val_lt _) (if (torusState m σ r.1).2 then 3 else 2) ?_
        unfold eulerBridgeVert
        simp only [show r.1 - 1 + 1 = r.1 by omega]
      rw [hb_eq]; exact haux _ hlt _ hadjQ hdir_match
  · by_cases hL : r.1 = 2 * (m * m)
    · have hnotlt : ¬((eulerFracVert hm σ r.succ).1.1 < m * m) := by
        unfold eulerFracVert eulerEndVert
        simp only [Fin.val_succ, hL, show ¬(2 * (m * m) + 1 = 0) by omega, ↓reduceDIte]; omega
      have hsub : ∀ b₁ b₂ : Quotient ((torusFracture m hm σ).rel (eulerFracVert hm σ r.succ).1),
          b₁ = b₂ := fun b₁ b₂ => Quotient.inductionOn₂ b₁ b₂ fun _ _ => Quotient.sound (by
        have hrel_eq : (torusFracture m hm σ).rel (eulerFracVert hm σ r.succ).1 =
            { r := fun _ _ => True
              iseqv := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩ } :=
          dite_eq_right_of_eq_false (eq_false hnotlt)
        change ((torusFracture m hm σ).rel _).r _ _
        rw [hrel_eq]; trivial)
      exact hsub _ _
    · have hlt : (eulerFracVert hm σ r.succ).1.1 < m * m := by
        unfold eulerFracVert
        simp only [Fin.val_succ, show ¬(r.1 + 1 = 0) by omega,
          show ¬(r.1 + 1 = 2 * (m * m) + 1) by omega, ↓reduceDIte, eulerBridgeVert_fst]
        exact ZMod.val_lt _
      have heq_vert : eulerFracVert hm σ r.succ = eulerBridgeVert hm σ ⟨r.1, by omega⟩ := by
        unfold eulerFracVert
        simp only [Fin.val_succ, show ¬(r.1 + 1 = 0) by omega,
          show ¬(r.1 + 1 = 2 * (m * m) + 1) by omega, ↓reduceDIte]
        rfl
      set d_in : Fin 4 := if (torusState m σ r.1).2 then 1 else 0
      set d_out : Fin 4 := if (torusState m σ (r.1 + 1)).2 then 3 else 2
      have hst_y : (eulerFracVert hm σ r.succ).1.1 = (torusState m σ (r.1 + 1)).1.val := by
        rw [heq_vert, eulerBridgeVert_fst]
      have hnb_in : torusNbr m (eulerFracVert hm σ r.succ).1.1 d_in =
          (eulerFracVert hm σ r.castSucc).1.1 := by
        rw [hst_y]
        by_cases h0 : r.1 = 0
        · have hp0 : torusState m σ r.1 = (0, false) := by rw [h0]; rfl
          have hp1 : (torusState m σ (r.1 + 1)).1.val = 1 := by
            have h1 : torusState m σ (r.1 + 1) = (1, σ.1 1) := by
              rw [h0, torusState_succ]; simp [torusState, torusStep_apply]
            rw [h1]
            have : (1 : ZMod (m * m)) = ((1 : ℕ) : ZMod (m * m)) := by norm_num
            rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          have hfst : (eulerFracVert hm σ r.castSucc).1.1 = m * m := by
            unfold eulerFracVert eulerStartVert
            simp only [Fin.val_castSucc, h0, ↓reduceDIte]
          change torusNbr m (torusState m σ (r.1 + 1)).1.val
            (if (torusState m σ r.1).2 then 1 else 0) = _
          rw [hp0, hp1, hfst]; simp [torusNbr_0]
        · have hfst : (eulerFracVert hm σ r.castSucc).1.1 = (torusState m σ r.1).1.val := by
            unfold eulerFracVert
            simp only [Fin.val_castSucc, h0, show ¬(r.1 = 2 * (m * m) + 1) by omega, ↓reduceDIte,
              eulerBridgeVert_fst, show r.1 - 1 + 1 = r.1 by omega]
          rw [hfst, torusState_succ_fst_val hm σ r.1]
          have hx_lt : (torusState m σ r.1).1.val < m * m := ZMod.val_lt _
          have hsucc_pred : ∀ s < m * m,
              (((torusState m σ r.1).1.val + s) % (m * m) + m * m - s) % (m * m) =
                (torusState m σ r.1).1.val := fun s hs => by
            by_cases hsum : (torusState m σ r.1).1.val + s < m * m
            · rw [Nat.mod_eq_of_lt hsum,
                show (torusState m σ r.1).1.val + s + m * m - s =
                  (torusState m σ r.1).1.val + m * m by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hx_lt]
            · have h1 : ((torusState m σ r.1).1.val + s) % (m * m) =
                  (torusState m σ r.1).1.val + s - m * m := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [h1,
                show (torusState m σ r.1).1.val + s - m * m + m * m - s =
                  (torusState m σ r.1).1.val by omega,
                Nat.mod_eq_of_lt hx_lt]
          dsimp only [d_in, torusArcTarget]
          cases hb : (torusState m σ r.1).2 with
          | true =>
            simp only [↓reduceIte, torusNbr_1]
            exact hsucc_pred m (by nlinarith)
          | false =>
            have hne1 : ((torusState m σ r.1).1.val + 1) % (m * m) ≠ 1 := by
              intro hmod1
              have hv0 : (torusState m σ r.1).1.val = 0 := by
                by_cases hsum : (torusState m σ r.1).1.val + 1 < m * m
                · rw [Nat.mod_eq_of_lt hsum] at hmod1; omega
                · have : (torusState m σ r.1).1.val + 1 = m * m := by omega
                  rw [this, Nat.mod_self] at hmod1; omega
              have hp0 : torusState m σ r.1 = (0, false) := Prod.ext
                (by rw [← ZMod.natCast_zmod_val (torusState m σ r.1).1, hv0]; simp) hb
              have hfin := (torusState_bijective hm σ).1
                (a₁ := ⟨r.1, by omega⟩) (a₂ := ⟨0, by omega⟩) hp0
              exact h0 (congrArg Fin.val hfin)
            simp only [Bool.false_eq_true, ↓reduceIte, torusNbr_0, hne1]
            exact hsucc_pred 1 (by omega)
      have hsame_block :
          torusBlockOfDir (σ.1 ((eulerFracVert hm σ r.succ).1.1 : ZMod (m * m))) d_out =
          torusBlockOfDir (σ.1 ((eulerFracVert hm σ r.succ).1.1 : ZMod (m * m))) d_in := by
        rw [hst_y, ZMod.natCast_zmod_val]
        have hstep_b : (torusState m σ (r.1 + 1)).2 =
            xor (torusState m σ r.1).2 (σ.1 (torusState m σ (r.1 + 1)).1) := by
          rw [torusState_succ]; rfl
        dsimp only [d_out, d_in]
        rw [hstep_b]
        cases (torusState m σ r.1).2 <;> cases σ.1 (torusState m σ (r.1 + 1)).1 <;> rfl
      have hb_eq : (eulerFracVert hm σ r.succ).2 =
          Quotient.mk ((torusFracture m hm σ).rel (eulerFracVert hm σ r.succ).1)
            (incidentEdgeOfAdj (torusNbr_adj hm hlt d_out)) := by
        have hcast : ∀ (a b : FractureVert (splitTorusGraph m).induced (torusFracture m hm σ))
            (hab : a = b) (ha : a.1.1 < m * m) (hb' : b.1.1 < m * m) (d : Fin 4),
            b.2 = Quotient.mk ((torusFracture m hm σ).rel b.1)
              (incidentEdgeOfAdj (torusNbr_adj hm hb' d)) →
            a.2 = Quotient.mk ((torusFracture m hm σ).rel a.1)
              (incidentEdgeOfAdj (torusNbr_adj hm ha d)) := by
          rintro _ _ rfl _ _ _ h; exact h
        exact hcast _ _ heq_vert hlt (ZMod.val_lt _) d_out rfl
      rw [hb_eq]
      apply Quotient.sound
      have hrel_eq : (torusFracture m hm σ).rel (eulerFracVert hm σ r.succ).1 =
          { r := fun e₁ e₂ =>
              torusBlockOfDir (σ.1 ((eulerFracVert hm σ r.succ).1.1 : ZMod (m * m)))
                (torusDirOfInc hm hlt e₁) =
              torusBlockOfDir (σ.1 ((eulerFracVert hm σ r.succ).1.1 : ZMod (m * m)))
                (torusDirOfInc hm hlt e₂)
            iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ } :=
        dite_eq_left_of_eq_true (eq_true hlt)
      change ((torusFracture m hm σ).rel _).r _ _
      rw [hrel_eq]; dsimp only
      rw [torusDirOfInc_eq_of_adj hm hlt d_out]
      have hdin_eq : torusDirOfInc hm hlt (incidentEdgeOfAdj hadjQ.symm) = d_in := by
        apply torusNbr_inj hm hlt
        rw [torusNbr_torusDirOfInc, incOtherVert_incidentEdgeOfAdj', hnb_in]
      rw [hdin_eq]; exact hsame_block

end EulerTrail

/-! ### 2. `validArcInsts` and `twoPathInterior` Structural Lemmas -/

section HostHelpers

theorem validArcInsts_nodup (m : ℕ) (x : CpHomInstance) :
    (validArcInsts m x).Nodup := by
  simp only [validArcInsts_def]
  refine List.Nodup.filter _ ?_
  have hpw := x.host.pairwise_edgeList
  have hnd1 : x.host.edgeList.Nodup := hpw.imp fun h => h.1.symm
  rw [List.nodup_append]
  refine ⟨hnd1, hnd1.map Prod.swap_injective, ?_⟩
  intro e he e' he'
  rw [List.mem_map] at he'
  rcases he' with ⟨e0, he0, rfl⟩
  intro hswap
  rcases List.mem_iff_getElem.mp he with ⟨i, hi, rfl⟩
  rcases List.mem_iff_getElem.mp he0 with ⟨j, hj, rfl⟩
  by_cases hij : i = j
  · subst hij
    have hm := x.host.of_mem_edgeList (List.getElem_mem hi)
    exact hm.2.1 (congrArg Prod.fst hswap)
  · rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hpw i j hi hj hlt).2 (by rw [hswap, Prod.swap_swap])
    · exact (List.pairwise_iff_getElem.mp hpw j i hj hi hgt).2 hswap

theorem mem_validArcInsts_iff {m : ℕ} {x : CpHomInstance} (u v : ℕ) :
    (u, v) ∈ validArcInsts m x ↔
      u ∈ x.host.vertices ∧ v ∈ x.host.vertices ∧ x.host.toSimpleGraph.Adj u v ∧
      (lookupCol x.host x.colList u, lookupCol x.host x.colList v) ∈ splitTorusArcs m := by
  simp only [validArcInsts_def]
  simp only [List.mem_filter, List.mem_append, List.mem_map, decide_eq_true_eq]
  constructor
  · rintro ⟨hmem | ⟨e, he, hsw⟩, harc⟩
    · have hm := x.host.of_mem_edgeList hmem
      exact ⟨hm.2.2.1, hm.2.2.2, ⟨hm.2.1, Or.inl hm.1⟩, harc⟩
    · have hm := x.host.of_mem_edgeList he
      have hu : u = e.2 := (Prod.mk.inj hsw).1.symm
      have hv : v = e.1 := (Prod.mk.inj hsw).2.symm
      subst hu; subst hv
      exact ⟨hm.2.2.2, hm.2.2.1, ⟨hm.2.1.symm, Or.inr hm.1⟩, harc⟩
  · rintro ⟨hu, hv, hadj, harc⟩
    refine ⟨?_, harc⟩
    have hadj' : x.host.induced.Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
    rcases x.host.exists_mem_edgeList hadj' with h | h
    · exact Or.inl h
    · exact Or.inr ⟨(v, u), h, rfl⟩

theorem lookupCol_eq_toQColoured {m : ℕ} {x : CpHomInstance}
    (hx : x.IsValidSurjective) (hpat : x.pattern = splitTorusGraph m)
    (u : {w // w ∈ x.host.vertices}) :
    lookupCol x.host x.colList u.1 =
      ((hpat ▸ (x.toQColoured hx) :
        QColouredGraph (splitTorusGraph m).induced {w // w ∈ x.host.vertices}).col u).1 := by
  have hgen : ∀ {Q₁ Q₂ : Graph} (heq : Q₁ = Q₂)
      (Gc : QColouredGraph Q₁.induced {w // w ∈ x.host.vertices}),
      ((heq ▸ Gc : QColouredGraph Q₂.induced {w // w ∈ x.host.vertices}).col u).1 =
        (Gc.col u).1 := by
    rintro Q₁ _ rfl _; rfl
  rw [hgen hpat (x.toQColoured hx)]; rfl

theorem twoPathInterior_length {T : Graph} {path : List ℕ} {m : ℕ}
    (hpath : IsDeg2Path T path (twoPathLen m)) :
    (twoPathInterior m path).length = twoPathLen m + 1 := by
  simp only [twoPathInterior_def]
  rw [List.length_take, List.length_drop, hpath.1]; omega

theorem twoPathInterior_getElem {T : Graph} {path : List ℕ} {m : ℕ}
    (hpath : IsDeg2Path T path (twoPathLen m)) (i : ℕ) (hi : i < twoPathLen m + 1) :
    (twoPathInterior m path)[i]'(by rw [twoPathInterior_length hpath]; exact hi) =
      path[i + 1]'(by rw [hpath.1]; omega) := by
  simp only [twoPathInterior_def, List.getElem_take, List.getElem_drop]
  congr 1; omega

theorem twoPathInterior_nodup {T : Graph} {path : List ℕ} {m : ℕ}
    (hpath : IsDeg2Path T path (twoPathLen m)) : (twoPathInterior m path).Nodup :=
  List.Nodup.sublist (List.take_sublist _ _) (List.Nodup.sublist (List.drop_sublist _ _) hpath.2.1)

theorem mem_twoPathInterior_iff {T : Graph} {path : List ℕ} {m : ℕ}
    (hpath : IsDeg2Path T path (twoPathLen m)) (v : ℕ) :
    v ∈ twoPathInterior m path ↔
      ∃ i : ℕ, ∃ hi : i < twoPathLen m + 1, path[i + 1]'(by rw [hpath.1]; omega) = v := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < twoPathLen m + 1 := by rw [twoPathInterior_length hpath] at hi; exact hi
    exact ⟨i, hi', (twoPathInterior_getElem hpath i hi').symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by rw [twoPathInterior_length hpath]; exact hi, twoPathInterior_getElem hpath i hi⟩

theorem q0_not_mem_twoPathInterior {T : Graph} {path : List ℕ} {m : ℕ}
    (hpath : IsDeg2Path T path (twoPathLen m)) :
    path[0]'(by rw [hpath.1]; omega) ∉ twoPathInterior m path := by
  rw [mem_twoPathInterior_iff hpath]
  rintro ⟨i, hi, heq⟩
  have := hpath.2.1.getElem_inj_iff.mp heq
  omega

theorem qL_not_mem_twoPathInterior {T : Graph} {path : List ℕ} {m : ℕ}
    (hpath : IsDeg2Path T path (twoPathLen m)) :
    path[twoPathLen m + 2]'(by rw [hpath.1]; omega) ∉ twoPathInterior m path := by
  rw [mem_twoPathInterior_iff hpath]
  rintro ⟨i, hi, heq⟩
  have := hpath.2.1.getElem_inj_iff.mp heq
  omega

/-- The unique two neighbours of an interior vertex `path[i + 1]` in `T` are `path[i]` and
`path[i + 2]`. -/
theorem neighborFinset_interior {T : Graph} {path : List ℕ} {m : ℕ}
    (hpath : IsDeg2Path T path (twoPathLen m)) (i : ℕ) (hi : i < twoPathLen m + 1) :
    let hlen := hpath.1
    let hmem := hpath.2.2.1
    let u : {w // w ∈ T.vertices} := ⟨path[i + 1]'(by omega), hmem _ (List.getElem_mem _)⟩
    T.induced.neighborFinset u =
      {⟨path[i]'(by omega), hmem _ (List.getElem_mem _)⟩,
       ⟨path[i + 2]'(by omega), hmem _ (List.getElem_mem _)⟩} := by
  classical
  rcases hpath with ⟨hlen, hnd, hmem, hadj, hdeg⟩
  set u : {w // w ∈ T.vertices} := ⟨path[i + 1]'(by omega), hmem _ (List.getElem_mem _)⟩
  have hdu : T.induced.degree u = 2 := hdeg u.1 (List.getElem_mem _) u.2
  have ha1 : T.induced.Adj u ⟨path[i]'(by omega), hmem _ (List.getElem_mem _)⟩ :=
    (hadj i (by omega)).symm
  have ha2 : T.induced.Adj u ⟨path[i + 2]'(by omega), hmem _ (List.getElem_mem _)⟩ :=
    hadj (i + 1) (by omega)
  have hne : (⟨path[i]'(by omega), hmem _ (List.getElem_mem _)⟩ : {w // w ∈ T.vertices}) ≠
      ⟨path[i + 2]'(by omega), hmem _ (List.getElem_mem _)⟩ := fun h => by
    have := hnd.getElem_inj_iff.mp (congrArg Subtype.val h); omega
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [SimpleGraph.mem_neighborFinset]
    rcases hz with rfl | rfl <;> assumption
  · rw [SimpleGraph.card_neighborFinset_eq_degree, hdu, Finset.card_pair hne]

/-- Every vertex of `T` outside `twoPathInterior m path` has a neighbour outside
`twoPathInterior m path`. -/
theorem exists_eInt_of_vFixed {T : Graph} (hT : T.induced.IsTree)
    {path : List ℕ} {m : ℕ} (hpath : IsDeg2Path T path (twoPathLen m))
    {v : ℕ} (hvT : v ∈ T.vertices) (hvNot : v ∉ twoPathInterior m path) :
    ∃ w ∈ T.vertices, w ∉ twoPathInterior m path ∧ T.toSimpleGraph.Adj v w := by
  classical
  set L := twoPathLen m
  have hL : 1 ≤ L := by unfold L; simp only [twoPathLen_def, twoPathSubdivLen_def]; nlinarith
  rcases hpath with ⟨hlen, hnd, hmem, hadj, hdeg⟩
  have hdeg_pos : 0 < T.induced.degree ⟨v, hvT⟩ := by
    have hq0 : path[0]'(by omega) ∈ T.vertices := hmem _ (List.getElem_mem _)
    have hq1 : path[1]'(by omega) ∈ T.vertices := hmem _ (List.getElem_mem _)
    have hne : (⟨path[0]'(by omega), hq0⟩ : {w // w ∈ T.vertices}) ≠
        ⟨path[1]'(by omega), hq1⟩ := fun h => by
      have := hnd.getElem_inj_iff.mp (congrArg Subtype.val h); omega
    have hreach : ∃ u : {w // w ∈ T.vertices}, u ≠ ⟨v, hvT⟩ := by
      by_cases hv0 : (⟨v, hvT⟩ : {w // w ∈ T.vertices}) = ⟨path[0]'(by omega), hq0⟩
      · exact ⟨⟨path[1]'(by omega), hq1⟩, fun h => hne (hv0.symm.trans h.symm)⟩
      · exact ⟨⟨path[0]'(by omega), hq0⟩, fun h => hv0 h.symm⟩
    obtain ⟨u, hu⟩ := hreach
    obtain ⟨w⟩ := hT.1 ⟨v, hvT⟩ u
    cases w with
    | nil => exact absurd rfl hu
    | @cons _ b _ hvb _ =>
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨b, (SimpleGraph.mem_neighborFinset ..).mpr hvb⟩
  by_contra hnbr
  push Not at hnbr
  have honly : ∀ u : {w // w ∈ T.vertices}, T.induced.Adj ⟨v, hvT⟩ u →
      (v = path[0]'(by omega) ∧ u.1 = path[1]'(by omega)) ∨
      (v = path[L + 2]'(by omega) ∧ u.1 = path[L + 1]'(by omega)) := by
    intro u hu
    have hu_int : u.1 ∈ twoPathInterior m path := by
      by_contra hni; exact hnbr u.1 u.2 hni hu
    obtain ⟨j, hj, hju⟩ := (mem_twoPathInterior_iff ⟨hlen, hnd, hmem, hadj, hdeg⟩ u.1).mp hu_int
    have hnbrs := neighborFinset_interior ⟨hlen, hnd, hmem, hadj, hdeg⟩ j hj
    have hv_in : (⟨v, hvT⟩ : {w // w ∈ T.vertices}) ∈ T.induced.neighborFinset
        ⟨path[j + 1]'(by omega), hmem _ (List.getElem_mem _)⟩ := by
      rw [SimpleGraph.mem_neighborFinset]
      change T.toSimpleGraph.Adj path[j + 1] v
      rw [hju]; exact hu.symm
    rw [hnbrs, Finset.mem_insert, Finset.mem_singleton] at hv_in
    rcases hv_in with h | h
    · have hveq : v = path[j]'(by omega) := congrArg Subtype.val h
      by_cases hj0 : j = 0
      · subst hj0; exact Or.inl ⟨hveq, hju.symm⟩
      · exfalso; apply hvNot
        refine (mem_twoPathInterior_iff ⟨hlen, hnd, hmem, hadj, hdeg⟩ v).mpr ⟨j - 1, by omega, ?_⟩
        exact Eq.trans (by congr 1; omega : path[j - 1 + 1]'(by omega) = path[j]'(by omega))
          hveq.symm
    · have hveq : v = path[j + 2]'(by omega) := congrArg Subtype.val h
      by_cases hjL : j = L
      · subst hjL; exact Or.inr ⟨hveq, hju.symm⟩
      · exfalso; apply hvNot
        exact (mem_twoPathInterior_iff ⟨hlen, hnd, hmem, hadj, hdeg⟩ v).mpr
          ⟨j + 1, by omega, hveq.symm⟩
  obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp
    (by rwa [SimpleGraph.card_neighborFinset_eq_degree] :
      0 < (T.induced.neighborFinset ⟨v, hvT⟩).card)
  rw [SimpleGraph.mem_neighborFinset] at hu₁
  have h1 := honly u₁ hu₁
  have hv_in_path : v ∈ path := by
    rcases h1 with ⟨hv0, _⟩ | ⟨hvL, _⟩
    · rw [hv0]; exact List.getElem_mem _
    · rw [hvL]; exact List.getElem_mem _
  have hdv : T.induced.degree ⟨v, hvT⟩ = 2 := hdeg v hv_in_path hvT
  have hsub : (T.induced.neighborFinset ⟨v, hvT⟩ \ {u₁}).Nonempty := by
    rw [← Finset.card_pos]
    have hcard : (T.induced.neighborFinset ⟨v, hvT⟩).card = 2 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdv
    have := Finset.card_sdiff_add_card_inter (T.induced.neighborFinset ⟨v, hvT⟩) {u₁}
    have hle : (T.induced.neighborFinset ⟨v, hvT⟩ ∩ {u₁}).card ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by rw [Finset.card_singleton])
    omega
  obtain ⟨u₂, hu₂⟩ := hsub
  rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hu₂
  have h2 := honly u₂ hu₂.1
  have h0_ne_L2 : path[0]'(by omega) ≠ path[L + 2]'(by omega) := fun h => by
    have := hnd.getElem_inj_iff.mp h; omega
  rcases h1 with ⟨hv0, hu11⟩ | ⟨hvL, hu1L⟩ <;> rcases h2 with ⟨hv0', hu21⟩ | ⟨hvL', hu2L⟩
  · exact hu₂.2 (Subtype.ext (hu21.trans hu11.symm))
  · exact h0_ne_L2 (hv0.symm.trans hvL')
  · exact h0_ne_L2 (hv0'.symm.trans hvL)
  · exact hu₂.2 (Subtype.ext (hu2L.trans hu1L.symm))

/-- The ONLY edges of `T` connecting `vFixed` to `twoPathInterior m path` are `{q_0, p_0}` and
`{q_L, p_L}`. -/
theorem adj_vFixed_interior_iff {T : Graph} {path : List ℕ} {m : ℕ}
    (hpath : IsDeg2Path T path (twoPathLen m))
    {v u : ℕ} (hvT : v ∈ T.vertices) (hvNot : v ∉ twoPathInterior m path)
    (huInt : u ∈ twoPathInterior m path) (hadj_vu : T.toSimpleGraph.Adj v u) :
    (v = path.getD 0 0 ∧ u = path[1]'(by rw [hpath.1]; omega)) ∨
    (v = path.getD (twoPathLen m + 2) 0 ∧ u = path[twoPathLen m + 1]'(by rw [hpath.1]; omega)) := by
  classical
  set L := twoPathLen m
  obtain ⟨j, hj, hju⟩ := (mem_twoPathInterior_iff hpath u).mp huInt
  have hnbrs := neighborFinset_interior hpath j hj
  have hj1 : j + 1 < path.length := by rw [hpath.1]; omega
  have hv_in : (⟨v, hvT⟩ : {w // w ∈ T.vertices}) ∈ T.induced.neighborFinset
      ⟨path[j + 1]'hj1, hpath.2.2.1 _ (List.getElem_mem _)⟩ := by
    rw [SimpleGraph.mem_neighborFinset]
    change T.toSimpleGraph.Adj (path[j + 1]'hj1) v
    rw [hju]; exact hadj_vu.symm
  rw [hnbrs, Finset.mem_insert, Finset.mem_singleton] at hv_in
  rcases hv_in with h | h
  · have hveq : v = path[j]'(by rw [hpath.1]; omega) := congrArg Subtype.val h
    by_cases hj0 : j = 0
    · subst hj0
      refine Or.inl ⟨?_, hju.symm⟩
      rw [hveq, List.getD_eq_getElem _ _ (by rw [hpath.1]; omega)]
    · exfalso; apply hvNot
      refine (mem_twoPathInterior_iff hpath v).mpr ⟨j - 1, by omega, ?_⟩
      exact Eq.trans
        (by congr 1; omega : path[j - 1 + 1]'(by rw [hpath.1]; omega) =
          path[j]'(by rw [hpath.1]; omega))
        hveq.symm
  · have hveq : v = path[j + 2]'(by rw [hpath.1]; omega) := congrArg Subtype.val h
    by_cases hjL : j = L
    · subst hjL
      refine Or.inr ⟨?_, hju.symm⟩
      rw [hveq, List.getD_eq_getElem _ _ (by rw [hpath.1]; omega)]
    · exfalso; apply hvNot
      exact (mem_twoPathInterior_iff hpath v).mpr ⟨j + 1, by omega, hveq.symm⟩

/-- In a tree `T`, no walk staying outside `twoPathInterior m path` connects `q_0` to `q_L`. -/
theorem not_walk_vFixed_q0_qL {T : Graph} (hT : T.induced.IsTree)
    {path : List ℕ} {m : ℕ} (hpath : IsDeg2Path T path (twoPathLen m))
    (w : T.induced.Walk
      ⟨path[0]'(by rw [hpath.1]; omega), hpath.2.2.1 _ (List.getElem_mem _)⟩
      ⟨path[twoPathLen m + 2]'(by rw [hpath.1]; omega), hpath.2.2.1 _ (List.getElem_mem _)⟩)
    (hw : ∀ z ∈ w.support, z.1 ∉ twoPathInterior m path) : False := by
  set L := twoPathLen m
  rcases hpath with ⟨hlen, hnd, hmem, hadj, hdeg⟩
  let mkV (i : ℕ) (hi : i < L + 3) : {v // v ∈ T.vertices} :=
    ⟨path[i]'(by omega), hmem _ (List.getElem_mem _)⟩
  have hbuild : ∀ (k : ℕ) (hk : k ≤ L + 2),
      ∃ p : T.induced.Walk (mkV 0 (by omega)) (mkV k (by omega)),
        p.IsPath ∧
        (∀ z ∈ p.support, ∃ j, ∃ hj : j ≤ k, z = mkV j (by omega)) ∧
        (∀ j, (hj : j ≤ k) → mkV j (by omega) ∈ p.support) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, ?_, ?_⟩
      · intro z hz; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        exact ⟨0, le_refl 0, hz⟩
      · intro j hj; have hj0 : j = 0 := by omega
        subst hj0; simp
    | succ k ih =>
      intro hk
      obtain ⟨p, hp, hsub, hsup⟩ := ih (by omega)
      have hadj_k : T.induced.Adj (mkV k (by omega)) (mkV (k + 1) (by omega)) := hadj k (by omega)
      have hnotmem : mkV (k + 1) (by omega) ∉ p.support := by
        intro hm
        obtain ⟨j, hjk, hj_eq⟩ := hsub _ hm
        have := hnd.getElem_inj_iff.mp (congrArg Subtype.val hj_eq)
        omega
      let p' : T.induced.Walk (mkV 0 (by omega)) (mkV (k + 1) (by omega)) :=
        p.concat hadj_k
      have hp' : p'.IsPath := hp.concat hnotmem hadj_k
      refine ⟨p', hp', ?_, ?_⟩
      · intro z hz
        rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · obtain ⟨j, hjk, hj_eq⟩ := hsub z hz
          exact ⟨j, by omega, hj_eq⟩
        · exact ⟨k + 1, le_refl _, rfl⟩
      · intro j hj
        rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton]
        by_cases hjk : j ≤ k
        · exact Or.inl (hsup j hjk)
        · have : j = k + 1 := by omega
          subst this; exact Or.inr rfl
  obtain ⟨p, hp, _, hsup⟩ := hbuild (L + 2) (le_refl _)
  let wp := w.toPath
  have hpeq : p = wp.1 := by
    have huniq := (SimpleGraph.isTree_iff_existsUnique_path.mp hT).2
      (mkV 0 (by omega)) (mkV (L + 2) (by omega))
    exact huniq.unique hp wp.2
  have hp1_in : mkV 1 (by omega) ∈ wp.1.support := by rw [← hpeq]; exact hsup 1 (by omega)
  have hp1_w : mkV 1 (by omega) ∈ w.support :=
    SimpleGraph.Walk.support_toPath_subset_support w hp1_in
  have hnot := hw (mkV 1 (by omega)) hp1_w
  exact hnot ((mem_twoPathInterior_iff ⟨hlen, hnd, hmem, hadj, hdeg⟩ _).mpr ⟨0, by omega, rfl⟩)

end HostHelpers

end Papers.arxiv_2301_01696
