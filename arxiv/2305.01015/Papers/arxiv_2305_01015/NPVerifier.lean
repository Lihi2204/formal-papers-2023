module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Gupta, Marc van Kreveld, Othon
   Michail, Andreas Padalkin, "Collision Detection for Modular Robots -- it is easy to cause
   collisions and hard to avoid them", arXiv:2305.01015, https://arxiv.org/abs/2305.01015.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01015.AffineOverlap
public import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# NP Membership for Discrete Collision-Free Schedules (`arXiv:2305.01015`)

This module proves soundness, completeness, and polynomial witness bounds for
`checkDiscreteWitness`, establishing that **Discrete Collision-free Schedule**
(`DiscreteCollisionFreeSet`) and its horizontal constant-coupling-size expansion restriction
(`DiscreteCollisionFreeHorizExpConstSet B`) belong to `Cslib.Complexity.NP encGridInstance`
(the `NP` membership half of **Theorem 7**, `th:dcs:nphard`, Section 4 of `arXiv:2305.01015`).

## Main definitions

- `GridInstance.checkAllExpansions`, `GridInstance.checkCouplingSizeLe`,
  `checkDiscreteHorizExpConstWitness`: restricted polynomial-time witness checker for Theorem 7.

## Main results

- `discreteCollisionFree_in_NP`: `DiscreteCollisionFreeSet ∈ Cslib.Complexity.NP encGridInstance`.
- `discreteCollisionFreeHorizExpConst_in_NP`:
  `DiscreteCollisionFreeHorizExpConstSet B ∈ Cslib.Complexity.NP encGridInstance`.
-/

namespace Papers.arxiv_2305_01015

public section

open Turing.MultiTapeTM

/-! ### Semantic soundness and completeness of `checkDiscreteWitness` -/

private def entityToRaw {inst : GridInstance} {hv : inst.Valid} :
    Entity (inst.toOpSystem hv) → Bool × (ℕ × ℕ)
  | .orig v => (false, (v.val, 0))
  | .exp u v _ _ => (true, (u.val, v.val))

private theorem entityToRaw_injective {inst : GridInstance} {hv : inst.Valid} :
    Function.Injective (entityToRaw (inst := inst) (hv := hv)) := by
  intro e₁ e₂ h
  cases e₁ with
  | orig u =>
    cases e₂ with
    | orig v =>
      simp only [entityToRaw, Prod.mk.injEq] at h
      exact congrArg Entity.orig (Fin.ext h.2.1)
    | exp _ _ _ _ => simp [entityToRaw] at h
  | exp u₁ v₁ _ _ =>
    cases e₂ with
    | orig _ => simp [entityToRaw] at h
    | exp u₂ v₂ _ _ =>
      simp only [entityToRaw, Prod.mk.injEq] at h
      have hu : u₁ = u₂ := Fin.ext h.2.1
      have hv' : v₁ = v₂ := Fin.ext h.2.2
      subst hu; subst hv'; rfl

private theorem entityToRaw_mem {inst : GridInstance} {hv : inst.Valid}
    (e : Entity (inst.toOpSystem hv)) : entityToRaw e ∈ rawEntities inst := by
  rw [rawEntities_eq, List.mem_append]
  cases e with
  | orig v =>
    left
    rw [List.mem_map]
    have hvlt : v.val < inst.positions.length := by rw [← inst.toShape_n hv]; exact v.isLt
    refine ⟨(inst.positions[v.val], v.val), ?_, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨v.val, by simp [hvlt], by simp⟩
  | exp u v hlt hexp =>
    right
    rw [inst.toOpSystem_op hv] at hexp
    cases hf : inst.findOp u.val v.val with
    | none => simp [hf] at hexp
    | some o =>
      rw [hf] at hexp
      have htrue : o.2.1 = true := by
        cases hb : o.2.1
        · simp [hb] at hexp
        · rfl
      rcases inst.findOp_spec u.val v.val o hf with ⟨ho, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · rw [List.mem_map]
        refine ⟨o, List.mem_filter.mpr ⟨ho, htrue⟩, ?_⟩
        have hlt' : u.val < v.val := hlt
        rw [h1, h2]
        simp only [entityToRaw, hlt', decide_true, ↓reduceIte]
      · rw [List.mem_map]
        refine ⟨o, List.mem_filter.mpr ⟨ho, htrue⟩, ?_⟩
        have hnotlt : ¬ (v.val < u.val) := Nat.not_lt.mpr (le_of_lt hlt)
        rw [h1, h2]
        simp only [entityToRaw, hnotlt, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem rawEntities_to_entity {inst : GridInstance} {hv : inst.Valid}
    {r : Bool × (ℕ × ℕ)} (hr : r ∈ rawEntities inst) :
    ∃ e : Entity (inst.toOpSystem hv), entityToRaw e = r := by
  have hops_range := (inst.valid_parts hv).2.2.2.2.1
  have hops_disj := (inst.valid_parts hv).2.2.2.2.2
  rw [rawEntities_eq, List.mem_append] at hr
  rcases hr with h1 | h2
  · rcases List.mem_map.mp h1 with ⟨⟨p, idx⟩, hmem, rfl⟩
    rcases List.getElem_of_mem hmem with ⟨i, hi, heq⟩
    rw [List.getElem_zipIdx] at heq
    have hidx : i = idx := by simpa using congrArg Prod.snd heq
    have hilt : idx < (inst.toShape hv).n := by
      rw [inst.toShape_n hv]; rw [← hidx]; simpa using hi
    exact ⟨.orig ⟨idx, hilt⟩, rfl⟩
  · rcases List.mem_map.mp h2 with ⟨o, ho_flt, rfl⟩
    rcases List.mem_filter.mp ho_flt with ⟨ho, htrue⟩
    rcases hops_range o ho with ⟨h1lt, h2lt, hadj, _⟩
    have hne : o.1.1 ≠ o.1.2 := by
      rw [GridInstance.adjBool_eq] at hadj
      simp only [Bool.and_eq_true, bne_iff_ne] at hadj; exact hadj.1
    have hfind_eq : inst.findOp o.1.1 o.1.2 = some o := by
      have his : (inst.findOp o.1.1 o.1.2).isSome = true := by
        rw [GridInstance.findOp_eq, List.find?_isSome]; exact ⟨o, ho, by simp⟩
      rcases Option.isSome_iff_exists.mp his with ⟨o', ho'⟩
      rcases inst.findOp_spec o.1.1 o.1.2 o' ho' with ⟨ho'_mem, hp'⟩
      have hzip : (inst.positions[o.1.1], o.1.1) ∈ inst.positions.zipIdx := by
        rw [List.mem_iff_getElem]; exact ⟨o.1.1, by simp [h1lt], by simp⟩
      have hlen := hops_disj _ hzip
      set flt := inst.ops.filter fun x => x.1.1 == o.1.1 || x.1.2 == o.1.1
      have hm1 : o ∈ flt := List.mem_filter.mpr ⟨ho, by simp⟩
      have hm2 : o' ∈ flt := List.mem_filter.mpr ⟨ho'_mem, by
        rcases hp' with ⟨a, _⟩ | ⟨_, a⟩ <;> simp [a]⟩
      have heq : o' = o := by
        cases hflt : flt with
        | nil => rw [hflt] at hm1; cases hm1
        | cons a rest =>
          rw [hflt] at hlen hm1 hm2
          cases rest with
          | nil =>
            simp only [List.mem_singleton] at hm1 hm2; exact hm2.trans hm1.symm
          | cons b rest' => simp at hlen
      rw [ho', heq]
    by_cases hlt : o.1.1 < o.1.2
    · let u : Fin (inst.toShape hv).n := ⟨o.1.1, h1lt⟩
      let v : Fin (inst.toShape hv).n := ⟨o.1.2, h2lt⟩
      have hexp : (inst.toOpSystem hv).op u v = some .expand := by
        rw [inst.toOpSystem_op hv, hfind_eq]; simp [htrue]
      exact ⟨.exp u v hlt hexp, by simp [entityToRaw, hlt, u, v]⟩
    · let u : Fin (inst.toShape hv).n := ⟨o.1.2, h2lt⟩
      let v : Fin (inst.toShape hv).n := ⟨o.1.1, h1lt⟩
      have hlt' : u < v := by change o.1.2 < o.1.1; omega
      have hexp : (inst.toOpSystem hv).op u v = some .expand := by
        rw [inst.toOpSystem_op hv, inst.findOp_symm, hfind_eq]; simp [htrue]
      exact ⟨.exp u v hlt' hexp, by simp [entityToRaw, hlt, u, v]⟩

private theorem rawIsContracting_iff {inst : GridInstance} {hv : inst.Valid}
    (e₁ e₂ : Entity (inst.toOpSystem hv)) :
    rawIsContracting inst (entityToRaw e₁) (entityToRaw e₂) = true ↔ e₁.IsContractingPair e₂ := by
  cases e₁ with
  | orig u =>
    cases e₂ with
    | orig v =>
      simp only [rawIsContracting_eq, entityToRaw, Bool.not_false, Bool.and_self, Bool.true_and,
        Entity.isContractingPair_orig_orig, GridInstance.isContractingEdge_eq]
      rw [inst.toOpSystem_op hv]
      cases hf : inst.findOp u.val v.val with
      | none => simp
      | some o => cases hb : o.2.1 <;> simp [hb]
    | exp _ _ _ _ => simp [rawIsContracting_eq, entityToRaw]
  | exp _ _ _ _ => cases e₂ <;> simp [rawIsContracting_eq, entityToRaw]

private theorem affineEntityBox_eval_eq {inst : GridInstance} {hv : inst.Valid}
    {t₀ : ContinuousSchedule (inst.toOpSystem hv).numCouplings} {t α : ℝ}
    {basePos velPos : List (ℤ × ℤ)}
    (hpos : ∀ v : Fin (inst.toShape hv).n,
      nodePosAt (inst.toOpSystem hv) t₀ t (inst.toShape hv).anchor v =
        (((basePos.getD v.val (0, 0)).1 : ℝ) + ((velPos.getD v.val (0, 0)).1 : ℝ) * α,
         ((basePos.getD v.val (0, 0)).2 : ℝ) + ((velPos.getD v.val (0, 0)).2 : ℝ) * α))
    (e : Entity (inst.toOpSystem hv)) :
    (affineEntityBox inst basePos velPos (entityToRaw e)).eval α =
      entityBox (inst.toOpSystem hv) t₀ t (inst.toShape hv).anchor e := by
  cases e with
  | orig v =>
    rw [entityToRaw, affineEntityBox_orig, entityBox_orig]
    ext <;> simp [hpos v] <;> ring
  | exp u v hlt hexp =>
    have hpu : inst.positions.getD u.val (0, 0) = (inst.toShape hv).pos u := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem u.isLt]; rfl
    have hpv : inst.positions.getD v.val (0, 0) = (inst.toShape hv).pos v := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem v.isLt]; rfl
    rw [entityToRaw, affineEntityBox_exp, entityBox_exp, expansionBox_eq]
    dsimp only
    rw [hpu, hpv, hpos u, hpos v]
    by_cases c1 : ((inst.toShape hv).pos v).1 = ((inst.toShape hv).pos u).1 + 1
    · simp only [c1, beq_self_eq_true, ↓reduceIte]
      ext <;> simp <;> ring
    · have hc1 : (((inst.toShape hv).pos v).1 == ((inst.toShape hv).pos u).1 + 1) = false :=
        beq_false_of_ne c1
      simp only [c1, hc1, Bool.false_eq_true, ↓reduceIte]
      by_cases c2 : ((inst.toShape hv).pos u).1 = ((inst.toShape hv).pos v).1 + 1
      · simp only [c2, beq_self_eq_true, ↓reduceIte]
        ext <;> simp <;> ring
      · have hc2 : (((inst.toShape hv).pos u).1 == ((inst.toShape hv).pos v).1 + 1) = false :=
          beq_false_of_ne c2
        simp only [c2, hc2, Bool.false_eq_true, ↓reduceIte]
        by_cases c3 : ((inst.toShape hv).pos v).2 = ((inst.toShape hv).pos u).2 + 1
        · simp only [c3, beq_self_eq_true, ↓reduceIte]
          ext <;> simp <;> ring
        · have hc3 : (((inst.toShape hv).pos v).2 == ((inst.toShape hv).pos u).2 + 1) = false :=
            beq_false_of_ne c3
          simp only [c3, hc3, Bool.false_eq_true, ↓reduceIte]
          ext <;> simp <;> ring

private theorem edgeDeltaOpt_some_anti (inst : GridInstance) (hv : inst.Valid)
    (c : Fin (inst.toOpSystem hv).numCouplings) (u v : Fin (inst.toShape hv).n) :
    vecAdd (inst.edgeDeltaOpt (some c.val) u.val v.val)
      (inst.edgeDeltaOpt (some c.val) v.val u.val) = (0, 0) := by
  rw [inst.edgeDeltaOpt_some_eq hv c u v, inst.edgeDeltaOpt_some_eq hv c v u,
    (inst.toOpSystem hv).couplingEdgeDelta_symm c u v]
  exact Prod.ext (by simp [vecAdd_fst, vecNeg_fst]) (by simp [vecAdd_snd, vecNeg_snd])

private theorem walkCouplingDelta_eq_pot {inst : GridInstance} {hv : inst.Valid}
    {c : Fin (inst.toOpSystem hv).numCouplings}
    (hce : inst.checkPotEdges (some c.val) (inst.relaxPot (some c.val)) = true)
    {u v : Fin (inst.toShape hv).n} (p : (inst.toShape hv).adj.Walk u v) :
    (inst.toOpSystem hv).walkCouplingDelta c p =
      vecSub ((inst.relaxPot (some c.val)).getD v.val (false, (0, 0))).2
        ((inst.relaxPot (some c.val)).getD u.val (false, (0, 0))).2 := by
  have hspec := inst.relaxPot_spec hv (some c.val) (edgeDeltaOpt_some_anti inst hv c)
  have hedges := hspec.2.2.2.2 hce
  induction p with
  | nil => simp [vecSub_self]
  | @cons a b d hab rest ih =>
    have h1 := hedges a b hab
    rw [inst.edgeDeltaOpt_some_eq hv c a b] at h1
    rw [OpSystem.walkCouplingDelta_cons, ih]
    have h1x := congrArg Prod.fst h1
    have h1y := congrArg Prod.snd h1
    simp only [vecAdd_fst, vecAdd_snd] at h1x h1y
    exact Prod.ext (by simp only [vecAdd_fst, vecSub_fst]; linarith)
      (by simp only [vecAdd_snd, vecSub_snd]; linarith)

private theorem inactive_coupling_walkDelta_zero {inst : GridInstance} {hv : inst.Valid}
    {c : Fin (inst.toOpSystem hv).numCouplings}
    (hnot : ∀ o ∈ inst.ops, o.2.2 ≠ c.val)
    {u v : Fin (inst.toShape hv).n} (p : (inst.toShape hv).adj.Walk u v) :
    (inst.toOpSystem hv).walkCouplingDelta c p = (0, 0) := by
  induction p with
  | nil => rfl
  | @cons a b _ _ rest ih =>
    have hc : (inst.toOpSystem hv).coupling a b ≠ some c := by
      intro h
      have hmap := congrArg (Option.map Fin.val) h
      rw [inst.toOpSystem_coupling_map hv a b] at hmap
      cases hf : inst.findOp a.val b.val with
      | none => simp [hf] at hmap
      | some o =>
        rw [hf] at hmap; simp only [Option.map_some, Option.some.injEq] at hmap
        exact hnot o (inst.findOp_spec a.val b.val o hf).1 hmap
    simp only [OpSystem.walkCouplingDelta_cons, OpSystem.couplingEdgeDelta_eq, hc, ↓reduceIte, ih,
      vecAdd_zero_left]

private theorem stepBasePositions_getD (inst : GridInstance) (hv : inst.Valid)
    (pref : List (List (Bool × (ℤ × ℤ)))) (v : Fin (inst.toShape hv).n) :
    (stepBasePositions inst pref).getD v.val (0, 0) =
      (((inst.toShape hv).pos v).1 +
          (pref.map fun pot => (pot.getD v.val (false, (0, 0))).2.1).sum,
       ((inst.toShape hv).pos v).2 +
          (pref.map fun pot => (pot.getD v.val (false, (0, 0))).2.2).sum) := by
  rw [stepBasePositions_eq]
  have hvlt : v.val < inst.positions.zipIdx.length := by simpa [inst.toShape_n hv] using v.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hvlt,
    Option.map_some, Option.getD_some, List.getElem_zipIdx]
  simp [inst.toShape_pos hv]

private theorem checkDiscreteWitness_sound (inst : GridInstance) (π : List ℕ)
    (hchk : checkDiscreteWitness (inst, π) = true) :
    inst ∈ DiscreteCollisionFreeSet := by
  rw [checkDiscreteWitness_eq] at hchk
  by_cases hv : inst.Valid
  · have hcv : inst.checkValid = true := hv
    simp only [hcv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    set piNodup := π.all fun c => decide (π.count c = 1)
    set piInOps := π.all fun c => inst.ops.any fun o => o.2.2 == c
    set opsInPi := inst.ops.all fun o => π.any fun c => c == o.2.2
    by_cases hperm : (piNodup && piInOps && opsInPi) = true
    · simp only [hperm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.any_eq_true,
        beq_iff_eq, piNodup, piInOps, opsInPi] at hperm
      rcases hperm with ⟨⟨hnd_cnt, hpi_ops⟩, hops_pi⟩
      have hnd : π.Nodup := List.nodup_iff_count_le_one.mpr fun a => by
        by_cases ha : a ∈ π
        · exact le_of_eq (hnd_cnt a ha)
        · rw [List.count_eq_zero.mpr ha]; omega
      set pots := π.map fun c => inst.relaxPot (some c)
      set potsOk := π.zipIdx.all fun cs => inst.checkPotEdges (some cs.1) (pots.getD cs.2 [])
      by_cases hpOk : potsOk = true
      · simp only [hpOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hchk
        have hops_range := (inst.valid_parts hv).2.2.2.2.1
        have hpi_lt : ∀ c ∈ π, c < (inst.toOpSystem hv).numCouplings := by
          intro c hc
          rw [inst.toOpSystem_numCouplings hv]
          rcases hpi_ops c hc with ⟨o, ho, hoc⟩
          rw [← hoc]; exact (hops_range o ho).2.2.2
        have hce_all : ∀ c : Fin (inst.toOpSystem hv).numCouplings, c.val ∈ π →
            inst.checkPotEdges (some c.val) (inst.relaxPot (some c.val)) = true := by
          intro c hc
          rcases List.getElem_of_mem hc with ⟨i, hi, heq⟩
          have hzip : (π[i], i) ∈ π.zipIdx := by
            rw [List.mem_iff_getElem]; exact ⟨i, by simp [hi], by simp⟩
          have h1 := List.all_eq_true.mp hpOk _ hzip
          have hget : pots.getD i [] = inst.relaxPot (some π[i]) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
          rw [hget, heq] at h1; exact h1
        let f : Fin (inst.toOpSystem hv).numCouplings → ℤ := fun c =>
          if c.val ∈ π then (π.idxOf c.val : ℤ) else (π.length : ℤ) + (c.val : ℤ)
        have hfinj : Function.Injective f := by
          intro a b hab
          dsimp only [f] at hab
          split_ifs at hab with ha hb hb
          · have h1 : π.idxOf a.val = π.idxOf b.val := by omega
            have ha_lt : π.idxOf a.val < π.length := List.idxOf_lt_length_of_mem ha
            have hb_lt : π.idxOf b.val < π.length := List.idxOf_lt_length_of_mem hb
            have hval : a.val = b.val := by
              rw [← List.getElem_idxOf ha_lt, ← List.getElem_idxOf hb_lt]; simp [h1]
            exact Fin.ext hval
          · have : π.idxOf a.val < π.length := List.idxOf_lt_length_of_mem ha
            omega
          · have : π.idxOf b.val < π.length := List.idxOf_lt_length_of_mem hb
            omega
          · exact Fin.ext (by omega)
        let d : DiscreteSchedule (inst.toOpSystem hv).numCouplings := ⟨f, hfinj⟩
        refine ⟨hv, d, ?_⟩
        intro ⟨t, hcol⟩
        have hnc_all : ∀ τ : ℝ, ¬ HasCycleCollisionAt (inst.toOpSystem hv) d.toContinuous τ := by
          rintro τ ⟨u, p, hp⟩
          apply hp
          have hzero : ∀ c : Fin (inst.toOpSystem hv).numCouplings,
              (inst.toOpSystem hv).walkCouplingDelta c p = (0, 0) := by
            intro c
            by_cases hc : c.val ∈ π
            · rw [walkCouplingDelta_eq_pot (hce_all c hc) p]; exact vecSub_self _
            · apply inactive_coupling_walkDelta_zero
              intro o ho hoc
              rcases hops_pi o ho with ⟨c', hc', heq⟩
              exact hc (hoc ▸ heq ▸ hc')
          exact Prod.ext (by simp [hzero]) (by simp [hzero])
        rcases hcol with hcyc | hnode
        · exact hnc_all t hcyc
        · cases hpi_cases : π with
          | nil =>
            have hops_nil : inst.ops = [] := by
              cases h : inst.ops with
              | nil => rfl
              | cons o rest =>
                rcases hops_pi o (by rw [h]; simp) with ⟨c, hc, _⟩
                rw [hpi_cases] at hc; cases hc
            have hwalk0 : ∀ (v : Fin (inst.toShape hv).n)
                (p : (inst.toShape hv).adj.Walk (inst.toShape hv).anchor v),
                walkDisp (inst.toOpSystem hv) d.toContinuous t p = (0, 0) := by
              intro v p
              have h0 : ∀ c : Fin (inst.toOpSystem hv).numCouplings,
                  (inst.toOpSystem hv).walkCouplingDelta c p = (0, 0) := fun c =>
                inactive_coupling_walkDelta_zero (fun o ho => by rw [hops_nil] at ho; cases ho) p
              exact Prod.ext (by simp [h0]) (by simp [h0])
            rcases hnode with ⟨e₁, e₂, hne, _, hov⟩
            have horig : ∀ e : Entity (inst.toOpSystem hv),
                ∃ v : Fin (inst.toShape hv).n, e = .orig v := by
              intro e
              cases e with
              | orig v => exact ⟨v, rfl⟩
              | exp u v _ hexp =>
                rw [inst.toOpSystem_op hv] at hexp
                cases hf : inst.findOp u.val v.val with
                | none => simp [hf] at hexp
                | some o =>
                  have ho := (inst.findOp_spec u.val v.val o hf).1
                  rw [hops_nil] at ho; cases ho
            rcases horig e₁ with ⟨v₁, rfl⟩
            rcases horig e₂ with ⟨v₂, rfl⟩
            have hvne : v₁ ≠ v₂ := fun h => hne (congrArg Entity.orig h)
            have hp1 : nodePosAt (inst.toOpSystem hv) d.toContinuous t (inst.toShape hv).anchor v₁ =
                ((((inst.toShape hv).pos v₁).1 : ℝ), (((inst.toShape hv).pos v₁).2 : ℝ)) := by
              obtain ⟨p⟩ := (inst.toShape hv).connected (inst.toShape hv).anchor v₁
              rw [nodePosAt_eq_of_walk _ _ _ (hnc_all t) _ _ p, hwalk0 v₁ p]; simp
            have hp2 : nodePosAt (inst.toOpSystem hv) d.toContinuous t (inst.toShape hv).anchor v₂ =
                ((((inst.toShape hv).pos v₂).1 : ℝ), (((inst.toShape hv).pos v₂).2 : ℝ)) := by
              obtain ⟨p⟩ := (inst.toShape hv).connected (inst.toShape hv).anchor v₂
              rw [nodePosAt_eq_of_walk _ _ _ (hnc_all t) _ _ p, hwalk0 v₂ p]; simp
            rw [entityBox_orig, entityBox_orig, hp1, hp2, Box.unitSquare_overlaps_iff] at hov
            have hx_eq : ((inst.toShape hv).pos v₁).1 = ((inst.toShape hv).pos v₂).1 := by
              have h1 := abs_lt.mp hov.1
              dsimp only at h1
              have hlt1 : ((inst.toShape hv).pos v₁).1 - ((inst.toShape hv).pos v₂).1 < 1 := by
                exact_mod_cast h1.2
              have hlt2 : -1 < ((inst.toShape hv).pos v₁).1 - ((inst.toShape hv).pos v₂).1 := by
                exact_mod_cast h1.1
              omega
            have hy_eq : ((inst.toShape hv).pos v₁).2 = ((inst.toShape hv).pos v₂).2 := by
              have h2 := abs_lt.mp hov.2
              dsimp only at h2
              have hlt1 : ((inst.toShape hv).pos v₁).2 - ((inst.toShape hv).pos v₂).2 < 1 := by
                exact_mod_cast h2.2
              have hlt2 : -1 < ((inst.toShape hv).pos v₁).2 - ((inst.toShape hv).pos v₂).2 := by
                exact_mod_cast h2.1
              omega
            exact hvne ((inst.toShape hv).pos_injective (Prod.ext hx_eq hy_eq))
          | cons c₀ rest =>
            have hplen : 0 < π.length := by rw [hpi_cases]; simp
            have hstep_ex : ∃ (s : ℕ) (hs : s < π.length) (α : ℝ),
                α ∈ Set.Icc (0 : ℝ) 1 ∧
                ∀ (j : ℕ) (hj : j < π.length),
                  progress (j : ℝ) t =
                    if j < s then (1 : ℝ) else if j = s then α else 0 := by
              by_cases ht0 : t ≤ 0
              · refine ⟨0, hplen, 0, ⟨le_refl _, by norm_num⟩, fun j _ => ?_⟩
                rw [progress_eq_zero_of_le (by linarith [Nat.cast_nonneg (α := ℝ) j])]
                split_ifs <;> first | omega | rfl
              · push Not at ht0
                by_cases ht1 : (π.length : ℝ) ≤ t
                · refine ⟨π.length - 1, by omega, 1, ⟨by norm_num, le_refl _⟩, fun j hj => ?_⟩
                  have hj1 : (j : ℝ) + 1 ≤ t := by
                    have : j + 1 ≤ π.length := hj
                    have : (j : ℝ) + 1 ≤ (π.length : ℝ) := by exact_mod_cast this
                    linarith
                  rw [progress_eq_one_of_le hj1]
                  split_ifs <;> first | omega | rfl
                · push Not at ht1
                  let s := Nat.floor t
                  have hs_lt : s < π.length := (Nat.floor_lt (le_of_lt ht0)).mpr ht1
                  have hs_le : (s : ℝ) ≤ t := Nat.floor_le (le_of_lt ht0)
                  have ht_lt : t < (s : ℝ) + 1 := Nat.lt_floor_add_one t
                  refine ⟨s, hs_lt, t - (s : ℝ), ⟨by linarith, by linarith⟩, fun j _ => ?_⟩
                  split_ifs with hlt heq
                  · have : (j : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hlt
                    exact progress_eq_one_of_le (by linarith)
                  · rw [heq]; exact progress_of_mem hs_le (le_of_lt ht_lt)
                  · have : (s : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show s + 1 ≤ j by omega)
                    exact progress_eq_zero_of_le (by linarith)
            rcases hstep_ex with ⟨s, hs, α, hα, hprog⟩
            let pref := pots.take s
            let velPot := pots.getD s []
            let basePos := stepBasePositions inst pref
            let velPos := velPot.map fun e => e.2
            have hnodePos : ∀ v : Fin (inst.toShape hv).n,
                nodePosAt (inst.toOpSystem hv) d.toContinuous t (inst.toShape hv).anchor v =
                  (((basePos.getD v.val (0, 0)).1 : ℝ) +
                      ((velPos.getD v.val (0, 0)).1 : ℝ) * α,
                   ((basePos.getD v.val (0, 0)).2 : ℝ) +
                      ((velPos.getD v.val (0, 0)).2 : ℝ) * α) := by
              intro v
              obtain ⟨p⟩ := (inst.toShape hv).connected (inst.toShape hv).anchor v
              rw [nodePosAt_eq_of_walk _ _ _ (hnc_all t) _ _ p,
                stepBasePositions_getD inst hv pref v]
              have hvel_eq : velPos.getD v.val (0, 0) =
                  ((inst.relaxPot (some π[s])).getD v.val (false, (0, 0))).2 := by
                have hvp : velPot = inst.relaxPot (some π[s]) := by
                  dsimp only [velPot, pots]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                    List.getElem?_eq_getElem hs]; rfl
                have hlen_rp : (inst.relaxPot (some π[s])).length = (inst.toShape hv).n :=
                  (inst.relaxPot_spec hv (some π[s])
                    (edgeDeltaOpt_some_anti inst hv ⟨π[s], hpi_lt _ (List.getElem_mem hs)⟩)).1
                dsimp only [velPos]
                rw [hvp, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_eq_getElem (hlen_rp.symm ▸ v.isLt)]; rfl
              have hsum_coord :
                  (walkDisp (inst.toOpSystem hv) d.toContinuous t p).1 =
                    (((pref.map fun pot => (pot.getD v.val (false, (0, 0))).2.1).sum : ℤ) : ℝ) +
                      (((inst.relaxPot (some π[s])).getD v.val (false, (0, 0))).2.1 : ℝ) * α ∧
                  (walkDisp (inst.toOpSystem hv) d.toContinuous t p).2 =
                    (((pref.map fun pot => (pot.getD v.val (false, (0, 0))).2.2).sum : ℤ) : ℝ) +
                      (((inst.relaxPot (some π[s])).getD v.val (false, (0, 0))).2.2 : ℝ) * α := by
                have hfin_eq : ∀ g : Fin (inst.toOpSystem hv).numCouplings → ℝ,
                    (∀ c, c.val ∉ π → g c = 0) →
                    (∑ c : Fin (inst.toOpSystem hv).numCouplings, g c) =
                      ∑ j : Fin π.length, g ⟨π[j.val], hpi_lt _ (List.getElem_mem j.isLt)⟩ := by
                  intro g hg0
                  let emb : Fin π.length ↪ Fin (inst.toOpSystem hv).numCouplings :=
                    ⟨fun j => ⟨π[j.val], hpi_lt _ (List.getElem_mem j.isLt)⟩, fun j₁ j₂ heq => by
                      have hv1 : π[j₁.val] = π[j₂.val] := congrArg Fin.val heq
                      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hv1)⟩
                  change _ = ∑ j : Fin π.length, g (emb j)
                  rw [← Finset.sum_map _ emb]
                  symm
                  apply Finset.sum_subset (Finset.subset_univ _)
                  intro c _ hnot
                  apply hg0 c
                  intro hmem
                  rcases List.getElem_of_mem hmem with ⟨j, hj, heqj⟩
                  apply hnot
                  rw [Finset.mem_map]
                  exact ⟨⟨j, hj⟩, Finset.mem_univ _, Fin.ext heqj⟩
                have hterm : ∀ j : Fin π.length,
                    let c : Fin (inst.toOpSystem hv).numCouplings :=
                      ⟨π[j.val], hpi_lt _ (List.getElem_mem j.isLt)⟩
                    progress (d.toContinuous c) t =
                      (if j.val < s then (1 : ℝ) else if j.val = s then α else 0) ∧
                    (inst.toOpSystem hv).walkCouplingDelta c p =
                      ((inst.relaxPot (some π[j.val])).getD v.val (false, (0, 0))).2 := by
                  intro j
                  let c : Fin (inst.toOpSystem hv).numCouplings :=
                    ⟨π[j.val], hpi_lt _ (List.getElem_mem j.isLt)⟩
                  have hcmem : c.val ∈ π := List.getElem_mem j.isLt
                  have hidx : π.idxOf c.val = j.val := List.Nodup.idxOf_getElem hnd j.val j.isLt
                  have hdc : d.toContinuous c = (j.val : ℝ) := by
                    simp [d, f, hcmem, hidx]
                  have hce := hce_all c hcmem
                  have h0 := (inst.relaxPot_spec hv (some c.val)
                    (edgeDeltaOpt_some_anti inst hv c)).2.2.1
                  have hw := walkCouplingDelta_eq_pot hce p
                  change _ ∧ (inst.toOpSystem hv).walkCouplingDelta c p = _
                  refine ⟨by rw [hdc]; exact hprog j.val j.isLt, ?_⟩
                  rw [hw, show (inst.toShape hv).anchor.val = 0 from rfl, h0]
                  exact Prod.ext (by simp [vecSub_fst, c]) (by simp [vecSub_snd, c])
                have hpref_sum : ∀ sel : (ℤ × ℤ) → ℤ,
                    ((pref.map fun pot => sel (pot.getD v.val (false, (0, 0))).2).sum : ℝ) +
                      (sel ((inst.relaxPot (some π[s])).getD v.val (false, (0, 0))).2 : ℝ) * α =
                    ∑ j : Fin π.length,
                      (if j.val < s then (1 : ℝ) else if j.val = s then α else 0) *
                        (sel ((inst.relaxPot (some π[j.val])).getD v.val (false, (0, 0))).2 : ℝ) :=
                    by
                  intro sel
                  have hsplit : (∑ j : Fin π.length,
                      (if j.val < s then (1 : ℝ) else if j.val = s then α else 0) *
                        (sel ((inst.relaxPot (some π[j.val])).getD v.val (false, (0, 0))).2 : ℝ)) =
                      (∑ j ∈ Finset.univ.filter (fun j : Fin π.length => j.val < s),
                        (sel ((inst.relaxPot (some π[j.val])).getD v.val (false, (0, 0))).2 : ℝ)) +
                      (sel ((inst.relaxPot (some π[s])).getD v.val (false, (0, 0))).2 : ℝ) * α := by
                    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
                      (fun j : Fin π.length => j.val < s)]
                    congr 1
                    · apply Finset.sum_congr rfl
                      intro j hj
                      have hlt : j.val < s := (Finset.mem_filter.mp hj).2
                      simp [hlt]
                    · rw [Finset.sum_eq_single ⟨s, hs⟩]
                      · simp; ring
                      · intro j hj hne
                        have hge : ¬ j.val < s := (Finset.mem_filter.mp hj).2
                        have hneq : j.val ≠ s := fun h => hne (Fin.ext h)
                        simp [hge, hneq]
                      · intro h
                        exact absurd (Finset.mem_filter.mpr
                          ⟨Finset.mem_univ (⟨s, hs⟩ : Fin π.length), Nat.lt_irrefl s⟩) h
                  rw [hsplit]
                  congr 1
                  have hmap_pref :
                      (pref.map fun pot => sel (pot.getD v.val (false, (0, 0))).2) =
                      (List.finRange s).map fun i =>
                        sel ((inst.relaxPot (some (π.get ⟨i.val, lt_trans i.isLt hs⟩))).getD
                          v.val (false, (0, 0))).2 := by
                    apply List.ext_getElem
                    · simp [pref, pots, Nat.min_eq_left (le_of_lt hs)]
                    · intro i hi1 hi2
                      have his : i < s := by simpa using hi2
                      simp [pref, pots, List.getElem_take]
                  rw [hmap_pref, Int.cast_list_sum, List.map_map, ← Fin.sum_univ_def]
                  let emb : Fin s ↪ Fin π.length :=
                    ⟨fun i => ⟨i.val, lt_trans i.isLt hs⟩,
                      fun a b h => Fin.ext (congrArg (Fin.val : Fin π.length → ℕ) h)⟩
                  change (∑ i : Fin s, (fun j : Fin π.length =>
                      (sel ((inst.relaxPot (some π[j.val])).getD v.val (false, (0, 0))).2 : ℝ))
                      (emb i)) = _
                  rw [← Finset.sum_map Finset.univ emb (fun j : Fin π.length =>
                    (sel ((inst.relaxPot (some π[j.val])).getD v.val (false, (0, 0))).2 : ℝ))]
                  apply Finset.sum_congr
                  · ext j
                    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, emb]
                    constructor
                    · rintro ⟨i, rfl⟩; exact i.isLt
                    · intro hlt; exact ⟨⟨j.val, hlt⟩, Fin.ext rfl⟩
                  · intro j _; rfl
                constructor
                · rw [walkDisp_fst]
                  rw [hfin_eq (fun c => progress (d.toContinuous c) t *
                      (((inst.toOpSystem hv).walkCouplingDelta c p).1 : ℝ)) (fun c hc => by
                    rw [inactive_coupling_walkDelta_zero (fun o ho hoc => by
                      rcases hops_pi o ho with ⟨c', hc', heq⟩
                      exact hc (hoc ▸ heq ▸ hc')) p]; simp)]
                  rw [hpref_sum Prod.fst]
                  apply Finset.sum_congr rfl
                  intro j _
                  rw [(hterm j).1, (hterm j).2]
                · rw [walkDisp_snd]
                  rw [hfin_eq (fun c => progress (d.toContinuous c) t *
                      (((inst.toOpSystem hv).walkCouplingDelta c p).2 : ℝ)) (fun c hc => by
                    rw [inactive_coupling_walkDelta_zero (fun o ho hoc => by
                      rcases hops_pi o ho with ⟨c', hc', heq⟩
                      exact hc (hoc ▸ heq ▸ hc')) p]; simp)]
                  rw [hpref_sum Prod.snd]
                  apply Finset.sum_congr rfl
                  intro j _
                  rw [(hterm j).1, (hterm j).2]
              rw [hvel_eq, hsum_coord.1, hsum_coord.2]
              ext <;> dsimp <;> push_cast <;> ring
            rcases hnode with ⟨e₁, e₂, hne, hncp, hov⟩
            have hzip_s : (π[s], s) ∈ π.zipIdx := by
              rw [List.mem_iff_getElem]; exact ⟨s, by simp [hs], by simp⟩
            have hstep_s := hchk (π[s], s) hzip_s
            have hr1_mem := entityToRaw_mem e₁
            have hr2_mem := entityToRaw_mem e₂
            have hpair_ok := hstep_s _ hr1_mem _ hr2_mem
            have hrne : (entityToRaw e₁ != entityToRaw e₂) = true := by
              rw [bne_iff_ne]; exact fun h => hne (entityToRaw_injective h)
            have hrncp : rawIsContracting inst (entityToRaw e₁) (entityToRaw e₂) = false :=
              Bool.eq_false_iff.mpr fun h => hncp ((rawIsContracting_iff e₁ e₂).mp h)
            simp only [hrne, hrncp, Bool.not_false, Bool.and_self, ↓reduceIte,
              Bool.not_eq_true'] at hpair_ok
            have hov_aff : affineBoxesOverlap
                (affineEntityBox inst basePos velPos (entityToRaw e₁))
                (affineEntityBox inst basePos velPos (entityToRaw e₂)) = true := by
              rw [affineBoxesOverlap_iff]
              refine ⟨α, hα, ?_⟩
              rw [affineEntityBox_eval_eq hnodePos e₁, affineEntityBox_eval_eq hnodePos e₂]
              exact hov
            rw [hov_aff] at hpair_ok; cases hpair_ok
      · have hf : potsOk = false := Bool.eq_false_iff.mpr hpOk
        simp [hf] at hchk
    · have hf : (piNodup && piInOps && opsInPi) = false := Bool.eq_false_iff.mpr hperm
      simp [hf] at hchk
  · have hcv : inst.checkValid = false := Bool.eq_false_iff.mpr hv
    simp [hcv] at hchk

private theorem checkDiscreteWitness_complete (inst : GridInstance)
    (hmem : inst ∈ DiscreteCollisionFreeSet) :
    ∃ π : List ℕ, checkDiscreteWitness (inst, π) = true ∧
      (encList encNat π).length ≤
        (2 * Polynomial.X ^ 2 + Polynomial.X + 1).eval (encGridInstance inst).length := by
  classical
  rcases hmem with ⟨hv, d, hnocoll⟩
  let S := inst.toShape hv
  let ops := inst.toOpSystem hv
  let activeFin : Finset (Fin ops.numCouplings) :=
    Finset.univ.filter fun c => ∃ o ∈ inst.ops, o.2.2 = c.val
  let r : Fin ops.numCouplings → Fin ops.numCouplings → Prop := fun a b => d.1 a ≤ d.1 b
  have : Std.Total r := ⟨fun a b => le_total (d.1 a) (d.1 b)⟩
  have : IsTrans (Fin ops.numCouplings) r := ⟨fun _ _ _ => le_trans⟩
  have : Std.Antisymm r := ⟨fun a b h1 h2 => d.2 (le_antisymm h1 h2)⟩
  let piFin : List (Fin ops.numCouplings) := activeFin.sort r
  let π : List ℕ := piFin.map Fin.val
  have hpiFin_nd : piFin.Nodup := activeFin.sort_nodup r
  have hpi_nd : π.Nodup := hpiFin_nd.map Fin.val_injective
  have hpi_mem_iff : ∀ c : ℕ, c ∈ π ↔ ∃ o ∈ inst.ops, o.2.2 = c := by
    intro c
    simp only [π, List.mem_map, piFin, Finset.mem_sort, activeFin, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨cf, ⟨o, ho, hoc⟩, rfl⟩; exact ⟨o, ho, hoc⟩
    · rintro ⟨o, ho, rfl⟩
      exact ⟨⟨o.2.2, ((inst.valid_parts hv).2.2.2.2.1 o ho).2.2.2⟩, ⟨o, ho, rfl⟩, rfl⟩
  have hpi_sorted : ∀ (i j : ℕ) (hi : i < piFin.length) (hj : j < piFin.length),
      i < j → d.1 piFin[i] < d.1 piFin[j] := by
    intro i j hi hj hij
    have hpw : piFin.Pairwise r := activeFin.pairwise_sort r
    have hle : d.1 piFin[i] ≤ d.1 piFin[j] := List.pairwise_iff_getElem.mp hpw i j hi hj hij
    have hne : piFin[i] ≠ piFin[j] := fun h =>
      Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff hpiFin_nd).mp h)
    exact lt_of_le_of_ne hle (fun h => hne (d.2 h))
  have hce_all : ∀ c : Fin ops.numCouplings,
      inst.checkPotEdges (some c.val) (inst.relaxPot (some c.val)) = true := by
    intro c
    have hspec := inst.relaxPot_spec hv (some c.val) (edgeDeltaOpt_some_anti inst hv c)
    rw [hspec.2.2.2.1]
    have hclosed : ∀ (u : Fin S.n) (p : S.adj.Walk u u), ops.walkCouplingDelta c p = (0, 0) := by
      intro u p
      have hnc0 : ¬ HasCycleCollisionAt ops d.toContinuous (d.1 c : ℝ) :=
        fun h => hnocoll ⟨(d.1 c : ℝ), Or.inl h⟩
      have hnc1 : ¬ HasCycleCollisionAt ops d.toContinuous ((d.1 c : ℝ) + 1) :=
        fun h => hnocoll ⟨(d.1 c : ℝ) + 1, Or.inl h⟩
      have hw0 : walkDisp ops d.toContinuous (d.1 c : ℝ) p = (0, 0) := by
        by_contra hne; exact hnc0 ⟨u, p, hne⟩
      have hw1 : walkDisp ops d.toContinuous ((d.1 c : ℝ) + 1) p = (0, 0) := by
        by_contra hne; exact hnc1 ⟨u, p, hne⟩
      have hdiff : ∀ c' : Fin ops.numCouplings,
          progress (d.toContinuous c') ((d.1 c : ℝ) + 1) -
            progress (d.toContinuous c') (d.1 c : ℝ) = if c' = c then 1 else 0 := by
        intro c'
        by_cases heq : c' = c
        · subst heq
          simp only [DiscreteSchedule.toContinuous_apply, ↓reduceIte]
          rw [progress_eq_one_of_le (le_refl _), progress_eq_zero_of_le (le_refl _)]; ring
        · simp only [DiscreteSchedule.toContinuous_apply, heq, ↓reduceIte]
          have hne : d.1 c' ≠ d.1 c := fun h => heq (d.2 h)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : (d.1 c' : ℝ) + 1 ≤ (d.1 c : ℝ) := by exact_mod_cast hlt
            rw [progress_eq_one_of_le (by linarith), progress_eq_one_of_le h1]; ring
          · have h1 : (d.1 c : ℝ) + 1 ≤ (d.1 c' : ℝ) := by exact_mod_cast hgt
            rw [progress_eq_zero_of_le h1, progress_eq_zero_of_le (by linarith)]; ring
      have hfx : ((ops.walkCouplingDelta c p).1 : ℝ) = 0 := by
        have hx0 : (walkDisp ops d.toContinuous (d.1 c : ℝ) p).1 = 0 := congrArg Prod.fst hw0
        have hx1 : (walkDisp ops d.toContinuous ((d.1 c : ℝ) + 1) p).1 = 0 := congrArg Prod.fst hw1
        have hsub : (walkDisp ops d.toContinuous ((d.1 c : ℝ) + 1) p).1 -
            (walkDisp ops d.toContinuous (d.1 c : ℝ) p).1 = 0 := by linarith
        rw [walkDisp_fst, walkDisp_fst, ← Finset.sum_sub_distrib] at hsub
        have hsum : (∑ c' : Fin ops.numCouplings,
            (progress (d.toContinuous c') ((d.1 c : ℝ) + 1) * ((ops.walkCouplingDelta c' p).1 : ℝ) -
             progress (d.toContinuous c') (d.1 c : ℝ) * ((ops.walkCouplingDelta c' p).1 : ℝ))) =
            ((ops.walkCouplingDelta c p).1 : ℝ) := by
          trans ∑ c' : Fin ops.numCouplings,
              (if c' = c then (1 : ℝ) else 0) * ((ops.walkCouplingDelta c' p).1 : ℝ)
          · apply Finset.sum_congr rfl
            intro c' _; rw [← sub_mul, hdiff c']
          · simp
        linarith
      have hfy : ((ops.walkCouplingDelta c p).2 : ℝ) = 0 := by
        have hy0 : (walkDisp ops d.toContinuous (d.1 c : ℝ) p).2 = 0 := congrArg Prod.snd hw0
        have hy1 : (walkDisp ops d.toContinuous ((d.1 c : ℝ) + 1) p).2 = 0 := congrArg Prod.snd hw1
        have hsub : (walkDisp ops d.toContinuous ((d.1 c : ℝ) + 1) p).2 -
            (walkDisp ops d.toContinuous (d.1 c : ℝ) p).2 = 0 := by linarith
        rw [walkDisp_snd, walkDisp_snd, ← Finset.sum_sub_distrib] at hsub
        have hsum : (∑ c' : Fin ops.numCouplings,
            (progress (d.toContinuous c') ((d.1 c : ℝ) + 1) * ((ops.walkCouplingDelta c' p).2 : ℝ) -
             progress (d.toContinuous c') (d.1 c : ℝ) * ((ops.walkCouplingDelta c' p).2 : ℝ))) =
            ((ops.walkCouplingDelta c p).2 : ℝ) := by
          trans ∑ c' : Fin ops.numCouplings,
              (if c' = c then (1 : ℝ) else 0) * ((ops.walkCouplingDelta c' p).2 : ℝ)
          · apply Finset.sum_congr rfl
            intro c' _; rw [← sub_mul, hdiff c']
          · simp
        linarith
      exact Prod.ext (Int.cast_eq_zero.mp hfx) (Int.cast_eq_zero.mp hfy)
    let f : Fin S.n → ℤ × ℤ := fun v => ops.walkCouplingDelta c (S.connected S.anchor v).some
    refine ⟨f, ?_, fun u v huv => ?_⟩
    · exact hclosed S.anchor (S.connected S.anchor S.anchor).some
    · rw [inst.edgeDeltaOpt_some_eq hv c u v]
      let pu := (S.connected S.anchor u).some
      let pv := (S.connected S.anchor v).some
      have hloop := hclosed S.anchor ((pu.append (.cons huv .nil)).append pv.reverse)
      rw [ops.walkCouplingDelta_append, ops.walkCouplingDelta_append,
        ops.walkCouplingDelta_reverse, OpSystem.walkCouplingDelta_cons,
        OpSystem.walkCouplingDelta_nil, vecAdd_zero_right] at hloop
      have hl1 := congrArg Prod.fst hloop
      have hl2 := congrArg Prod.snd hloop
      simp only [vecAdd_fst, vecAdd_snd, vecNeg_fst, vecNeg_snd] at hl1 hl2
      exact Prod.ext (by rw [vecAdd_fst]; linarith) (by rw [vecAdd_snd]; linarith)
  refine ⟨π, ?_, ?_⟩
  · rw [checkDiscreteWitness_eq]
    dsimp only
    have hcv : inst.checkValid = true := hv
    have hnd_b : (π.all fun c => decide (π.count c = 1)) = true := by
      rw [List.all_eq_true]; intro c hc
      rw [decide_eq_true_eq]
      have h1 := List.nodup_iff_count_le_one.mp hpi_nd c
      have h2 := List.count_pos_iff.mpr hc
      omega
    have hpiInOps_b : (π.all fun c => inst.ops.any fun o => o.2.2 == c) = true := by
      rw [List.all_eq_true]; intro c hc
      rw [List.any_eq_true]
      rcases (hpi_mem_iff c).mp hc with ⟨o, ho, hoc⟩
      exact ⟨o, ho, by simp [hoc]⟩
    have hopsInPi_b : (inst.ops.all fun o => π.any fun c => c == o.2.2) = true := by
      rw [List.all_eq_true]; intro o ho
      rw [List.any_eq_true]
      exact ⟨o.2.2, (hpi_mem_iff o.2.2).mpr ⟨o, ho, rfl⟩, by simp⟩
    set pots := π.map fun c => inst.relaxPot (some c)
    have hpotsOk_b : (π.zipIdx.all fun cs =>
        inst.checkPotEdges (some cs.1) (pots.getD cs.2 [])) = true := by
      rw [List.all_eq_true]; intro ⟨c, s⟩ hmem
      rcases List.getElem_of_mem hmem with ⟨i, hi, heq⟩
      rw [List.getElem_zipIdx] at heq
      have hsi : s = i := by simpa using (congrArg Prod.snd heq).symm
      have hci : c = π[i]'(by simpa using hi) := (congrArg Prod.fst heq).symm
      subst hsi; subst hci
      have hilt : s < π.length := by simpa using hi
      have hget : pots.getD s [] = inst.relaxPot (some π[s]) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hilt]; rfl
      rw [hget]
      have hilt' : s < piFin.length := by simpa [π] using hilt
      have hval : π[s] = (piFin[s]).val := by simp [π]
      rw [hval]; exact hce_all piFin[s]
    simp only [hcv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnd_b, hpiInOps_b, hopsInPi_b,
      Bool.and_self, hpotsOk_b, List.all_eq_true]
    intro ⟨c, s⟩ hmem r1 hr1 r2 hr2
    by_cases hcond : ((r1 != r2) && !(rawIsContracting inst r1 r2)) = true
    · simp only [hcond, ↓reduceIte, Bool.not_eq_true']
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hcond
      rcases List.getElem_of_mem hmem with ⟨i, hi, heq⟩
      rw [List.getElem_zipIdx] at heq
      have hsi : s = i := by simpa using (congrArg Prod.snd heq).symm
      have hci : c = π[i]'(by simpa using hi) := (congrArg Prod.fst heq).symm
      rw [hsi, hci] at *
      have hilt : i < π.length := by simpa using hi
      have hilt' : i < piFin.length := by simpa [π] using hilt
      by_contra hov_t
      have hov_true : affineBoxesOverlap
          (affineEntityBox inst (stepBasePositions inst (pots.take i))
            ((pots.getD i []).map fun e => e.2) r1)
          (affineEntityBox inst (stepBasePositions inst (pots.take i))
            ((pots.getD i []).map fun e => e.2) r2) = true :=
        Bool.eq_true_of_not_eq_false hov_t
      rcases (affineBoxesOverlap_iff _ _).mp hov_true with ⟨α, ⟨hα0, hα1⟩, hov⟩
      let t : ℝ := (d.1 piFin[i] : ℝ) + α
      have hnc : ¬ HasCycleCollisionAt ops d.toContinuous t :=
        fun h => hnocoll ⟨t, Or.inl h⟩
      have hnodePos : ∀ v : Fin S.n,
          nodePosAt ops d.toContinuous t S.anchor v =
            ((((stepBasePositions inst (pots.take i)).getD v.val ((0 : ℤ), (0 : ℤ))).1 : ℝ) +
                ((((pots.getD i []).map fun e => e.2).getD v.val ((0 : ℤ), (0 : ℤ))).1 : ℝ) * α,
             (((stepBasePositions inst (pots.take i)).getD v.val ((0 : ℤ), (0 : ℤ))).2 : ℝ) +
                ((((pots.getD i []).map fun e => e.2).getD v.val ((0 : ℤ), (0 : ℤ))).2 : ℝ) *
                  α) := by
        intro v
        obtain ⟨p⟩ := S.connected S.anchor v
        rw [nodePosAt_eq_of_walk ops d.toContinuous t hnc S.anchor v p,
          stepBasePositions_getD inst hv (pots.take i) v]
        have hvel_eq : ((pots.getD i []).map fun e => e.2).getD v.val (0, 0) =
            ((inst.relaxPot (some (piFin[i]).val)).getD v.val (false, (0, 0))).2 := by
          have hvp : pots.getD i [] = inst.relaxPot (some (piFin[i]).val) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem hilt]; simp [π]
          have hlen_rp : (inst.relaxPot (some (piFin[i]).val)).length = S.n :=
            (inst.relaxPot_spec hv (some (piFin[i]).val)
              (edgeDeltaOpt_some_anti inst hv piFin[i])).1
          rw [hvp, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (hlen_rp.symm ▸ v.isLt)]; rfl
        have hfin_eq : ∀ g : Fin ops.numCouplings → ℝ,
            (∀ c', c'.val ∉ π → g c' = 0) →
            (∑ c' : Fin ops.numCouplings, g c') = ∑ j : Fin piFin.length, g piFin[j.val] := by
          intro g hg0
          let emb : Fin piFin.length ↪ Fin ops.numCouplings :=
            ⟨fun j => piFin[j.val], fun j₁ j₂ heq =>
              Fin.ext ((List.Nodup.getElem_inj_iff hpiFin_nd).mp heq)⟩
          change _ = ∑ j : Fin piFin.length, g (emb j)
          rw [← Finset.sum_map _ emb]
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro c' _ hnot
          apply hg0 c'
          intro hmem
          rw [hpi_mem_iff] at hmem
          have hcf : c' ∈ piFin := by
            simp only [piFin, Finset.mem_sort, activeFin, Finset.mem_filter, Finset.mem_univ,
              true_and]
            exact hmem
          rcases List.getElem_of_mem hcf with ⟨j, hj, heqj⟩
          apply hnot
          rw [Finset.mem_map]
          exact ⟨⟨j, hj⟩, Finset.mem_univ _, heqj⟩
        have hterm : ∀ j : Fin piFin.length,
            progress (d.toContinuous piFin[j.val]) t =
              (if j.val < i then (1 : ℝ) else if j.val = i then α else 0) ∧
            ops.walkCouplingDelta piFin[j.val] p =
              ((inst.relaxPot (some (piFin[j.val]).val)).getD v.val (false, (0, 0))).2 := by
          intro j
          have h0 := (inst.relaxPot_spec hv (some (piFin[j.val]).val)
            (edgeDeltaOpt_some_anti inst hv piFin[j.val])).2.2.1
          have hw := walkCouplingDelta_eq_pot (hce_all piFin[j.val]) p
          refine ⟨?_, ?_⟩
          · rw [DiscreteSchedule.toContinuous_apply]; dsimp only [t]
            split_ifs with hlt heq
            · have hds := hpi_sorted j.val i j.isLt hilt' hlt
              have hle : (d.1 piFin[j.val] : ℝ) + 1 ≤ (d.1 piFin[i] : ℝ) := by exact_mod_cast hds
              exact progress_eq_one_of_le (by linarith)
            · subst heq
              rw [progress_of_mem (by linarith) (by linarith)]; ring
            · have hgt : i < j.val := by omega
              have hds := hpi_sorted i j.val hilt' j.isLt hgt
              have hle : (d.1 piFin[i] : ℝ) + 1 ≤ (d.1 piFin[j.val] : ℝ) := by exact_mod_cast hds
              exact progress_eq_zero_of_le (by linarith)
          · rw [hw, show S.anchor.val = 0 from rfl, h0]
            exact Prod.ext (by simp [vecSub_fst]) (by simp [vecSub_snd])
        have hpref_sum : ∀ sel : (ℤ × ℤ) → ℤ,
            (((pots.take i).map fun pot => sel (pot.getD v.val (false, (0, 0))).2).sum : ℝ) +
              (sel ((inst.relaxPot (some (piFin[i]).val)).getD v.val (false, (0, 0))).2 : ℝ) * α =
            ∑ j : Fin piFin.length,
              (if j.val < i then (1 : ℝ) else if j.val = i then α else 0) *
                (sel ((inst.relaxPot (some (piFin[j.val]).val)).getD
                  v.val (false, (0, 0))).2 : ℝ) := by
          intro sel
          have hsplit : (∑ j : Fin piFin.length,
              (if j.val < i then (1 : ℝ) else if j.val = i then α else 0) *
                (sel ((inst.relaxPot (some (piFin[j.val]).val)).getD
                  v.val (false, (0, 0))).2 : ℝ)) =
              (∑ j ∈ Finset.univ.filter (fun j : Fin piFin.length => j.val < i),
                (sel ((inst.relaxPot (some (piFin[j.val]).val)).getD
                  v.val (false, (0, 0))).2 : ℝ)) +
              (sel ((inst.relaxPot (some (piFin[i]).val)).getD
                v.val (false, (0, 0))).2 : ℝ) * α := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun j : Fin piFin.length => j.val < i)]
            congr 1
            · apply Finset.sum_congr rfl
              intro j hj
              have hlt : j.val < i := (Finset.mem_filter.mp hj).2
              simp [hlt]
            · rw [Finset.sum_eq_single ⟨i, hilt'⟩]
              · simp; ring
              · intro j hj hne
                have hge : ¬ j.val < i := (Finset.mem_filter.mp hj).2
                have hneq : j.val ≠ i := fun h => hne (Fin.ext h)
                simp [hge, hneq]
              · intro h
                exact absurd (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ (⟨i, hilt'⟩ : Fin piFin.length), Nat.lt_irrefl i⟩) h
          rw [hsplit]
          congr 1
          have hmap_pref :
              ((pots.take i).map fun pot => sel (pot.getD v.val (false, (0, 0))).2) =
              (List.finRange i).map fun k =>
                sel ((inst.relaxPot (some (piFin.get ⟨k.val, lt_trans k.isLt hilt'⟩).val)).getD
                  v.val (false, (0, 0))).2 := by
            apply List.ext_getElem
            · simp [pots, π, Nat.min_eq_left (le_of_lt hilt')]
            · intro k hk1 hk2
              have hki : k < i := by simpa using hk2
              simp [pots, π, List.getElem_take]
          rw [hmap_pref, Int.cast_list_sum, List.map_map, ← Fin.sum_univ_def]
          let emb : Fin i ↪ Fin piFin.length :=
            ⟨fun k => ⟨k.val, lt_trans k.isLt hilt'⟩,
              fun a b h => Fin.ext (congrArg (Fin.val : Fin piFin.length → ℕ) h)⟩
          change (∑ k : Fin i, (fun j : Fin piFin.length =>
              (sel ((inst.relaxPot (some (piFin[j.val]).val)).getD v.val (false, (0, 0))).2 : ℝ))
              (emb k)) = _
          rw [← Finset.sum_map Finset.univ emb (fun j : Fin piFin.length =>
            (sel ((inst.relaxPot (some (piFin[j.val]).val)).getD v.val (false, (0, 0))).2 : ℝ))]
          apply Finset.sum_congr
          · ext j
            simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, emb]
            constructor
            · rintro ⟨k, rfl⟩; exact k.isLt
            · intro hlt; exact ⟨⟨j.val, hlt⟩, Fin.ext rfl⟩
          · intro j _; rfl
        have hwx : (walkDisp ops d.toContinuous t p).1 =
            ((((pots.take i).map fun pot => (pot.getD v.val (false, (0, 0))).2.1).sum : ℤ) : ℝ) +
              (((inst.relaxPot (some (piFin[i]).val)).getD v.val (false, (0, 0))).2.1 : ℝ) * α := by
          rw [walkDisp_fst]
          rw [hfin_eq (fun c' => progress (d.toContinuous c') t *
              ((ops.walkCouplingDelta c' p).1 : ℝ)) (fun c' hc' => by
            rw [inactive_coupling_walkDelta_zero (fun o ho hoc =>
              hc' ((hpi_mem_iff c'.val).mpr ⟨o, ho, hoc⟩)) p]; simp)]
          rw [hpref_sum Prod.fst]
          apply Finset.sum_congr rfl
          intro j _
          rw [(hterm j).1, (hterm j).2]
        have hwy : (walkDisp ops d.toContinuous t p).2 =
            ((((pots.take i).map fun pot => (pot.getD v.val (false, (0, 0))).2.2).sum : ℤ) : ℝ) +
              (((inst.relaxPot (some (piFin[i]).val)).getD v.val (false, (0, 0))).2.2 : ℝ) * α := by
          rw [walkDisp_snd]
          rw [hfin_eq (fun c' => progress (d.toContinuous c') t *
              ((ops.walkCouplingDelta c' p).2 : ℝ)) (fun c' hc' => by
            rw [inactive_coupling_walkDelta_zero (fun o ho hoc =>
              hc' ((hpi_mem_iff c'.val).mpr ⟨o, ho, hoc⟩)) p]; simp)]
          rw [hpref_sum Prod.snd]
          apply Finset.sum_congr rfl
          intro j _
          rw [(hterm j).1, (hterm j).2]
        rw [hvel_eq, hwx, hwy]
        ext <;> dsimp <;> push_cast <;> ring
      rcases rawEntities_to_entity (hv := hv) hr1 with ⟨e₁, rfl⟩
      rcases rawEntities_to_entity (hv := hv) hr2 with ⟨e₂, rfl⟩
      rw [affineEntityBox_eval_eq hnodePos e₁, affineEntityBox_eval_eq hnodePos e₂] at hov
      have hene : e₁ ≠ e₂ := fun h => hcond.1 (by rw [h])
      have hencp : ¬ e₁.IsContractingPair e₂ := fun h => by
        have := (rawIsContracting_iff e₁ e₂).mpr h
        rw [this] at hcond; cases hcond.2
      exact hnocoll ⟨t, Or.inr ⟨e₁, e₂, hene, hencp, hov⟩⟩
    · simp [hcond]
  · have hpi_len : π.length ≤ inst.ops.length := by
      have hsub : π.toFinset ⊆ (inst.ops.map fun o => o.2.2).toFinset := by
        intro c hc
        simp only [List.mem_toFinset, List.mem_map] at hc ⊢
        rcases (hpi_mem_iff c).mp hc with ⟨o, ho, hoc⟩
        exact ⟨o, ho, hoc⟩
      calc π.length = π.toFinset.card := (List.toFinset_card_of_nodup hpi_nd).symm
        _ ≤ (inst.ops.map fun o => o.2.2).toFinset.card := Finset.card_le_card hsub
        _ ≤ (inst.ops.map fun o => o.2.2).length := List.toFinset_card_le _
        _ = inst.ops.length := List.length_map _
    have hops_le : inst.ops.length ≤ (encGridInstance inst).length := by
      have h1 : inst.ops.length ≤ (encOpList inst.ops).length := by
        rw [encOpList_eq, length_encList]
        induction inst.ops with
        | nil => simp
        | cons a rest ih => simp; omega
      exact le_trans h1 (encGridInstance_ops_length_le inst)
    have hitem_le : ∀ c ∈ π, (encNat c).length ≤ (encGridInstance inst).length := by
      intro c hc
      rcases (hpi_mem_iff c).mp hc with ⟨o, ho, rfl⟩
      have h1 : (encNat o.2.2).length ≤
          (encPair (encPair encNat encNat) (encPair encBool encNat) o).length := by
        simp only [encPair_apply, List.length_append, length_frame]; omega
      have h2 := length_le_encList_of_mem
        (encPair (encPair encNat encNat) (encPair encBool encNat)) ho
      exact le_trans h1 (le_trans h2 (encGridInstance_ops_length_le inst))
    have hlen := length_encList_le encNat π hitem_le
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    nlinarith

/-! ### Additional restriction checks for Theorem 7 (`AllExpansions` & `CouplingSizeLe B`) -/

/-- Boolean test checking whether all scheduled operations in `inst` are expansions. -/
@[expose] def GridInstance.checkAllExpansions (inst : GridInstance) : Bool :=
  inst.ops.all fun o => o.2.1

/-- Formula for `GridInstance.checkAllExpansions`. -/
theorem GridInstance.checkAllExpansions_eq (inst : GridInstance) :
    inst.checkAllExpansions = inst.ops.all fun o => o.2.1 := rfl

/-- Semantic agreement of `checkAllExpansions` with `OpSystem.AllExpansions`. -/
theorem GridInstance.checkAllExpansions_iff (inst : GridInstance) (hv : inst.Valid) :
    inst.checkAllExpansions = true ↔ (inst.toOpSystem hv).AllExpansions := by
  unfold GridInstance.checkAllExpansions
  rw [OpSystem.allExpansions_iff, List.all_eq_true]
  constructor
  · intro h u v k hop
    rw [inst.toOpSystem_op hv] at hop
    cases hf : inst.findOp u.val v.val with
    | none => simp [hf] at hop
    | some o =>
      rw [hf] at hop
      have htrue := h o (inst.findOp_spec u.val v.val o hf).1
      simp only [htrue, ↓reduceIte, Option.map_some, Option.some.injEq] at hop
      exact hop.symm
  · intro h o ho
    rcases (inst.valid_parts hv).2.2.2.2.1 o ho with ⟨h1lt, h2lt, _, _⟩
    let u : Fin (inst.toShape hv).n := ⟨o.1.1, h1lt⟩
    let v : Fin (inst.toShape hv).n := ⟨o.1.2, h2lt⟩
    have hf : inst.findOp u.val v.val = some o := by
      have his : (inst.findOp u.val v.val).isSome = true := by
        rw [GridInstance.findOp_eq, List.find?_isSome]; exact ⟨o, ho, by simp [u, v]⟩
      rcases Option.isSome_iff_exists.mp his with ⟨o', ho'⟩
      rcases inst.findOp_spec u.val v.val o' ho' with ⟨ho'_mem, hp'⟩
      have hzip : (inst.positions[o.1.1], o.1.1) ∈ inst.positions.zipIdx := by
        rw [List.mem_iff_getElem]; exact ⟨o.1.1, by simp [h1lt], by simp⟩
      have hlen := (inst.valid_parts hv).2.2.2.2.2 _ hzip
      set flt := inst.ops.filter fun x => x.1.1 == o.1.1 || x.1.2 == o.1.1
      have hm1 : o ∈ flt := List.mem_filter.mpr ⟨ho, by simp⟩
      have hm2 : o' ∈ flt := List.mem_filter.mpr ⟨ho'_mem, by
        rcases hp' with ⟨a, _⟩ | ⟨_, a⟩ <;> simp [u, a]⟩
      have heq : o' = o := by
        cases hflt : flt with
        | nil => rw [hflt] at hm1; cases hm1
        | cons a rest =>
          rw [hflt] at hlen hm1 hm2
          cases rest with
          | nil => simp only [List.mem_singleton] at hm1 hm2; exact hm2.trans hm1.symm
          | cons b rest' => simp at hlen
      rw [ho', heq]
    have hk := h u v (if o.2.1 then .expand else .contract) (by
      rw [inst.toOpSystem_op hv, hf]; rfl)
    cases hb : o.2.1
    · simp [hb] at hk
    · rfl

private theorem length_filter_le_of_imp {α : Type*} (p q : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    simp only [List.filter_cons]
    cases hp : p a
    · cases q a <;> simp <;> omega
    · have hq : q a = true := h a (List.mem_cons_self ..) hp
      simp [hq]; omega

/-- Boolean test checking whether every coupling group has at most `B` undirected edges. -/
@[expose] def GridInstance.checkCouplingSizeLe (B : ℕ) (inst : GridInstance) : Bool :=
  inst.ops.all fun o => decide ((inst.ops.filter fun o' => o'.2.2 == o.2.2).length ≤ B)

/-- Formula for `GridInstance.checkCouplingSizeLe`. -/
theorem GridInstance.checkCouplingSizeLe_eq (B : ℕ) (inst : GridInstance) :
    inst.checkCouplingSizeLe B =
      inst.ops.all fun o => decide ((inst.ops.filter fun o' => o'.2.2 == o.2.2).length ≤ B) := rfl

/-- Semantic agreement of `checkCouplingSizeLe B` with `OpSystem.CouplingSizeLe B`. -/
theorem GridInstance.checkCouplingSizeLe_iff (B : ℕ) (inst : GridInstance) (hv : inst.Valid) :
    inst.checkCouplingSizeLe B = true ↔ (inst.toOpSystem hv).CouplingSizeLe B := by
  have hops_range := (inst.valid_parts hv).2.2.2.2.1
  have hops_disj := (inst.valid_parts hv).2.2.2.2.2
  have hfind_eq : ∀ o ∈ inst.ops, inst.findOp o.1.1 o.1.2 = some o := by
    intro o ho
    have h1lt := (hops_range o ho).1
    have his : (inst.findOp o.1.1 o.1.2).isSome = true := by
      rw [GridInstance.findOp_eq, List.find?_isSome]; exact ⟨o, ho, by simp⟩
    rcases Option.isSome_iff_exists.mp his with ⟨o', ho'⟩
    rcases inst.findOp_spec o.1.1 o.1.2 o' ho' with ⟨ho'_mem, hp'⟩
    have hzip : (inst.positions[o.1.1], o.1.1) ∈ inst.positions.zipIdx := by
      rw [List.mem_iff_getElem]; exact ⟨o.1.1, by simp [h1lt], by simp⟩
    have hlen := hops_disj _ hzip
    set flt := inst.ops.filter fun x => x.1.1 == o.1.1 || x.1.2 == o.1.1
    have hm1 : o ∈ flt := List.mem_filter.mpr ⟨ho, by simp⟩
    have hm2 : o' ∈ flt := List.mem_filter.mpr ⟨ho'_mem, by
      rcases hp' with ⟨a, _⟩ | ⟨_, a⟩ <;> simp [a]⟩
    have heq : o' = o := by
      cases hflt : flt with
      | nil => rw [hflt] at hm1; cases hm1
      | cons a rest =>
        rw [hflt] at hlen hm1 hm2
        cases rest with
        | nil => simp only [List.mem_singleton] at hm1 hm2; exact hm2.trans hm1.symm
        | cons b rest' => simp at hlen
    rw [ho', heq]
  have hops_nd : inst.ops.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro o
    by_cases ho : o ∈ inst.ops
    · have h1lt := (hops_range o ho).1
      have hzip : (inst.positions[o.1.1], o.1.1) ∈ inst.positions.zipIdx := by
        rw [List.mem_iff_getElem]; exact ⟨o.1.1, by simp [h1lt], by simp⟩
      have hlen := hops_disj _ hzip
      dsimp only at hlen
      have hcnt : inst.ops.count o ≤
          (inst.ops.filter fun x => x.1.1 == o.1.1 || x.1.2 == o.1.1).length := by
        rw [List.count_eq_length_filter]
        exact length_filter_le_of_imp _ _ _ fun x _ hx => by
          have heq : x = o := beq_iff_eq.mp hx
          subst heq; simp
      omega
    · rw [List.count_eq_zero.mpr ho]; omega
  have hcard_eq : ∀ c : Fin (inst.toOpSystem hv).numCouplings,
      (Finset.univ.filter fun p : Fin (inst.toShape hv).n × Fin (inst.toShape hv).n =>
        p.1 < p.2 ∧ (inst.toOpSystem hv).coupling p.1 p.2 = some c).card =
      (inst.ops.filter fun o' => o'.2.2 == c.val).length := by
    intro c
    let S_c := Finset.univ.filter fun p : Fin (inst.toShape hv).n × Fin (inst.toShape hv).n =>
      p.1 < p.2 ∧ (inst.toOpSystem hv).coupling p.1 p.2 = some c
    let L_c := inst.ops.filter fun o' => o'.2.2 == c.val
    have hL_nd : L_c.Nodup := hops_nd.filter _
    rw [← List.toFinset_card_of_nodup hL_nd]
    apply Finset.card_bij
      (fun (p : Fin (inst.toShape hv).n × Fin (inst.toShape hv).n)
        (hp : p ∈ S_c) =>
        (inst.findOp p.1.val p.2.val).get (by
          have hc := (Finset.mem_filter.mp hp).2.2
          have hmap := congrArg (Option.map Fin.val) hc
          rw [inst.toOpSystem_coupling_map hv] at hmap
          cases hf : inst.findOp p.1.val p.2.val with
          | none => simp [hf] at hmap
          | some _ => rfl))
    · intro p hp
      have hc := (Finset.mem_filter.mp hp).2.2
      have hmap := congrArg (Option.map Fin.val) hc
      rw [inst.toOpSystem_coupling_map hv] at hmap
      generalize_proofs hget
      rcases Option.isSome_iff_exists.mp hget with ⟨o, hf⟩
      rw [hf] at hmap
      simp only [Option.map_some, Option.some.injEq] at hmap
      simp only [hf, Option.get_some, L_c, List.mem_toFinset, List.mem_filter, beq_iff_eq]
      exact ⟨(inst.findOp_spec p.1.val p.2.val o hf).1, hmap⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hlt₁ := (Finset.mem_filter.mp hp₁).2.1
      have hlt₂ := (Finset.mem_filter.mp hp₂).2.1
      generalize_proofs hg₁ hg₂ at heq
      rcases Option.isSome_iff_exists.mp hg₁ with ⟨o₁, hf₁⟩
      rcases Option.isSome_iff_exists.mp hg₂ with ⟨o₂, hf₂⟩
      simp only [hf₁, hf₂, Option.get_some] at heq
      subst heq
      rcases (inst.findOp_spec p₁.1.val p₁.2.val o₁ hf₁).2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
        rcases (inst.findOp_spec p₂.1.val p₂.2.val o₁ hf₂).2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · have : p₁.1.val < p₁.2.val := hlt₁; have : p₂.1.val < p₂.2.val := hlt₂; omega
      · have : p₁.1.val < p₁.2.val := hlt₁; have : p₂.1.val < p₂.2.val := hlt₂; omega
      · exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro o ho
      simp only [L_c, List.mem_toFinset, List.mem_filter, beq_iff_eq] at ho
      rcases ho with ⟨ho_mem, hoc⟩
      rcases hops_range o ho_mem with ⟨h1lt, h2lt, hadj, _⟩
      have hne : o.1.1 ≠ o.1.2 := by
        rw [GridInstance.adjBool_eq] at hadj
        simp only [Bool.and_eq_true, bne_iff_ne] at hadj; exact hadj.1
      by_cases hlt : o.1.1 < o.1.2
      · let p : Fin (inst.toShape hv).n × Fin (inst.toShape hv).n := (⟨o.1.1, h1lt⟩, ⟨o.1.2, h2lt⟩)
        have hfp : inst.findOp p.1.val p.2.val = some o := hfind_eq o ho_mem
        have hcp : (inst.toOpSystem hv).coupling p.1 p.2 = some c := by
          have hmap := inst.toOpSystem_coupling_map hv p.1 p.2
          rw [hfp] at hmap
          cases hco : (inst.toOpSystem hv).coupling p.1 p.2 with
          | none => simp [hco] at hmap
          | some c' =>
            rw [hco] at hmap; simp only [Option.map_some, Option.some.injEq] at hmap
            exact congrArg some (Fin.ext (hmap.trans hoc))
        refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hcp⟩, ?_⟩
        simp [hfp]
      · let p : Fin (inst.toShape hv).n × Fin (inst.toShape hv).n := (⟨o.1.2, h2lt⟩, ⟨o.1.1, h1lt⟩)
        have hfp : inst.findOp p.1.val p.2.val = some o := by
          rw [inst.findOp_symm]; exact hfind_eq o ho_mem
        have hcp : (inst.toOpSystem hv).coupling p.1 p.2 = some c := by
          have hmap := inst.toOpSystem_coupling_map hv p.1 p.2
          rw [hfp] at hmap
          cases hco : (inst.toOpSystem hv).coupling p.1 p.2 with
          | none => simp [hco] at hmap
          | some c' =>
            rw [hco] at hmap; simp only [Option.map_some, Option.some.injEq] at hmap
            exact congrArg some (Fin.ext (hmap.trans hoc))
        have hlt' : p.1 < p.2 := by change o.1.2 < o.1.1; omega
        refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt', hcp⟩, ?_⟩
        simp [hfp]
  unfold GridInstance.checkCouplingSizeLe
  rw [OpSystem.couplingSizeLe_iff]
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h c
    rw [hcard_eq c]
    cases hflt : inst.ops.filter fun o' => o'.2.2 == c.val with
    | nil => simp
    | cons o rest =>
      have hm : o ∈ inst.ops.filter fun o' => o'.2.2 == c.val := by rw [hflt]; simp
      rcases List.mem_filter.mp hm with ⟨ho, hoc⟩
      have hoc' : o.2.2 = c.val := beq_iff_eq.mp hoc
      have hb := h o ho
      rw [hoc', hflt] at hb; exact hb
  · intro h o ho
    let c : Fin (inst.toOpSystem hv).numCouplings := ⟨o.2.2, (hops_range o ho).2.2.2⟩
    have hc := h c
    rw [hcard_eq c] at hc; exact hc

/-- Polynomial-time witness checker for `DiscreteCollisionFreeHorizExpConstSet B`. -/
@[expose] def checkDiscreteHorizExpConstWitness (B : ℕ) (p : GridInstance × List ℕ) : Bool :=
  p.1.checkAllHorizontal && p.1.checkAllExpansions && p.1.checkCouplingSizeLe B &&
    checkDiscreteWitness p

/-- `checkDiscreteHorizExpConstWitness B` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_checkDiscreteHorizExpConstWitness (B : ℕ) :
    ComputableInPolyTime (checkDiscreteHorizExpConstWitness B)
      (encPair encGridInstance (encList encNat)) encBool := by
  unfold checkDiscreteHorizExpConstWitness
  let encP := encPair encGridInstance (encList encNat)
  let encOp := encPair (encPair encNat encNat) (encPair encBool encNat)
  have hinst := ComputableInPolyTime.fst' (ComputableInPolyTime.id' (encIn := encP))
  have hallH : ComputableInPolyTime GridInstance.checkAllHorizontal encGridInstance encBool := by
    have hfun : GridInstance.checkAllHorizontal = fun inst =>
        inst.ops.all fun o =>
          (inst.positions.getD o.1.1 (0, 0)).2 == (inst.positions.getD o.1.2 (0, 0)).2 :=
      funext GridInstance.checkAllHorizontal_eq
    rw [hfun]
    let encQ := encPair encGridInstance encOp
    have hq := ComputableInPolyTime.id' (encIn := encQ)
    have hpos := encGridInstance_positions_polyTime (ComputableInPolyTime.fst' hq)
    let encPt := encPair encIntBin encIntBin
    have hg1 := ComputableInPolyTime.listGetD_binary (encA := encPt) ((0 : ℤ), (0 : ℤ)) hpos
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hq)))
    have hg2 := ComputableInPolyTime.listGetD_binary (encA := encPt) ((0 : ℤ), (0 : ℤ)) hpos
      (ComputableInPolyTime.snd' (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hq)))
    have htest := ComputableInPolyTime.beq (encA := encQ) (encB := encIntBin)
      (ComputableInPolyTime.snd' hg1) (ComputableInPolyTime.snd' hg2)
    exact ComputableInPolyTime.allWith htest (ComputableInPolyTime.id' (encIn := encGridInstance))
      (encGridInstance_ops_polyTime (ComputableInPolyTime.id' (encIn := encGridInstance)))
  have hallE : ComputableInPolyTime GridInstance.checkAllExpansions encGridInstance encBool := by
    unfold GridInstance.checkAllExpansions
    let encQ := encPair encBool encOp
    have hq := ComputableInPolyTime.id' (encIn := encQ)
    exact ComputableInPolyTime.allWith
      (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hq)))
      (ComputableInPolyTime.const (encIn := encGridInstance) (encOut := encBool) false)
      (encGridInstance_ops_polyTime (ComputableInPolyTime.id' (encIn := encGridInstance)))
  have hcsz : ComputableInPolyTime (GridInstance.checkCouplingSizeLe B)
      encGridInstance encBool := by
    unfold GridInstance.checkCouplingSizeLe
    let encQ := encPair encGridInstance encOp
    let encR := encPair encQ encOp
    have hr := ComputableInPolyTime.id' (encIn := encR)
    have hpred := ComputableInPolyTime.beq (encA := encR) (encB := encNat)
      (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hr)))
      (ComputableInPolyTime.snd' (ComputableInPolyTime.snd'
        (ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hr))))
    have hq := ComputableInPolyTime.id' (encIn := encQ)
    have hflt := ComputableInPolyTime.filterWithInput
      (list := fun q : GridInstance × ((ℕ × ℕ) × (Bool × ℕ)) => q.1.ops)
      (test := fun q o' => o'.2.2 == q.2.2.2)
      (encGridInstance_ops_polyTime (ComputableInPolyTime.fst' hq)) hpred
    have htest := ComputableInPolyTime.unary_le'
      ((ComputableInPolyTime.length_list encOp).comp hflt)
      (ComputableInPolyTime.const (encIn := encQ) (encOut := encUnary) B)
    exact ComputableInPolyTime.allWith htest (ComputableInPolyTime.id' (encIn := encGridInstance))
      (encGridInstance_ops_polyTime (ComputableInPolyTime.id' (encIn := encGridInstance)))
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (hallH.comp hinst) (hallE.comp hinst))
      (hcsz.comp hinst))
    computableInPolyTime_checkDiscreteWitness

/-! ### `NP` membership theorems -/

/-- **Discrete Collision-free Schedule** belongs to `Cslib.Complexity.NP encGridInstance`. -/
theorem discreteCollisionFree_in_NP :
    DiscreteCollisionFreeSet ∈ Cslib.Complexity.NP encGridInstance := by
  exact Cslib.Complexity.mem_NP_of_check
    (p := 2 * Polynomial.X ^ 2 + Polynomial.X + 1)
    (Decoder.list Decoder.nat)
    computableInPolyTime_checkDiscreteWitness
    checkDiscreteWitness_sound
    checkDiscreteWitness_complete

/-- **Discrete Collision-free Schedule** restricted to horizontal expansions with coupling size at
most `B` belongs to `Cslib.Complexity.NP encGridInstance` (the `NP` membership half of
**Theorem 7** of `arXiv:2305.01015`). -/
theorem discreteCollisionFreeHorizExpConst_in_NP (B : ℕ) :
    DiscreteCollisionFreeHorizExpConstSet B ∈ Cslib.Complexity.NP encGridInstance := by
  refine Cslib.Complexity.mem_NP_of_check
    (p := 2 * Polynomial.X ^ 2 + Polynomial.X + 1)
    (Decoder.list Decoder.nat)
    (computableInPolyTime_checkDiscreteHorizExpConstWitness B)
    (fun inst π hchk => ?_)
    (fun inst hmem => ?_)
  · unfold checkDiscreteHorizExpConstWitness at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases checkDiscreteWitness_sound inst π hchk.2 with ⟨hv, hcf⟩
    exact ⟨hv, (inst.checkAllHorizontal_iff hv).mp hchk.1.1.1,
      (inst.checkAllExpansions_iff hv).mp hchk.1.1.2,
      (inst.checkCouplingSizeLe_iff B hv).mp hchk.1.2, hcf⟩
  · rcases hmem with ⟨hv, hH, hE, hC, hcf⟩
    rcases checkDiscreteWitness_complete inst ⟨hv, hcf⟩ with ⟨π, hchk, hlen⟩
    refine ⟨π, ?_, hlen⟩
    unfold checkDiscreteHorizExpConstWitness
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨(inst.checkAllHorizontal_iff hv).mpr hH,
      (inst.checkAllExpansions_iff hv).mpr hE⟩,
      (inst.checkCouplingSizeLe_iff B hv).mpr hC⟩, hchk⟩

end

end Papers.arxiv_2305_01015
