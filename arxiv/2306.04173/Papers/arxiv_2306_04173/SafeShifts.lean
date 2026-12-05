module

/- Source paper attribution (adapted work):
   Adapted from: Clinton T. Conley, Jan Grebík, and Oleg Pikhurko,
   "Local version of Vizing's theorem for multi-graphs", arXiv:2306.04173v1,
   https://arxiv.org/abs/2306.04173 (J. Graph Theory, https://doi.org/10.1002/jgt.23155).
   Copyright (c) 2023-2024 Clinton T. Conley, Jan Grebík, and Oleg Pikhurko,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2306_04173.PartialColoring

/-!
# $\phi$-Chains, Colour Shifts, $\phi$-Safe Chains, and Safe Shifts

Formalization of $\phi$-chains, colour shifts along chains, $\phi$-safe chains, and Lemma 2.1
(`lm:GoodShift`, safe-shift preservation of proper local `[k]`-colourings and potential
monotonicity / equality characterization) from Section 2 of Clinton T. Conley, Jan Grebík, and
Oleg Pikhurko, *"Local version of Vizing's theorem for multi-graphs"* (`arXiv:2306.04173v1`),
in standard Lean axioms.

## Main declarations

- `isPhiChain_singleton_iff`, `isPhiChain_pair_iff`, `chainShift_singleton_of_none`,
  `chainShift_pair`, `chainShift_append_cons`, `chainShift_of_notMem`, `chainShift_getLast`,
  `chainShift_getElem_of_lt`, `isSome_chainShift_iff_of_isPhiChain`,
  `isPhiChain_drop_chainShift_take`: structural and domain lemmas for $\phi$-chains and
  `chainShift` (Sec. 2, lines 232–233).
- `isSafeChain_singleton_iff`, `isSafeChain_pair_iff`, `isSafeChain_cons_cons_iff`,
  `isSafeChain_take`, `isSafeChain_append_cons`: structural lemmas for $\phi$-safe chains
  (Sec. 2, lines 234–238).
- `goodShift`, `goodShift_lt_iff`, `isProperLocalKColoring_chainShift_of_isSafeChain`,
  `potential_chainShift_le_of_isSafeChain`: safe-shift preservation and potential monotonicity /
  strict-decrease characterization (`\label{lm:GoodShift}`, Sec. 2, lines 246–253).
-/

public section

namespace Papers.arxiv_2306_04173

open Finset Set
open scoped Graph

section ChainsAndShifts

variable {α β : Type*} {G : Graph α β}

/-! ### 1. $\phi$-Chains and Colour Shifts -/

/-- A singleton list `[e]` is a $\phi$-chain iff `e` is uncoloured under `ϕ`. -/
@[simp]
theorem isPhiChain_singleton_iff {ϕ : E(G) → Option ℕ+} {e : E(G)} :
    IsPhiChain G ϕ [e] ↔ ϕ e = none := by
  rw [isPhiChain_iff]
  exact ⟨fun h ↦ h.2.2.1 (List.cons_ne_nil _ _), fun h0 ↦
    ⟨List.cons_ne_nil _ _, List.nodup_singleton _, fun _ ↦ h0,
      fun i hi _ ↦ by simp at hi; omega, fun i hi ↦ by simp at hi⟩⟩

/-- A two-edge list `[e₁, e₂]` is a $\phi$-chain iff `e₁ ≠ e₂`, `ϕ e₁ = none`,
`(ϕ e₂).isSome`, and `e₁, e₂` share a unique vertex. -/
@[simp]
theorem isPhiChain_pair_iff {ϕ : E(G) → Option ℕ+} {e₁ e₂ : E(G)} :
    IsPhiChain G ϕ [e₁, e₂] ↔
      e₁ ≠ e₂ ∧ ϕ e₁ = none ∧ (ϕ e₂).isSome ∧ ∃! x : α, G.Inc e₁.1 x ∧ G.Inc e₂.1 x := by
  rw [isPhiChain_iff]
  refine ⟨fun ⟨_, hnd, h0, hpos, huniq⟩ ↦ ?_, fun ⟨hne, h0, hsome, huniq⟩ ↦ ?_⟩
  · exact ⟨(List.nodup_cons.mp hnd).1 ∘ List.mem_singleton.mpr,
      h0 (List.cons_ne_nil _ _), hpos 1 (by simp) Nat.one_pos, huniq 0 (by simp)⟩
  · refine ⟨List.cons_ne_nil _ _, by simp [hne], fun _ ↦ h0, fun i hi _ ↦ ?_, fun i hi ↦ ?_⟩
    · match i with | 0 => omega | 1 => simpa using hsome | _ + 2 => simp at hi
    · match i with | 0 => simpa using huniq | _ + 1 => simp at hi

/-- Shifting `ϕ` along `[e]` when `ϕ e = none` leaves `ϕ` unchanged. -/
@[simp]
theorem chainShift_singleton_of_none {ϕ : E(G) → Option ℕ+} {e : E(G)} (he : ϕ e = none) :
    chainShift ϕ [e] = ϕ := by
  ext f; by_cases hf : f = e
  · subst hf; simp [he]
  · simp [hf]

/-- Shifting `ϕ` along `[e₁, e₂]` agrees with `stepShift ϕ e₁ e₂`. -/
theorem chainShift_pair (ϕ : E(G) → Option ℕ+) (e₁ e₂ : E(G)) :
    chainShift ϕ [e₁, e₂] = stepShift ϕ e₁ e₂ := by
  ext f; rw [chainShift_cons_cons]; by_cases h2 : f = e₂
  · subst h2; simp
  · simp [h2]

/-- Junction composition law for `chainShift`: shifting along `L₁ ++ e :: L₂` factors through
`L₁ ++ [e]` followed by `e :: L₂`. -/
theorem chainShift_append_cons (ϕ : E(G) → Option ℕ+) (L₁ : List E(G)) (e : E(G))
    (L₂ : List E(G)) :
    chainShift ϕ (L₁ ++ e :: L₂) = chainShift (chainShift ϕ (L₁ ++ [e])) (e :: L₂) := by
  induction L₁ generalizing ϕ with
  | nil =>
    cases L₂ with
    | nil => ext f; by_cases hf : f = e; · subst hf; simp
             · simp [hf]
    | cons e₂ rest =>
      simp only [List.nil_append, chainShift_cons_cons]; congr 1
      ext f; by_cases h2 : f = e₂; · subst h2; simp
      by_cases h1 : f = e; · subst h1; simp [stepShift_apply_left _ h2, Ne.symm h2]
      simp [h1, h2]
  | cons e₁ rest ih =>
    cases rest with
    | nil => exact ih (stepShift ϕ e₁ e)
    | cons e₂ rest' => exact ih (stepShift ϕ e₁ e₂)

/-- An edge `f ∉ C` retains its colour `ϕ f` under `chainShift ϕ C`. -/
theorem chainShift_of_notMem (ϕ : E(G) → Option ℕ+) (C : List E(G)) {f : E(G)} (hf : f ∉ C) :
    chainShift ϕ C f = ϕ f :=
  match C with
  | [] => rfl
  | [_] => chainShift_singleton_of_ne ϕ fun h ↦ hf (h ▸ List.mem_singleton_self _)
  | e₁ :: e₂ :: rest => by
    rw [chainShift_cons_cons,
      chainShift_of_notMem _ (e₂ :: rest) fun h ↦ hf (List.mem_cons_of_mem _ h)]
    exact stepShift_apply_of_ne ϕ (fun h ↦ hf (h ▸ List.mem_cons_self))
      (fun h ↦ hf (h ▸ List.mem_cons_of_mem _ List.mem_cons_self))

/-- The last edge of a nonempty list `C` is uncoloured under `chainShift ϕ C`. -/
theorem chainShift_getLast (ϕ : E(G) → Option ℕ+) {C : List E(G)} (hC : C ≠ []) :
    chainShift ϕ C (C.getLast hC) = none :=
  match C with
  | [] => absurd rfl hC
  | [_] => by simp
  | e₁ :: e₂ :: rest => by
    rw [List.getLast_cons (List.cons_ne_nil _ _), chainShift_cons_cons]
    exact chainShift_getLast (stepShift ϕ e₁ e₂) (List.cons_ne_nil _ _)

/-- For a `Nodup` list `C` and `i + 1 < C.length`, `chainShift ϕ C (C[i]) = ϕ (C[i + 1])`. -/
theorem chainShift_getElem_of_lt (ϕ : E(G) → Option ℕ+) {C : List E(G)} (hnd : C.Nodup)
    {i : ℕ} (hi : i + 1 < C.length) :
    chainShift ϕ C (C[i]'(Nat.lt_of_succ_lt hi)) = ϕ (C[i + 1]'hi) :=
  match C with
  | [] | [_] => by simp at hi
  | e₁ :: e₂ :: rest => by
    have h1not := (List.nodup_cons.mp hnd).1; have hnd' := (List.nodup_cons.mp hnd).2
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, chainShift_cons_cons]
      have hne12 : e₁ ≠ e₂ := fun h ↦ h1not (by rw [h]; exact List.mem_cons_self)
      rw [chainShift_of_notMem _ (e₂ :: rest) h1not, stepShift_apply_left ϕ hne12]
    | succ j =>
      simp only [List.getElem_cons_succ, chainShift_cons_cons]
      have hj : j + 1 < (e₂ :: rest).length := by simpa using hi
      have hrec := chainShift_getElem_of_lt (stepShift ϕ e₁ e₂) hnd' hj
      have hnot1 : (e₂ :: rest)[j + 1]'hj ≠ e₁ := fun h ↦
        h1not (by rw [← h]; exact List.getElem_mem _)
      have hnot2 : (e₂ :: rest)[j + 1]'hj ≠ e₂ := fun h ↦ by
        have h' : (e₂ :: rest)[j + 1]'hj = (e₂ :: rest)[0]'(by simp) := h
        have := (List.Nodup.getElem_inj_iff hnd').mp h'; omega
      rwa [stepShift_apply_of_ne ϕ hnot1 hnot2] at hrec

/-- Domain identity for `chainShift ϕ C` along a `ϕ`-chain `C` of length at least `2`. -/
theorem isSome_chainShift_iff_of_isPhiChain {ϕ : E(G) → Option ℕ+} {C : List E(G)}
    (hC : IsPhiChain G ϕ C) (hlen : 2 ≤ C.length) (f : E(G)) :
    (chainShift ϕ C f).isSome ↔ ((ϕ f).isSome ∧ f ≠ C.getLast hC.1) ∨ f = C[0]'(by omega) := by
  have hphi := isPhiChain_iff.mp hC
  by_cases hfC : f ∈ C
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hfC
    by_cases hilast : i + 1 < C.length
    · rw [chainShift_getElem_of_lt ϕ hphi.2.1 hilast]
      have hsome := hphi.2.2.2.1 (i + 1) hilast (Nat.succ_pos i)
      have hne_last : C[i] ≠ C.getLast hC.1 := by
        rw [List.getLast_eq_getElem]; intro h
        have := (List.Nodup.getElem_inj_iff hphi.2.1).mp h; omega
      cases i with
      | zero => simp [hsome]
      | succ j => simp [hsome, hphi.2.2.2.1 (j + 1) hi (Nat.succ_pos j), hne_last]
    · have hlast : C[i] = C.getLast hC.1 := by rw [List.getLast_eq_getElem]; congr 1; omega
      rw [hlast, chainShift_getLast ϕ hC.1]
      have hne0 : C.getLast hC.1 ≠ C[0] := by
        rw [List.getLast_eq_getElem]; intro h
        have := (List.Nodup.getElem_inj_iff hphi.2.1).mp h; omega
      simp [hne0]
  · rw [chainShift_of_notMem ϕ C hfC]
    have hne_last : f ≠ C.getLast hC.1 := fun h ↦ hfC (h ▸ List.getLast_mem hC.1)
    have hne0 : f ≠ C[0]'(by omega) := fun h ↦ hfC (h ▸ List.getElem_mem _)
    simp [hne_last, hne0]

/-- Shifting a `ϕ`-chain `C` along a prefix `C.take (m + 1)` leaves a `ϕ'`-chain `C.drop m`. -/
theorem isPhiChain_drop_chainShift_take {ϕ : E(G) → Option ℕ+} {C : List E(G)}
    (hC : IsPhiChain G ϕ C) {m : ℕ} (hm : m < C.length) :
    IsPhiChain G (chainShift ϕ (C.take (m + 1))) (C.drop m) := by
  have hphi := isPhiChain_iff.mp hC
  have hne_drop : C.drop m ≠ [] := fun h ↦ by
    have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this; omega
  have hne_take : C.take (m + 1) ≠ [] := fun h ↦ by
    have := congrArg List.length h; simp only [List.length_take, List.length_nil] at this; omega
  rw [isPhiChain_iff]
  refine ⟨hne_drop, hphi.2.1.drop, fun _ ↦ ?_, fun i hi hpos ↦ ?_, fun i hi ↦ ?_⟩
  · have hlast : (C.take (m + 1)).getLast hne_take = C[m]'hm := by
      rw [List.getLast_eq_getElem]; simp only [List.length_take, List.getElem_take]; congr 1; omega
    have h0 : (C.drop m)[0]'(List.length_pos_of_ne_nil hne_drop) = C[m]'hm := by
      simp [List.getElem_drop]
    rw [h0, ← hlast]; exact chainShift_getLast ϕ hne_take
  · simp only [List.length_drop] at hi; rw [List.getElem_drop]
    have hnot : C[m + i]'(by omega) ∉ C.take (m + 1) := fun hmem ↦ by
      obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hmem
      simp only [List.length_take, List.getElem_take] at hj hj_eq
      have := (List.Nodup.getElem_inj_iff hphi.2.1).mp hj_eq; omega
    rw [chainShift_of_notMem ϕ (C.take (m + 1)) hnot]
    exact hphi.2.2.2.1 (m + i) (by omega) (by omega)
  · simp only [List.length_drop] at hi
    simpa [List.getElem_drop, Nat.add_assoc] using hphi.2.2.2.2 (m + i) (by omega)

/-! ### 2. $\phi$-Safe Chains and Safe Shifts (`lm:GoodShift`) -/

private theorem isSafeTwoChain_existsUnique_shared [G.Loopless] {ϕ : E(G) → Option ℕ+}
    {e e' : E(G)} (h : IsSafeTwoChain G ϕ e e') : ∃! w : α, G.Inc e.1 w ∧ G.Inc e'.1 w := by
  obtain ⟨x, _, _, _, hxy, hxz, hyz, _, _, _, _⟩ := isSafeTwoChain_iff.mp h
  refine ⟨x, ⟨hxy.inc_left, hxz.inc_left⟩, fun w ⟨hw1, hw2⟩ ↦ ?_⟩
  rcases hw1.eq_or_eq_of_isLink hxy with rfl | rfl; · rfl
  rcases hw2.eq_or_eq_of_isLink hxz with rfl | rfl
  · exact absurd rfl hxy.ne
  · exact absurd rfl hyz

/-- A singleton list `[e]` is a $\phi$-safe chain iff `ϕ e = none`. -/
@[simp]
theorem isSafeChain_singleton_iff {ϕ : E(G) → Option ℕ+} {e : E(G)} :
    IsSafeChain G ϕ [e] ↔ ϕ e = none := by
  rw [isSafeChain_iff]
  exact ⟨fun h ↦ isPhiChain_singleton_iff.mp h.1, fun h0 ↦
    ⟨isPhiChain_singleton_iff.mpr h0, fun _ hi ↦ by simp at hi⟩⟩

private theorem isSafeTwoChain_uncolor_head {ϕ : E(G) → Option ℕ+} {e e' : E(G)}
    (hne : e ≠ e') (hnone : ϕ e = none) :
    IsSafeTwoChain G (chainShift ϕ [e]) e e' ↔ IsSafeTwoChain G ϕ e e' := by
  simp only [isSafeTwoChain_iff, isColorMissing_iff, chainShift_singleton_self,
    chainShift_singleton_of_ne ϕ hne.symm]
  refine exists₄_congr fun _ y _ c ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun ⟨_, h2⟩ ↦ ⟨hnone, h2.1, h2.2.1, fun f hf hfc ↦ ?_⟩,
      fun ⟨_, h2⟩ ↦ ⟨by simp, h2.1, h2.2.1, fun f hf hfc ↦ ?_⟩⟩
  · by_cases hfe : f = e; · subst hfe; cases hnone.symm.trans hfc
    exact h2.2.2 hf (by simpa [hfe] using hfc)
  · by_cases hfe : f = e; · subst hfe; simp at hfc
    exact h2.2.2 hf (by simpa [hfe] using hfc)

/-- A two-edge list `[e, e']` in a loopless multigraph is a $\phi$-safe chain iff
`IsSafeTwoChain G ϕ e e'`. -/
@[simp]
theorem isSafeChain_pair_iff [G.Loopless] {ϕ : E(G) → Option ℕ+} {e e' : E(G)} :
    IsSafeChain G ϕ [e, e'] ↔ IsSafeTwoChain G ϕ e e' := by
  rw [isSafeChain_iff, isPhiChain_pair_iff]
  refine ⟨fun ⟨⟨hne, hnone, _, _⟩, hstep⟩ ↦
      (isSafeTwoChain_uncolor_head hne hnone).mp (by simpa using hstep 0 (by simp)), fun h ↦ ?_⟩
  obtain ⟨x, y, z, c, hxy, hxz, hyz, hnone, hce', hloc, hmiss⟩ := isSafeTwoChain_iff.mp h
  have hne : e ≠ e' := fun heq ↦ hyz (hxy.right_unique (heq ▸ hxz))
  refine ⟨⟨hne, hnone, by simp [hce'], isSafeTwoChain_existsUnique_shared h⟩, fun i hi ↦ ?_⟩
  have hi0 : i = 0 := by simp at hi; omega
  subst hi0; simpa using (isSafeTwoChain_uncolor_head hne hnone).mpr h

/-- Recursive characterization of `IsSafeChain` on `e₁ :: e₂ :: rest`. -/
theorem isSafeChain_cons_cons_iff [G.Loopless] {ϕ : E(G) → Option ℕ+}
    {e₁ e₂ : E(G)} {rest : List E(G)} :
    IsSafeChain G ϕ (e₁ :: e₂ :: rest) ↔
      e₁ ∉ e₂ :: rest ∧ IsSafeTwoChain G ϕ e₁ e₂ ∧
        IsSafeChain G (stepShift ϕ e₁ e₂) (e₂ :: rest) := by
  have hshift_take : ∀ i, i + 1 < (e₂ :: rest).length →
      chainShift ϕ ((e₁ :: e₂ :: rest).take (i + 2)) =
        chainShift (stepShift ϕ e₁ e₂) ((e₂ :: rest).take (i + 1)) := fun i hi ↦ by
    rw [List.take_succ_cons]
    cases rest with | nil => simp at hi | cons _ _ => simp [List.take_succ_cons]
  rw [isSafeChain_iff, isSafeChain_iff, isPhiChain_iff, isPhiChain_iff]
  constructor
  · rintro ⟨⟨_, hnd_all, hnone_all, hpos_all, hadj_all⟩, hsteps⟩
    have hnd := List.nodup_cons.mp hnd_all
    have hnone1 := hnone_all (List.cons_ne_nil _ _)
    have hne12 : e₁ ≠ e₂ := fun h ↦ hnd.1 (by rw [h]; exact List.mem_cons_self)
    refine ⟨hnd.1,
      (isSafeTwoChain_uncolor_head hne12 hnone1).mp (by simpa using hsteps 0 (by simp)),
      ⟨List.cons_ne_nil _ _, hnd.2, fun _ ↦ by simp, fun i hi _ ↦ ?_,
        fun i hi ↦ hadj_all (i + 1) (by simpa using hi)⟩, fun i hi ↦ ?_⟩
    · have hne1 : (e₂ :: rest)[i]'hi ≠ e₁ := fun h ↦ hnd.1 (by rw [← h]; exact List.getElem_mem _)
      have hne2 : (e₂ :: rest)[i]'hi ≠ e₂ := fun h ↦ by
        have h' : (e₂ :: rest)[i]'hi = (e₂ :: rest)[0]'(by simp) := h
        have := (List.Nodup.getElem_inj_iff hnd.2).mp h'; omega
      rw [stepShift_apply_of_ne ϕ hne1 hne2]
      exact hpos_all (i + 1) (by simpa using hi) (Nat.succ_pos i)
    · have hsi := hsteps (i + 1) (by simpa using hi); rw [hshift_take i hi] at hsi
      simpa [List.getElem_cons_succ] using hsi
  · rintro ⟨hnotMem, hsafe12, ⟨_, hnd_tail, _, hpos_tail, hadj_tail⟩, hsteps_tail⟩
    obtain ⟨x, y, z, c, hxy, hxz, hyz, hnone1, hce2, hloc, hmiss⟩ :=
      isSafeTwoChain_iff.mp hsafe12
    have hnd : (e₁ :: e₂ :: rest).Nodup := List.nodup_cons.mpr ⟨hnotMem, hnd_tail⟩
    refine ⟨⟨List.cons_ne_nil _ _, hnd, fun _ ↦ hnone1, fun i hi _ ↦ ?_, fun i hi ↦ ?_⟩,
      fun i hi ↦ ?_⟩
    · rcases i with _ | _ | k
      · omega
      · simp [hce2]
      · have hne1 : (e₁ :: e₂ :: rest)[k + 2]'hi ≠ e₁ := fun h ↦ by
          have h' : (e₁ :: e₂ :: rest)[k + 2]'hi = (e₁ :: e₂ :: rest)[0]'(by simp) := h
          have := (List.Nodup.getElem_inj_iff hnd).mp h'; omega
        have hne2 : (e₁ :: e₂ :: rest)[k + 2]'hi ≠ e₂ := fun h ↦ by
          have h' : (e₁ :: e₂ :: rest)[k + 2]'hi = (e₁ :: e₂ :: rest)[1]'(by simp) := h
          have := (List.Nodup.getElem_inj_iff hnd).mp h'; omega
        have hsome := hpos_tail (k + 1) (by simpa using hi) (Nat.succ_pos k)
        have hstep : stepShift ϕ e₁ e₂ (rest[k]'(by simpa using hi)) =
            ϕ (rest[k]'(by simpa using hi)) := stepShift_apply_of_ne ϕ hne1 hne2
        simpa [hstep] using hsome
    · cases i with
      | zero => simpa using isSafeTwoChain_existsUnique_shared hsafe12
      | succ j => exact hadj_tail j (by simpa using hi)
    · cases i with
      | zero =>
        simpa using (isSafeTwoChain_uncolor_head (fun h ↦ hnotMem
          (by rw [h]; exact List.mem_cons_self)) hnone1).mpr hsafe12
      | succ j =>
        have hj : j + 1 < (e₂ :: rest).length := by simpa using hi
        have hst := hsteps_tail j hj; rw [← hshift_take j hj] at hst
        simpa [List.getElem_cons_succ] using hst

/-- Any nonempty prefix `C.take (m + 1)` of a $\phi$-safe chain `C` is $\phi$-safe. -/
theorem isSafeChain_take {ϕ : E(G) → Option ℕ+} {C : List E(G)} (hC : IsSafeChain G ϕ C)
    {m : ℕ} (hm : m < C.length) : IsSafeChain G ϕ (C.take (m + 1)) := by
  have hsafe := isSafeChain_iff.mp hC; have hphi := isPhiChain_iff.mp hsafe.1
  have hne : C.take (m + 1) ≠ [] := fun h ↦ by
    have := congrArg List.length h; simp only [List.length_take, List.length_nil] at this; omega
  rw [isSafeChain_iff, isPhiChain_iff]
  refine ⟨⟨hne, hphi.2.1.take, fun _ ↦ by simpa [List.getElem_take] using hphi.2.2.1 hphi.1,
    fun i hi hpos ↦ ?_, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩
  · simp only [List.length_take] at hi; rw [List.getElem_take]
    exact hphi.2.2.2.1 i (by omega) hpos
  · simp only [List.length_take] at hi; simpa [List.getElem_take] using hphi.2.2.2.2 i (by omega)
  · simp only [List.length_take] at hi; rw [List.take_take, Nat.min_eq_left (by omega)]
    simpa [List.getElem_take] using hsafe.2 i (by omega)

/-- Splitting a $\phi$-safe chain `L₁ ++ e :: L₂` into `L₁ ++ [e]` and `e :: L₂`. -/
theorem isSafeChain_append_cons [G.Loopless] {ϕ : E(G) → Option ℕ+}
    {L₁ : List E(G)} {e : E(G)} {L₂ : List E(G)} (h : IsSafeChain G ϕ (L₁ ++ e :: L₂)) :
    IsSafeChain G ϕ (L₁ ++ [e]) ∧ IsSafeChain G (chainShift ϕ (L₁ ++ [e])) (e :: L₂) := by
  induction L₁ generalizing ϕ with
  | nil =>
    simp only [List.nil_append] at h ⊢
    have hphi := isPhiChain_iff.mp (isSafeChain_iff.mp h).1
    have h0 : ϕ e = none := hphi.2.2.1 hphi.1
    exact ⟨isSafeChain_singleton_iff.mpr h0, by rwa [chainShift_singleton_of_none h0]⟩
  | cons a rest ih =>
    simp only [List.cons_append] at h ⊢; cases rest with
    | nil =>
      rw [List.nil_append] at h ⊢
      obtain ⟨_, hsafe, htail⟩ := isSafeChain_cons_cons_iff.mp h
      exact ⟨isSafeChain_pair_iff.mpr hsafe, by simpa [chainShift_pair] using htail⟩
    | cons b rest' =>
      obtain ⟨hnot, hsafe, htail⟩ := isSafeChain_cons_cons_iff.mp h
      obtain ⟨hp1, hp2⟩ := ih htail
      refine ⟨isSafeChain_cons_cons_iff.mpr ⟨fun hmem ↦ hnot ?_, hsafe, hp1⟩,
        by simpa [chainShift_cons_cons] using hp2⟩
      rcases List.mem_cons.mp hmem with rfl | hmem'; · exact List.mem_cons_self
      rcases List.mem_append.mp hmem' with hb | he
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hb)
      · simp only [List.mem_singleton] at he; subst he
        exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)

private theorem isColorMissing_stepShift_iff_of_ne {ϕ : E(G) → Option ℕ+}
    {e e' : E(G)} {x y z : α} {c : ℕ+} (hxy : G.IsLink e.1 x y) (hxz : G.IsLink e'.1 x z)
    (hyz : y ≠ z) (hnone : ϕ e = none) (hce' : ϕ e' = some c) {w : α} (hwy : w ≠ y)
    (hwz : w ≠ z) (d : ℕ+) :
    IsColorMissing G (stepShift ϕ e e') w d ↔ IsColorMissing G ϕ w d := by
  have hne : e ≠ e' := fun h ↦ hyz (hxy.right_unique (h ▸ hxz))
  rw [isColorMissing_iff, isColorMissing_iff]
  refine ⟨fun hd f hf hfc ↦ ?_, fun hd f hf hfc ↦ ?_⟩
  · by_cases hfe : f = e; · subst hfe; cases hnone.symm.trans hfc
    by_cases hfe' : f = e'
    · subst hfe'; have hwx : w = x := (hf.eq_or_eq_of_isLink hxz).resolve_right hwz
      subst hwx; obtain rfl : d = c := Option.some.inj (hfc.symm.trans hce')
      exact hd hxy.inc_left (by rw [stepShift_apply_left ϕ hne, hce'])
    exact hd hf (by simpa [stepShift_apply_of_ne ϕ hfe hfe'] using hfc)
  · by_cases hfe : f = e
    · subst hfe; have hwx : w = x := (hf.eq_or_eq_of_isLink hxy).resolve_right hwy
      subst hwx; rw [stepShift_apply_left ϕ hne, hce'] at hfc
      exact hd hxz.inc_left ((Option.some.inj hfc) ▸ hce')
    by_cases hfe' : f = e'; · subst hfe'; simp at hfc
    exact hd hf (by simpa [stepShift_apply_of_ne ϕ hfe hfe'] using hfc)

private theorem safeColors_eq_of_pnat_iff {k : ℕ} {ϕ : E(G) → Option ℕ+} {w : α}
    {s : Finset ℕ} (h : ∀ d : ℕ+, (d : ℕ) ∈ s ↔ (d : ℕ) ≤ k ∧
      (d : ℕ) ≤ G.degree w + maxMultiplicityAt G w ∧ IsColorMissing G ϕ w d)
    (h0 : ∀ n, ¬ 1 ≤ n → n ∉ s) : safeColors G k ϕ w = s := by
  ext n; by_cases hn : 1 ≤ n
  · let d : ℕ+ := ⟨n, hn⟩
    change (d : ℕ) ∈ safeColors G k ϕ w ↔ (d : ℕ) ∈ s; rw [coe_mem_safeColors_iff, h d]
  · simp [mem_safeColors_iff, hn, h0 n hn]

private theorem safeColors_stepShift_y_and_z [G.Loopless] {k : ℕ} {ϕ : E(G) → Option ℕ+}
    (hproper : IsProperPartialColoring G ϕ) {e e' : E(G)} {x y z : α} {c : ℕ+}
    (hxy : G.IsLink e.1 x y) (hxz : G.IsLink e'.1 x z) (hyz : y ≠ z)
    (hnone : ϕ e = none) (hce' : ϕ e' = some c) (hck : (c : ℕ) ≤ k)
    (hlocy : (c : ℕ) ≤ G.degree y + maxMultiplicityAt G y) (hmissy : IsColorMissing G ϕ y c) :
    (safeColors G k (stepShift ϕ e e') y).card + 1 = (safeColors G k ϕ y).card ∧
    (safeColors G k (stepShift ϕ e e') z).card = (safeColors G k ϕ z).card +
      (if (c : ℕ) ≤ G.degree z + maxMultiplicityAt G z then 1 else 0) := by
  have hne : e ≠ e' := fun h ↦ hyz (hxy.right_unique (h ▸ hxz))
  let ϕ' := stepShift ϕ e e'; have hϕ'e : ϕ' e = some c := hce' ▸ stepShift_apply_left ϕ hne
  have hsy : safeColors G k ϕ' y = (safeColors G k ϕ y).erase (c : ℕ) :=
    safeColors_eq_of_pnat_iff (fun d ↦ by
      have hm : IsColorMissing G ϕ' y d ↔ d ≠ c ∧ IsColorMissing G ϕ y d := by
        rw [isColorMissing_iff, isColorMissing_iff]
        refine ⟨fun hd ↦ ⟨fun hdc ↦ hd hxy.inc_right (hdc ▸ hϕ'e), fun f hf hfc ↦ ?_⟩,
            fun ⟨hdne, hd⟩ f hf hfc ↦ ?_⟩
        · by_cases hfe : f = e; · subst hfe; cases hnone.symm.trans hfc
          by_cases hfe' : f = e'
          · subst hfe'; exact (hf.eq_or_eq_of_isLink hxz).elim (hxy.ne ∘ Eq.symm) hyz
          exact hd hf (by simpa [ϕ', hfe, hfe'] using hfc)
        · by_cases hfe : f = e; · subst hfe; rw [hϕ'e] at hfc; exact hdne (Option.some.inj hfc).symm
          by_cases hfe' : f = e'; · subst hfe'; simp [ϕ'] at hfc
          exact hd hf (by simpa [ϕ', hfe, hfe'] using hfc)
      rw [Finset.mem_erase, coe_mem_safeColors_iff, hm]
      exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h2, h3, fun heq ↦ h1 (congrArg PNat.val heq), h4⟩,
        fun ⟨h1, h2, h3, h4⟩ ↦ ⟨fun heq ↦ h3 (PNat.coe_injective heq), h1, h2, h4⟩⟩)
      fun n hn ↦ by simp [mem_safeColors_iff, hn]
  have hmiss_z : ∀ d : ℕ+, IsColorMissing G ϕ' z d ↔ d = c ∨ IsColorMissing G ϕ z d := fun d ↦ by
    rw [isColorMissing_iff, isColorMissing_iff]
    refine ⟨fun hd ↦ ?_, fun hd f hf hfc ↦ ?_⟩
    · by_cases hdc : d = c; · exact Or.inl hdc
      refine Or.inr fun f hf hfc ↦ ?_
      by_cases hfe : f = e; · subst hfe; cases hnone.symm.trans hfc
      by_cases hfe' : f = e'; · subst hfe'; rw [hce'] at hfc; exact hdc (Option.some.inj hfc).symm
      exact hd hf (by simpa [ϕ', hfe, hfe'] using hfc)
    · by_cases hfe : f = e
      · subst hfe; exact (hf.eq_or_eq_of_isLink hxy).elim (hxz.ne ∘ Eq.symm) (hyz ∘ Eq.symm)
      by_cases hfe' : f = e'; · subst hfe'; simp [ϕ'] at hfc
      have hf' : ϕ f = some d := by simpa [ϕ', hfe, hfe'] using hfc
      exact hd.elim (fun hdc ↦ hfe' ((isProperPartialColoring_iff.mp hproper)
        hf hxz.inc_right (hdc ▸ hf') hce'))
        fun hm ↦ hm hf hf'
  have hcy : (c : ℕ) ∈ safeColors G k ϕ y := coe_mem_safeColors_iff.mpr ⟨hck, hlocy, hmissy⟩
  refine ⟨by rw [hsy, Finset.card_erase_add_one hcy], ?_⟩
  by_cases hlocz : (c : ℕ) ≤ G.degree z + maxMultiplicityAt G z
  · have hncz : (c : ℕ) ∉ safeColors G k ϕ z :=
      fun hc ↦ (coe_mem_safeColors_iff.mp hc).2.2 hxz.inc_right hce'
    have hsz : safeColors G k ϕ' z = insert (c : ℕ) (safeColors G k ϕ z) :=
      safeColors_eq_of_pnat_iff (fun d ↦ by
        rw [Finset.mem_insert, coe_mem_safeColors_iff, hmiss_z d]
        refine ⟨?_, fun ⟨h1, h2, h⟩ ↦ h.elim (fun heq ↦ Or.inl (congrArg PNat.val heq))
          (fun hm ↦ Or.inr ⟨h1, h2, hm⟩)⟩
        rintro (heq | hmem)
        · obtain rfl : d = c := PNat.coe_injective heq; exact ⟨hck, hlocz, Or.inl rfl⟩
        · exact ⟨hmem.1, hmem.2.1, Or.inr hmem.2.2⟩) fun n hn ↦ by
          simp only [Finset.mem_insert, mem_safeColors_iff]; rintro (rfl | h)
          · exact absurd c.pos hn
          · exact absurd h.1 hn
    change (safeColors G k ϕ' z).card = _
    rw [hsz, Finset.card_insert_of_notMem hncz, ite_eq_left_iff.mpr fun h ↦ absurd hlocz h]
  · have hsz : safeColors G k ϕ' z = safeColors G k ϕ z := safeColors_eq_of_pnat_iff (fun d ↦ by
      rw [coe_mem_safeColors_iff, hmiss_z d]
      exact ⟨fun ⟨h1, h2, hm⟩ ↦ ⟨h1, h2, Or.inr hm⟩,
        fun ⟨h1, h2, h⟩ ↦ ⟨h1, h2, h.resolve_left fun heq ↦ hlocz (heq ▸ h2)⟩⟩)
      fun n hn ↦ by simp [mem_safeColors_iff, hn]
    change (safeColors G k ϕ' z).card = _
    rw [hsz, ite_eq_right_iff.mpr fun h ↦ absurd h hlocz, add_zero]

/-- Shifting a proper local `[k]`-colouring `ϕ` along a $\phi$-safe 2-chain `[e, e']` with
`G.IsLink e.1 x y` and `G.IsLink e'.1 x z` preserves `IsProperLocalKColoring`, does not increase
`potential G k`, and achieves equality iff `ϕ e' = some c` with
`(c : ℕ) ≤ G.degree z + maxMultiplicityAt G z`. -/
theorem goodShift [G.Loopless] [Finite E(G)] {k : ℕ} {ϕ : E(G) → Option ℕ+}
    (hϕ : IsProperLocalKColoring G k ϕ) {e e' : E(G)} (hsafe : IsSafeChain G ϕ [e, e'])
    {x y z : α} (hxy : G.IsLink e.1 x y) (hxz : G.IsLink e'.1 x z) :
    IsProperLocalKColoring G k (chainShift ϕ [e, e']) ∧
      potential G k (chainShift ϕ [e, e']) ≤ potential G k ϕ ∧
      (potential G k (chainShift ϕ [e, e']) = potential G k ϕ ↔
        ∃ c : ℕ+, ϕ e' = some c ∧ (c : ℕ) ≤ G.degree z + maxMultiplicityAt G z) := by
  have hsafe₀ := isSafeChain_pair_iff.mp hsafe
  obtain ⟨x₀, y₀, z₀, c, hxy₀, hxz₀, hyz₀, hnone, hce', hlocy₀, hmissy₀⟩ :=
    isSafeTwoChain_iff.mp hsafe₀
  have hx_eq : x = x₀ := (isSafeTwoChain_existsUnique_shared hsafe₀).unique
    ⟨hxy.inc_left, hxz.inc_left⟩ ⟨hxy₀.inc_left, hxz₀.inc_left⟩
  subst hx_eq; obtain rfl : y = y₀ := hxy.right_unique hxy₀
  obtain rfl : z = z₀ := hxz.right_unique hxz₀
  have hyz := hyz₀; have hne : e ≠ e' := fun h ↦ hyz (hxy.right_unique (h ▸ hxz))
  have hck := hϕ.le_of_eq_some hce'; let ϕ' := stepShift ϕ e e'
  have hϕ'e : ϕ' e = some c := hce' ▸ stepShift_apply_left ϕ hne
  have hproper : IsProperPartialColoring G ϕ' := by
    classical
    have hupd : ϕ' = Function.update (Function.update ϕ e' none) e (some c) := by
      ext f; by_cases hf2 : f = e'; · subst hf2; simp [ϕ', hne.symm]
      by_cases hf1 : f = e; · subst hf1; simp [ϕ', hϕ'e]
      · simp [ϕ', hf1, hf2]
    rw [hupd]; exact (hϕ.proper.update_none e').update_some hxy (fun f hf hcol ↦ by
      by_cases hfe' : f = e'; · simp [hfe'] at hcol
      exact hfe' (hϕ.proper hf hxz.inc_left (by simpa [hfe'] using hcol) hce'))
      (hmissy₀.update_none e')
  have hlocal : IsLocalPartialColoring G ϕ' := isLocalPartialColoring_iff.mpr fun f _ hfd ↦ by
    by_cases hfe' : f = e'; · subst hfe'; simp [ϕ'] at hfd
    by_cases hfe : f = e
    · subst hfe; rw [hϕ'e] at hfd; exact ⟨y, hxy.inc_right, (Option.some.inj hfd) ▸ hlocy₀⟩
    exact hϕ.isLocal (by simpa [ϕ', hfe, hfe'] using hfd)
  have hk_bound : ∀ ⦃f : E(G)⦄ ⦃d : ℕ+⦄, ϕ' f = some d → (d : ℕ) ≤ k := fun f _ hfd ↦ by
    by_cases hfe' : f = e'; · subst hfe'; simp [ϕ'] at hfd
    by_cases hfe : f = e; · subst hfe; rw [hϕ'e] at hfd; exact (Option.some.inj hfd) ▸ hck
    exact hϕ.le_of_eq_some (by simpa [ϕ', hfe, hfe'] using hfd)
  have hsafe_off : ∀ w ∈ V(G), w ≠ y → w ≠ z →
      (safeColors G k ϕ' w).card = (safeColors G k ϕ w).card := fun w _ hwy hwz ↦
    congrArg Finset.card (safeColors_congr fun d ↦
      isColorMissing_stepShift_iff_of_ne hxy hxz hyz hnone hce' hwy hwz d)
  obtain ⟨hcard_y, hcard_z⟩ :=
    safeColors_stepShift_y_and_z hϕ.proper hxy hxz hyz hnone hce' hck hlocy₀ hmissy₀
  change (safeColors G k ϕ' y).card + 1 = (safeColors G k ϕ y).card at hcard_y
  change (safeColors G k ϕ' z).card = (safeColors G k ϕ z).card +
    (if (c : ℕ) ≤ G.degree z + maxMultiplicityAt G z then 1 else 0) at hcard_z
  have hdiff := potential_add_eq_of_eq_off_pair (k := k) (ϕ := ϕ) (ϕ' := ϕ')
    hxy.right_mem hxz.right_mem hyz hsafe_off
  rw [chainShift_pair]; change _ ∧ potential G k ϕ' ≤ potential G k ϕ ∧
    (potential G k ϕ' = _ ↔ _)
  refine ⟨isProperLocalKColoring_iff.mpr ⟨hproper, hlocal, hk_bound⟩, ?_, ?_⟩
  · by_cases hlocz : (c : ℕ) ≤ G.degree z + maxMultiplicityAt G z
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlocz h] at hcard_z; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlocz, add_zero] at hcard_z; omega
  · refine ⟨fun hpot ↦ ⟨c, hce', ?_⟩, ?_⟩
    · by_contra hnot; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, add_zero] at hcard_z; omega
    · rintro ⟨d, hde', hdl⟩; obtain rfl : d = c := Option.some.inj (hde'.symm.trans hce')
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hdl h] at hcard_z; omega

/-- Shifting along a $\phi$-safe 2-chain `[e, e']` (`e = xy`, `e' = xz`) strictly decreases
`potential G k` iff `ϕ e' = some c` with `G.degree z + maxMultiplicityAt G z < (c : ℕ)`. -/
theorem goodShift_lt_iff [G.Loopless] [Finite E(G)] {k : ℕ} {ϕ : E(G) → Option ℕ+}
    (hϕ : IsProperLocalKColoring G k ϕ) {e e' : E(G)} (hsafe : IsSafeChain G ϕ [e, e'])
    {x y z : α} (hxy : G.IsLink e.1 x y) (hxz : G.IsLink e'.1 x z) :
    potential G k (chainShift ϕ [e, e']) < potential G k ϕ ↔
      ∃ c : ℕ+, ϕ e' = some c ∧ G.degree z + maxMultiplicityAt G z < (c : ℕ) := by
  obtain ⟨_, hle, heq⟩ := goodShift hϕ hsafe hxy hxz
  have hsafe₀ := isSafeChain_pair_iff.mp hsafe
  obtain ⟨x₀, y₀, z₀, c, hxy₀, hxz₀, hyz₀, hnone, hce', hlocy₀, hmissy₀⟩ :=
    isSafeTwoChain_iff.mp hsafe₀
  have hx_eq : x = x₀ := (isSafeTwoChain_existsUnique_shared hsafe₀).unique
    ⟨hxy.inc_left, hxz.inc_left⟩ ⟨hxy₀.inc_left, hxz₀.inc_left⟩
  subst hx_eq; obtain rfl : z = z₀ := hxz.right_unique hxz₀
  refine ⟨fun hlt ↦ ⟨c, hce', ?_⟩, fun ⟨d, hde', hgt⟩ ↦ lt_of_le_of_ne hle fun heq' ↦ ?_⟩
  · by_contra hnot; push Not at hnot; have := heq.mpr ⟨c, hce', hnot⟩; omega
  · obtain ⟨d', hd'e', hle'⟩ := heq.mp heq'
    obtain rfl : d = d' := Option.some.inj (hde'.symm.trans hd'e'); omega

/-- Multi-step preservation of `IsProperLocalKColoring` along any $\phi$-safe chain `C`. -/
theorem isProperLocalKColoring_chainShift_of_isSafeChain [G.Loopless] [Finite E(G)] {k : ℕ}
    {ϕ : E(G) → Option ℕ+} (hϕ : IsProperLocalKColoring G k ϕ) {C : List E(G)}
    (hC : IsSafeChain G ϕ C) : IsProperLocalKColoring G k (chainShift ϕ C) := by
  induction C generalizing ϕ with
  | nil => exact absurd rfl (isPhiChain_iff.mp (isSafeChain_iff.mp hC).1).1
  | cons e rest ih => cases rest with
    | nil => rwa [chainShift_singleton_of_none (isSafeChain_singleton_iff.mp hC)]
    | cons e' rest' =>
      obtain ⟨_, hsafe2, htail⟩ := isSafeChain_cons_cons_iff.mp hC
      obtain ⟨x, y, z, c, hxy, hxz, hyz, hnone, hce', hloc, hmiss⟩ :=
        isSafeTwoChain_iff.mp hsafe2
      exact ih (by rw [← chainShift_pair]; exact (goodShift hϕ
        (isSafeChain_pair_iff.mpr hsafe2) hxy hxz).1) htail

/-- Multi-step potential monotonicity along any $\phi$-safe chain `C`. -/
theorem potential_chainShift_le_of_isSafeChain [G.Loopless] [Finite E(G)] {k : ℕ}
    {ϕ : E(G) → Option ℕ+} (hϕ : IsProperLocalKColoring G k ϕ) {C : List E(G)}
    (hC : IsSafeChain G ϕ C) : potential G k (chainShift ϕ C) ≤ potential G k ϕ := by
  induction C generalizing ϕ with
  | nil => exact absurd rfl (isPhiChain_iff.mp (isSafeChain_iff.mp hC).1).1
  | cons e rest ih => cases rest with
    | nil => rw [chainShift_singleton_of_none (isSafeChain_singleton_iff.mp hC)]
    | cons e' rest' =>
      obtain ⟨_, hsafe2, htail⟩ := isSafeChain_cons_cons_iff.mp hC
      obtain ⟨x, y, z, c, hxy, hxz, hyz, hnone, hce', hloc, hmiss⟩ :=
        isSafeTwoChain_iff.mp hsafe2
      have hgood := goodShift hϕ (isSafeChain_pair_iff.mpr hsafe2) hxy hxz
      rw [chainShift_pair] at hgood; exact (ih hgood.1 htail).trans hgood.2.1

end ChainsAndShifts

end Papers.arxiv_2306_04173
