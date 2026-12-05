module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulle G. F. Borges, Rafael C. S. Schouery,
   Flávio K. Miyazawa, "Mathematical Models and Exact Algorithms for the Colored Bin Packing
   Problem", arXiv:2305.15291, https://arxiv.org/abs/2305.15291. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15291.VRPSolver

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Color-Resources Partition Model (`CR-partition`) for CBPP

Formalization of Section 4.2 (`sec-exp-crsp`, `tex/exp.tex` lines 78–109) of Yulle G. F. Borges,
Rafael C. S. Schouery, and Flávio K. Miyazawa, *"Mathematical Models and Exact Algorithms for the
Colored Bin Packing Problem"* (`arXiv:2305.15291`, 2023), under standard Lean axioms.

## Source correspondence

Compiled `tex/exp.tex`, lines 78–109:
- `CRArc`, `CRResource`, `crRCSP`: RCSP graph with capacity resource `r̄` and color discrepancy
  resources `r_c` (`c ∈ [Q]`).
- `crRCSP_isResourceConstrainedPath_iff_isFeasibleBin`: exact correspondence between resource-
  constrained paths and CBPP-feasible bins via Theorem `theo:definition`.
- `crMaster`, `crPackingSets`, `crMaster_to_cbppPartition`, `cbppPartition_to_crMaster`,
  `crMaster_isValidPackingSets`, `crMaster_optimal_to_cbppOptimal`: master formulation equivalence
  and packing-set validity.
-/

public section

namespace Papers.arxiv_2305_15291

open Finset

/-- Directed multi-graph arcs `A = {a_i^+, a_i^- : i ∈ [N]}` of the `CR-partition` model on
`N + 1` vertices `Fin (N + 1)`. -/
inductive CRArc (N : ℕ) : Fin (N + 1) → Fin (N + 1) → Type
  | pos (i : Fin N) : CRArc N i.castSucc i.succ
  | neg (i : Fin N) : CRArc N i.castSucc i.succ

private def crArcCode {N : ℕ} : (Σ x y, CRArc N x y) → Fin N × Bool
  | ⟨_, _, .pos i⟩ => (i, true)
  | ⟨_, _, .neg i⟩ => (i, false)

instance instDecidableEqSigmaCRArc (N : ℕ) : DecidableEq (Σ x y, CRArc N x y) := by
  let code : (Σ x y, CRArc N x y) → Fin N × Bool
    | ⟨_, _, .pos i⟩ => (i, true)
    | ⟨_, _, .neg i⟩ => (i, false)
  have hinj : Function.Injective code := by
    rintro ⟨_, _, a⟩ ⟨_, _, b⟩ h; cases a <;> cases b <;> simp only [code, Prod.mk.injEq,
      and_true, Bool.true_eq_false, Bool.false_eq_true, and_false] at h <;> (subst h; rfl)
  exact fun a b ↦ decidable_of_iff (code a = code b) hinj.eq_iff

/-- Resources of the `CR-partition` RCSP: capacity `cap` and color discrepancy `color c`. -/
inductive CRResource (I : CBPPInstance) : Type
  | cap : CRResource I
  | color (c : Fin I.Q) : CRResource I
  deriving DecidableEq

/-- The `CR-partition` RCSP pricing problem for a CBPP instance `I`. -/
noncomputable def crRCSP (I : CBPPInstance) :
    RCSPProblem (Fin (Fintype.card I.CopyItem + 1)) (CRArc (Fintype.card I.CopyItem))
      (CRResource I) 0 (Fin.last (Fintype.card I.CopyItem)) where
  cost := fun _ _ _ ↦ 0
  consumption r _ _ a := match r, a with
    | .cap, .pos i => (I.copyLen (crItem I i) : ℝ)
    | .color c, .pos i => (I.colorSign c (crItem I i) : ℝ)
    | _, .neg _ => 0
  lo r _ _ _ := match r with | .cap => 0 | .color _ => -(Fintype.card I.CopyItem : ℝ)
  hi r _ v _ := match r with
    | .cap => (I.L : ℝ)
    | .color _ => if v = Fin.last _ then 1 else (Fintype.card I.CopyItem : ℝ)
  lo_le_hi r _ v _ := by
    cases r with
    | cap => exact Nat.cast_nonneg _
    | color _ =>
      dsimp only; split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I.CopyItem)]

/-- Subset of indices `Fin N` whose positive arc `CRArc.pos i` is traversed by a walk `p`. -/
def crFinSubset {N : ℕ} {s t : Fin (N + 1)} (p : TauCeti.ArrowWalk (CRArc N) s t) :
    Finset (Fin N) :=
  Finset.univ.filter fun i ↦ ⟨i.castSucc, i.succ, CRArc.pos i⟩ ∈ p.arrows

theorem crFinSubset_def {N : ℕ} {s t : Fin (N + 1)} (p : TauCeti.ArrowWalk (CRArc N) s t) :
    crFinSubset p = Finset.univ.filter fun i ↦ ⟨i.castSucc, i.succ, CRArc.pos i⟩ ∈ p.arrows := by
  rfl
@[simp] theorem mem_crFinSubset_iff {N : ℕ} {s t : Fin (N + 1)}
    (p : TauCeti.ArrowWalk (CRArc N) s t) (i : Fin N) :
    i ∈ crFinSubset p ↔ ⟨i.castSucc, i.succ, CRArc.pos i⟩ ∈ p.arrows := by simp [crFinSubset_def]

/-- Subset of copy items `S ⊆ I'` selected by a walk `p` in the `CR-partition` graph. -/
noncomputable def crSubsetOfWalk (I : CBPPInstance) {s t : Fin (Fintype.card I.CopyItem + 1)}
    (p : TauCeti.ArrowWalk (CRArc (Fintype.card I.CopyItem)) s t) : Finset I.CopyItem :=
  (crFinSubset p).map (crItemEquiv I).symm.toEmbedding

theorem crSubsetOfWalk_def (I : CBPPInstance) {s t : Fin (Fintype.card I.CopyItem + 1)}
    (p : TauCeti.ArrowWalk (CRArc (Fintype.card I.CopyItem)) s t) :
    crSubsetOfWalk I p = (crFinSubset p).map (crItemEquiv I).symm.toEmbedding := by rfl
@[simp] theorem mem_crSubsetOfWalk_iff (I : CBPPInstance)
    {s t : Fin (Fintype.card I.CopyItem + 1)}
    (p : TauCeti.ArrowWalk (CRArc (Fintype.card I.CopyItem)) s t) (x : I.CopyItem) :
    x ∈ crSubsetOfWalk I p ↔ crItemEquiv I x ∈ crFinSubset p := by
  rw [crSubsetOfWalk_def, Finset.mem_map]
  exact ⟨fun ⟨i, hi, hix⟩ ↦ by subst hix; simpa using hi,
    fun hx ↦ ⟨crItemEquiv I x, hx, (crItemEquiv I).symm_apply_apply x⟩⟩

private lemma crArc_target_val {N : ℕ} {u v : Fin (N + 1)} (a : CRArc N u v) : v.1 = u.1 + 1 := by
  cases a <;> simp

private lemma crWalk_mem_arrows_le {N : ℕ} {v : Fin (N + 1)}
    (p : TauCeti.ArrowWalk (CRArc N) 0 v) :
    ∀ {x y : Fin (N + 1)} {a : CRArc N x y}, ⟨x, y, a⟩ ∈ p.arrows → y.1 ≤ v.1 := by
  induction p with
  | nil => simp
  | @cons u v p e ih =>
    change CRArc N u v at e; intro x y a ha; have huv := crArc_target_val e
    rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | ha
    · exact (ih ha).trans (by omega)
    · rcases Sigma.mk.inj_iff.1 ha with ⟨rfl, ha'⟩
      obtain ⟨rfl, _⟩ := Sigma.mk.inj_iff.1 (eq_of_heq ha'); exact le_rfl

private lemma crFinSubset_lt {N : ℕ} {v : Fin (N + 1)} (p : TauCeti.ArrowWalk (CRArc N) 0 v)
    {i : Fin N} (hi : i ∈ crFinSubset p) : i.1 < v.1 := by
  have hle := crWalk_mem_arrows_le p ((mem_crFinSubset_iff p i).1 hi)
  simp only [Fin.val_succ] at hle; omega

private lemma crArc_ne_of_code {N : ℕ} {a b : Σ x y, CRArc N x y}
    (h : crArcCode a ≠ crArcCode b) : a ≠ b := fun heq ↦ h (congrArg crArcCode heq)

private lemma crFinSubset_cons {N : ℕ} {u v : Fin (N + 1)}
    (p : TauCeti.ArrowWalk (CRArc N) 0 u) (e : CRArc N u v) :
    crFinSubset (TauCeti.ArrowWalk.cons p e) = match e with
      | .pos i => insert i (crFinSubset p) | .neg _ => crFinSubset p := by
  ext j; cases e with
  | pos i =>
    simp only [mem_crFinSubset_iff, TauCeti.ArrowWalk.arrows_cons, List.mem_append,
      List.mem_singleton, Finset.mem_insert]
    exact ⟨fun h ↦ h.elim Or.inr fun h ↦ Or.inl (Fin.ext (by
        simpa using congrArg Fin.val (Sigma.mk.inj_iff.1 h).1)),
      fun h ↦ h.elim (fun heq ↦ Or.inr (by subst heq; rfl)) Or.inl⟩
  | neg i =>
    simp only [mem_crFinSubset_iff, TauCeti.ArrowWalk.arrows_cons, List.mem_append,
      List.mem_singleton]
    exact ⟨fun h ↦ h.elim id fun h ↦ absurd h
      (crArc_ne_of_code (b := ⟨_, _, CRArc.neg i⟩) (by simp [crArcCode])), Or.inl⟩

private lemma crSubsetOfWalk_nil (I : CBPPInstance) :
    crSubsetOfWalk I (TauCeti.ArrowWalk.nil (Q := CRArc (Fintype.card I.CopyItem)) 0) = ∅ := by
  ext x; simp
private lemma crSubsetOfWalk_cons_pos (I : CBPPInstance) (i : Fin (Fintype.card I.CopyItem))
    (p : TauCeti.ArrowWalk (CRArc (Fintype.card I.CopyItem)) 0 i.castSucc) :
    crSubsetOfWalk I (TauCeti.ArrowWalk.cons p (CRArc.pos i)) =
      insert (crItem I i) (crSubsetOfWalk I p) := by
  rw [crSubsetOfWalk_def, crFinSubset_cons, Finset.map_insert, crSubsetOfWalk_def, crItem_def]; rfl
private lemma crSubsetOfWalk_cons_neg (I : CBPPInstance) (i : Fin (Fintype.card I.CopyItem))
    (p : TauCeti.ArrowWalk (CRArc (Fintype.card I.CopyItem)) 0 i.castSucc) :
    crSubsetOfWalk I (TauCeti.ArrowWalk.cons p (CRArc.neg i)) = crSubsetOfWalk I p := by
  rw [crSubsetOfWalk_def, crFinSubset_cons, crSubsetOfWalk_def]
private lemma crItem_notMem_crSubsetOfWalk (I : CBPPInstance) (i : Fin (Fintype.card I.CopyItem))
    (p : TauCeti.ArrowWalk (CRArc (Fintype.card I.CopyItem)) 0 i.castSucc) :
    crItem I i ∉ crSubsetOfWalk I p := by
  rw [mem_crSubsetOfWalk_iff, crItemEquiv_crItem]
  exact fun hi ↦ absurd (crFinSubset_lt p hi) (by simp)
private lemma card_crSubsetOfWalk_le (I : CBPPInstance) {v : Fin (Fintype.card I.CopyItem + 1)}
    (p : TauCeti.ArrowWalk (CRArc (Fintype.card I.CopyItem)) 0 v) :
    (crSubsetOfWalk I p).card ≤ v.1 := by
  rw [crSubsetOfWalk_def, Finset.card_map, ← Finset.card_range v.1]
  exact Finset.card_le_card_of_injOn Fin.val
    (fun i hi ↦ Finset.mem_range.2 (crFinSubset_lt p hi)) (fun _ _ _ _ h ↦ Fin.ext h)

private lemma crWalk_arc_counts {N : ℕ} {v : Fin (N + 1)} (p : TauCeti.ArrowWalk (CRArc N) 0 v) :
    (∀ i : Fin N, i.1 < v.1 → pathArcCount p (CRArc.pos i) + pathArcCount p (CRArc.neg i) = 1) ∧
    (∀ i : Fin N, v.1 ≤ i.1 →
      pathArcCount p (CRArc.pos i) = 0 ∧ pathArcCount p (CRArc.neg i) = 0) := by
  induction p with
  | nil => exact ⟨fun _ hi ↦ by simp at hi, fun _ _ ↦ by simp [pathArcCount_apply]⟩
  | @cons u v p e ih =>
    change CRArc N u v at e; rcases ih with ⟨ih_lt, ih_ge⟩; have huv := crArc_target_val e
    have hstep : ∀ i : Fin N, i.1 ≠ u.1 →
        pathArcCount (TauCeti.ArrowWalk.cons p e) (CRArc.pos i) = pathArcCount p (CRArc.pos i) ∧
        pathArcCount (TauCeti.ArrowWalk.cons p e) (CRArc.neg i) =
          pathArcCount p (CRArc.neg i) := fun i hi ↦ by
      have hne : ∀ a : CRArc N i.castSucc i.succ,
          (⟨u, v, e⟩ : Σ x y, CRArc N x y) ≠ ⟨i.castSucc, i.succ, a⟩ := fun a h ↦
        hi (by simpa using congrArg (fun z : Σ x y, CRArc N x y ↦ z.1.1) h.symm)
      simp [pathArcCount_apply, TauCeti.ArrowWalk.arrows_cons, hne]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · by_cases hiu : i.1 = u.1
      · have h0 := ih_ge i (by omega)
        simp only [pathArcCount_apply, TauCeti.ArrowWalk.arrows_cons, List.count_append] at h0 ⊢
        rw [h0.1, h0.2, zero_add, zero_add]
        cases e with
        | pos k =>
          obtain rfl : k = i := Fin.ext (by simpa using hiu.symm)
          simp [crArc_ne_of_code (a := ⟨_, _, CRArc.pos k⟩) (b := ⟨_, _, CRArc.neg k⟩)
            (by simp [crArcCode])]
        | neg k =>
          obtain rfl : k = i := Fin.ext (by simpa using hiu.symm)
          simp [crArc_ne_of_code (a := ⟨_, _, CRArc.neg k⟩) (b := ⟨_, _, CRArc.pos k⟩)
            (by simp [crArcCode])]
      · rw [(hstep i hiu).1, (hstep i hiu).2]; exact ih_lt i (by omega)
    · have hiu : i.1 ≠ u.1 := by omega
      rw [(hstep i hiu).1, (hstep i hiu).2]; exact ih_ge i (by omega)

theorem crWalk_pos_add_neg {N : ℕ} (p : TauCeti.ArrowWalk (CRArc N) 0 (Fin.last N)) (i : Fin N) :
    pathArcCount p (CRArc.pos i) + pathArcCount p (CRArc.neg i) = 1 :=
  (crWalk_arc_counts p).1 i (by simp)

theorem crWalk_pos_count_eq_ite {N : ℕ} (p : TauCeti.ArrowWalk (CRArc N) 0 (Fin.last N))
    (i : Fin N) : pathArcCount p (CRArc.pos i) = if i ∈ crFinSubset p then 1 else 0 := by
  have hsum := crWalk_pos_add_neg p i
  by_cases hi : i ∈ crFinSubset p
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
    have hpos : 0 < pathArcCount p (CRArc.pos i) := by
      rw [pathArcCount_apply, List.count_pos_iff]; exact (mem_crFinSubset_iff p i).1 hi
    omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
    exact pathArcCount_eq_zero_of_notMem p ((mem_crFinSubset_iff p i).not.1 hi)

/-- Construct the `CR-partition` walk corresponding to a subset `S ⊆ I'` up to prefix `k`. -/
noncomputable def crWalkPrefix (I : CBPPInstance) (S : Finset I.CopyItem) :
    ∀ (k : ℕ) (hk : k ≤ Fintype.card I.CopyItem),
      TauCeti.ArrowWalk (CRArc (Fintype.card I.CopyItem)) 0 ⟨k, Nat.lt_succ_of_le hk⟩
  | 0, _ => TauCeti.ArrowWalk.nil 0
  | k + 1, hk =>
      let i : Fin (Fintype.card I.CopyItem) := ⟨k, hk⟩
      TauCeti.ArrowWalk.cons (crWalkPrefix I S k (Nat.le_of_lt hk))
        (if crItem I i ∈ S then CRArc.pos i else CRArc.neg i)

/-- The unique `0 → N` walk in the `CR-partition` graph selecting subset `S ⊆ I'`. -/
noncomputable def crWalkOfFinset (I : CBPPInstance) (S : Finset I.CopyItem) :
    TauCeti.ArrowWalk (CRArc (Fintype.card I.CopyItem)) 0 (Fin.last (Fintype.card I.CopyItem)) :=
  crWalkPrefix I S (Fintype.card I.CopyItem) le_rfl

private lemma crFinSubset_crWalkPrefix (I : CBPPInstance) (S : Finset I.CopyItem)
    (k : ℕ) (hk : k ≤ Fintype.card I.CopyItem) (i : Fin (Fintype.card I.CopyItem)) :
    i ∈ crFinSubset (crWalkPrefix I S k hk) ↔ i.1 < k ∧ crItem I i ∈ S := by
  induction k with
  | zero => simp [crWalkPrefix, crFinSubset_def]
  | succ m ih =>
    dsimp only [crWalkPrefix]
    by_cases hm : crItem I ⟨m, hk⟩ ∈ S
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), crFinSubset_cons, Finset.mem_insert,
        ih (Nat.le_of_lt hk)]
      exact ⟨fun h ↦ h.elim (fun h' ↦ h' ▸ ⟨Nat.lt_succ_self m, hm⟩)
          fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩,
        fun ⟨h1, h2⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.1 h1).elim
          (fun h ↦ Or.inr ⟨h, h2⟩) (fun h ↦ Or.inl (Fin.ext h))⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm), crFinSubset_cons, ih (Nat.le_of_lt hk)]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨(Nat.lt_succ_iff_lt_or_eq.1 h1).resolve_right
          fun heq ↦ hm ((Fin.ext heq : i = ⟨m, hk⟩) ▸ h2), h2⟩⟩

@[simp] theorem crSubsetOfWalk_crWalkOfFinset (I : CBPPInstance) (S : Finset I.CopyItem) :
    crSubsetOfWalk I (crWalkOfFinset I S) = S := by
  ext x
  rw [mem_crSubsetOfWalk_iff, crWalkOfFinset,
    crFinSubset_crWalkPrefix I S (Fintype.card I.CopyItem) le_rfl (crItemEquiv I x),
    crItem_crItemEquiv]
  exact ⟨fun h ↦ h.2, fun hx ↦ ⟨(crItemEquiv I x).2, hx⟩⟩

private lemma crArc_cases_target {N : ℕ} {u v : Fin (N + 1)} (e : CRArc N u v) :
    ∃ i : Fin N, v = i.succ ∧
      ((⟨u, v, e⟩ : Σ x y, CRArc N x y) = ⟨i.castSucc, i.succ, CRArc.pos i⟩ ∨
        (⟨u, v, e⟩ : Σ x y, CRArc N x y) = ⟨i.castSucc, i.succ, CRArc.neg i⟩) := by
  cases e with | pos i => exact ⟨i, rfl, Or.inl rfl⟩ | neg i => exact ⟨i, rfl, Or.inr rfl⟩

private lemma crArc_eq_of_sigma {N : ℕ} {u v : Fin (N + 1)} {e₁ e₂ : CRArc N u v}
    (h : (⟨u, v, e₁⟩ : Σ x y, CRArc N x y) = ⟨u, v, e₂⟩) : e₁ = e₂ :=
  eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).2

private lemma crWalk_ext_aux {N : ℕ} : ∀ (k : ℕ) {v : Fin (N + 1)}, v.1 = k →
    ∀ p q : TauCeti.ArrowWalk (CRArc N) 0 v,
      (∀ i : Fin N, i ∈ crFinSubset p ↔ i ∈ crFinSubset q) → p = q
  | 0, v, _, p, q, _ => by
    cases p with
    | nil => cases q with
      | nil => rfl | @cons _ _ _ e => exact absurd (crArc_target_val e) (by omega)
    | @cons _ _ _ e => exact absurd (crArc_target_val e) (by omega)
  | k + 1, v, hv, p, q, hsub => by
    cases p with | nil => simp at hv | @cons u _ p' ep =>
    cases q with | nil => simp at hv | @cons w _ q' eq =>
    change CRArc N u v at ep; change CRArc N w v at eq
    rcases crArc_cases_target ep with ⟨i, rfl, hep | hep⟩ <;>
      rcases crArc_cases_target eq with ⟨j, hjv, heq | heq⟩ <;>
      obtain rfl : i = j := Fin.ext (by simpa using congrArg Fin.val hjv) <;>
      obtain rfl : u = i.castSucc := (Sigma.mk.inj_iff.1 hep).1 <;>
      obtain rfl : w = i.castSucc := (Sigma.mk.inj_iff.1 heq).1 <;>
      obtain rfl := crArc_eq_of_sigma hep <;> obtain rfl := crArc_eq_of_sigma heq
    · have hpq' := crWalk_ext_aux k (by simpa using hv) p' q' fun l ↦ by
        by_cases hl : l = i
        · subst hl; exact ⟨fun hm ↦ absurd (crFinSubset_lt _ hm) (by simp),
            fun hm ↦ absurd (crFinSubset_lt _ hm) (by simp)⟩
        · have hm := hsub l; rw [arrowWalk_cons_eq, arrowWalk_cons_eq, crFinSubset_cons,
            crFinSubset_cons] at hm; dsimp only at hm; simpa [hl] using hm
      subst hpq'; rfl
    · have hm := hsub i
      rw [arrowWalk_cons_eq, arrowWalk_cons_eq, crFinSubset_cons, crFinSubset_cons] at hm
      exact absurd (crFinSubset_lt q' (hm.1 (Finset.mem_insert_self _ _))) (by simp)
    · have hm := hsub i
      rw [arrowWalk_cons_eq, arrowWalk_cons_eq, crFinSubset_cons, crFinSubset_cons] at hm
      exact absurd (crFinSubset_lt p' (hm.2 (Finset.mem_insert_self _ _))) (by simp)
    · have hpq' := crWalk_ext_aux k (by simpa using hv) p' q' fun l ↦ by
        have hm := hsub l
        rw [arrowWalk_cons_eq, arrowWalk_cons_eq, crFinSubset_cons, crFinSubset_cons] at hm
        exact hm
      subst hpq'; rfl

theorem crWalkOfFinset_crSubsetOfWalk (I : CBPPInstance)
    (p : TauCeti.ArrowWalk (CRArc (Fintype.card I.CopyItem)) 0
      (Fin.last (Fintype.card I.CopyItem))) : crWalkOfFinset I (crSubsetOfWalk I p) = p := by
  refine crWalk_ext_aux (Fintype.card I.CopyItem) (by simp) _ p fun i ↦ ?_
  have hmem := congrArg (fun S ↦ crItem I i ∈ S)
    (crSubsetOfWalk_crWalkOfFinset I (crSubsetOfWalk I p))
  rw [mem_crSubsetOfWalk_iff, mem_crSubsetOfWalk_iff, crItemEquiv_crItem] at hmem
  exact iff_of_eq hmem

theorem crSubsetOfWalk_injective (I : CBPPInstance) :
    Function.Injective (crSubsetOfWalk I (s := 0) (t := Fin.last (Fintype.card I.CopyItem))) :=
  fun p q h ↦ by rw [← crWalkOfFinset_crSubsetOfWalk I p, ← crWalkOfFinset_crSubsetOfWalk I q, h]

private lemma crRCSP_cap_spec (I : CBPPInstance) {v : Fin (Fintype.card I.CopyItem + 1)}
    (p : TauCeti.ArrowWalk (CRArc (Fintype.card I.CopyItem)) 0 v) :
    (crRCSP I).rcspAccum .cap p = (I.binLength (crSubsetOfWalk I p) : ℝ) ∧
      ((crRCSP I).IsResourceFeasibleFrom .cap 0 p.arrows ↔
        I.binLength (crSubsetOfWalk I p) ≤ I.L) := by
  induction p with
  | nil => simp [crSubsetOfWalk_nil, CBPPInstance.binLength_def]
  | @cons u v p e ih =>
    change CRArc _ u v at e
    rw [arrowWalk_cons_eq, RCSPProblem.rcspAccum_cons,
      RCSPProblem.isResourceFeasibleFrom_cons_walk, ih.1, ih.2]
    cases e with
    | pos i =>
      have hsum : I.binLength (insert (crItem I i) (crSubsetOfWalk I p)) =
          I.binLength (crSubsetOfWalk I p) + I.copyLen (crItem I i) := by
        simp [CBPPInstance.binLength_def, Finset.sum_insert (crItem_notMem_crSubsetOfWalk I i p),
          add_comm]
      change max 0 _ = _ ∧ (_ ∧ max 0 _ ≤ (I.L : ℝ) ↔ _)
      rw [show (crRCSP I).consumption .cap (CRArc.pos i) = (I.copyLen (crItem I i) : ℝ) from rfl,
        crSubsetOfWalk_cons_pos, max_eq_right (by positivity), hsum]
      exact ⟨by push_cast; ring, by norm_cast; omega⟩
    | neg i =>
      change max 0 _ = _ ∧ (_ ∧ max 0 _ ≤ (I.L : ℝ) ↔ _)
      rw [show (crRCSP I).consumption .cap (CRArc.neg i) = 0 from rfl,
        crSubsetOfWalk_cons_neg, add_zero, max_eq_right (Nat.cast_nonneg _)]
      exact ⟨rfl, by norm_cast; simp⟩

private lemma colorDiscrepancy_bounds (I : CBPPInstance) (S : Finset I.CopyItem) (c : Fin I.Q) :
    -(S.card : ℤ) ≤ I.colorDiscrepancy S c ∧ I.colorDiscrepancy S c ≤ S.card := by
  rw [CBPPInstance.colorDiscrepancy_def]
  exact ⟨by simpa using Finset.sum_le_sum fun x _ ↦
      show (-1 : ℤ) ≤ I.colorSign c x by rw [CBPPInstance.colorSign_def]; split_ifs <;> omega,
    by simpa using Finset.sum_le_sum fun x _ ↦
      show I.colorSign c x ≤ (1 : ℤ) by rw [CBPPInstance.colorSign_def]; split_ifs <;> omega⟩

private lemma crRCSP_color_spec (I : CBPPInstance) (c : Fin I.Q)
    {v : Fin (Fintype.card I.CopyItem + 1)}
    (p : TauCeti.ArrowWalk (CRArc (Fintype.card I.CopyItem)) 0 v) :
    (crRCSP I).rcspAccum (.color c) p = (I.colorDiscrepancy (crSubsetOfWalk I p) c : ℝ) ∧
      ((crRCSP I).IsResourceFeasibleFrom (.color c) 0 p.arrows ↔
        (v = Fin.last (Fintype.card I.CopyItem) →
          I.colorDiscrepancy (crSubsetOfWalk I p) c ≤ 1)) := by
  induction p with
  | nil => simp [crSubsetOfWalk_nil, CBPPInstance.colorDiscrepancy_def]
  | @cons u w p e ih =>
    change CRArc _ u w at e
    have hu_ne : u ≠ Fin.last (Fintype.card I.CopyItem) := by
      have := crArc_target_val e; have hw := w.2; intro hu; rw [hu] at this; simp at this hw; omega
    have hcard : (crSubsetOfWalk I (TauCeti.ArrowWalk.cons p e)).card ≤
        Fintype.card I.CopyItem := (card_crSubsetOfWalk_le I _).trans (Nat.lt_succ_iff.1 w.2)
    have hb := colorDiscrepancy_bounds I (crSubsetOfWalk I (TauCeti.ArrowWalk.cons p e)) c
    have hacc : (crRCSP I).rcspAccum (.color c) (TauCeti.ArrowWalk.cons p e) =
        (I.colorDiscrepancy (crSubsetOfWalk I (TauCeti.ArrowWalk.cons p e)) c : ℝ) := by
      rw [← arrowWalk_cons_eq, RCSPProblem.rcspAccum_cons, ih.1]
      change max (-(Fintype.card I.CopyItem : ℝ)) _ = _
      cases e with
      | pos i =>
        have hsum : I.colorDiscrepancy (insert (crItem I i) (crSubsetOfWalk I p)) c =
            I.colorDiscrepancy (crSubsetOfWalk I p) c + I.colorSign c (crItem I i) := by
          simp [CBPPInstance.colorDiscrepancy_def,
            Finset.sum_insert (crItem_notMem_crSubsetOfWalk I i p), add_comm]
        rw [crSubsetOfWalk_cons_pos] at hb hcard ⊢; rw [hsum] at hb
        have hbr : -(Fintype.card I.CopyItem : ℝ) ≤
            (I.colorDiscrepancy (crSubsetOfWalk I p) c : ℝ) +
              (I.colorSign c (crItem I i) : ℝ) := by exact_mod_cast (by omega :
            -(Fintype.card I.CopyItem : ℤ) ≤ _ + _)
        rw [show (crRCSP I).consumption (.color c) (CRArc.pos i) =
            (I.colorSign c (crItem I i) : ℝ) from rfl, max_eq_right hbr, hsum]
        push_cast; ring
      | neg i =>
        rw [crSubsetOfWalk_cons_neg] at hb hcard ⊢
        have hbr : -(Fintype.card I.CopyItem : ℝ) ≤
            (I.colorDiscrepancy (crSubsetOfWalk I p) c : ℝ) := by exact_mod_cast (by omega)
        rw [show (crRCSP I).consumption (.color c) (CRArc.neg i) = 0 from rfl,
          add_zero, max_eq_right hbr]
    refine ⟨hacc, ?_⟩
    rw [arrowWalk_cons_eq, RCSPProblem.isResourceFeasibleFrom_cons_walk,
      iff_true_intro (ih.2.2 fun h ↦ absurd h hu_ne), true_and,
      ← RCSPProblem.rcspAccum_cons, hacc]
    change (I.colorDiscrepancy (crSubsetOfWalk I (TauCeti.ArrowWalk.cons p e)) c : ℝ) ≤
      (if w = Fin.last _ then 1 else (Fintype.card I.CopyItem : ℝ)) ↔ _
    by_cases hw : w = Fin.last (Fintype.card I.CopyItem)
    · simp only [hw, ↓reduceIte, forall_true_left]; norm_cast
    · have hle : I.colorDiscrepancy (crSubsetOfWalk I (TauCeti.ArrowWalk.cons p e)) c ≤
          (Fintype.card I.CopyItem : ℤ) := hb.2.trans (Int.ofNat_le.2 hcard)
      simp only [hw, ↓reduceIte, IsEmpty.forall_iff, iff_true]; exact_mod_cast hle

/-- Exact characterization of resource-constrained paths `p ∈ P` in `crRCSP I`. -/
theorem crRCSP_isResourceConstrainedPath_iff (I : CBPPInstance) (hm : 0 < I.m)
    (p : TauCeti.ArrowWalk (CRArc (Fintype.card I.CopyItem)) 0
      (Fin.last (Fintype.card I.CopyItem))) :
    (crRCSP I).IsResourceConstrainedPath p ↔
      I.binLength (crSubsetOfWalk I p) ≤ I.L ∧ I.discrepancy (crSubsetOfWalk I p) ≤ 1 := by
  have _ := card_copyItem_pos hm
  have hne : p.arrows ≠ [] := TauCeti.ArrowWalk.arrows_ne_nil p fun h ↦ by
    have : (0 : ℕ) = Fintype.card I.CopyItem := by simpa using congrArg Fin.val h
    omega
  rw [RCSPProblem.isResourceConstrainedPath_def, iff_true_intro hne, true_and]
  exact ⟨fun hr ↦ ⟨(crRCSP_cap_spec I p).2.1 (hr .cap), by
      rw [CBPPInstance.discrepancy_def]
      exact Finset.sup'_le _ _ fun c _ ↦ (crRCSP_color_spec I c p).2.1 (hr (.color c)) rfl⟩,
    fun ⟨hlen, hdisc⟩ r ↦ match r with
      | .cap => (crRCSP_cap_spec I p).2.2 hlen
      | .color c => (crRCSP_color_spec I c p).2.2 fun _ ↦
          (I.colorDiscrepancy_le_discrepancy _ c).trans hdisc⟩

/-- By Theorem `theo:definition`, a walk `p` in `crRCSP I` is resource-constrained iff its item
subset `crSubsetOfWalk I p` admits a permutation forming a valid CBPP packing pattern. -/
theorem crRCSP_isResourceConstrainedPath_iff_exists_packingPattern (I : CBPPInstance)
    (hm : 0 < I.m) (p : TauCeti.ArrowWalk (CRArc (Fintype.card I.CopyItem)) 0
      (Fin.last (Fintype.card I.CopyItem))) :
    (crRCSP I).IsResourceConstrainedPath p ↔
      I.binLength (crSubsetOfWalk I p) ≤ I.L ∧
        ∃ P : List I.CopyItem, P.Perm (crSubsetOfWalk I p).toList ∧ I.IsPackingPattern P := by
  rw [crRCSP_isResourceConstrainedPath_iff I hm p]
  exact and_congr_right fun hlen ↦ (I.exists_isPackingPattern_of_finset_iff _ hlen).symm

/-- Equivalence with `CBPPInstance.IsFeasibleBin`. -/
theorem crRCSP_isResourceConstrainedPath_iff_isFeasibleBin (I : CBPPInstance) (hm : 0 < I.m)
    (p : TauCeti.ArrowWalk (CRArc (Fintype.card I.CopyItem)) 0
      (Fin.last (Fintype.card I.CopyItem))) :
    (crRCSP I).IsResourceConstrainedPath p ↔ I.IsFeasibleBin (crSubsetOfWalk I p) := by
  rw [crRCSP_isResourceConstrainedPath_iff I hm p, CBPPInstance.isFeasibleBin_def]
  exact and_congr_right fun _ ↦ (I.colorAlternating_iff_tfae _).out 3 1

private noncomputable def crMapping (I : CBPPInstance) (hm : 0 < I.m) :
    Fin (Fintype.card I.CopyItem + 1) →
      Finset (Σ u v, CRArc (Fintype.card I.CopyItem) u v) := fun j ↦
  if _ : j = 0 then
    {⟨_, _, CRArc.pos ⟨0, card_copyItem_pos hm⟩⟩, ⟨_, _, CRArc.neg ⟨0, card_copyItem_pos hm⟩⟩}
  else {⟨_, _, CRArc.pos ⟨j.1 - 1, by omega⟩⟩}

private lemma crMapping_nonempty (I : CBPPInstance) (hm : 0 < I.m)
    (j : Fin (Fintype.card I.CopyItem + 1)) : (crMapping I hm j).Nonempty := by
  by_cases hj : j = 0 <;> simp [crMapping, hj]

/-- The `CR-partition` VRPSolver master formulation `(9)-(13)` for a nonempty CBPP instance. -/
noncomputable def crMaster (I : CBPPInstance) (hm : 0 < I.m) :
    VRPSolverMaster (crRCSP I) (Fintype.card I.CopyItem + 1) 0 (2 * Fintype.card I.CopyItem) :=
  cbppVRPMaster I (crRCSP I) (crMapping I hm) (crMapping_nonempty I hm)

/-- Packing sets `P = ∪_{x ∈ I'} {{a_x^+}}` of the `CR-partition` formulation. -/
noncomputable def crPackingSets (I : CBPPInstance) :
    I.CopyItem → Finset (Σ u v, CRArc (Fintype.card I.CopyItem) u v) :=
  fun x ↦ {⟨_, _, CRArc.pos (crItemEquiv I x)⟩}

theorem crPackingSets_def (I : CBPPInstance) (x : I.CopyItem) :
    crPackingSets I x = {⟨_, _, CRArc.pos (crItemEquiv I x)⟩} := by rfl

private lemma crMapping_zero_sum (I : CBPPInstance) (hm : 0 < I.m) (p : RCSPPath (crRCSP I)) :
    (∑ a ∈ crMapping I hm 0, pathArcCount p.1 a.2.2) = 1 := by
  let i₀ : Fin (Fintype.card I.CopyItem) := ⟨0, card_copyItem_pos hm⟩
  have hne : (⟨i₀.castSucc, i₀.succ, CRArc.pos i₀⟩ :
      Σ u v, CRArc (Fintype.card I.CopyItem) u v) ≠ ⟨i₀.castSucc, i₀.succ, CRArc.neg i₀⟩ :=
    crArc_ne_of_code (by simp [crArcCode])
  have hmap : crMapping I hm 0 =
      {⟨i₀.castSucc, i₀.succ, CRArc.pos i₀⟩, ⟨i₀.castSucc, i₀.succ, CRArc.neg i₀⟩} := rfl
  rw [hmap, Finset.sum_pair hne]; exact crWalk_pos_add_neg p.1 i₀

private lemma crMapping_succ_sum (I : CBPPInstance) (hm : 0 < I.m) (p : RCSPPath (crRCSP I))
    (i : Fin (Fintype.card I.CopyItem)) :
    (∑ a ∈ crMapping I hm i.succ, pathArcCount p.1 a.2.2) =
      if i ∈ crFinSubset p.1 then 1 else 0 := by
  have hmap : crMapping I hm i.succ = {⟨i.castSucc, i.succ, CRArc.pos i⟩} := by
    simp [crMapping, Fin.succ_ne_zero]
  rw [hmap, Finset.sum_singleton]; exact crWalk_pos_count_eq_ite p.1 i

theorem crMaster_objVal_eq (I : CBPPInstance) (hm : 0 < I.m)
    (sol : VRPSolverSolution (crMaster I hm)) :
    (crMaster I hm).objVal sol = (sol.x 0 : ℝ) ∧ sol.x 0 = ↑(sol.lam.sum fun _ k ↦ k) :=
  cbppVRPMaster_objVal_lam I (crRCSP I) (crMapping I hm) (crMapping_nonempty I hm)
    (crMapping_zero_sum I hm) sol

theorem crMaster_demand_eq_one (I : CBPPInstance) (hm : 0 < I.m)
    (sol : VRPSolverSolution (crMaster I hm)) (i : Fin (Fintype.card I.CopyItem)) :
    sol.x i.succ = 1 ∧
      (sol.lam.sum fun p k ↦ (if i ∈ crFinSubset p.1 then 1 else 0) * k) = 1 := by
  obtain ⟨hx1, hsum⟩ := cbppVRPMaster_demand_eq_one I (crRCSP I) (crMapping I hm)
    (crMapping_nonempty I hm) sol i
  refine ⟨hx1, Eq.trans ?_ hsum⟩
  rw [Finsupp.sum, Finsupp.sum]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [crMapping_succ_sum I hm p i]

/-- Every feasible solution of `crMaster` satisfies every packing-set constraint
`P_x = {{a_x^+}}`. -/
theorem crMaster_packingSet_satisfied (I : CBPPInstance) (hm : 0 < I.m)
    (sol : VRPSolverSolution (crMaster I hm)) (x : I.CopyItem) :
    VRPSolverMaster.IsPackingSetSatisfied sol (crPackingSets I x) := by
  rw [VRPSolverMaster.isPackingSetSatisfied_def, crPackingSets_def]
  have hsum : (sol.lam.sum fun p k ↦
      (∑ a ∈ ({⟨_, _, CRArc.pos (crItemEquiv I x)⟩} :
        Finset (Σ u v, CRArc (Fintype.card I.CopyItem) u v)), pathArcCount p.1 a.2.2) * k) =
      sol.lam.sum fun p k ↦ (if crItemEquiv I x ∈ crFinSubset p.1 then 1 else 0) * k := by
    rw [Finsupp.sum, Finsupp.sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [Finset.sum_singleton, crWalk_pos_count_eq_ite]
  rw [hsum, (crMaster_demand_eq_one I hm sol (crItemEquiv I x)).2]

/-- Empty-bin path in `crRCSP I` taking `neg i` for all `i`. -/
noncomputable def crEmptyPath (I : CBPPInstance) (hm : 0 < I.m) : RCSPPath (crRCSP I) :=
  ⟨crWalkOfFinset I ∅, (crRCSP_isResourceConstrainedPath_iff I hm _).2
    ⟨by rw [crSubsetOfWalk_crWalkOfFinset, CBPPInstance.binLength_def]; simp,
     by rw [crSubsetOfWalk_crWalkOfFinset]
        exact ((I.colorAlternating_iff_tfae ∅).out 1 3).1
          ((I.admitsColorAlternatingPerm_def ∅).2 ⟨[], List.nodup_nil, by simp, by simp⟩)⟩⟩

/-- From any feasible `CR-partition` master solution, extract a `CBPPPartitionSolution I` with
`part.numBins + sol.lam (crEmptyPath I hm) ≤ objVal sol` (and `part.numBins = objVal sol` when
`sol.lam (crEmptyPath I hm) = 0`). -/
theorem crMaster_to_cbppPartition (I : CBPPInstance) (hm : 0 < I.m)
    (sol : VRPSolverSolution (crMaster I hm)) :
    ∃ part : CBPPPartitionSolution I,
      (part.numBins + sol.lam (crEmptyPath I hm) : ℝ) ≤ (crMaster I hm).objVal sol ∧
        (sol.lam (crEmptyPath I hm) = 0 → (part.numBins : ℝ) = (crMaster I hm).objVal sol) := by
  classical
  let active := sol.lam.support.filter fun p : RCSPPath (crRCSP I) ↦
    (crSubsetOfWalk I p.1).Nonempty
  have huniq (x : I.CopyItem) {p} (hp : p ∈ sol.lam.support) (hx : x ∈ crSubsetOfWalk I p.1) :
      sol.lam p = 1 ∧ ∀ q ∈ sol.lam.support, q ≠ p → x ∉ crSubsetOfWalk I q.1 := by
    obtain ⟨hl, _, hq0⟩ := support_mul_eq_one sol.lam
      (fun r ↦ if crItemEquiv I x ∈ crFinSubset r.1 then 1 else 0)
      (crMaster_demand_eq_one I hm sol (crItemEquiv I x)).2 hp
      (by simp [(mem_crSubsetOfWalk_iff I p.1 x).1 hx])
    exact ⟨hl, fun q hq hqp hxq ↦ by
      simpa [(mem_crSubsetOfWalk_iff I q.1 x).1 hxq] using hq0 q hq hqp⟩
  have hlam1 : ∀ p ∈ active, sol.lam p = 1 := fun p hp ↦
    let ⟨hps, x, hx⟩ := Finset.mem_filter.1 hp; (huniq x hps hx).1
  have hdisj : ∀ p ∈ active, ∀ q ∈ active, p ≠ q →
      Disjoint (crSubsetOfWalk I p.1) (crSubsetOfWalk I q.1) := fun p hp q hq hpq ↦
    Finset.disjoint_left.2 fun x hxp hxq ↦ (huniq x (Finset.mem_filter.1 hp).1 hxp).2 q
      (Finset.mem_filter.1 hq).1 hpq.symm hxq
  have hinj : Set.InjOn (fun p : RCSPPath (crRCSP I) ↦ crSubsetOfWalk I p.1) active :=
    fun p hp q hq heq ↦ by_contra fun hpq ↦ (Finset.mem_filter.1 hp).2.ne_empty
      ((Finset.disjoint_self_iff_empty _).1 (by simpa [heq] using hdisj p hp q hq hpq))
  let parts : Finset (Finset I.CopyItem) := active.image fun p ↦ crSubsetOfWalk I p.1
  have hex_unique : ∀ x ∈ (Finset.univ : Finset I.CopyItem), ∃! B ∈ parts, x ∈ B := fun x _ ↦ by
    have hex_p : ∃ p ∈ sol.lam.support, crItemEquiv I x ∈ crFinSubset p.1 := by
      by_contra hnone; push Not at hnone
      have hdem := (crMaster_demand_eq_one I hm sol (crItemEquiv I x)).2
      rw [Finsupp.sum, Finset.sum_eq_zero fun p hp ↦ by simp [hnone p hp]] at hdem
      exact one_ne_zero hdem.symm
    obtain ⟨p, hps, hpx⟩ := hex_p
    have hxB : x ∈ crSubsetOfWalk I p.1 := (mem_crSubsetOfWalk_iff I p.1 x).2 hpx
    have hpa : p ∈ active := Finset.mem_filter.2 ⟨hps, ⟨x, hxB⟩⟩
    refine ⟨crSubsetOfWalk I p.1, ⟨Finset.mem_image_of_mem _ hpa, hxB⟩, ?_⟩
    rintro B ⟨hB, hxB'⟩; obtain ⟨q, hqa, rfl⟩ := Finset.mem_image.1 hB; by_contra hne
    exact Finset.disjoint_left.1
      (hdisj p hpa q hqa fun h ↦ hne (congrArg (crSubsetOfWalk I ∘ Subtype.val) h.symm)) hxB hxB'
  let part : CBPPPartitionSolution I :=
    ⟨Finpartition.ofExistsUnique parts (fun _ _ ↦ Finset.subset_univ _) hex_unique
      (fun h0 ↦ let ⟨p, hp, hpe⟩ := Finset.mem_image.1 h0; (Finset.mem_filter.1 hp).2.ne_empty hpe),
    fun B hB ↦ by
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 (by exact hB)
      exact ((crRCSP_isResourceConstrainedPath_iff I hm p.1).1 p.2).1,
    fun B hB ↦ by
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 (by exact hB)
      exact ((I.isFeasibleBin_def _).1
        ((crRCSP_isResourceConstrainedPath_iff_isFeasibleBin I hm p.1).1 p.2)).2⟩
  have hbins : part.numBins = active.card := by
    rw [CBPPPartitionSolution.numBins_def]; exact Finset.card_image_of_injOn hinj
  have hact_sum : active.card = ∑ p ∈ active, sol.lam p :=
    (Finset.card_eq_sum_ones _).trans (Finset.sum_congr rfl fun p hp ↦ (hlam1 p hp).symm)
  have hempty : crEmptyPath I hm ∉ active := fun hmem ↦
    (Finset.mem_filter.1 hmem).2.ne_empty (crSubsetOfWalk_crWalkOfFinset I ∅)
  refine ⟨part, ?_, fun hzero ↦ ?_⟩
  · have hact_le : active.card + sol.lam (crEmptyPath I hm) ≤ sol.lam.sum fun _ k ↦ k := by
      rw [Finsupp.sum]
      by_cases h0 : sol.lam (crEmptyPath I hm) = 0
      · rw [h0, add_zero, hact_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ Nat.zero_le _
      · have hsub : insert (crEmptyPath I hm) active ⊆ sol.lam.support :=
          Finset.insert_subset_iff.2 ⟨Finsupp.mem_support_iff.2 h0, Finset.filter_subset _ _⟩
        have hle1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r ↦ sol.lam r) hsub
          fun _ _ _ ↦ Nat.zero_le _
        rw [Finset.sum_insert hempty, ← hact_sum] at hle1; omega
    rw [(crMaster_objVal_eq I hm sol).1, (crMaster_objVal_eq I hm sol).2, hbins]
    exact_mod_cast hact_le
  · have hsupp : sol.lam.support = active := Finset.ext fun p ↦ ⟨fun hp ↦
      Finset.mem_filter.2 ⟨hp, Finset.nonempty_iff_ne_empty.2 fun he ↦
        Finsupp.mem_support_iff.1 hp ((Subtype.ext
          (by rw [← crWalkOfFinset_crSubsetOfWalk I p.1, he]; rfl) :
          p = crEmptyPath I hm) ▸ hzero)⟩, fun hp ↦ (Finset.mem_filter.1 hp).1⟩
    have heq_sum : active.card = sol.lam.sum fun _ k ↦ k := hact_sum.trans (by rw [← hsupp]; rfl)
    simp [(crMaster_objVal_eq I hm sol).1, (crMaster_objVal_eq I hm sol).2, hbins, ← heq_sum]

/-- Lift any `CBPPPartitionSolution I` to a feasible `CR-partition` master solution with the exact
same objective value `numBins`. -/
theorem cbppPartition_to_crMaster (I : CBPPInstance) (hm : 0 < I.m)
    (part : CBPPPartitionSolution I) :
    ∃ sol : VRPSolverSolution (crMaster I hm),
      (crMaster I hm).objVal sol = (part.numBins : ℝ) := by
  classical
  let pathOfPart : {B // B ∈ part.partition.parts} → RCSPPath (crRCSP I) := fun B ↦
    ⟨crWalkOfFinset I B.1, (crRCSP_isResourceConstrainedPath_iff_isFeasibleBin I hm _).2
      (by rw [crSubsetOfWalk_crWalkOfFinset, CBPPInstance.isFeasibleBin_def]
          exact ⟨part.length_le B.1 B.2, part.alternating B.1 B.2⟩)⟩
  let lam : RCSPPath (crRCSP I) →₀ ℕ :=
    ∑ B ∈ part.partition.parts.attach, Finsupp.single (pathOfPart B) 1
  have htotal : (lam.sum fun _ k ↦ k) = part.numBins := by
    rw [sum_finsupp_single_one _ _ _ (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finset.sum_const,
      Finset.card_attach, smul_eq_mul, mul_one, CBPPPartitionSolution.numBins_def]
  have hpos : 1 ≤ part.numBins := by
    obtain ⟨B, hB, _⟩ := part.partition.exists_mem
      (Finset.mem_univ (⟨⟨0, hm⟩, ⟨0, I.demand_pos _⟩⟩ : I.CopyItem))
    rw [CBPPPartitionSolution.numBins_def]; exact Finset.card_pos.2 ⟨B, hB⟩
  have hle : part.numBins ≤ Fintype.card I.CopyItem := by
    rw [CBPPPartitionSolution.numBins_def]; exact part.partition.card_parts_le_card
  let sol : VRPSolverSolution (crMaster I hm) :=
    mkCBPPVRPSolution I (crRCSP I) (crMapping I hm) (crMapping_nonempty I hm) lam
      (fun p _ ↦ crMapping_zero_sum I hm p) (fun i ↦ by
        rw [sum_finsupp_single_one _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)]
        obtain ⟨B₀, hB₀, hxB₀⟩ := part.partition.exists_mem (Finset.mem_univ (crItem I i))
        have hmem (B : {B // B ∈ part.partition.parts}) :
            i ∈ crFinSubset (pathOfPart B).1 ↔ crItem I i ∈ B.1 := by
          simpa [pathOfPart] using (mem_crSubsetOfWalk_iff I (pathOfPart B).1 (crItem I i)).symm
        rw [Finset.sum_eq_single ⟨B₀, hB₀⟩ (fun B _ hne ↦ by
          rw [crMapping_succ_sum I hm _ i, mul_one, ite_eq_right_iff.mpr fun hm' ↦ absurd
            (Subtype.ext (part.partition.eq_of_mem_parts B.2 hB₀ ((hmem B).1 hm') hxB₀)) hne])
          (fun h ↦ absurd (Finset.mem_attach _ _) h), crMapping_succ_sum I hm _ i, mul_one,
          ite_eq_left_iff.mpr (fun h ↦ absurd ((hmem ⟨B₀, hB₀⟩).2 hxB₀) h)])
      (by omega) (by omega)
  exact ⟨sol, by
    rw [(crMaster_objVal_eq I hm sol).1, (crMaster_objVal_eq I hm sol).2, mkCBPPVRPSolution_lam]
    exact_mod_cast htotal⟩

/-- When all item lengths are at most `L`, `crMaster` admits an optimal solution. -/
theorem crMaster_exists_optimal (I : CBPPInstance) (hm : 0 < I.m)
    (hlen : ∀ u : Fin I.m, I.len u ≤ I.L) :
    ∃ sol : VRPSolverSolution (crMaster I hm), (crMaster I hm).IsOptimal sol :=
  cbppVRPMaster_exists_optimal I (crRCSP I) (crMapping I hm) (crMapping_nonempty I hm)
    (fun s ↦ (crMaster_objVal_eq I hm s).1.trans
      (by exact_mod_cast (crMaster_objVal_eq I hm s).2))
    (let ⟨s, _⟩ := cbppPartition_to_crMaster I hm (singletonCBPPPartition I hlen); ⟨s⟩)

/-- The singleton packing sets `P_x = {{a_x^+}}` form a valid packing-set family for `crMaster`
whenever `I` is feasible (`∀ u, I.len u ≤ I.L`). -/
theorem crMaster_isValidPackingSets (I : CBPPInstance) (hm : 0 < I.m)
    (hlen : ∀ u : Fin I.m, I.len u ≤ I.L) :
    (crMaster I hm).IsValidPackingSets (crPackingSets I) := by
  rw [VRPSolverMaster.isValidPackingSets_def]
  refine ⟨fun x y hxy ↦ ?_, let ⟨sol, hopt⟩ := crMaster_exists_optimal I hm hlen
    ⟨sol, hopt, fun x ↦ crMaster_packingSet_satisfied I hm sol x⟩⟩
  dsimp only; rw [crPackingSets_def, crPackingSets_def, Finset.disjoint_singleton]
  intro heq
  exact hxy ((crItemEquiv I).injective
    (Fin.ext (by simpa using congrArg Fin.val (Sigma.mk.inj_iff.1 heq).1)))

/-- Every optimal `CR-partition` solution places zero weight on the empty-bin path and yields an
optimal `CBPPPartitionSolution I` with exact equality `part.numBins = objVal sol`. -/
theorem crMaster_optimal_to_cbppOptimal (I : CBPPInstance) (hm : 0 < I.m)
    {sol : VRPSolverSolution (crMaster I hm)} (hopt : (crMaster I hm).IsOptimal sol) :
    ∃ part : CBPPPartitionSolution I,
      (part.numBins : ℝ) = (crMaster I hm).objVal sol ∧
        ∀ part' : CBPPPartitionSolution I, part.numBins ≤ part'.numBins := by
  rw [VRPSolverMaster.isOptimal_def] at hopt
  obtain ⟨part, hle, heq⟩ := crMaster_to_cbppPartition I hm sol
  obtain ⟨solPart, hobjPart⟩ := cbppPartition_to_crMaster I hm part
  have h0 : sol.lam (crEmptyPath I hm) = 0 := by
    have hz : (sol.lam (crEmptyPath I hm) : ℝ) ≤ 0 := by
      linarith [hle.trans (hobjPart ▸ hopt solPart)]
    exact le_antisymm (by exact_mod_cast hz) (Nat.zero_le _)
  refine ⟨part, heq h0, fun part' ↦ ?_⟩
  obtain ⟨sol', hobj'⟩ := cbppPartition_to_crMaster I hm part'
  have hle' := hopt sol'; rw [← heq h0, hobj'] at hle'; exact_mod_cast hle'



end Papers.arxiv_2305_15291
