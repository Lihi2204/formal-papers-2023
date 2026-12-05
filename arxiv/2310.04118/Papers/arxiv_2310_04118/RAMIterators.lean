module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Muñoz, Cristian Riveros, Stijn
   Vansummeren, "Enumeration and updates for conjunctive linear algebra queries through
   expressibility", arXiv:2310.04118, https://arxiv.org/abs/2310.04118, DOI:
   https://doi.org/10.46298/lmcs-22(1:1)2025. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04118.RAMTableEnum

import Mathlib.Tactic.Linarith

/-!
# Verified Constant-Delay Full-Reduced Multi-Level Bucket-Tree Cursor (`CursorPlan`)

This module constructs the verified constant-delay `URAM` enumeration cursor (`CursorPlan`,
`cursor_spec`) for any `m`-level full-reduced family of `DLTable`s in preorder (writing **zero**
memory banks so it preserves all underlying tables in both static and dynamic settings).
It powers both Yannakakis free-connex enumeration (`FreeConnexUpper`) and
Berkholz–Keppeler–Schwentick q-hierarchical dynamic maintenance (`QHierarchicalUpper`).
-/

namespace Papers.arxiv_2310_04118

public section

namespace CursorPlan

variable {nVars m outAr : ℕ}

/-- The canonical ordered list of all satisfying valuations `(ν : Fin nVars → ℕ+, ∏_i M_i(ν))`. -/
noncomputable def allExtensions (P : CursorPlan nVars m outAr) {K : Type*} [CommSemiring K]
    (M : ∀ i : Fin m, (Fin (P.level i).keyAr → ℕ+) → (Fin (P.level i).valAr → ℕ+) → K)
    {σ : URAMState K}
    (hinv : ∀ i : Fin m, DLRep (P.level i).bank (P.level i).keyAr (P.level i).valAr (M i) σ)
    (idx : ℕ) (ν : Fin nVars → ℕ+) (w : K) : List ((Fin nVars → ℕ+) × K) :=
  if h : idx < m then
    let i : Fin m := ⟨idx, h⟩
    let k : Fin (P.level i).keyAr → ℕ+ := fun r => ν ((P.level i).keyVars r)
    ((hinv i).buckets k).flatMap fun u =>
      let v := (hinv i).valOf u
      let ν' : Fin nVars → ℕ+ := fun x =>
        if hx : ∃ q : Fin (P.level i).valAr, (P.level i).valVars q = x then
          v (Classical.choose hx)
        else ν x
      allExtensions P M hinv (idx + 1) ν' (w * M i k v)
  else
    [(ν, w)]
termination_by m - idx

private theorem allExtensions_congr (P : CursorPlan nVars m outAr) {K : Type*} [CommSemiring K]
    (M : ∀ i : Fin m, (Fin (P.level i).keyAr → ℕ+) → (Fin (P.level i).valAr → ℕ+) → K)
    {σ : URAMState K}
    (hinv : ∀ i : Fin m, DLRep (P.level i).bank (P.level i).keyAr (P.level i).valAr (M i) σ)
    (l : ℕ) (a b : Fin nVars → ℕ+) (w : K)
    (heq : ∀ j : Fin m, j.val < l → ∀ q : Fin (P.level j).valAr,
      a ((P.level j).valVars q) = b ((P.level j).valVars q)) :
    P.allExtensions M hinv l a w = P.allExtensions M hinv l b w := by
  unfold allExtensions
  by_cases hlm : l < m
  · simp only [hlm, ↓reduceDIte]
    have hkeq : (fun r => a ((P.level ⟨l, hlm⟩).keyVars r)) =
        (fun r => b ((P.level ⟨l, hlm⟩).keyVars r)) := funext fun r => by
      rcases P.key_earlier ⟨l, hlm⟩ r with ⟨j, hj, q, hq⟩
      rw [← hq]; exact heq j hj q
    rw [hkeq]
    refine List.flatMap_congr fun u _ =>
      allExtensions_congr P M hinv (l + 1) _ _ _ fun j hj q => ?_
    by_cases hjl : j.val = l
    · have : j = ⟨l, hlm⟩ := Fin.ext hjl; subst this
      have hex : ∃ q', (P.level ⟨l, hlm⟩).valVars q' = (P.level ⟨l, hlm⟩).valVars q := ⟨q, rfl⟩
      simp only [hex, ↓reduceDIte]
    · have hneg : ¬ ∃ q', (P.level ⟨l, hlm⟩).valVars q' = (P.level j).valVars q := by
        rintro ⟨q', hq'⟩
        have := congrArg Fin.val (P.val_disjoint ⟨l, hlm⟩ j q' q hq')
        dsimp at this; omega
      simp only [hneg, ↓reduceDIte]; exact heq j (by omega) q
  · simp only [hlm, ↓reduceDIte]
    congr 1; exact Prod.ext (funext fun x => by
      rcases P.val_cover x with ⟨j, q, rfl⟩; exact heq j (by omega) q) rfl
termination_by m - l

private theorem levelStepBound_ge (P : CursorPlan nVars m outAr) (i : Fin m) :
    7 * (P.level i).keyAr + (P.level i).valAr + 10 ≤ P.levelStepBound := by
  have hfold : ∀ (l : List (Fin m)) (a : ℕ),
      a ≤ l.foldl (fun acc j => acc + 7 * (P.level j).keyAr + (P.level j).valAr + 10) a := by
    intro l; induction l with
    | nil => intro a; exact le_rfl
    | cons x xs ih =>
      intro a
      exact le_trans (show a ≤ a + 7 * (P.level x).keyAr + (P.level x).valAr + 10 by omega) (ih _)
  have hmem : ∀ (l : List (Fin m)) (a : ℕ), i ∈ l →
      7 * (P.level i).keyAr + (P.level i).valAr + 10 ≤
        l.foldl (fun acc j => acc + 7 * (P.level j).keyAr + (P.level j).valAr + 10) a := by
    intro l; induction l with
    | nil => intro _ h; nomatch h
    | cons x xs ih =>
      intro a hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_trans
          (show 7 * (P.level i).keyAr + (P.level i).valAr + 10 ≤
            a + 7 * (P.level i).keyAr + (P.level i).valAr + 10 by omega)
          (hfold xs _)
      · exact ih _ hx'
  exact hmem (List.finRange m) 10 (List.mem_finRange i)

private theorem levelStepBound_ge_10 (P : CursorPlan nVars m outAr) : 10 ≤ P.levelStepBound := by
  have hfold : ∀ (l : List (Fin m)) (a : ℕ),
      a ≤ l.foldl (fun acc j => acc + 7 * (P.level j).keyAr + (P.level j).valAr + 10) a := by
    intro l; induction l with
    | nil => intro a; exact le_rfl
    | cons x xs ih =>
      intro a
      exact le_trans (show a ≤ a + 7 * (P.level x).keyAr + (P.level x).valAr + 10 by omega) (ih _)
  exact hfold (List.finRange m) 10

private theorem mem_allExtensions_iff (P : CursorPlan nVars m outAr) {K : Type*} [CommSemiring K]
    (M : ∀ i : Fin m, (Fin (P.level i).keyAr → ℕ+) → (Fin (P.level i).valAr → ℕ+) → K)
    {σ : URAMState K}
    (hinv : ∀ i : Fin m, DLRep (P.level i).bank (P.level i).keyAr (P.level i).valAr (M i) σ)
    (idx : ℕ) (ν : Fin nVars → ℕ+) (w : K) (p : (Fin nVars → ℕ+) × K) :
    p ∈ P.allExtensions M hinv idx ν w ↔
      (∀ (j : Fin m) (_ : j.val < idx) (q : Fin (P.level j).valAr),
        p.1 ((P.level j).valVars q) = ν ((P.level j).valVars q)) ∧
      (∀ (j : Fin m) (_ : idx ≤ j.val),
        M j (fun r => p.1 ((P.level j).keyVars r)) (fun q => p.1 ((P.level j).valVars q)) ≠ 0) ∧
      p.2 = w * ((List.finRange m).filter (fun j => idx ≤ j.val)).foldl
        (fun acc j => acc * M j (fun r => p.1 ((P.level j).keyVars r))
          (fun q => p.1 ((P.level j).valVars q))) 1 := by
  unfold allExtensions
  split_ifs with h
  · let i : Fin m := ⟨idx, h⟩
    let k : Fin (P.level i).keyAr → ℕ+ := fun r => ν ((P.level i).keyVars r)
    rw [List.mem_flatMap]
    have hfilt := finRange_filter_ge_step m idx h
    constructor
    · rintro ⟨u, hu, hp⟩
      let v := (hinv i).valOf u
      let ν' : Fin nVars → ℕ+ := fun x =>
        if hx : ∃ q : Fin (P.level i).valAr, (P.level i).valVars q = x then
          v (Classical.choose hx)
        else ν x
      have ih := (mem_allExtensions_iff P M hinv (idx + 1) ν' (w * M i k v) p).mp hp
      rcases ih with ⟨hpre, hpost, hwt⟩
      have hν'_prev : ∀ (j : Fin m) (_ : j.val < idx) (q : Fin (P.level j).valAr),
          ν' ((P.level j).valVars q) = ν ((P.level j).valVars q) := fun j hj q => by
        have hneg : ¬ ∃ q', (P.level i).valVars q' = (P.level j).valVars q := by
          rintro ⟨q', hq'⟩
          have := congrArg Fin.val (P.val_disjoint i j q' q hq')
          dsimp [i] at this; omega
        simp only [ν', hneg, ↓reduceDIte]
      have hν'_curr : ∀ q : Fin (P.level i).valAr, ν' ((P.level i).valVars q) = v q := fun q => by
        have hex : ∃ q', (P.level i).valVars q' = (P.level i).valVars q := ⟨q, rfl⟩
        simp only [ν', hex, ↓reduceDIte]
        exact congrArg v ((P.level i).valVars_inj (Classical.choose_spec hex))
      have hp_k : (fun r => p.1 ((P.level i).keyVars r)) = k := funext fun r => by
        rcases P.key_earlier i r with ⟨j, hj, q, hq⟩
        have hj_lt : j.val < idx := by dsimp [i] at hj; omega
        rw [← hq, hpre j (by omega) q, hν'_prev j hj_lt q, hq]
      have hp_v : (fun q => p.1 ((P.level i).valVars q)) = v := funext fun q => by
        rw [hpre i (by dsimp [i]; omega) q, hν'_curr q]
      refine ⟨fun j hj q => by rw [hpre j (by omega) q, hν'_prev j hj q], fun j hj => ?_, ?_⟩
      · by_cases hjeq : j.val = idx
        · cases (Fin.ext hjeq : j = i)
          rw [hp_k, hp_v]; exact ((hinv i).node_sound k u hu).1
        · exact hpost j (by omega)
      · rw [hfilt, List.foldl_cons, one_mul, foldl_mul_pull, hp_k, hp_v, hwt, mul_assoc]
    · rintro ⟨hpre, hpost, hwt⟩
      have hp_k : (fun r => p.1 ((P.level i).keyVars r)) = k := funext fun r => by
        rcases P.key_earlier i r with ⟨j, hj, q, hq⟩
        have hj_lt : j.val < idx := by dsimp [i] at hj; omega
        rw [← hq, hpre j hj_lt q, hq]
      let v : Fin (P.level i).valAr → ℕ+ := fun q => p.1 ((P.level i).valVars q)
      have hne : M i k v ≠ 0 := by rw [← hp_k]; exact hpost i le_rfl
      rcases (hinv i).lookup_nonzero k v hne with ⟨u, hu, hvu, _⟩
      refine ⟨u, hu, ?_⟩
      let ν' : Fin nVars → ℕ+ := fun x =>
        if hx : ∃ q : Fin (P.level i).valAr, (P.level i).valVars q = x then
          (hinv i).valOf u (Classical.choose hx)
        else ν x
      rw [mem_allExtensions_iff P M hinv (idx + 1) ν' (w * M i k ((hinv i).valOf u)) p]
      refine ⟨fun j hj q => ?_, fun j hj => hpost j (by omega), ?_⟩
      · by_cases hjeq : j.val = idx
        · cases (Fin.ext hjeq : j = i)
          have hex : ∃ q', (P.level i).valVars q' = (P.level i).valVars q := ⟨q, rfl⟩
          simp only [ν', hex, ↓reduceDIte, hvu]
          rw [(P.level i).valVars_inj (Classical.choose_spec hex)]
        · have hneg : ¬ ∃ q', (P.level i).valVars q' = (P.level j).valVars q := by
            rintro ⟨q', hq'⟩
            have := congrArg Fin.val (P.val_disjoint i j q' q hq')
            dsimp [i] at this; omega
          simp only [ν', hneg, ↓reduceDIte]; exact hpre j (by omega) q
      · rw [hwt, hfilt, List.foldl_cons, one_mul, foldl_mul_pull, hp_k, hvu, mul_assoc]
  · have hfilt : (List.finRange m).filter (fun j => idx ≤ j.val) = [] := by
      rw [List.filter_eq_nil_iff]; intro j _; simp; omega
    simp only [List.mem_singleton, hfilt, List.foldl_nil, mul_one]
    constructor
    · rintro rfl
      exact ⟨fun _ _ _ => rfl, fun j hj => absurd j.isLt (by omega), rfl⟩
    · rintro ⟨hpre, _, hwt⟩
      refine Prod.ext (funext fun x => ?_) hwt
      rcases P.val_cover x with ⟨j, q, rfl⟩
      exact hpre j (by omega) q
termination_by m - idx

private theorem allExtensions_nodup (P : CursorPlan nVars m outAr) {K : Type*} [CommSemiring K]
    (M : ∀ i : Fin m, (Fin (P.level i).keyAr → ℕ+) → (Fin (P.level i).valAr → ℕ+) → K)
    {σ : URAMState K}
    (hinv : ∀ i : Fin m, DLRep (P.level i).bank (P.level i).keyAr (P.level i).valAr (M i) σ)
    (idx : ℕ) (ν : Fin nVars → ℕ+) (w : K) :
    ((P.allExtensions M hinv idx ν w).map Prod.fst).Nodup := by
  unfold allExtensions
  split_ifs with h
  · let i : Fin m := ⟨idx, h⟩
    let k : Fin (P.level i).keyAr → ℕ+ := fun r => ν ((P.level i).keyVars r)
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun u _ => allExtensions_nodup P M hinv (idx + 1) _ _, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ ((hinv i).linked k).nodup
    intro u₁ u₂ hu₁ hu₂ hne ν₁ h1 h2
    rcases List.mem_map.mp h1 with ⟨⟨ν₁', w₁⟩, hm1, rfl⟩
    rcases List.mem_map.mp h2 with ⟨⟨ν₂', w₂⟩, hm2, heq⟩
    cases heq
    have hi_lt : i.val < idx + 1 := by dsimp [i]; omega
    have hp1 := ((P.mem_allExtensions_iff M hinv (idx + 1) _ _ (ν₁', w₁)).mp hm1).1 i hi_lt
    have hp2 := ((P.mem_allExtensions_iff M hinv (idx + 1) _ _ (ν₁', w₂)).mp hm2).1 i hi_lt
    have hv_eq : (hinv i).valOf u₁ = (hinv i).valOf u₂ := funext fun q => by
      have h1q := hp1 q; have h2q := hp2 q
      have hex : ∃ q', (P.level ⟨idx, h⟩).valVars q' = (P.level i).valVars q := ⟨q, rfl⟩
      simp only [hex, ↓reduceDIte] at h1q h2q
      rw [(P.level i).valVars_inj (Classical.choose_spec hex)] at h1q h2q
      exact h1q.symm.trans h2q
    have hu1 := ((hinv i).node_sound k u₁ hu₁).2.2.2
    have hu2 := ((hinv i).node_sound k u₂ hu₂).2.2.2
    exact hne (by rw [← hu1, ← hu2, hv_eq])
  · simp
termination_by m - idx

/-- Invariant of a paused cursor state representing remaining suffix `rem`. -/
private structure CursorStateInv (P : CursorPlan nVars m outAr) {K : Type*} [CommSemiring K]
    (M : ∀ i : Fin m, (Fin (P.level i).keyAr → ℕ+) → (Fin (P.level i).valAr → ℕ+) → K)
    (σ₀ : URAMState K)
    (hinv : ∀ i : Fin m, DLRep (P.level i).bank (P.level i).keyAr (P.level i).valAr (M i) σ₀)
    (τ : URAMState K) (rem : List ((Fin nVars → ℕ+) × K)) : Prop where
  nMem_eq : τ.nMem = σ₀.nMem
  kMem_eq : τ.kMem = σ₀.kMem
  hasNext_iff : τ.nReg P.hasNextReg = 0 ↔ rem = []
  active : ∀ (_ : rem ≠ []),
    ∃ (ν : Fin nVars → ℕ+) (prefs suffs : ∀ _ : Fin m, List ℕ) (cur : ∀ _ : Fin m, ℕ),
      (∀ x : Fin nVars, τ.nReg x.val = (ν x).val) ∧
      (∀ i : Fin m, τ.nReg (P.nidReg i) = cur i) ∧
      (∀ i : Fin m, τ.kReg i.val = M i (fun r => ν ((P.level i).keyVars r))
        (fun q => ν ((P.level i).valVars q))) ∧
      (∀ i : Fin m, (hinv i).buckets (fun r => ν ((P.level i).keyVars r)) =
        prefs i ++ cur i :: suffs i) ∧
      (∀ i : Fin m, (hinv i).valOf (cur i) = fun q => ν ((P.level i).valVars q)) ∧
      rem = (ν, (List.finRange m).foldl
          (fun acc i => acc * M i (fun r => ν ((P.level i).keyVars r))
            (fun q => ν ((P.level i).valVars q))) 1) ::
        (List.finRange m).reverse.flatMap fun i =>
          let w_pref := ((List.finRange m).filter (fun j => j.val < i.val)).foldl
            (fun acc j => acc * M j (fun r => ν ((P.level j).keyVars r))
              (fun q => ν ((P.level j).valVars q))) 1
          (suffs i).flatMap fun u =>
            let v := (hinv i).valOf u
            let ν' : Fin nVars → ℕ+ := fun x =>
              if hx : ∃ q : Fin (P.level i).valAr, (P.level i).valVars q = x then
                v (Classical.choose hx)
              else ν x
            P.allExtensions M hinv (i.val + 1) ν'
              (w_pref * M i (fun r => ν ((P.level i).keyVars r)) v)

private theorem resetFrom_exec (P : CursorPlan nVars m outAr) {K : Type*} [CommSemiring K]
    (ops : URAMOps K)
    {M : ∀ i : Fin m, (Fin (P.level i).keyAr → ℕ+) → (Fin (P.level i).valAr → ℕ+) → K}
    {σ₀ : URAMState K}
    (hinv : ∀ i : Fin m, DLRep (P.level i).bank (P.level i).keyAr (P.level i).valAr (M i) σ₀)
    (hfull : P.FullReduced M)
    (idx : ℕ) (hidx : idx ≤ m)
    (τ : URAMState K) (hnm : τ.nMem = σ₀.nMem) (hkm : τ.kMem = σ₀.kMem)
    (ν₀ : Fin nVars → ℕ+)
    (hregs : ∀ (j : Fin m), j.val < idx → ∀ q : Fin (P.level j).valAr,
      τ.nReg ((P.level j).valVars q).val = (ν₀ ((P.level j).valVars q)).val)
    (hmatch : ∀ j : Fin m, j.val < idx →
      M j (fun r => ν₀ ((P.level j).keyVars r)) (fun q => ν₀ ((P.level j).valVars q)) ≠ 0) :
    ∃ τ' t,
      URAMExec ops (P.resetFrom idx) τ τ' t ∧
      t ≤ (m - idx + 1) * P.levelStepBound ∧
      τ'.nMem = σ₀.nMem ∧ τ'.kMem = σ₀.kMem ∧
      (∀ j : Fin m, j.val < idx → τ'.nReg (P.nidReg j) = τ.nReg (P.nidReg j)) ∧
      (∀ j : Fin m, j.val < idx → τ'.kReg j.val = τ.kReg j.val) ∧
      (∀ j : Fin m, j.val < idx → ∀ q : Fin (P.level j).valAr,
        τ'.nReg ((P.level j).valVars q).val = (ν₀ ((P.level j).valVars q)).val) ∧
      (∀ j : Fin outAr, τ'.nReg (P.outReg j) = τ.nReg (P.outReg j)) ∧
      τ'.nReg P.doneReg = τ.nReg P.doneReg ∧
      τ'.kReg P.outKReg = τ.kReg P.outKReg ∧
      ((idx = 0 ∧ ∃ h0 : 0 < m,
          (hinv ⟨0, h0⟩).buckets (fun r => ν₀ ((P.level ⟨0, h0⟩).keyVars r)) = [] ∧
          τ'.nReg P.hasNextReg = 0) ∨
       (τ'.nReg P.hasNextReg = 1 ∧
        ∃ (ν : Fin nVars → ℕ+) (cur : ∀ j : Fin m, idx ≤ j.val → ℕ)
          (suffs : ∀ j : Fin m, idx ≤ j.val → List ℕ),
          (∀ j : Fin m, j.val < idx → ∀ q : Fin (P.level j).valAr,
            ν ((P.level j).valVars q) = ν₀ ((P.level j).valVars q)) ∧
          (∀ j : Fin m, ∀ hj : idx ≤ j.val,
            (∀ q : Fin (P.level j).valAr, τ'.nReg ((P.level j).valVars q).val =
              (ν ((P.level j).valVars q)).val) ∧
            τ'.nReg (P.nidReg j) = cur j hj ∧
            τ'.kReg j.val = M j (fun r => ν ((P.level j).keyVars r))
              (fun q => ν ((P.level j).valVars q)) ∧
            (hinv j).buckets (fun r => ν ((P.level j).keyVars r)) = cur j hj :: suffs j hj ∧
            (hinv j).valOf (cur j hj) = fun q => ν ((P.level j).valVars q)))) := by
  have h10_le := P.levelStepBound_ge_10
  rw [resetFrom_eq]
  by_cases hlt : idx < m
  · simp only [hlt, ↓reduceDIte]
    let i : Fin m := ⟨idx, hlt⟩
    let k : Fin (P.level i).keyAr → ℕ+ := fun r => ν₀ ((P.level i).keyVars r)
    have hk_regs : ∀ r, τ.nReg (P.keyRegs i r) = (k r).val := fun r => by
      rcases P.key_earlier i r with ⟨j, hj, q, hq⟩
      simp only [keyRegs_eq, k, ← hq]; exact hregs j hj q
    let hinv_τ : DLRep (P.level i).bank (P.level i).keyAr (P.level i).valAr (M i) τ :=
      (hinv i).frame fun b _ _ => ⟨congrFun hnm.symm b, congrFun hkm.symm b⟩
    rcases dlHeadProg_exec ops (s0 := P.scratchBase)
        (fun r => by
          simp only [keyRegs_eq, scratchBase_eq]; have := ((P.level i).keyVars r).isLt; omega)
        hinv_τ hk_regs (dst := P.nidReg i) with
      ⟨τ₁, hex₁, hhead₁, h0iff₁, hnm₁, hkm₁, hkr₁, hpre₁⟩
    cases hbk : (hinv i).buckets k with
    | nil =>
      have hidx0 : idx = 0 := by
        by_contra hpos
        rcases hfull i ν₀ hmatch (show i.val > 0 by dsimp [i]; omega) with ⟨v, hv⟩
        rcases (hinv i).lookup_nonzero k v hv with ⟨u, hu, _, _⟩
        rw [hbk] at hu; nomatch hu
      have hnid0 : τ₁.nReg (P.nidReg i) = 0 := h0iff₁.mpr hbk
      let τ₂ := (URAMInstr.nConst P.hasNextReg 0).step ops τ₁
      refine ⟨τ₂, 7 * (P.level i).keyAr + 2 + (1 + 1),
        .seq hex₁ (.ifnz_false hnid0 (.instr _ _)), ?_, hnm₁.trans hnm, hkm₁.trans hkm,
        ?_, ?_, ?_, ?_, ?_, ?_, Or.inl ⟨hidx0, by omega, ?_, ?_⟩⟩
      · have hle := P.levelStepBound_ge i
        have hm : 1 ≤ m - idx + 1 := by omega
        nlinarith
      · intro j hj; omega
      · intro j hj; omega
      · intro j hj; omega
      · intro j
        have h2 : τ₂.nReg (P.outReg j) = τ₁.nReg (P.outReg j) := by
          simp [τ₂, URAMInstr.step_eq, URAMState.setNReg_eq,
            Function.update_of_ne (show P.outReg j ≠ P.hasNextReg by
              simp only [outReg_eq, hasNextReg_eq]; omega)]
        rw [h2, hpre₁ _ (by simp only [outReg_eq, scratchBase_eq]; omega)
          (by simp only [outReg_eq, nidReg_eq]; omega)]
      · have h2 : τ₂.nReg P.doneReg = τ₁.nReg P.doneReg := by
          simp [τ₂, URAMInstr.step_eq, URAMState.setNReg_eq,
            Function.update_of_ne (show P.doneReg ≠ P.hasNextReg by
              simp only [doneReg_eq, hasNextReg_eq]; omega)]
        rw [h2, hpre₁ _ (by
          simp only [doneReg_eq,
            scratchBase_eq]; omega) (by simp only [doneReg_eq, nidReg_eq]; omega)]
      · exact congrFun hkr₁ P.outKReg
      · subst hidx0; exact hbk
      · simp [τ₂, URAMInstr.step_eq, URAMState.setNReg_eq]
    | cons u suff_i =>
      have hu_mem : u ∈ (hinv i).buckets k := by rw [hbk]; exact List.mem_cons_self
      have hu_eq : τ₁.nReg (P.nidReg i) = u := by
        rw [hhead₁, hnm]
        have := ((hinv i).linked k).head_eq; rwa [hbk] at this
      have hne0 : τ₁.nReg (P.nidReg i) ≠ 0 := by
        rw [hu_eq]; exact Nat.ne_of_gt (((hinv i).linked k).pos u hu_mem)
      let hinv_τ₁ : DLRep (P.level i).bank (P.level i).keyAr (P.level i).valAr (M i) τ₁ :=
        (hinv i).frame fun b _ _ =>
          ⟨congrFun (hnm₁.trans hnm).symm b, congrFun (hkm₁.trans hkm).symm b⟩
      rcases dlReadNodeProg_exec ops (fun q₁ q₂ hq => (P.level i).valVars_inj (Fin.ext hq))
          (fun q => by simp only [nidReg_eq]; have := ((P.level i).valVars q).isLt; omega)
          hinv_τ₁ hu_mem hu_eq (kDst := i.val) with
        ⟨τ₂, hex₂, hk₂, hcoords₂, hnm₂, hkm₂, hpres₂, hkr₂⟩
      let v := (hinv i).valOf u
      let ν₁ : Fin nVars → ℕ+ := fun x =>
        if hx : ∃ q : Fin (P.level i).valAr, (P.level i).valVars q = x then
          v (Classical.choose hx)
        else ν₀ x
      have hν₁_prev : ∀ (j : Fin m) (_ : j.val < idx) (q : Fin (P.level j).valAr),
          ν₁ ((P.level j).valVars q) = ν₀ ((P.level j).valVars q) := fun j hj q => by
        have hneg : ¬ ∃ q', (P.level i).valVars q' = (P.level j).valVars q := by
          rintro ⟨q', hq'⟩
          have := congrArg Fin.val (P.val_disjoint i j q' q hq')
          dsimp [i] at this; omega
        simp only [ν₁, hneg, ↓reduceDIte]
      have hν₁_curr : ∀ q : Fin (P.level i).valAr, ν₁ ((P.level i).valVars q) = v q := fun q => by
        have hex : ∃ q', (P.level i).valVars q' = (P.level i).valVars q := ⟨q, rfl⟩
        simp only [ν₁, hex, ↓reduceDIte]
        exact congrArg v ((P.level i).valVars_inj (Classical.choose_spec hex))
      have hregs₂ : ∀ (j : Fin m), j.val < idx + 1 → ∀ q : Fin (P.level j).valAr,
          τ₂.nReg ((P.level j).valVars q).val = (ν₁ ((P.level j).valVars q)).val := by
        intro j hj q
        by_cases hjeq : j.val = idx
        · cases (Fin.ext hjeq : j = i)
          rw [hν₁_curr q]; exact hcoords₂ q
        · rw [hν₁_prev j (by omega) q]
          rw [hpres₂ _ (fun q' heq => by
            have := congrArg Fin.val (P.val_disjoint i j q' q (Fin.ext heq.symm))
            dsimp [i] at this; omega)]
          rw [hpre₁ _ (by simp only [scratchBase_eq]; omega) (by simp only [nidReg_eq]; omega)]
          exact hregs j (by omega) q
      have hmatch₂ : ∀ j : Fin m, j.val < idx + 1 →
          M j (fun r => ν₁ ((P.level j).keyVars r))
            (fun q => ν₁ ((P.level j).valVars q)) ≠ 0 := by
        intro j hj
        by_cases hjeq : j.val = idx
        · cases (Fin.ext hjeq : j = i)
          have hk' : (fun r => ν₁ ((P.level i).keyVars r)) = k := funext fun r => by
            rcases P.key_earlier i r with ⟨j', hj', q', hq'⟩
            have hj'_lt : j'.val < idx := by dsimp [i] at hj'; omega
            rw [← hq', hν₁_prev j' hj'_lt q', hq']
          rw [hk', show (fun q => ν₁ ((P.level i).valVars q)) = v from funext hν₁_curr]
          exact ((hinv i).node_sound k u hu_mem).1
        · have hk' : (fun r => ν₁ ((P.level j).keyVars r)) =
              (fun r => ν₀ ((P.level j).keyVars r)) := funext fun r => by
            rcases P.key_earlier j r with ⟨j', hj', q', hq'⟩
            rw [← hq', hν₁_prev j' (by omega) q']
          have hv' : (fun q => ν₁ ((P.level j).valVars q)) =
              (fun q => ν₀ ((P.level j).valVars q)) := funext fun q => hν₁_prev j (by omega) q
          rw [hk', hv']; exact hmatch j (by omega)
      rcases resetFrom_exec P ops hinv hfull (idx + 1) (by omega) τ₂
          (hnm₂.trans (hnm₁.trans hnm)) (hkm₂.trans (hkm₁.trans hkm)) ν₁ hregs₂ hmatch₂ with
        ⟨τ₃, t₃, hex₃, ht₃, hnm₃, hkm₃, hnid₃, hkr₃, hvar₃, hout₃, hdone₃, houtK₃, hres₃⟩
      rcases hres₃ with ⟨h0, _, _, _⟩ | ⟨hhas₃, ν, cur, suffs, hν_pre, hν_post⟩
      · omega
      · refine ⟨τ₃, 7 * (P.level i).keyAr + 2 + ((P.level i).valAr + 1 + t₃ + 1),
          .seq hex₁ (.ifnz_true hne0 (.seq hex₂ hex₃)), ?_, hnm₃, hkm₃, ?_, ?_, ?_, ?_, ?_, ?_,
          Or.inr ⟨hhas₃, ν, fun j hj => if hjeq : j.val = idx then u else cur j (by omega),
            fun j hj => if hjeq : j.val = idx then suff_i else suffs j (by omega), ?_, ?_⟩⟩
        · have hle := P.levelStepBound_ge i
          have hsub : m - idx + 1 = (m - (idx + 1) + 1) + 1 := by omega
          rw [hsub]; nlinarith
        · intro j hj
          rw [hnid₃ j (by omega), hpres₂ _ (fun q => by simp [nidReg_eq]; omega),
            hpre₁ _ (by simp only [nidReg_eq, scratchBase_eq]; omega)
              (by simp only [nidReg_eq]; dsimp [i]; omega)]
        · intro j hj; rw [hkr₃ j (by omega), hkr₂ _ (by dsimp [i]; omega), hkr₁]
        · intro j hj q; rw [hvar₃ j (by omega) q, hν₁_prev j hj q]
        · intro j
          rw [hout₃ j, hpres₂ _ (fun q => by simp [outReg_eq]; omega),
            hpre₁ _ (by simp only [outReg_eq, scratchBase_eq]; omega)
              (by simp only [outReg_eq, nidReg_eq]; omega)]
        · rw [hdone₃, hpres₂ _ (fun q => by simp [doneReg_eq]; omega),
            hpre₁ _ (by simp only [doneReg_eq, scratchBase_eq]; omega)
              (by simp only [doneReg_eq, nidReg_eq]; omega)]
        · rw [houtK₃, hkr₂ _ (by simp only [outKReg_eq]; omega), hkr₁]
        · intro j hj q; rw [hν_pre j (by omega) q, hν₁_prev j hj q]
        · intro j hj
          by_cases hjeq : j.val = idx
          · simp only [hjeq, ↓reduceDIte]
            cases (Fin.ext hjeq : j = i)
            have hi_lt : i.val < idx + 1 := by dsimp [i]; omega
            have hν_k : (fun r => ν ((P.level i).keyVars r)) = k := funext fun r => by
              rcases P.key_earlier i r with ⟨j', hj', q', hq'⟩
              have hj'_lt : j'.val < idx := by dsimp [i] at hj'; omega
              rw [← hq', hν_pre j' (by omega) q', hν₁_prev j' hj'_lt q', hq']
            have hν_v : (fun q => ν ((P.level i).valVars q)) = v := funext fun q => by
              rw [hν_pre i hi_lt q, hν₁_curr q]
            refine ⟨fun q => by rw [hvar₃ i hi_lt q, hν_pre i hi_lt q], ?_, ?_, ?_, ?_⟩
            · rw [hnid₃ i hi_lt, hpres₂ _ (fun q => by simp [nidReg_eq]; omega), hu_eq]
            · rw [hkr₃ i hi_lt, hk₂, hν_k, hν_v]; rfl
            · rw [hν_k, hbk]
            · rw [hν_v]
          · simp only [hjeq, ↓reduceDIte]; exact hν_post j (by omega)
  · simp only [hlt, ↓reduceDIte]
    let τ' := (URAMInstr.nConst P.hasNextReg 1).step ops τ
    refine ⟨τ', 1, .instr _ _, by nlinarith, hnm, hkm, ?_, ?_, ?_, ?_, ?_, rfl,
      Or.inr ⟨by simp [τ', URAMInstr.step_eq, URAMState.setNReg_eq], ν₀,
        fun j hj => absurd j.isLt (by omega), fun j hj => absurd j.isLt (by omega),
        fun _ _ _ => rfl, fun j hj => absurd j.isLt (by omega)⟩⟩
    · intro j _; simp [τ', URAMInstr.step_eq, URAMState.setNReg_eq,
        Function.update_of_ne (show P.nidReg j ≠ P.hasNextReg by
          simp only [nidReg_eq, hasNextReg_eq]; omega)]
    · intro j _; rfl
    · intro j hj q
      have : τ'.nReg ((P.level j).valVars q).val = τ.nReg ((P.level j).valVars q).val := by
        simp [τ', URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (show ((P.level j).valVars q).val ≠ P.hasNextReg by
            simp only [hasNextReg_eq]; omega)]
      rw [this]; exact hregs j hj q
    · intro j; simp [τ', URAMInstr.step_eq, URAMState.setNReg_eq,
        Function.update_of_ne (show P.outReg j ≠ P.hasNextReg by
          simp only [outReg_eq, hasNextReg_eq]; omega)]
    · simp [τ', URAMInstr.step_eq, URAMState.setNReg_eq,
        Function.update_of_ne (show P.doneReg ≠ P.hasNextReg by
          simp only [doneReg_eq, hasNextReg_eq]; omega)]
termination_by m - idx

private theorem emitCurrent_exec (P : CursorPlan nVars m outAr) {K : Type*} [CommSemiring K]
    (ops : URAMOps K) (τ : URAMState K) :
    ∃ τ', URAMExec ops P.emitCurrent τ τ' (outAr + m + 2) ∧
      τ'.nMem = τ.nMem ∧ τ'.kMem = τ.kMem ∧
      τ'.nReg P.doneReg = 0 ∧
      (∀ j : Fin outAr, τ'.nReg (P.outReg j) = τ.nReg (P.headVars j).val) ∧
      (∀ r, r ≠ P.doneReg → (∀ j, r ≠ P.outReg j) → τ'.nReg r = τ.nReg r) ∧
      τ'.kReg P.outKReg = (List.finRange m).foldl (fun acc i => acc * τ.kReg i.val) 1 ∧
      (∀ r, r ≠ P.outKReg → τ'.kReg r = τ.kReg r) := by
  let τ₁ := (URAMInstr.nConst P.doneReg 0).step ops τ
  have hcopy : ∀ (js : List (Fin outAr)), js.Nodup → ∀ s : URAMState K,
      ∃ s', URAMExec ops (URAMStmt.seqList (js.map fun j =>
          .instr (.nCopy (P.outReg j) (P.headVars j).val))) s s' js.length ∧
        s'.nMem = s.nMem ∧ s'.kMem = s.kMem ∧ s'.kReg = s.kReg ∧
        (∀ j ∈ js, s'.nReg (P.outReg j) = s.nReg (P.headVars j).val) ∧
        (∀ r, (∀ j ∈ js, r ≠ P.outReg j) → s'.nReg r = s.nReg r) := by
    intro js hnd
    induction js with
    | nil => intro s; exact ⟨s, .skip s, rfl, rfl, rfl, (fun _ h => nomatch h), fun _ _ => rfl⟩
    | cons j rest ih =>
      intro s
      rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
      let s₁ := (URAMInstr.nCopy (P.outReg j) (P.headVars j).val).step ops s
      cases rest with
      | nil =>
        refine ⟨s₁, .instr _ _, rfl, rfl, rfl, ?_, ?_⟩
        · intro j' hj'; simp only [List.mem_singleton] at hj'; subst hj'
          simp [s₁, URAMInstr.step_eq, URAMState.setNReg_eq]
        · intro r hr; simp [s₁, URAMInstr.step_eq, URAMState.setNReg_eq,
            Function.update_of_ne (hr j List.mem_cons_self)]
      | cons j₂ rs =>
        rcases ih hnd' s₁ with ⟨s₂, hex₂, hnm₂, hkm₂, hkr₂, hcp₂, hfr₂⟩
        have hlen : 1 + (j₂ :: rs).length = (j :: j₂ :: rs).length := by simp; omega
        refine ⟨s₂, ?_, hnm₂, hkm₂, hkr₂, ?_, ?_⟩
        · change URAMExec ops (.seq (.instr (.nCopy (P.outReg j) (P.headVars j).val))
            (URAMStmt.seqList ((j₂ :: rs).map fun j' =>
              .instr (.nCopy (P.outReg j') (P.headVars j').val)))) s s₂ _
          rw [← hlen]; exact .seq (.instr _ _) hex₂
        · intro j' hj'
          rcases List.mem_cons.mp hj' with hj_eq | hjr
          · subst hj_eq
            rw [hfr₂ _ (fun j'' hj'' heq => hnot (by
              have : j' = j'' := Fin.ext (by simp only [outReg_eq] at heq; omega)
              subst this; exact hj''))]
            simp [s₁, URAMInstr.step_eq, URAMState.setNReg_eq]
          · rw [hcp₂ j' hjr]
            simp [s₁, URAMInstr.step_eq, URAMState.setNReg_eq,
              Function.update_of_ne (show (P.headVars j').val ≠ P.outReg j by
                simp only [outReg_eq]; omega)]
        · intro r hr
          rw [hfr₂ r (fun j'' hj'' => hr j'' (List.mem_cons_of_mem j hj''))]
          simp [s₁, URAMInstr.step_eq, URAMState.setNReg_eq,
            Function.update_of_ne (hr j List.mem_cons_self)]
  rcases hcopy (List.finRange outAr) (List.nodup_finRange outAr) τ₁ with
    ⟨τ₂, hex₂, hnm₂, hkm₂, hkr₂, hcp₂, hfr₂⟩
  rw [List.length_finRange] at hex₂
  let τ₃ := (URAMInstr.kOne P.outKReg).step ops τ₂
  have hmul : ∀ (is : List (Fin m)) (s : URAMState K),
      ∃ s', URAMExec ops (URAMStmt.seqList (is.map fun i =>
          .instr (.kMul P.outKReg P.outKReg i.val))) s s' is.length ∧
        s'.nMem = s.nMem ∧ s'.kMem = s.kMem ∧ s'.nReg = s.nReg ∧
        s'.kReg P.outKReg = is.foldl (fun acc i => acc * s.kReg i.val) (s.kReg P.outKReg) ∧
        (∀ r, r ≠ P.outKReg → s'.kReg r = s.kReg r) := by
    intro is
    induction is with
    | nil => intro s; exact ⟨s, .skip s, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    | cons i rest ih =>
      intro s
      let s₁ := (URAMInstr.kMul P.outKReg P.outKReg i.val).step ops s
      have hs₁_ne : ∀ r, r ≠ P.outKReg → s₁.kReg r = s.kReg r := fun r hr => by
        simp [s₁, URAMInstr.step_eq, URAMState.setKReg_eq, Function.update_of_ne hr]
      cases rest with
      | nil =>
        refine ⟨s₁, .instr _ _, rfl, rfl, rfl, ?_, hs₁_ne⟩
        simp [s₁, URAMInstr.step_eq, URAMState.setKReg_eq]
      | cons i₂ rs =>
        rcases ih s₁ with ⟨s₂, hex₂', hnm₂', hkm₂', hnr₂', hk₂', hfr₂'⟩
        have hlen : 1 + (i₂ :: rs).length = (i :: i₂ :: rs).length := by simp; omega
        refine ⟨s₂, ?_, hnm₂', hkm₂', hnr₂', ?_, ?_⟩
        · change URAMExec ops (.seq (.instr (.kMul P.outKReg P.outKReg i.val))
            (URAMStmt.seqList ((i₂ :: rs).map fun j =>
              .instr (.kMul P.outKReg P.outKReg j.val)))) s s₂ _
          rw [← hlen]; exact .seq (.instr _ _) hex₂'
        · rw [hk₂']
          have hacc : s₁.kReg P.outKReg = s.kReg P.outKReg * s.kReg i.val := by
            simp [s₁, URAMInstr.step_eq, URAMState.setKReg_eq]
          rw [hacc, List.foldl_cons]
          have hcongr : ∀ (l : List (Fin m)) (a : K),
              l.foldl (fun acc j => acc * s₁.kReg j.val) a =
              l.foldl (fun acc j => acc * s.kReg j.val) a := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons x xs ihx =>
              intro a; simp only [List.foldl_cons]
              rw [hs₁_ne x.val (by simp only [outKReg_eq]; omega)]; exact ihx _
          exact hcongr (i₂ :: rs) _
        · intro r hr; rw [hfr₂' r hr, hs₁_ne r hr]
  rcases hmul (List.finRange m) τ₃ with ⟨τ₄, hex₄, hnm₄, hkm₄, hnr₄, hk₄, hfr₄⟩
  rw [List.length_finRange] at hex₄
  have hsteps : 1 + (outAr + (1 + m)) = outAr + m + 2 := by omega
  refine ⟨τ₄, hsteps ▸ .seq (.instr _ _) (.seq hex₂ (.seq (.instr _ _) hex₄)),
    hnm₄.trans hnm₂, hkm₄.trans hkm₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnr₄]; change τ₂.nReg P.doneReg = 0
    rw [hfr₂ P.doneReg (fun j _ => by simp only [doneReg_eq, outReg_eq]; omega)]
    simp [τ₁, URAMInstr.step_eq, URAMState.setNReg_eq]
  · intro j
    rw [hnr₄]; change τ₂.nReg (P.outReg j) = τ.nReg (P.headVars j).val
    rw [hcp₂ j (List.mem_finRange j)]
    simp [τ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
      Function.update_of_ne (show (P.headVars j).val ≠ P.doneReg by simp only [doneReg_eq]; omega)]
  · intro r hrd hro
    rw [hnr₄]; change τ₂.nReg r = τ.nReg r
    rw [hfr₂ r (fun j _ => hro j)]
    simp [τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_of_ne hrd]
  · rw [hk₄]
    have hτ₃_one : τ₃.kReg P.outKReg = 1 := by simp [τ₃, URAMInstr.step_eq, URAMState.setKReg_eq]
    rw [hτ₃_one]
    have hcongr : ∀ (l : List (Fin m)) (a : K),
        l.foldl (fun acc j => acc * τ₃.kReg j.val) a =
        l.foldl (fun acc j => acc * τ.kReg j.val) a := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons x xs ihx =>
        intro a; simp only [List.foldl_cons]
        have hx : τ₃.kReg x.val = τ.kReg x.val := by
          have h1 : τ₃.kReg x.val = τ₂.kReg x.val := by
            simp [τ₃, URAMInstr.step_eq, URAMState.setKReg_eq,
              Function.update_of_ne (show x.val ≠ P.outKReg by simp only [outKReg_eq]; omega)]
          rw [h1, hkr₂]; rfl
        rw [hx]; exact ihx _
    exact hcongr (List.finRange m) 1
  · intro r hr
    rw [hfr₄ r hr]
    have h1 : τ₃.kReg r = τ₂.kReg r := by
      simp [τ₃, URAMInstr.step_eq, URAMState.setKReg_eq, Function.update_of_ne hr]
    rw [h1, hkr₂]; rfl

private theorem allExtensions_decomp (P : CursorPlan nVars m outAr) {K : Type*} [CommSemiring K]
    (M : ∀ i : Fin m, (Fin (P.level i).keyAr → ℕ+) → (Fin (P.level i).valAr → ℕ+) → K)
    {σ₀ : URAMState K}
    (hinv : ∀ i : Fin m, DLRep (P.level i).bank (P.level i).keyAr (P.level i).valAr (M i) σ₀)
    (idx : ℕ) (hidx : idx ≤ m)
    (ν : Fin nVars → ℕ+) (cur : ∀ j : Fin m, idx ≤ j.val → ℕ)
    (suffs : ∀ j : Fin m, idx ≤ j.val → List ℕ)
    (hbk : ∀ (j : Fin m) (hj : idx ≤ j.val),
      (hinv j).buckets (fun r => ν ((P.level j).keyVars r)) = cur j hj :: suffs j hj)
    (hval : ∀ (j : Fin m) (hj : idx ≤ j.val),
      (hinv j).valOf (cur j hj) = fun q => ν ((P.level j).valVars q))
    (w : K) :
    P.allExtensions M hinv idx ν w =
      (ν, w * ((List.finRange m).filter (fun j => idx ≤ j.val)).foldl
        (fun acc j => acc * M j (fun r => ν ((P.level j).keyVars r))
          (fun q => ν ((P.level j).valVars q))) 1) ::
      (((List.finRange m).filter (fun j => idx ≤ j.val)).reverse.flatMap fun j =>
        let w_pref := w * ((List.finRange m).filter (fun j' => idx ≤ j'.val ∧ j'.val < j.val)).foldl
          (fun acc j' => acc * M j' (fun r => ν ((P.level j').keyVars r))
            (fun q => ν ((P.level j').valVars q))) 1
        if hj : idx ≤ j.val then
          (suffs j hj).flatMap fun u =>
            let v := (hinv j).valOf u
            let ν' : Fin nVars → ℕ+ := fun x =>
              if hx : ∃ q : Fin (P.level j).valAr, (P.level j).valVars q = x then
                v (Classical.choose hx)
              else ν x
            P.allExtensions M hinv (j.val + 1) ν'
              (w_pref * M j (fun r => ν ((P.level j).keyVars r)) v)
        else []) := by
  conv_lhs => unfold allExtensions
  by_cases hlt : idx < m
  · simp only [hlt, ↓reduceDIte]
    let i : Fin m := ⟨idx, hlt⟩
    rw [hbk i le_rfl, List.flatMap_cons]
    have hν_same : (fun x =>
        if hx : ∃ q : Fin (P.level i).valAr, (P.level i).valVars q = x then
          (hinv i).valOf (cur i le_rfl) (Classical.choose hx)
        else ν x) = ν := by
      funext x; split_ifs with hx
      · rw [hval i le_rfl]; exact congrArg ν (Classical.choose_spec hx)
      · rfl
    rw [hν_same, hval i le_rfl]
    let wi := M i (fun r => ν ((P.level i).keyVars r)) (fun q => ν ((P.level i).valVars q))
    have ih := allExtensions_decomp P M hinv (idx + 1) (by omega) ν
      (fun j hj => cur j (by omega)) (fun j hj => suffs j (by omega))
      (fun j hj => hbk j (by omega)) (fun j hj => hval j (by omega)) (w * wi)
    rw [ih, List.cons_append]
    congr 1
    · congr 1
      conv_rhs =>
        rw [finRange_filter_ge_step m idx hlt, List.foldl_cons, one_mul, foldl_mul_pull]
      rw [mul_assoc]
    · rw [finRange_filter_ge_step m idx hlt, List.reverse_cons, List.flatMap_append,
        List.flatMap_singleton]
      congr 1
      · refine List.flatMap_congr fun j hj => ?_
        have hlt_j : idx + 1 ≤ j.val := by
          have := (List.mem_filter.mp (List.mem_reverse.mp hj)).2; simpa using this
        have hge_j : idx ≤ j.val := by omega
        simp only [hlt_j, hge_j, ↓reduceDIte]
        have hfilt_mid : (List.finRange m).filter (fun j' => idx ≤ j'.val ∧ j'.val < j.val) =
            i :: (List.finRange m).filter (fun j' => idx + 1 ≤ j'.val ∧ j'.val < j.val) := by
          have h1 : (List.finRange m).filter (fun j' => idx ≤ j'.val ∧ j'.val < j.val) =
              ((List.finRange m).filter (fun j' => idx ≤ j'.val)).filter
                (fun j' => j'.val < j.val) := by
            rw [List.filter_filter]; congr 1; funext x; simp [Bool.and_comm]
          have h2 : (List.finRange m).filter (fun j' => idx + 1 ≤ j'.val ∧ j'.val < j.val) =
              ((List.finRange m).filter (fun j' => idx + 1 ≤ j'.val)).filter
                (fun j' => j'.val < j.val) := by
            rw [List.filter_filter]; congr 1; funext x; simp [Bool.and_comm]
          rw [h1, h2, finRange_filter_ge_step m idx hlt, List.filter_cons]
          simp [i, show idx < j.val by omega]
        rw [hfilt_mid, List.foldl_cons, one_mul]
        conv_rhs => rw [foldl_mul_pull, ← mul_assoc]
      · have hfilt_empty :
            (List.finRange m).filter (fun j' => idx ≤ j'.val ∧ j'.val < i.val) = [] := by
          rw [List.filter_eq_nil_iff]; intro j' _; simp [i]
        simp only [i, le_rfl, ↓reduceDIte]
        have hfilt_empty' :
            (List.finRange m).filter (fun j' => idx ≤ j'.val ∧ j'.val < idx) = [] := hfilt_empty
        simp only [hfilt_empty', List.foldl_nil, mul_one]
  · simp only [hlt, ↓reduceDIte]
    have hfilt : (List.finRange m).filter (fun j => idx ≤ j.val) = [] := by
      rw [List.filter_eq_nil_iff]; intro j _; simp; omega
    simp [hfilt]
termination_by m - idx

/-- Helper for advancing at a specific level `i` when `suffs i = u :: rest_i`. -/
private theorem advanceAt_cons (P : CursorPlan nVars m outAr) {K : Type*} [CommSemiring K]
    (ops : URAMOps K)
    {M : ∀ i : Fin m, (Fin (P.level i).keyAr → ℕ+) → (Fin (P.level i).valAr → ℕ+) → K}
    {σ₀ : URAMState K}
    (hinv : ∀ i : Fin m, DLRep (P.level i).bank (P.level i).keyAr (P.level i).valAr (M i) σ₀)
    (hfull : P.FullReduced M)
    (i : Fin m) (u : ℕ) (rest_i : List ℕ)
    (τ : URAMState K) (hnm : τ.nMem = σ₀.nMem) (hkm : τ.kMem = σ₀.kMem)
    (ν : Fin nVars → ℕ+) (prefs suffs : ∀ _ : Fin m, List ℕ) (cur : ∀ _ : Fin m, ℕ)
    (hvars : ∀ x : Fin nVars, τ.nReg x.val = (ν x).val)
    (hnids : ∀ j : Fin m, j.val ≤ i.val → τ.nReg (P.nidReg j) = cur j)
    (hks : ∀ j : Fin m, τ.kReg j.val = M j (fun r => ν ((P.level j).keyVars r))
      (fun q => ν ((P.level j).valVars q)))
    (hbks : ∀ j : Fin m, (hinv j).buckets (fun r => ν ((P.level j).keyVars r)) =
      prefs j ++ cur j :: suffs j)
    (hvals : ∀ j : Fin m, (hinv j).valOf (cur j) = fun q => ν ((P.level j).valVars q))
    (hsuff : suffs i = u :: rest_i)
    (hnextProg : URAMStmt) :
    let stepStmt := .seq (.instr (.nLoad (P.nidReg i) ((P.level i).bank + 4) (P.nidReg i)))
      (.ifnz (P.nidReg i)
        (.seq (dlReadNodeProg (P.level i).bank (P.nidReg i) (P.valRegs i) i.val)
          (P.resetFrom (i.val + 1)))
        hnextProg)
    let remTail := (((List.finRange m).filter (fun j => j.val ≤ i.val)).reverse.flatMap fun j =>
      let w_pref := ((List.finRange m).filter (fun j' => j'.val < j.val)).foldl
        (fun acc j' => acc * M j' (fun r => ν ((P.level j').keyVars r))
          (fun q => ν ((P.level j').valVars q))) 1
      (suffs j).flatMap fun u' =>
        let v' := (hinv j).valOf u'
        let ν' : Fin nVars → ℕ+ := fun x =>
          if hx : ∃ q : Fin (P.level j).valAr, (P.level j).valVars q = x then
            v' (Classical.choose hx)
          else ν x
        P.allExtensions M hinv (j.val + 1) ν'
          (w_pref * M j (fun r => ν ((P.level j).keyVars r)) v'))
    ∃ τ' t,
      URAMExec ops stepStmt τ τ' t ∧
      t ≤ (m + 2) * P.levelStepBound ∧
      (∀ j : Fin outAr, τ'.nReg (P.outReg j) = τ.nReg (P.outReg j)) ∧
      τ'.nReg P.doneReg = τ.nReg P.doneReg ∧
      τ'.kReg P.outKReg = τ.kReg P.outKReg ∧
      P.CursorStateInv M σ₀ hinv τ' remTail := by
  let ki : Fin (P.level i).keyAr → ℕ+ := fun r => ν ((P.level i).keyVars r)
  let τ₁ := (URAMInstr.nLoad (P.nidReg i) ((P.level i).bank + 4) (P.nidReg i)).step ops τ
  have hlink := (hinv i).linked ki
  have hbk_i := hbks i
  have hadj : σ₀.nMem ((P.level i).bank + 4) (cur i) = u := by
    have ha := (hlink.adj (prefs i).length (by rw [hbk_i, hsuff]; simp)).1
    have he1 : ((hinv i).buckets ki)[(prefs i).length]'(by rw [hbk_i, hsuff]; simp) = cur i := by
      have aux : ∀ l : List ℕ, l = prefs i ++ cur i :: u :: rest_i →
          ∀ h : (prefs i).length < l.length, l[(prefs i).length]'h = cur i := by
        rintro _ rfl _; simp
      exact aux _ (by simpa [hsuff] using hbk_i) _
    have he2 : ((hinv i).buckets ki)[(prefs i).length + 1]'(by rw [hbk_i, hsuff]; simp) = u := by
      have aux : ∀ l : List ℕ, l = prefs i ++ cur i :: u :: rest_i →
          ∀ h : (prefs i).length + 1 < l.length, l[(prefs i).length + 1]'h = u := by
        rintro _ rfl _; rw [List.getElem_append_right (by omega)]; simp
      exact aux _ (by simpa [hsuff] using hbk_i) _
    rwa [he1, he2] at ha
  have hu_mem : u ∈ (hinv i).buckets ki := by
    rw [hbk_i, hsuff]; exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hu_eq : τ₁.nReg (P.nidReg i) = u := by
    simp [τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, hnm, hnids i le_rfl, hadj]
  have hne0 : τ₁.nReg (P.nidReg i) ≠ 0 := by rw [hu_eq]; exact Nat.ne_of_gt (hlink.pos u hu_mem)
  let hinv₁ : DLRep (P.level i).bank (P.level i).keyAr (P.level i).valAr (M i) τ₁ :=
    (hinv i).frame fun b _ _ => ⟨congrFun hnm.symm b, congrFun hkm.symm b⟩
  rcases dlReadNodeProg_exec ops (fun q₁ q₂ hq => (P.level i).valVars_inj (Fin.ext hq))
      (fun q => by simp only [nidReg_eq]; have := ((P.level i).valVars q).isLt; omega)
      hinv₁ hu_mem hu_eq (kDst := i.val) with
    ⟨τ₂, hex₂, hk₂, hcoords₂, hnm₂, hkm₂, hpres₂, hkr₂⟩
  let v := (hinv i).valOf u
  let ν₁ : Fin nVars → ℕ+ := fun x =>
    if hx : ∃ q : Fin (P.level i).valAr, (P.level i).valVars q = x then
      v (Classical.choose hx)
    else ν x
  have hν₁_prev : ∀ (j : Fin m) (_ : j.val < i.val) (q : Fin (P.level j).valAr),
      ν₁ ((P.level j).valVars q) = ν ((P.level j).valVars q) := fun j hj q => by
    have hneg : ¬ ∃ q', (P.level i).valVars q' = (P.level j).valVars q := by
      rintro ⟨q', hq'⟩; have := congrArg Fin.val (P.val_disjoint i j q' q hq'); omega
    simp only [ν₁, hneg, ↓reduceDIte]
  have hν₁_curr : ∀ q : Fin (P.level i).valAr, ν₁ ((P.level i).valVars q) = v q := fun q => by
    have hex : ∃ q', (P.level i).valVars q' = (P.level i).valVars q := ⟨q, rfl⟩
    simp only [ν₁, hex, ↓reduceDIte]
    exact congrArg v ((P.level i).valVars_inj (Classical.choose_spec hex))
  have hregs₂ : ∀ j : Fin m, j.val < i.val + 1 → ∀ q : Fin (P.level j).valAr,
      τ₂.nReg ((P.level j).valVars q).val = (ν₁ ((P.level j).valVars q)).val := by
    intro j hj q
    by_cases hjeq : j.val = i.val
    · cases (Fin.ext hjeq : j = i)
      rw [hν₁_curr q]; exact hcoords₂ q
    · rw [hν₁_prev j (by omega) q]
      rw [hpres₂ _ (fun q' heq => by
        have := congrArg Fin.val (P.val_disjoint i j q' q (Fin.ext heq.symm)); omega)]
      simp [τ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
        Function.update_of_ne (show ((P.level j).valVars q).val ≠ P.nidReg i by
          simp only [nidReg_eq]; omega),
        hvars]
  have hmatch₂ : ∀ j : Fin m, j.val < i.val + 1 →
      M j (fun r => ν₁ ((P.level j).keyVars r)) (fun q => ν₁ ((P.level j).valVars q)) ≠ 0 := by
    intro j hj
    by_cases hjeq : j.val = i.val
    · cases (Fin.ext hjeq : j = i)
      have hk' : (fun r => ν₁ ((P.level i).keyVars r)) = ki := funext fun r => by
        rcases P.key_earlier i r with ⟨j', hj', q', hq'⟩; rw [← hq', hν₁_prev j' hj' q', hq']
      rw [hk', show (fun q => ν₁ ((P.level i).valVars q)) = v from funext hν₁_curr]
      exact ((hinv i).node_sound ki u hu_mem).1
    · have hk' : (fun r => ν₁ ((P.level j).keyVars r)) = (fun r => ν ((P.level j).keyVars r)) :=
        funext fun r => by
          rcases P.key_earlier j r with ⟨j', hj', q', hq'⟩; rw [← hq', hν₁_prev j' (by omega) q']
      have hv' : (fun q => ν₁ ((P.level j).valVars q)) = (fun q => ν ((P.level j).valVars q)) :=
        funext fun q => hν₁_prev j (by omega) q
      rw [hk', hv']
      have hcur_mem : cur j ∈ (hinv j).buckets (fun r => ν ((P.level j).keyVars r)) := by
        rw [hbks j]; exact List.mem_append_right _ List.mem_cons_self
      have hns := ((hinv j).node_sound _ (cur j) hcur_mem).1
      rwa [hvals j] at hns
  rcases P.resetFrom_exec ops hinv hfull (i.val + 1) (by omega) τ₂ (hnm₂.trans hnm)
      (hkm₂.trans hkm) ν₁ hregs₂ hmatch₂ with
    ⟨τ₃, t₃, hex₃, ht₃, hnm₃, hkm₃, hnid₃, hkr₃, hvar₃, hout₃, hdone₃, houtK₃, hres₃⟩
  rcases hres₃ with ⟨h0, _, _, _⟩ | ⟨hhas₃, ν', cur', suffs', hν'_pre, hν'_post⟩
  · omega
  · have hν'_lt : ∀ (j : Fin m) (_ : j.val < i.val) (q : Fin (P.level j).valAr),
        ν' ((P.level j).valVars q) = ν ((P.level j).valVars q) := fun j hj q =>
      (hν'_pre j (by omega) q).trans (hν₁_prev j hj q)
    have hν'_eq : ∀ q : Fin (P.level i).valAr, ν' ((P.level i).valVars q) = v q := fun q =>
      (hν'_pre i (by omega) q).trans (hν₁_curr q)
    have hν'_ki : (fun r => ν' ((P.level i).keyVars r)) = ki := funext fun r => by
      rcases P.key_earlier i r with ⟨j', hj', q', hq'⟩; rw [← hq', hν'_lt j' hj' q', hq']
    have hν'_k_lt : ∀ j : Fin m, j.val < i.val →
        (fun r => ν' ((P.level j).keyVars r)) = (fun r => ν ((P.level j).keyVars r)) := fun j hj =>
      funext fun r => by
        rcases P.key_earlier j r with ⟨j', hj', q', hq'⟩; rw [← hq', hν'_lt j' (by omega) q']
    have hν'_v_lt : ∀ j : Fin m, j.val < i.val →
        (fun q => ν' ((P.level j).valVars q)) = (fun q => ν ((P.level j).valVars q)) := fun j hj =>
      funext fun q => hν'_lt j hj q
    let w_pref_i := ((List.finRange m).filter (fun j' => j'.val < i.val)).foldl
      (fun acc j' => acc * M j' (fun r => ν ((P.level j').keyVars r))
        (fun q => ν ((P.level j').valVars q))) 1
    have hdecomp := P.allExtensions_decomp M hinv (i.val + 1) (by omega) ν' cur' suffs'
      (fun j hj => (hν'_post j hj).2.2.2.1) (fun j hj => (hν'_post j hj).2.2.2.2)
      (w_pref_i * M i ki v)
    have hν'_same : P.allExtensions M hinv (i.val + 1) ν₁ (w_pref_i * M i ki v) =
        P.allExtensions M hinv (i.val + 1) ν' (w_pref_i * M i ki v) :=
      P.allExtensions_congr M hinv (i.val + 1) ν₁ ν' _ fun j hj q => (hν'_pre j hj q).symm
    have hfilt_le_split : (List.finRange m).filter (fun j => j.val ≤ i.val) =
        (List.finRange m).filter (fun j => j.val < i.val) ++ [i] := by
      cases hi : i.val with
      | zero =>
        have hlt0 : (List.finRange m).filter (fun j => j.val < 0) = [] := by
          rw [List.filter_eq_nil_iff]; intro j _; simp
        rw [hlt0, List.nil_append, finRange_filter_le_zero m (by omega)]
        congr 1; exact Fin.ext hi.symm
      | succ k' =>
        have hlt_eq : (List.finRange m).filter (fun j => j.val < k' + 1) =
            (List.finRange m).filter (fun j => j.val ≤ k') :=
          List.filter_congr fun x _ => by simp
        rw [hlt_eq, finRange_filter_le_step m k' (by omega)]
        congr 2; exact Fin.ext hi.symm
    have hfinRange_split : List.finRange m =
        (List.finRange m).filter (fun j => j.val < i.val) ++
        i :: (List.finRange m).filter (fun j => i.val + 1 ≤ j.val) := by
      have hgen : ∀ (n k : ℕ) (hk : k < n),
          List.finRange n =
            (List.finRange n).filter (fun j : Fin n => j.val < k) ++
            ⟨k, hk⟩ :: (List.finRange n).filter (fun j : Fin n => k + 1 ≤ j.val) := by
        intro n; induction n with
        | zero => intro k hk; omega
        | succ n ih =>
          intro k hk
          cases k with
          | zero =>
            have h0 : (List.finRange (n + 1)).filter (fun j : Fin (n + 1) => j.val < 0) = [] := by
              rw [List.filter_eq_nil_iff]; intro j _; simp
            rw [h0, List.nil_append]
            have hstep := finRange_filter_ge_step (n + 1) 0 (by omega)
            have hall : (List.finRange (n + 1)).filter (fun j : Fin (n + 1) => 0 ≤ j.val) =
                List.finRange (n + 1) := by rw [List.filter_eq_self]; intro x _; simp
            rwa [hall] at hstep
          | succ k' =>
            rw [List.finRange_succ, List.filter_cons, List.filter_cons]
            simp only [Fin.val_zero, Nat.zero_lt_succ, decide_true, ↓reduceIte,
              show ¬(k' + 1 + 1 ≤ 0) by omega, decide_false, Bool.false_eq_true,
              List.cons_append, List.filter_map, Function.comp_def, Fin.val_succ,
              Nat.succ_lt_succ_iff, Nat.succ_le_succ_iff]
            congr 1
            have hmap := congrArg (List.map Fin.succ) (ih k' (by omega))
            simpa [List.map_append, List.map_cons] using hmap
      simpa [Fin.eta] using hgen m i.val i.isLt
    refine ⟨τ₃, 1 + ((P.level i).valAr + 1 + t₃ + 1),
      .seq (.instr _ _) (.ifnz_true hne0 (.seq hex₂ hex₃)), ?_, ?_, ?_, ?_, ?_⟩
    · have hle := P.levelStepBound_ge i
      have h10 := P.levelStepBound_ge_10
      have hsub : m - (i.val + 1) + 1 ≤ m := by omega
      nlinarith
    · intro j
      rw [hout₃ j, hpres₂ _ (fun q => by simp [outReg_eq]; omega)]
      simp [τ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
        Function.update_of_ne (show P.outReg j ≠ P.nidReg i by
          simp only [outReg_eq, nidReg_eq]; omega)]
    · rw [hdone₃, hpres₂ _ (fun q => by simp [doneReg_eq]; omega)]
      simp [τ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
        Function.update_of_ne (show P.doneReg ≠ P.nidReg i by
          simp only [doneReg_eq, nidReg_eq]; omega)]
    · rw [houtK₃, hkr₂ _ (by simp only [outKReg_eq]; omega)]; rfl
    · -- Prove `CursorStateInv` for `remTail`
      have hrem_eq : (((List.finRange m).filter (fun j => j.val ≤ i.val)).reverse.flatMap fun j =>
          let w_pref := ((List.finRange m).filter (fun j' => j'.val < j.val)).foldl
            (fun acc j' => acc * M j' (fun r => ν ((P.level j').keyVars r))
              (fun q => ν ((P.level j').valVars q))) 1
          (suffs j).flatMap fun u' =>
            let v' := (hinv j).valOf u'
            let ν'' : Fin nVars → ℕ+ := fun x =>
              if hx : ∃ q : Fin (P.level j).valAr, (P.level j).valVars q = x then
                v' (Classical.choose hx)
              else ν x
            P.allExtensions M hinv (j.val + 1) ν''
              (w_pref * M j (fun r => ν ((P.level j).keyVars r)) v')) =
          P.allExtensions M hinv (i.val + 1) ν' (w_pref_i * M i ki v) ++
          (rest_i.flatMap fun u' =>
            let v' := (hinv i).valOf u'
            let ν'' : Fin nVars → ℕ+ := fun x =>
              if hx : ∃ q : Fin (P.level i).valAr, (P.level i).valVars q = x then
                v' (Classical.choose hx)
              else ν x
            P.allExtensions M hinv (i.val + 1) ν'' (w_pref_i * M i ki v')) ++
          (((List.finRange m).filter (fun j => j.val < i.val)).reverse.flatMap fun j =>
            let w_pref := ((List.finRange m).filter (fun j' => j'.val < j.val)).foldl
              (fun acc j' => acc * M j' (fun r => ν ((P.level j').keyVars r))
                (fun q => ν ((P.level j').valVars q))) 1
            (suffs j).flatMap fun u' =>
              let v' := (hinv j).valOf u'
              let ν'' : Fin nVars → ℕ+ := fun x =>
                if hx : ∃ q : Fin (P.level j).valAr, (P.level j).valVars q = x then
                  v' (Classical.choose hx)
                else ν x
              P.allExtensions M hinv (j.val + 1) ν''
                (w_pref * M j (fun r => ν ((P.level j).keyVars r)) v')) := by
        rw [hfilt_le_split, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.flatMap_cons, hsuff, List.flatMap_cons, hν'_same, List.append_assoc]
      refine ⟨hnm₃, hkm₃, ?_, ?_⟩
      · rw [hhas₃, hrem_eq, hdecomp]; simp
      · intro _
        let prefsFull : ∀ j : Fin m, List ℕ := fun j =>
          if j.val < i.val then prefs j else if j.val = i.val then prefs i ++ [cur i] else []
        let curFull : ∀ j : Fin m, ℕ := fun j =>
          if hlt : j.val < i.val then cur j
          else if heq : j.val = i.val then u
          else cur' j (by omega)
        let suffsFull : ∀ j : Fin m, List ℕ := fun j =>
          if hlt : j.val < i.val then suffs j
          else if heq : j.val = i.val then rest_i
          else suffs' j (by omega)
        refine ⟨ν', prefsFull, suffsFull, curFull, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x
          rcases P.val_cover x with ⟨j, q, rfl⟩
          by_cases hj : j.val < i.val + 1
          · rw [hvar₃ j hj q, hν'_pre j hj q]
          · exact (hν'_post j (by omega)).1 q
        · intro j
          by_cases hlt : j.val < i.val
          · simp only [curFull, hlt, ↓reduceDIte]
            rw [hnid₃ j (by omega), hpres₂ _ (fun q => by simp [nidReg_eq]; omega)]
            simp [τ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
              Function.update_of_ne (show P.nidReg j ≠ P.nidReg i by simp only [nidReg_eq]; omega),
              hnids j (by omega)]
          · by_cases heq : j.val = i.val
            · cases (Fin.ext heq : j = i)
              simp only [curFull, lt_irrefl, ↓reduceDIte]
              rw [hnid₃ i (by omega), hpres₂ _ (fun q => by simp [nidReg_eq]; omega), hu_eq]
            · simp only [curFull, hlt, heq, ↓reduceDIte]; exact (hν'_post j (by omega)).2.1
        · intro j
          by_cases hlt : j.val < i.val
          · rw [hkr₃ j (by omega), hkr₂ _ (by omega), hν'_k_lt j hlt, hν'_v_lt j hlt]; exact hks j
          · by_cases heq : j.val = i.val
            · cases (Fin.ext heq : j = i)
              rw [hkr₃ i (by omega), hk₂, hν'_ki, funext hν'_eq]; rfl
            · exact (hν'_post j (by omega)).2.2.1
        · intro j
          by_cases hlt : j.val < i.val
          · simp only [prefsFull, curFull, suffsFull, hlt, ↓reduceIte, ↓reduceDIte, hν'_k_lt j hlt]
            exact hbks j
          · by_cases heq : j.val = i.val
            · cases (Fin.ext heq : j = i)
              simp only [prefsFull, curFull, suffsFull, lt_irrefl, ↓reduceIte, ↓reduceDIte, hν'_ki]
              simpa [hsuff, List.append_assoc] using hbk_i
            · simp only [prefsFull, curFull, suffsFull, hlt, heq, ↓reduceIte, ↓reduceDIte,
                List.nil_append]
              exact (hν'_post j (by omega)).2.2.2.1
        · intro j
          by_cases hlt : j.val < i.val
          · simp only [curFull, hlt, ↓reduceDIte, hν'_v_lt j hlt]; exact hvals j
          · by_cases heq : j.val = i.val
            · cases (Fin.ext heq : j = i)
              simp only [curFull, lt_irrefl, ↓reduceDIte]; exact (funext hν'_eq).symm
            · simp only [curFull, hlt, heq, ↓reduceDIte]; exact (hν'_post j (by omega)).2.2.2.2
        · -- Match `remTail` list equality!
          rw [hrem_eq, hdecomp, List.cons_append, List.cons_append]
          have hw_pref_eq : ((List.finRange m).filter (fun j' => j'.val < i.val)).foldl
              (fun acc j' => acc * M j' (fun r => ν' ((P.level j').keyVars r))
                (fun q => ν' ((P.level j').valVars q))) 1 = w_pref_i := by
            have hcongr : ∀ (l : List (Fin m)), (∀ x ∈ l, x.val < i.val) → ∀ a : K,
                l.foldl (fun acc j' => acc * M j' (fun r => ν' ((P.level j').keyVars r))
                  (fun q => ν' ((P.level j').valVars q))) a =
                l.foldl (fun acc j' => acc * M j' (fun r => ν ((P.level j').keyVars r))
                  (fun q => ν ((P.level j').valVars q))) a := by
              intro l hl; induction l with
              | nil => intro _; rfl
              | cons x xs ihx =>
                intro a; simp only [List.foldl_cons]
                have hx := hl x List.mem_cons_self
                rw [hν'_k_lt x hx, hν'_v_lt x hx]
                exact ihx (fun y hy => hl y (List.mem_cons_of_mem x hy)) _
            exact hcongr _ (fun x hx => by simpa using (List.mem_filter.mp hx).2) 1
          congr 1
          · congr 1
            conv_rhs =>
              rw [hfinRange_split, List.foldl_append, List.foldl_cons, hw_pref_eq, hν'_ki,
                funext hν'_eq, foldl_mul_pull]
          · have hrev : (List.finRange m).reverse =
                ((List.finRange m).filter (fun j => i.val + 1 ≤ j.val)).reverse ++
                [i] ++ ((List.finRange m).filter (fun j => j.val < i.val)).reverse := by
              conv_lhs => rw [hfinRange_split]
              rw [List.reverse_append, List.reverse_cons, List.append_assoc]
            rw [hrev, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
            congr 1
            · congr 1
              · refine List.flatMap_congr fun j hj => ?_
                have hjgt : i.val + 1 ≤ j.val := by
                  have := (List.mem_filter.mp (List.mem_reverse.mp hj)).2; simpa using this
                have hnotlt : ¬ j.val < i.val := by omega
                have hnoteq : j.val ≠ i.val := by omega
                simp only [suffsFull, hnotlt, hnoteq, hjgt, ↓reduceDIte]
                have hfilt_lt : (List.finRange m).filter (fun j' => j'.val < j.val) =
                    (List.finRange m).filter (fun j' => j'.val < i.val) ++
                    i :: (List.finRange m).filter
                      (fun j' => i.val + 1 ≤ j'.val ∧ j'.val < j.val) := by
                  conv_lhs => rw [hfinRange_split]
                  rw [List.filter_append, List.filter_cons]
                  have h1 : ((List.finRange m).filter (fun j' => j'.val < i.val)).filter
                      (fun j' => j'.val < j.val) =
                      (List.finRange m).filter (fun j' => j'.val < i.val) := by
                    rw [List.filter_eq_self]; intro x hx
                    have hxi : x.val < i.val := by simpa using (List.mem_filter.mp hx).2
                    simp; omega
                  have h2 : ((List.finRange m).filter (fun j' => i.val + 1 ≤ j'.val)).filter
                      (fun j' => j'.val < j.val) =
                      (List.finRange m).filter (fun j' => i.val + 1 ≤ j'.val ∧ j'.val < j.val) := by
                    rw [List.filter_filter]; congr 1; funext x; simp [Bool.and_comm]
                  simp only [show i.val < j.val by omega, decide_true, ↓reduceIte, h1, h2]
                rw [hfilt_lt, List.foldl_append, List.foldl_cons, hw_pref_eq, hν'_ki,
                  funext hν'_eq]
                conv_rhs => rw [foldl_mul_pull]
              · simp only [suffsFull, lt_irrefl, ↓reduceDIte, hw_pref_eq, hν'_ki]
                refine List.flatMap_congr fun u' _ =>
                  P.allExtensions_congr M hinv (i.val + 1) _ _ _ fun j hj q => ?_
                by_cases hjeq : j.val = i.val
                · have hji : j = i := Fin.ext hjeq
                  cases hji
                  have hex : ∃ q', (P.level i).valVars q' = (P.level i).valVars q := ⟨q, rfl⟩
                  simp only [hex, ↓reduceDIte]
                · have hneg : ¬ ∃ q', (P.level i).valVars q' = (P.level j).valVars q := by
                    rintro ⟨q', hq'⟩; have := congrArg Fin.val (P.val_disjoint i j q' q hq'); omega
                  simp only [hneg, ↓reduceDIte]
                  exact (hν'_lt j (by omega) q).symm
            · refine List.flatMap_congr fun j hj => ?_
              have hjlt : j.val < i.val := by
                have := (List.mem_filter.mp (List.mem_reverse.mp hj)).2; simpa using this
              simp only [suffsFull, hjlt, ↓reduceDIte, hν'_k_lt j hjlt]
              have hw_j : ((List.finRange m).filter (fun j' => j'.val < j.val)).foldl
                  (fun acc j' => acc * M j' (fun r => ν' ((P.level j').keyVars r))
                    (fun q => ν' ((P.level j').valVars q))) 1 =
                  ((List.finRange m).filter (fun j' => j'.val < j.val)).foldl
                    (fun acc j' => acc * M j' (fun r => ν ((P.level j').keyVars r))
                      (fun q => ν ((P.level j').valVars q))) 1 := by
                have hcongr : ∀ (l : List (Fin m)), (∀ x ∈ l, x.val < i.val) → ∀ a : K,
                    l.foldl (fun acc j' => acc * M j' (fun r => ν' ((P.level j').keyVars r))
                      (fun q => ν' ((P.level j').valVars q))) a =
                    l.foldl (fun acc j' => acc * M j' (fun r => ν ((P.level j').keyVars r))
                      (fun q => ν ((P.level j').valVars q))) a := by
                  intro l hl; induction l with
                  | nil => intro _; rfl
                  | cons x xs ihx =>
                    intro a; simp only [List.foldl_cons]
                    have hx := hl x List.mem_cons_self
                    rw [hν'_k_lt x hx, hν'_v_lt x hx]
                    exact ihx (fun y hy => hl y (List.mem_cons_of_mem x hy)) _
                exact hcongr _ (fun x hx => by
                  have := (List.mem_filter.mp hx).2; simp only [decide_eq_true_eq] at this; omega) 1
              rw [hw_j]
              refine List.flatMap_congr fun u' _ =>
                P.allExtensions_congr M hinv (j.val + 1) _ _ _ fun j' hj' q => ?_
              by_cases hjeq : j'.val = j.val
              · have hjj : j' = j := Fin.ext hjeq
                cases hjj
                have hex : ∃ q', (P.level j).valVars q' = (P.level j).valVars q := ⟨q, rfl⟩
                simp only [hex, ↓reduceDIte]
              · have hneg : ¬ ∃ q', (P.level j).valVars q' = (P.level j').valVars q := by
                  rintro ⟨q', hq'⟩; have := congrArg Fin.val (P.val_disjoint j j' q' q hq'); omega
                simp only [hneg, ↓reduceDIte]
                exact (hν'_lt j' (by omega) q).symm

/-- Specification of `advanceFrom idx` on an active cursor state. -/
private theorem advanceFrom_exec (P : CursorPlan nVars m outAr) {K : Type*} [CommSemiring K]
    (ops : URAMOps K)
    {M : ∀ i : Fin m, (Fin (P.level i).keyAr → ℕ+) → (Fin (P.level i).valAr → ℕ+) → K}
    {σ₀ : URAMState K}
    (hinv : ∀ i : Fin m, DLRep (P.level i).bank (P.level i).keyAr (P.level i).valAr (M i) σ₀)
    (hfull : P.FullReduced M)
    (idx : ℕ) (hidx : idx < m)
    (τ : URAMState K) (hnm : τ.nMem = σ₀.nMem) (hkm : τ.kMem = σ₀.kMem)
    (ν : Fin nVars → ℕ+) (prefs suffs : ∀ _ : Fin m, List ℕ) (cur : ∀ _ : Fin m, ℕ)
    (hvars : ∀ x : Fin nVars, τ.nReg x.val = (ν x).val)
    (hnids : ∀ i : Fin m, i.val ≤ idx → τ.nReg (P.nidReg i) = cur i)
    (hks : ∀ i : Fin m, τ.kReg i.val = M i (fun r => ν ((P.level i).keyVars r))
      (fun q => ν ((P.level i).valVars q)))
    (hbks : ∀ i : Fin m, (hinv i).buckets (fun r => ν ((P.level i).keyVars r)) =
      prefs i ++ cur i :: suffs i)
    (hvals : ∀ i : Fin m, (hinv i).valOf (cur i) = fun q => ν ((P.level i).valVars q)) :
    let remTail := (((List.finRange m).filter (fun i => i.val ≤ idx)).reverse.flatMap fun i =>
      let w_pref := ((List.finRange m).filter (fun j => j.val < i.val)).foldl
        (fun acc j => acc * M j (fun r => ν ((P.level j).keyVars r))
          (fun q => ν ((P.level j).valVars q))) 1
      (suffs i).flatMap fun u =>
        let v := (hinv i).valOf u
        let ν' : Fin nVars → ℕ+ := fun x =>
          if hx : ∃ q : Fin (P.level i).valAr, (P.level i).valVars q = x then
            v (Classical.choose hx)
          else ν x
        P.allExtensions M hinv (i.val + 1) ν'
          (w_pref * M i (fun r => ν ((P.level i).keyVars r)) v))
    ∃ τ' t,
      URAMExec ops (P.advanceFrom idx) τ τ' t ∧
      t ≤ (idx + 1) * ((m + 3) * P.levelStepBound) ∧
      (∀ j : Fin outAr, τ'.nReg (P.outReg j) = τ.nReg (P.outReg j)) ∧
      τ'.nReg P.doneReg = τ.nReg P.doneReg ∧
      τ'.kReg P.outKReg = τ.kReg P.outKReg ∧
      P.CursorStateInv M σ₀ hinv τ' remTail := by
  have h10 := P.levelStepBound_ge_10
  induction idx generalizing τ with
  | zero =>
    let i : Fin m := ⟨0, hidx⟩
    cases hsuff : suffs i with
    | nil =>
      let k0 : Fin (P.level i).keyAr → ℕ+ := fun r => ν ((P.level i).keyVars r)
      let τ₁ := (URAMInstr.nLoad (P.nidReg i) ((P.level i).bank + 4) (P.nidReg i)).step ops τ
      have hlast : σ₀.nMem ((P.level i).bank + 4) (cur i) = 0 := by
        have hl := ((hinv i).linked k0).next_last (by rw [hbks i, hsuff]; simp)
        have heq :
            ((hinv i).buckets k0)[((hinv i).buckets k0).length - 1]'(by rw [hbks i, hsuff]; simp) =
            cur i := by
          have aux : ∀ l : List ℕ, l = prefs i ++ [cur i] →
              ∀ h : l.length - 1 < l.length, l[l.length - 1]'h = cur i := by
            rintro _ rfl _; rw [List.getElem_append_right (by simp)]; simp
          exact aux _ (by simpa [hsuff] using hbks i) _
        rwa [heq] at hl
      have hnid0 : τ₁.nReg (P.nidReg i) = 0 := by
        simp [τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, hnm, hnids i le_rfl, hlast]
      let τ₂ := (URAMInstr.nConst P.hasNextReg 0).step ops τ₁
      refine ⟨τ₂, 3, ?_, by nlinarith, ?_, ?_, rfl, ?_⟩
      · rw [advanceFrom_zero]; simp only [hidx, ↓reduceDIte]
        exact .seq (.instr _ _) (.ifnz_false hnid0 (.instr _ _))
      · intro j
        simp [τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (show P.outReg j ≠ P.hasNextReg by
            simp only [outReg_eq, hasNextReg_eq]; omega),
          Function.update_of_ne (show P.outReg j ≠ P.nidReg i by
            simp only [outReg_eq, nidReg_eq]; omega)]
      · simp [τ₂, τ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (show P.doneReg ≠ P.hasNextReg by
            simp only [doneReg_eq, hasNextReg_eq]; omega),
          Function.update_of_ne (show P.doneReg ≠ P.nidReg i by
            simp only [doneReg_eq, nidReg_eq]; omega)]
      · rw [finRange_filter_le_zero m hidx]
        simp only [List.reverse_singleton, List.flatMap_singleton, i, hsuff, List.flatMap_nil]
        exact ⟨hnm, hkm, by simp [τ₂, URAMInstr.step_eq, URAMState.setNReg_eq],
          fun h => absurd rfl h⟩
    | cons u rest_i =>
      rcases P.advanceAt_cons ops hinv hfull i u rest_i τ hnm hkm ν prefs suffs cur
          hvars hnids hks hbks hvals hsuff (.instr (.nConst P.hasNextReg 0)) with
        ⟨τ', t, hex, ht, hout, hdone, houtK, hci⟩
      refine ⟨τ', t, ?_, by nlinarith, hout, hdone, houtK, hci⟩
      rw [advanceFrom_zero]; simp only [hidx, ↓reduceDIte]; exact hex
  | succ k ih =>
    let i : Fin m := ⟨k + 1, hidx⟩
    cases hsuff : suffs i with
    | nil =>
      let ki : Fin (P.level i).keyAr → ℕ+ := fun r => ν ((P.level i).keyVars r)
      let τ₁ := (URAMInstr.nLoad (P.nidReg i) ((P.level i).bank + 4) (P.nidReg i)).step ops τ
      have hlast : σ₀.nMem ((P.level i).bank + 4) (cur i) = 0 := by
        have hl := ((hinv i).linked ki).next_last (by rw [hbks i, hsuff]; simp)
        have heq :
            ((hinv i).buckets ki)[((hinv i).buckets ki).length - 1]'(by rw [hbks i, hsuff]; simp) =
            cur i := by
          have aux : ∀ l : List ℕ, l = prefs i ++ [cur i] →
              ∀ h : l.length - 1 < l.length, l[l.length - 1]'h = cur i := by
            rintro _ rfl _; rw [List.getElem_append_right (by simp)]; simp
          exact aux _ (by simpa [hsuff] using hbks i) _
        rwa [heq] at hl
      have hnid0 : τ₁.nReg (P.nidReg i) = 0 := by
        simp [τ₁, URAMInstr.step_eq, URAMState.setNReg_eq, hnm, hnids i le_rfl, hlast]
      have hvars₁ : ∀ x : Fin nVars, τ₁.nReg x.val = (ν x).val := fun x => by
        simp [τ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (show x.val ≠ P.nidReg i by simp only [nidReg_eq]; omega), hvars x]
      have hnids₁ : ∀ j : Fin m, j.val ≤ k → τ₁.nReg (P.nidReg j) = cur j := fun j hj => by
        simp [τ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (show P.nidReg j ≠ P.nidReg i by
            simp only [nidReg_eq]; simp [i]; omega),
          hnids j (by omega)]
      rcases ih (by omega) τ₁ hnm hkm hvars₁ hnids₁ hks with
        ⟨τ', t', hex', ht', hout', hdone', houtK', hci'⟩
      have hrem_same : (List.finRange m).filter (fun j => j.val ≤ k + 1) =
          (List.finRange m).filter (fun j => j.val ≤ k) ++ [i] := finRange_filter_le_step m k hidx
      refine ⟨τ', 1 + (t' + 1), ?_, ?_, ?_, ?_, houtK', ?_⟩
      · rw [advanceFrom_succ]; simp only [hidx, ↓reduceDIte]
        exact .seq (.instr _ _) (.ifnz_false hnid0 hex')
      · nlinarith
      · intro j; rw [hout' j]
        simp [τ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (show P.outReg j ≠ P.nidReg i by
            simp only [outReg_eq, nidReg_eq]; omega)]
      · rw [hdone']
        simp [τ₁, URAMInstr.step_eq, URAMState.setNReg_eq,
          Function.update_of_ne (show P.doneReg ≠ P.nidReg i by
            simp only [doneReg_eq, nidReg_eq]; omega)]
      · simpa [hrem_same, hsuff] using hci'
    | cons u rest_i =>
      rcases P.advanceAt_cons ops hinv hfull i u rest_i τ hnm hkm ν prefs suffs cur
          hvars hnids hks hbks hvals hsuff (P.advanceFrom k) with
        ⟨τ', t, hex, ht, hout, hdone, houtK, hci⟩
      refine ⟨τ', t, ?_, by nlinarith, hout, hdone, houtK, hci⟩
      rw [advanceFrom_succ]; simp only [hidx, ↓reduceDIte]; exact hex

/-- **Main Theorem for `CursorPlan`**: on any full-reduced family of `DLTable`s `M` (where every
variable is exposed in `headVars`, i.e., a full query), `P.initProg` + `P.nextProg` enumerates
every satisfying assignment `(ν ∘ headVars, ∏_i M_i(ν))` without duplicates in `O(1)` init time
and `O(1)` delay, writing ZERO memory banks. -/
public theorem cursor_spec (P : CursorPlan nVars m outAr) {K : Type*} [CommSemiring K]
    (ops : URAMOps K)
    {M : ∀ i : Fin m, (Fin (P.level i).keyAr → ℕ+) → (Fin (P.level i).valAr → ℕ+) → K}
    {σ₀ : URAMState K}
    (hinv : ∀ i : Fin m, DLRep (P.level i).bank (P.level i).keyAr (P.level i).valAr (M i) σ₀)
    (hfull : P.FullReduced M)
    (hhead_surj : ∀ x : Fin nVars, ∃ j : Fin outAr, P.headVars j = x) :
    let delay := outAr + m + 5 + (m + 1) * ((m + 3) * P.levelStepBound)
    ∃ σ_init t_init outs,
      URAMExec ops P.initProg σ₀ σ_init t_init ∧
      t_init ≤ (m + 1) * P.levelStepBound ∧
      σ_init.nMem = σ₀.nMem ∧ σ_init.kMem = σ₀.kMem ∧
      EnumTrace ops P.nextProg P.doneReg P.outReg P.outKReg delay σ_init outs ∧
      outs.Nodup ∧
      ∀ p : (Fin outAr → ℕ+) × K, p ∈ outs ↔
        ∃ ν : Fin nVars → ℕ+,
          (∀ j : Fin outAr, p.1 j = ν (P.headVars j)) ∧
          (∀ i : Fin m, M i (fun r => ν ((P.level i).keyVars r))
            (fun q => ν ((P.level i).valVars q)) ≠ 0) ∧
          p.2 = (List.finRange m).foldl
            (fun acc i => acc * M i (fun r => ν ((P.level i).keyVars r))
              (fun q => ν ((P.level i).valVars q))) 1 := by
  intro delay
  let ν_d : Fin nVars → ℕ+ := fun _ => 1
  -- Step 1: `initProg = resetFrom 0` establishes `CursorStateInv` for `allExtensions 0 ν_d 1`
  rcases P.resetFrom_exec ops hinv hfull 0 (Nat.zero_le m) σ₀ rfl rfl ν_d
      (fun _ hj => absurd hj (Nat.not_lt_zero _))
      (fun _ hj => absurd hj (Nat.not_lt_zero _)) with
    ⟨σ_init, t_init, hex_init, ht_init, hnm_init, hkm_init, _, _, _, _, _, _, hres⟩
  let allList := P.allExtensions M hinv 0 ν_d 1
  have hci_init : P.CursorStateInv M σ₀ hinv σ_init allList := by
    rcases hres with ⟨_, h0, hbk0, hhas0⟩ | ⟨hhas1, ν, cur, suffs, _, hpost⟩
    · have hall_nil : allList = [] := by
        simp only [allList]; unfold allExtensions; simp [h0, hbk0]
      exact ⟨hnm_init, hkm_init, by rw [hhas0, hall_nil]; simp, fun h => absurd hall_nil h⟩
    · have hdecomp := P.allExtensions_decomp M hinv 0 (Nat.zero_le m) ν cur suffs
        (fun j hj => (hpost j hj).2.2.2.1) (fun j hj => (hpost j hj).2.2.2.2) 1
      have hsame : allList = P.allExtensions M hinv 0 ν 1 :=
        P.allExtensions_congr M hinv 0 ν_d ν 1 fun _ hj => absurd hj (Nat.not_lt_zero _)
      have hfilt0 : (List.finRange m).filter (fun j => 0 ≤ j.val) = List.finRange m := by
        rw [List.filter_eq_self]; intro j _; simp
      rw [hfilt0] at hdecomp
      have hrem_eq : allList = (ν, (List.finRange m).foldl
          (fun acc j => acc * M j (fun r => ν ((P.level j).keyVars r))
            (fun q => ν ((P.level j).valVars q))) 1) ::
          ((List.finRange m).reverse.flatMap fun j =>
            let w_pref := ((List.finRange m).filter (fun j' => j'.val < j.val)).foldl
              (fun acc j' => acc * M j' (fun r => ν ((P.level j').keyVars r))
                (fun q => ν ((P.level j').valVars q))) 1
            (suffs j (Nat.zero_le _)).flatMap fun u =>
              let v := (hinv j).valOf u
              let ν' : Fin nVars → ℕ+ := fun x =>
                if hx : ∃ q : Fin (P.level j).valAr, (P.level j).valVars q = x then
                  v (Classical.choose hx)
                else ν x
              P.allExtensions M hinv (j.val + 1) ν'
                (w_pref * M j (fun r => ν ((P.level j).keyVars r)) v)) := by
        rw [hsame, hdecomp, one_mul]
        congr 1
        refine List.flatMap_congr fun j _ => ?_
        simp only [Nat.zero_le, true_and, ↓reduceDIte, one_mul]
      refine ⟨hnm_init, hkm_init, ?_, ?_⟩
      · rw [hhas1, hrem_eq]; simp
      · intro _
        refine ⟨ν, fun _ => [], fun j => suffs j (Nat.zero_le _), fun j => cur j (Nat.zero_le _),
          fun x => ?_, fun i => (hpost i (Nat.zero_le _)).2.1,
          fun i => (hpost i (Nat.zero_le _)).2.2.1, fun i => (hpost i (Nat.zero_le _)).2.2.2.1,
          fun i => (hpost i (Nat.zero_le _)).2.2.2.2, hrem_eq⟩
        rcases P.val_cover x with ⟨j, q, rfl⟩
        exact (hpost j (Nat.zero_le _)).1 q
  -- Step 2: Run `nextProg` by induction on `rem`
  have htrace : ∀ (rem : List ((Fin nVars → ℕ+) × K)) (τ : URAMState K),
      P.CursorStateInv M σ₀ hinv τ rem →
      EnumTrace ops P.nextProg P.doneReg P.outReg P.outKReg delay τ
        (rem.map fun p => (fun j => p.1 (P.headVars j), p.2)) := by
    intro rem
    induction rem with
    | nil =>
      intro τ hci
      have h0 : τ.nReg P.hasNextReg = 0 := hci.hasNext_iff.mpr rfl
      exact .stop (.ifnz_false h0 (.instr _ _)) (by unfold delay; omega)
        (by simp [URAMInstr.step_eq, URAMState.setNReg_eq])
    | cons head rest ih =>
      intro τ hci
      have hne_rem : head :: rest ≠ [] := List.cons_ne_nil _ _
      have hhas_ne : τ.nReg P.hasNextReg ≠ 0 := fun h0 => hne_rem (hci.hasNext_iff.mp h0)
      rcases hci.active hne_rem with ⟨ν, prefs, suffs, cur, hvars, hnids, hks, hbks, hvals, hrem⟩
      rcases List.cons.inj hrem with ⟨hhead_eq, hrest_eq⟩
      rcases P.emitCurrent_exec ops τ with
        ⟨τ₁, hex₁, hnm₁, hkm₁, hdone₁, hout₁, hpres₁, houtK₁, hkr₁⟩
      have hvars₁ : ∀ x : Fin nVars, τ₁.nReg x.val = (ν x).val := fun x => by
        rw [hpres₁ x.val (by simp only [doneReg_eq]; omega)
          (fun j => by simp only [outReg_eq]; omega), hvars x]
      have hnids₁ : ∀ i : Fin m, τ₁.nReg (P.nidReg i) = cur i := fun i => by
        rw [hpres₁ (P.nidReg i) (by simp only [nidReg_eq, doneReg_eq]; omega)
          (fun j => by simp only [nidReg_eq, outReg_eq]; omega), hnids i]
      have hks₁ : ∀ i : Fin m, τ₁.kReg i.val = M i (fun r => ν ((P.level i).keyVars r))
          (fun q => ν ((P.level i).valVars q)) := fun i => by
        rw [hkr₁ i.val (by simp only [outKReg_eq]; omega), hks i]
      -- Advance cursor (`m = 0` vs `m > 0`)
      have hadv : ∃ τ₂ t₂,
          URAMExec ops (if m = 0 then .instr (.nConst P.hasNextReg 0) else P.advanceFrom (m - 1))
            τ₁ τ₂ t₂ ∧
          t₂ ≤ (m + 1) * ((m + 3) * P.levelStepBound) ∧
          (∀ j : Fin outAr, τ₂.nReg (P.outReg j) = (ν (P.headVars j)).val) ∧
          τ₂.nReg P.doneReg = 0 ∧
          τ₂.kReg P.outKReg = (List.finRange m).foldl
            (fun acc i => acc * M i (fun r => ν ((P.level i).keyVars r))
              (fun q => ν ((P.level i).valVars q))) 1 ∧
          P.CursorStateInv M σ₀ hinv τ₂ rest := by
        by_cases hm0 : m = 0
        · simp only [hm0, ↓reduceIte]
          have hfr : List.finRange m = [] := by
            cases m with
            | zero => rfl
            | succ _ => omega
          let τ₂ := (URAMInstr.nConst P.hasNextReg 0).step ops τ₁
          have hrest_nil : rest = [] := by rw [hrest_eq, hfr]; rfl
          refine ⟨τ₂, 1, .instr _ _, ?_, ?_, ?_, ?_, ?_⟩
          · have := P.levelStepBound_ge_10; nlinarith
          · intro j
            have : τ₂.nReg (P.outReg j) = τ₁.nReg (P.outReg j) := by
              simp [τ₂, URAMInstr.step_eq, URAMState.setNReg_eq,
                Function.update_of_ne (show P.outReg j ≠ P.hasNextReg by
                  simp only [outReg_eq, hasNextReg_eq]; omega)]
            rw [this, hout₁ j, hvars]
          · simp [τ₂, URAMInstr.step_eq, URAMState.setNReg_eq,
              Function.update_of_ne (show P.doneReg ≠ P.hasNextReg by
                simp only [doneReg_eq, hasNextReg_eq]; omega),
              hdone₁]
          · rw [show τ₂.kReg = τ₁.kReg from rfl, houtK₁, hfr]; rfl
          · rw [hrest_nil]
            exact ⟨hnm₁.trans hci.nMem_eq, hkm₁.trans hci.kMem_eq,
              by simp [τ₂, URAMInstr.step_eq, URAMState.setNReg_eq], fun h => absurd rfl h⟩
        · simp only [hm0, ↓reduceIte]
          rcases P.advanceFrom_exec ops hinv hfull (m - 1) (by omega) τ₁
              (hnm₁.trans hci.nMem_eq) (hkm₁.trans hci.kMem_eq) ν prefs suffs cur
              hvars₁ (fun i _ => hnids₁ i) hks₁ hbks hvals with
            ⟨τ₂, t₂, hex₂, ht₂, hout₂, hdone₂, houtK₂, hci₂⟩
          have hfilt_all :
              (List.finRange m).filter (fun i => i.val ≤ m - 1) = List.finRange m := by
            rw [List.filter_eq_self]; intro i _; simp; omega
          have hci₂' : P.CursorStateInv M σ₀ hinv τ₂ rest := by
            rw [hrest_eq]; rwa [hfilt_all] at hci₂
          have hsub : m - 1 + 1 ≤ m + 1 := by omega
          refine ⟨τ₂, t₂, hex₂, by nlinarith, ?_, ?_, ?_, hci₂'⟩
          · intro j; rw [hout₂ j, hout₁ j, hvars]
          · rw [hdone₂, hdone₁]
          · rw [houtK₂, houtK₁]
            have hcongr : ∀ (l : List (Fin m)) (a : K),
                l.foldl (fun acc i => acc * τ.kReg i.val) a =
                l.foldl (fun acc i => acc * M i (fun r => ν ((P.level i).keyVars r))
                  (fun q => ν ((P.level i).valVars q))) a := by
              intro l; induction l with
              | nil => intro _; rfl
              | cons x xs ihx => intro a; simp only [List.foldl_cons, hks x]; exact ihx _
            exact hcongr (List.finRange m) 1
      rcases hadv with ⟨τ₂, t₂, hex₂, ht₂, hout₂, hdone₂, houtK₂, hci₂⟩
      have hpos : ∀ j : Fin outAr, 0 < τ₂.nReg (P.outReg j) := fun j => by
        rw [hout₂ j]; exact (ν (P.headVars j)).pos
      have hex_next : URAMExec ops P.nextProg τ τ₂ (outAr + m + 2 + t₂ + 1) :=
        .ifnz_true hhas_ne (.seq hex₁ hex₂)
      have hemit := EnumTrace.emit hex_next (by unfold delay; omega) hdone₂ hpos (ih τ₂ hci₂)
      have hfn : (fun j => (⟨τ₂.nReg (P.outReg j), hpos j⟩ : ℕ+)) =
          (fun j => head.1 (P.headVars j)) := funext fun j => by
        rw [hhead_eq]; exact PNat.eq (hout₂ j)
      have hkw : τ₂.kReg P.outKReg = head.2 := by rw [hhead_eq]; exact houtK₂
      rw [List.map_cons, ← hfn, ← hkw]
      exact hemit
  let outs := allList.map fun p => (fun j => p.1 (P.headVars j), p.2)
  refine ⟨σ_init, t_init, outs, hex_init, ht_init, hnm_init, hkm_init,
    htrace allList σ_init hci_init, ?_, ?_⟩
  · -- `outs.Nodup` from `allExtensions_nodup` + surjectivity of `headVars`
    have hnd := P.allExtensions_nodup M hinv 0 ν_d 1
    have hnd_all : allList.Nodup := List.Nodup.of_map Prod.fst hnd
    refine List.Nodup.map_on ?_ hnd_all
    intro p₁ _ p₂ _ heq
    rcases Prod.mk.inj heq with ⟨hfst, hsnd⟩
    have hνeq : p₁.1 = p₂.1 := funext fun x => by
      rcases hhead_surj x with ⟨j, rfl⟩; exact congrFun hfst j
    exact Prod.ext hνeq hsnd
  · intro ⟨t, kw⟩
    have hfilt0 : (List.finRange m).filter (fun j => 0 ≤ j.val) = List.finRange m := by
      rw [List.filter_eq_self]; intro j _; simp
    constructor
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨⟨ν, w⟩, hmem_all, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have hspec := (P.mem_allExtensions_iff M hinv 0 ν_d 1 (ν, w)).mp hmem_all
      rw [hfilt0, one_mul] at hspec
      exact ⟨ν, fun _ => rfl, fun i => hspec.2.1 i (Nat.zero_le _), hspec.2.2⟩
    · rintro ⟨ν, ht, hne, hkw⟩
      refine List.mem_map.mpr ⟨(ν, kw), ?_, ?_⟩
      · rw [P.mem_allExtensions_iff M hinv 0 ν_d 1 (ν, kw), hfilt0, one_mul]
        exact ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun i _ => hne i, hkw⟩
      · apply Prod.ext
        · funext j; exact (ht j).symm
        · rfl

end CursorPlan

end

end Papers.arxiv_2310_04118
