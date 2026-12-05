module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Grobler, Sebastian Siebertz,
   "Büchi-like characterizations for Parikh-recognizable omega-languages", arXiv:2302.04087,
   https://arxiv.org/abs/2302.04087. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04087.GbaSemilinear

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-!
# Section 4: Characterization of `𝓛_{PA, Reg}^ω` by LPBA and RPBA

This module completes Section 4 of `arXiv:2302.04087`:
- **Lemma 4.2** (`isLLPBA_of_isLPAReg`): `𝓛_{PA, Reg}^ω ⊆ 𝓛_LPBA`;
- **Corollary 4.1** (`isLRPBA_of_isLPAReg`): `𝓛_{PA, Reg}^ω ⊆ 𝓛_RPBA`;
- **Lemma 4.4** (`isLPAReg_of_isLLPBA`): `𝓛_LPBA ⊆ 𝓛_{PA, Reg}^ω`;
- **Lemma 4.5** (`isLPAReg_of_isLRPBA`): `𝓛_RPBA ⊆ 𝓛_{PA, Reg}^ω`;
- **Theorem 4.1** (`thm:LimitEqualsReach`, `limit_equals_reach`):
  `𝓛_{PA, Reg}^ω = 𝓛_LPBA = 𝓛_RPBA`.
-/

public section

namespace Papers.arxiv_2302_04087

open Filter Set Cslib Cslib.ωSequence Cslib.ωLanguage Cslib.Automata
open scoped Pointwise

/-! ### Shared helpers for ω-sequence append and disjoint-union runs -/

private theorem get_append_of_le {β : Type*} (l : List β) (s : ωSequence β) {i : ℕ}
    (hi : l.length ≤ i) : (l ++ω s) i = s (i - l.length) := by
  induction l generalizing i with
  | nil => simp [ωSequence.appendωSequence]
  | cons a l ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      simp only [List.length_cons, Nat.succ_sub_succ_eq_sub] at hi ⊢
      exact ih (by omega)

private def unionVec₁ {d₁ d₂ : ℕ} (v : Fin d₁ → ℕ) (b : ℕ) : Fin (d₁ + d₂ + 2) → ℕ :=
  Fin.append (Fin.append v (0 : Fin d₂ → ℕ)) (fun i : Fin 2 ↦ if i = 0 then b else 0)

private def unionVec₂ {d₁ d₂ : ℕ} (v : Fin d₂ → ℕ) (b : ℕ) : Fin (d₁ + d₂ + 2) → ℕ :=
  Fin.append (Fin.append (0 : Fin d₁ → ℕ) v) (fun i : Fin 2 ↦ if i = 1 then b else 0)

private def unionTr₁ {Q₁ Q₂ α : Type*} {d₁ d₂ : ℕ} (t : LabeledTransition Q₁ α d₁) :
    LabeledTransition (Option (Q₁ ⊕ Q₂)) α (d₁ + d₂ + 2) :=
  ⟨some (Sum.inl t.src), t.sym, unionVec₁ t.vec 0, some (Sum.inl t.dst)⟩

private def unionTr₂ {Q₁ Q₂ α : Type*} {d₁ d₂ : ℕ} (t : LabeledTransition Q₂ α d₂) :
    LabeledTransition (Option (Q₁ ⊕ Q₂)) α (d₁ + d₂ + 2) :=
  ⟨some (Sum.inr t.src), t.sym, unionVec₂ t.vec 0, some (Sum.inr t.dst)⟩

private def unionInit₁ {Q₁ Q₂ α : Type*} {d₁ d₂ : ℕ} (t : LabeledTransition Q₁ α d₁) :
    LabeledTransition (Option (Q₁ ⊕ Q₂)) α (d₁ + d₂ + 2) :=
  ⟨none, t.sym, unionVec₁ t.vec 1, some (Sum.inl t.dst)⟩

private def unionInit₂ {Q₁ Q₂ α : Type*} {d₁ d₂ : ℕ} (t : LabeledTransition Q₂ α d₂) :
    LabeledTransition (Option (Q₁ ⊕ Q₂)) α (d₁ + d₂ + 2) :=
  ⟨none, t.sym, unionVec₂ t.vec 1, some (Sum.inr t.dst)⟩

private def unionTransitions {Q₁ Q₂ α : Type*} {d₁ d₂ : ℕ}
    (Δ₁ : Set (LabeledTransition Q₁ α d₁)) (q₁ : Q₁)
    (Δ₂ : Set (LabeledTransition Q₂ α d₂)) (q₂ : Q₂) :
    Set (LabeledTransition (Option (Q₁ ⊕ Q₂)) α (d₁ + d₂ + 2)) :=
  (unionTr₁ '' Δ₁) ∪ (unionTr₂ '' Δ₂) ∪
    (unionInit₁ '' { t ∈ Δ₁ | t.src = q₁ }) ∪
    (unionInit₂ '' { t ∈ Δ₂ | t.src = q₂ })

private theorem unionTransitions_finite {Q₁ Q₂ α : Type*} {d₁ d₂ : ℕ}
    {Δ₁ : Set (LabeledTransition Q₁ α d₁)} {q₁ : Q₁}
    {Δ₂ : Set (LabeledTransition Q₂ α d₂)} {q₂ : Q₂}
    (h₁ : Δ₁.Finite) (h₂ : Δ₂.Finite) :
    (unionTransitions Δ₁ q₁ Δ₂ q₂).Finite :=
  (((h₁.image unionTr₁).union (h₂.image unionTr₂)).union
    ((h₁.subset (Set.sep_subset _ _)).image unionInit₁)).union
    ((h₂.subset (Set.sep_subset _ _)).image unionInit₂)

private theorem union_parikh_left {Q₁ Q₂ α : Type*} {d₁ d₂ : ℕ}
    {r : ωSequence (LabeledTransition (Option (Q₁ ⊕ Q₂)) α (d₁ + d₂ + 2))}
    {r₁ : ωSequence (LabeledTransition Q₁ α d₁)}
    (h0 : r 0 = unionInit₁ (r₁ 0)) (hs : ∀ n, r (n + 1) = unionTr₁ (r₁ (n + 1))) :
    (∀ m, 0 < m → parikhImage (r.extract 0 m) = unionVec₁ (parikhImage (r₁.extract 0 m)) 1) ∧
    limitParikhImage r =
      Fin.append (Fin.append (limitParikhImage r₁) (0 : Fin d₂ → ℕ∞))
        (fun i : Fin 2 ↦ if i = 0 then (1 : ℕ∞) else 0) := by
  have hpi : ∀ m, 0 < m →
      parikhImage (r.extract 0 m) = unionVec₁ (parikhImage (r₁.extract 0 m)) 1 := by
    intro m hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    induction m' with
    | zero =>
      rw [parikhImage_extract_succ r 0 0 le_rfl, parikhImage_extract_succ r₁ 0 0 le_rfl]
      simp only [extract_eq_nil, parikhImage_nil, zero_add]
      rw [h0]
      rfl
    | succ m' ih =>
      rw [parikhImage_extract_succ r 0 (m' + 1) (Nat.zero_le _),
        parikhImage_extract_succ r₁ 0 (m' + 1) (Nat.zero_le _),
        ih (Nat.succ_pos m'), hs m']
      ext c
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) c
      · refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j <;>
          simp [unionTr₁, unionVec₁, Fin.append_left, Fin.append_right]
      · fin_cases j <;> simp [unionTr₁, unionVec₁, Fin.append_right]
  refine ⟨hpi, ?_⟩
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j
    · simp only [Fin.append_left]
      rw [limitParikhImage_apply, limitParikhImage_apply]
      congr 1; funext N
      cases N with
      | zero => simp [extract_eq_nil]
      | succ N =>
        rw [hpi (N + 1) (Nat.succ_pos N)]
        simp [unionVec₁, Fin.append_left]
    · simp only [Fin.append_left, Fin.append_right, Pi.zero_apply]
      have hz : ∀ n ≥ 0, (r n).vec (Fin.castAdd 2 (Fin.natAdd d₁ k)) = 0 := by
        intro n _
        cases n with
        | zero => rw [h0]; simp [unionInit₁, unionVec₁, Fin.append_left, Fin.append_right]
        | succ n => rw [hs n]; simp [unionTr₁, unionVec₁, Fin.append_left, Fin.append_right]
      rw [limitParikhImage_eq_natCast_of_forall_zero r _ 0 hz]
      simp [extract_eq_nil]
  · simp only [Fin.append_right]
    have hz : ∀ n ≥ 1, (r n).vec (Fin.natAdd (d₁ + d₂) j) = 0 := by
      intro n hn
      cases n with
      | zero => omega
      | succ n => rw [hs n]; simp [unionTr₁, unionVec₁, Fin.append_right]
    rw [limitParikhImage_eq_natCast_of_forall_zero r _ 1 hz]
    rw [parikhImage_extract_succ r 0 0 le_rfl, extract_eq_nil, parikhImage_nil, zero_add, h0]
    fin_cases j <;> simp [unionInit₁, unionVec₁, Fin.append_right]

private theorem union_parikh_right {Q₁ Q₂ α : Type*} {d₁ d₂ : ℕ}
    {r : ωSequence (LabeledTransition (Option (Q₁ ⊕ Q₂)) α (d₁ + d₂ + 2))}
    {r₂ : ωSequence (LabeledTransition Q₂ α d₂)}
    (h0 : r 0 = unionInit₂ (r₂ 0)) (hs : ∀ n, r (n + 1) = unionTr₂ (r₂ (n + 1))) :
    (∀ m, 0 < m → parikhImage (r.extract 0 m) = unionVec₂ (parikhImage (r₂.extract 0 m)) 1) ∧
    limitParikhImage r =
      Fin.append (Fin.append (0 : Fin d₁ → ℕ∞) (limitParikhImage r₂))
        (fun i : Fin 2 ↦ if i = 1 then (1 : ℕ∞) else 0) := by
  have hpi : ∀ m, 0 < m →
      parikhImage (r.extract 0 m) = unionVec₂ (parikhImage (r₂.extract 0 m)) 1 := by
    intro m hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    induction m' with
    | zero =>
      rw [parikhImage_extract_succ r 0 0 le_rfl, parikhImage_extract_succ r₂ 0 0 le_rfl]
      simp only [extract_eq_nil, parikhImage_nil, zero_add]
      rw [h0]
      rfl
    | succ m' ih =>
      rw [parikhImage_extract_succ r 0 (m' + 1) (Nat.zero_le _),
        parikhImage_extract_succ r₂ 0 (m' + 1) (Nat.zero_le _),
        ih (Nat.succ_pos m'), hs m']
      ext c
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) c
      · refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j <;>
          simp [unionTr₂, unionVec₂, Fin.append_left, Fin.append_right]
      · fin_cases j <;> simp [unionTr₂, unionVec₂, Fin.append_right]
  refine ⟨hpi, ?_⟩
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j
    · simp only [Fin.append_left, Pi.zero_apply]
      have hz : ∀ n ≥ 0, (r n).vec (Fin.castAdd 2 (Fin.castAdd d₂ k)) = 0 := by
        intro n _
        cases n with
        | zero => rw [h0]; simp [unionInit₂, unionVec₂, Fin.append_left]
        | succ n => rw [hs n]; simp [unionTr₂, unionVec₂, Fin.append_left]
      rw [limitParikhImage_eq_natCast_of_forall_zero r _ 0 hz]
      simp [extract_eq_nil]
    · simp only [Fin.append_left, Fin.append_right]
      rw [limitParikhImage_apply, limitParikhImage_apply]
      congr 1; funext N
      cases N with
      | zero => simp [extract_eq_nil]
      | succ N =>
        rw [hpi (N + 1) (Nat.succ_pos N)]
        simp [unionVec₂, Fin.append_left, Fin.append_right]
  · simp only [Fin.append_right]
    have hz : ∀ n ≥ 1, (r n).vec (Fin.natAdd (d₁ + d₂) j) = 0 := by
      intro n hn
      cases n with
      | zero => omega
      | succ n => rw [hs n]; simp [unionTr₂, unionVec₂, Fin.append_right]
    rw [limitParikhImage_eq_natCast_of_forall_zero r _ 1 hz]
    rw [parikhImage_extract_succ r 0 0 le_rfl, extract_eq_nil, parikhImage_nil, zero_add, h0]
    fin_cases j <;> simp [unionInit₂, unionVec₂, Fin.append_right]

private theorem union_omegaRun_decomp {Q₁ Q₂ α : Type*} {d₁ d₂ : ℕ}
    {Δ₁ : Set (LabeledTransition Q₁ α d₁)} {q₁ : Q₁}
    {Δ₂ : Set (LabeledTransition Q₂ α d₂)} {q₂ : Q₂}
    {w : ωSequence α} {r : ωSequence (LabeledTransition (Option (Q₁ ⊕ Q₂)) α (d₁ + d₂ + 2))}
    (hrun : OmegaRun (unionTransitions Δ₁ q₁ Δ₂ q₂) none w r) :
    (∃ r₁, OmegaRun Δ₁ q₁ w r₁ ∧ r 0 = unionInit₁ (r₁ 0) ∧
      ∀ n, r (n + 1) = unionTr₁ (r₁ (n + 1))) ∨
    (∃ r₂, OmegaRun Δ₂ q₂ w r₂ ∧ r 0 = unionInit₂ (r₂ 0) ∧
      ∀ n, r (n + 1) = unionTr₂ (r₂ (n + 1))) := by
  classical
  rcases hrun.mem 0 with ((⟨t, _, hteq⟩ | ⟨t, _, hteq⟩) | ⟨t₀, ⟨ht₀, ht₀src⟩, hteq⟩) |
    ⟨t₀, ⟨ht₀, ht₀src⟩, hteq⟩
  · have : (r 0).src = some (Sum.inl t.src) := by rw [← hteq]; rfl
    rw [hrun.init] at this; cases this
  · have : (r 0).src = some (Sum.inr t.src) := by rw [← hteq]; rfl
    rw [hrun.init] at this; cases this
  · have hstep : ∀ n, ∃ t ∈ Δ₁, r (n + 1) = unionTr₁ t := by
      intro n
      induction n with
      | zero =>
        have hsrc : (r 1).src = some (Sum.inl t₀.dst) := by rw [← hrun.chain 0, ← hteq]; rfl
        rcases hrun.mem 1 with ((⟨t, ht, heq⟩ | ⟨t, _, heq⟩) | ⟨t, _, heq⟩) | ⟨t, _, heq⟩
        · exact ⟨t, ht, heq.symm⟩
        · rw [← heq] at hsrc; cases hsrc
        · rw [← heq] at hsrc; cases hsrc
        · rw [← heq] at hsrc; cases hsrc
      | succ n ih =>
        rcases ih with ⟨t', _, ht'eq⟩
        have hsrc : (r (n + 2)).src = some (Sum.inl t'.dst) := by
          rw [← hrun.chain (n + 1), ht'eq]; rfl
        rcases hrun.mem (n + 2) with ((⟨t, ht, heq⟩ | ⟨t, _, heq⟩) | ⟨t, _, heq⟩) | ⟨t, _, heq⟩
        · exact ⟨t, ht, heq.symm⟩
        · rw [← heq] at hsrc; cases hsrc
        · rw [← heq] at hsrc; cases hsrc
        · rw [← heq] at hsrc; cases hsrc
    let r₁ : ωSequence (LabeledTransition Q₁ α d₁) :=
      ⟨fun n ↦ match n with | 0 => t₀ | n + 1 => Classical.choose (hstep n)⟩
    have hr₁_eq : ∀ n, r (n + 1) = unionTr₁ (r₁ (n + 1)) :=
      fun n ↦ (Classical.choose_spec (hstep n)).2
    refine Or.inl ⟨r₁, ⟨ht₀src, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩, hteq.symm, hr₁_eq⟩
    · cases n with
      | zero =>
        have hc := hrun.chain 0; rw [← hteq, hr₁_eq 0] at hc
        exact Sum.inl.inj (Option.some.inj hc)
      | succ n =>
        have hc := hrun.chain (n + 1); rw [hr₁_eq n, hr₁_eq (n + 1)] at hc
        exact Sum.inl.inj (Option.some.inj hc)
    · cases n with
      | zero => have hs := hrun.sym 0; rw [← hteq] at hs; exact hs
      | succ n => have hs := hrun.sym (n + 1); rw [hr₁_eq n] at hs; exact hs
    · cases n with
      | zero => exact ht₀
      | succ n => exact (Classical.choose_spec (hstep n)).1
  · have hstep : ∀ n, ∃ t ∈ Δ₂, r (n + 1) = unionTr₂ t := by
      intro n
      induction n with
      | zero =>
        have hsrc : (r 1).src = some (Sum.inr t₀.dst) := by rw [← hrun.chain 0, ← hteq]; rfl
        rcases hrun.mem 1 with ((⟨t, _, heq⟩ | ⟨t, ht, heq⟩) | ⟨t, _, heq⟩) | ⟨t, _, heq⟩
        · rw [← heq] at hsrc; cases hsrc
        · exact ⟨t, ht, heq.symm⟩
        · rw [← heq] at hsrc; cases hsrc
        · rw [← heq] at hsrc; cases hsrc
      | succ n ih =>
        rcases ih with ⟨t', _, ht'eq⟩
        have hsrc : (r (n + 2)).src = some (Sum.inr t'.dst) := by
          rw [← hrun.chain (n + 1), ht'eq]; rfl
        rcases hrun.mem (n + 2) with ((⟨t, _, heq⟩ | ⟨t, ht, heq⟩) | ⟨t, _, heq⟩) | ⟨t, _, heq⟩
        · rw [← heq] at hsrc; cases hsrc
        · exact ⟨t, ht, heq.symm⟩
        · rw [← heq] at hsrc; cases hsrc
        · rw [← heq] at hsrc; cases hsrc
    let r₂ : ωSequence (LabeledTransition Q₂ α d₂) :=
      ⟨fun n ↦ match n with | 0 => t₀ | n + 1 => Classical.choose (hstep n)⟩
    have hr₂_eq : ∀ n, r (n + 1) = unionTr₂ (r₂ (n + 1)) :=
      fun n ↦ (Classical.choose_spec (hstep n)).2
    refine Or.inr ⟨r₂, ⟨ht₀src, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩, hteq.symm, hr₂_eq⟩
    · cases n with
      | zero =>
        have hc := hrun.chain 0; rw [← hteq, hr₂_eq 0] at hc
        exact Sum.inr.inj (Option.some.inj hc)
      | succ n =>
        have hc := hrun.chain (n + 1); rw [hr₂_eq n, hr₂_eq (n + 1)] at hc
        exact Sum.inr.inj (Option.some.inj hc)
    · cases n with
      | zero => have hs := hrun.sym 0; rw [← hteq] at hs; exact hs
      | succ n => have hs := hrun.sym (n + 1); rw [hr₂_eq n] at hs; exact hs
    · cases n with
      | zero => exact ht₀
      | succ n => exact (Classical.choose_spec (hstep n)).1

/-! ### Lemma 4.2 (`𝓛_{PA, Reg}^ω ⊆ 𝓛_LPBA`) and Corollary 4.1 (`𝓛_{PA, Reg}^ω ⊆ 𝓛_RPBA`) -/

/-- The empty $\omega$-language is LPBA-recognizable. -/
theorem isLLPBA_bot {α : Type*} : IsLLPBA (⊥ : ωLanguage α) := by
  rw [isLLPBA_iff]
  let A : LimitParikhAutomaton Unit α 1 := {
    init := ()
    transitions := ∅
    finite_transitions := Set.finite_empty
    accept := ∅
    target := ∅
    semilinear_target := IsSemilinearSet.empty
  }
  refine ⟨Unit, inferInstance, 1, A, ?_⟩
  apply ωLanguage.mem_ext
  intro w
  rw [LimitParikhAutomaton.mem_lpbaLanguage_iff]
  simp only [ωLanguage.notMem_bot, iff_false, not_exists, not_and]
  intro r hr _
  exact hr.mem 0

/-- LPBA-recognizable $\omega$-languages are closed under binary union (`main.tex:480`). -/
theorem isLLPBA_sup {α : Type*} {L₁ L₂ : ωLanguage α}
    (h₁ : IsLLPBA L₁) (h₂ : IsLLPBA L₂) : IsLLPBA (L₁ ⊔ L₂) := by
  classical
  rw [isLLPBA_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨Q₁, hQ₁, d₁, A₁, rfl⟩
  rcases h₂ with ⟨Q₂, hQ₂, d₂, A₂, rfl⟩
  let e₀ : Fin 2 → ℕ∞ := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → ℕ∞ := fun i ↦ if i = 1 then 1 else 0
  let C₁ : Set (Fin (d₁ + d₂ + 2) → ℕ∞) := setVecConcat (setVecConcat A₁.target {0}) {e₀}
  let C₂ : Set (Fin (d₁ + d₂ + 2) → ℕ∞) := setVecConcat (setVecConcat {0} A₂.target) {e₁}
  have hC₁ : IsSemilinearSet C₁ :=
    isSemilinearSet_setVecConcat
      (isSemilinearSet_setVecConcat A₁.semilinear_target (IsSemilinearSet.singleton 0))
      (IsSemilinearSet.singleton e₀)
  have hC₂ : IsSemilinearSet C₂ :=
    isSemilinearSet_setVecConcat
      (isSemilinearSet_setVecConcat (IsSemilinearSet.singleton 0) A₂.semilinear_target)
      (IsSemilinearSet.singleton e₁)
  let acc : Set (Option (Q₁ ⊕ Q₂)) :=
    (fun q ↦ some (Sum.inl q)) '' A₁.accept ∪ (fun q ↦ some (Sum.inr q)) '' A₂.accept
  let A : LimitParikhAutomaton (Option (Q₁ ⊕ Q₂)) α (d₁ + d₂ + 2) := {
    init := none
    transitions := unionTransitions A₁.transitions A₁.init A₂.transitions A₂.init
    finite_transitions := unionTransitions_finite A₁.finite_transitions A₂.finite_transitions
    accept := acc
    target := C₁ ∪ C₂
    semilinear_target := hC₁.union hC₂
  }
  refine ⟨Option (Q₁ ⊕ Q₂), inferInstance, d₁ + d₂ + 2, A, ?_⟩
  apply ωLanguage.mem_ext
  intro w
  rw [ωLanguage.mem_sup, LimitParikhAutomaton.mem_lpbaLanguage_iff,
    LimitParikhAutomaton.mem_lpbaLanguage_iff, LimitParikhAutomaton.mem_lpbaLanguage_iff]
  simp_rw [LimitParikhAutomaton.lpbaAccepts_iff]
  constructor
  · rintro ⟨r, hrun, hinf, hlim⟩
    rcases union_omegaRun_decomp hrun with ⟨r₁, hrun₁, h0, hs⟩ | ⟨r₂, hrun₂, h0, hs⟩
    · have hlim_eq := (union_parikh_left h0 hs).2
      rw [hlim_eq] at hlim
      have hmem₁ : limitParikhImage r₁ ∈ A₁.target := by
        rcases hlim with hC₁m | hC₂m
        · rw [fin_append_mem_setVecConcat_iff, fin_append_mem_setVecConcat_iff] at hC₁m
          exact hC₁m.1.1
        · rw [fin_append_mem_setVecConcat_iff] at hC₂m
          have h01 := congrFun hC₂m.2 0
          simp [e₁] at h01
      have hinf₁ : ∃ᶠ i in atTop, runState r₁ i ∈ A₁.accept := by
        rw [Filter.frequently_atTop] at hinf ⊢
        intro N
        rcases hinf (N + 1) with ⟨m, hm, hmacc⟩
        cases m with
        | zero => omega
        | succ n =>
          have hsrc : runState r (n + 1) = some (Sum.inl (runState r₁ (n + 1))) := by
            simp [runState_apply, hs n, unionTr₁]
          rw [hsrc] at hmacc
          rcases hmacc with ⟨q, hq, hqeq⟩ | ⟨_, _, hqeq⟩
          · exact ⟨n + 1, by omega, (Sum.inl.inj (Option.some.inj hqeq)) ▸ hq⟩
          · cases hqeq
      exact Or.inl ⟨r₁, hrun₁, hinf₁, hmem₁⟩
    · have hlim_eq := (union_parikh_right h0 hs).2
      rw [hlim_eq] at hlim
      have hmem₂ : limitParikhImage r₂ ∈ A₂.target := by
        rcases hlim with hC₁m | hC₂m
        · rw [fin_append_mem_setVecConcat_iff] at hC₁m
          have h01 := congrFun hC₁m.2 0
          simp [e₀] at h01
        · rw [fin_append_mem_setVecConcat_iff, fin_append_mem_setVecConcat_iff] at hC₂m
          exact hC₂m.1.2
      have hinf₂ : ∃ᶠ i in atTop, runState r₂ i ∈ A₂.accept := by
        rw [Filter.frequently_atTop] at hinf ⊢
        intro N
        rcases hinf (N + 1) with ⟨m, hm, hmacc⟩
        cases m with
        | zero => omega
        | succ n =>
          have hsrc : runState r (n + 1) = some (Sum.inr (runState r₂ (n + 1))) := by
            simp [runState_apply, hs n, unionTr₂]
          rw [hsrc] at hmacc
          rcases hmacc with ⟨_, _, hqeq⟩ | ⟨q, hq, hqeq⟩
          · cases hqeq
          · exact ⟨n + 1, by omega, (Sum.inr.inj (Option.some.inj hqeq)) ▸ hq⟩
      exact Or.inr ⟨r₂, hrun₂, hinf₂, hmem₂⟩
  · rintro (⟨r₁, hrun₁, hinf₁, hlim₁⟩ | ⟨r₂, hrun₂, hinf₂, hlim₂⟩)
    · let r : ωSequence (LabeledTransition (Option (Q₁ ⊕ Q₂)) α (d₁ + d₂ + 2)) :=
        ⟨fun n ↦ match n with | 0 => unionInit₁ (r₁ 0) | n + 1 => unionTr₁ (r₁ (n + 1))⟩
      have hrun : OmegaRun A.transitions none w r := by
        refine ⟨rfl, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
        · cases n with
          | zero => simp [r, unionInit₁, unionTr₁, hrun₁.chain 0]
          | succ n => simp [r, unionTr₁, hrun₁.chain (n + 1)]
        · cases n with
          | zero => exact hrun₁.sym 0
          | succ n => exact hrun₁.sym (n + 1)
        · cases n with
          | zero => exact Or.inl (Or.inr ⟨r₁ 0, ⟨hrun₁.mem 0, hrun₁.init⟩, rfl⟩)
          | succ n => exact Or.inl (Or.inl (Or.inl ⟨r₁ (n + 1), hrun₁.mem (n + 1), rfl⟩))
      refine ⟨r, hrun, ?_, ?_⟩
      · rw [Filter.frequently_atTop] at hinf₁ ⊢
        intro N
        rcases hinf₁ (N + 1) with ⟨m, hm, hmacc⟩
        cases m with
        | zero => omega
        | succ n => exact ⟨n + 1, by omega, Or.inl ⟨runState r₁ (n + 1), hmacc, rfl⟩⟩
      · rw [(union_parikh_left (r := r) (r₁ := r₁) rfl (fun _ ↦ rfl)).2]
        refine Or.inl ?_
        rw [fin_append_mem_setVecConcat_iff, fin_append_mem_setVecConcat_iff]
        exact ⟨⟨hlim₁, rfl⟩, rfl⟩
    · let r : ωSequence (LabeledTransition (Option (Q₁ ⊕ Q₂)) α (d₁ + d₂ + 2)) :=
        ⟨fun n ↦ match n with | 0 => unionInit₂ (r₂ 0) | n + 1 => unionTr₂ (r₂ (n + 1))⟩
      have hrun : OmegaRun A.transitions none w r := by
        refine ⟨rfl, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
        · cases n with
          | zero => simp [r, unionInit₂, unionTr₂, hrun₂.chain 0]
          | succ n => simp [r, unionTr₂, hrun₂.chain (n + 1)]
        · cases n with
          | zero => exact hrun₂.sym 0
          | succ n => exact hrun₂.sym (n + 1)
        · cases n with
          | zero => exact Or.inr ⟨r₂ 0, ⟨hrun₂.mem 0, hrun₂.init⟩, rfl⟩
          | succ n => exact Or.inl (Or.inl (Or.inr ⟨r₂ (n + 1), hrun₂.mem (n + 1), rfl⟩))
      refine ⟨r, hrun, ?_, ?_⟩
      · rw [Filter.frequently_atTop] at hinf₂ ⊢
        intro N
        rcases hinf₂ (N + 1) with ⟨m, hm, hmacc⟩
        cases m with
        | zero => omega
        | succ n => exact ⟨n + 1, by omega, Or.inr ⟨runState r₂ (n + 1), hmacc, rfl⟩⟩
      · rw [(union_parikh_right (r := r) (r₂ := r₂) rfl (fun _ ↦ rfl)).2]
        refine Or.inr ?_
        rw [fin_append_mem_setVecConcat_iff, fin_append_mem_setVecConcat_iff]
        exact ⟨⟨rfl, hlim₂⟩, rfl⟩

/-- The empty $\omega$-language is RPBA-recognizable. -/
theorem isLRPBA_bot {α : Type*} : IsLRPBA (⊥ : ωLanguage α) := by
  rw [isLRPBA_iff]
  let A : ParikhAutomaton Unit α 1 := {
    init := ()
    transitions := ∅
    finite_transitions := Set.finite_empty
    accept := ∅
    target := ∅
    semilinear_target := IsSemilinearSet.empty
  }
  refine ⟨Unit, inferInstance, 1, A, ?_⟩
  apply ωLanguage.mem_ext
  intro w
  rw [ParikhAutomaton.mem_rpbaLanguage_iff]
  simp only [ωLanguage.notMem_bot, iff_false, not_exists, not_and]
  intro r hr _
  exact hr.mem 0

/-- RPBA-recognizable $\omega$-languages are closed under binary union. -/
theorem isLRPBA_sup {α : Type*} {L₁ L₂ : ωLanguage α}
    (h₁ : IsLRPBA L₁) (h₂ : IsLRPBA L₂) : IsLRPBA (L₁ ⊔ L₂) := by
  classical
  rw [isLRPBA_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨Q₁, hQ₁, d₁, A₁, rfl⟩
  rcases h₂ with ⟨Q₂, hQ₂, d₂, A₂, rfl⟩
  let e₀ : Fin 2 → ℕ := fun i ↦ if i = 0 then 1 else 0
  let e₁ : Fin 2 → ℕ := fun i ↦ if i = 1 then 1 else 0
  let C₁ : Set (Fin (d₁ + d₂ + 2) → ℕ) := setVecConcat (setVecConcat A₁.target {0}) {e₀}
  let C₂ : Set (Fin (d₁ + d₂ + 2) → ℕ) := setVecConcat (setVecConcat {0} A₂.target) {e₁}
  have hC₁ : IsSemilinearSet C₁ :=
    isSemilinearSet_setVecConcat
      (isSemilinearSet_setVecConcat A₁.semilinear_target (IsSemilinearSet.singleton 0))
      (IsSemilinearSet.singleton e₀)
  have hC₂ : IsSemilinearSet C₂ :=
    isSemilinearSet_setVecConcat
      (isSemilinearSet_setVecConcat (IsSemilinearSet.singleton 0) A₂.semilinear_target)
      (IsSemilinearSet.singleton e₁)
  let acc : Set (Option (Q₁ ⊕ Q₂)) :=
    (fun q ↦ some (Sum.inl q)) '' A₁.accept ∪ (fun q ↦ some (Sum.inr q)) '' A₂.accept
  let A : ParikhAutomaton (Option (Q₁ ⊕ Q₂)) α (d₁ + d₂ + 2) := {
    init := none
    transitions := unionTransitions A₁.transitions A₁.init A₂.transitions A₂.init
    finite_transitions := unionTransitions_finite A₁.finite_transitions A₂.finite_transitions
    accept := acc
    target := C₁ ∪ C₂
    semilinear_target := hC₁.union hC₂
  }
  refine ⟨Option (Q₁ ⊕ Q₂), inferInstance, d₁ + d₂ + 2, A, ?_⟩
  apply ωLanguage.mem_ext
  intro w
  rw [ωLanguage.mem_sup, ParikhAutomaton.mem_rpbaLanguage_iff,
    ParikhAutomaton.mem_rpbaLanguage_iff, ParikhAutomaton.mem_rpbaLanguage_iff]
  simp_rw [ParikhAutomaton.rpbaAccepts_iff]
  constructor
  · rintro ⟨r, hrun, ⟨i, hipos, hiacc, hipi⟩, hinf⟩
    rcases union_omegaRun_decomp hrun with ⟨r₁, hrun₁, h0, hs⟩ | ⟨r₂, hrun₂, h0, hs⟩
    · have hpi := (union_parikh_left h0 hs).1 i hipos
      rw [hpi] at hipi
      have hipi₁ : parikhImage (r₁.extract 0 i) ∈ A₁.target := by
        rcases hipi with hC₁m | hC₂m
        · rw [unionVec₁, fin_append_mem_setVecConcat_iff, fin_append_mem_setVecConcat_iff] at hC₁m
          exact hC₁m.1.1
        · rw [unionVec₁, fin_append_mem_setVecConcat_iff] at hC₂m
          have h01 := congrFun hC₂m.2 0
          simp [e₁] at h01
      have hiacc₁ : runState r₁ i ∈ A₁.accept := by
        cases i with
        | zero => omega
        | succ n =>
          have hsrc : runState r (n + 1) = some (Sum.inl (runState r₁ (n + 1))) := by
            simp [runState_apply, hs n, unionTr₁]
          rw [hsrc] at hiacc
          rcases hiacc with ⟨q, hq, hqeq⟩ | ⟨_, _, hqeq⟩
          · exact (Sum.inl.inj (Option.some.inj hqeq)) ▸ hq
          · cases hqeq
      have hinf₁ : ∃ᶠ j in atTop, runState r₁ j ∈ A₁.accept := by
        rw [Filter.frequently_atTop] at hinf ⊢
        intro N
        rcases hinf (N + 1) with ⟨m, hm, hmacc⟩
        cases m with
        | zero => omega
        | succ n =>
          have hsrc : runState r (n + 1) = some (Sum.inl (runState r₁ (n + 1))) := by
            simp [runState_apply, hs n, unionTr₁]
          rw [hsrc] at hmacc
          rcases hmacc with ⟨q, hq, hqeq⟩ | ⟨_, _, hqeq⟩
          · exact ⟨n + 1, by omega, (Sum.inl.inj (Option.some.inj hqeq)) ▸ hq⟩
          · cases hqeq
      exact Or.inl ⟨r₁, hrun₁, ⟨i, hipos, hiacc₁, hipi₁⟩, hinf₁⟩
    · have hpi := (union_parikh_right h0 hs).1 i hipos
      rw [hpi] at hipi
      have hipi₂ : parikhImage (r₂.extract 0 i) ∈ A₂.target := by
        rcases hipi with hC₁m | hC₂m
        · rw [unionVec₂, fin_append_mem_setVecConcat_iff] at hC₁m
          have h01 := congrFun hC₁m.2 0
          simp [e₀] at h01
        · rw [unionVec₂, fin_append_mem_setVecConcat_iff, fin_append_mem_setVecConcat_iff] at hC₂m
          exact hC₂m.1.2
      have hiacc₂ : runState r₂ i ∈ A₂.accept := by
        cases i with
        | zero => omega
        | succ n =>
          have hsrc : runState r (n + 1) = some (Sum.inr (runState r₂ (n + 1))) := by
            simp [runState_apply, hs n, unionTr₂]
          rw [hsrc] at hiacc
          rcases hiacc with ⟨_, _, hqeq⟩ | ⟨q, hq, hqeq⟩
          · cases hqeq
          · exact (Sum.inr.inj (Option.some.inj hqeq)) ▸ hq
      have hinf₂ : ∃ᶠ j in atTop, runState r₂ j ∈ A₂.accept := by
        rw [Filter.frequently_atTop] at hinf ⊢
        intro N
        rcases hinf (N + 1) with ⟨m, hm, hmacc⟩
        cases m with
        | zero => omega
        | succ n =>
          have hsrc : runState r (n + 1) = some (Sum.inr (runState r₂ (n + 1))) := by
            simp [runState_apply, hs n, unionTr₂]
          rw [hsrc] at hmacc
          rcases hmacc with ⟨_, _, hqeq⟩ | ⟨q, hq, hqeq⟩
          · cases hqeq
          · exact ⟨n + 1, by omega, (Sum.inr.inj (Option.some.inj hqeq)) ▸ hq⟩
      exact Or.inr ⟨r₂, hrun₂, ⟨i, hipos, hiacc₂, hipi₂⟩, hinf₂⟩
  · rintro (⟨r₁, hrun₁, ⟨i, hipos, hiacc₁, hipi₁⟩, hinf₁⟩ |
      ⟨r₂, hrun₂, ⟨i, hipos, hiacc₂, hipi₂⟩, hinf₂⟩)
    · let r : ωSequence (LabeledTransition (Option (Q₁ ⊕ Q₂)) α (d₁ + d₂ + 2)) :=
        ⟨fun n ↦ match n with | 0 => unionInit₁ (r₁ 0) | n + 1 => unionTr₁ (r₁ (n + 1))⟩
      have hrun : OmegaRun A.transitions none w r := by
        refine ⟨rfl, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
        · cases n with
          | zero => simp [r, unionInit₁, unionTr₁, hrun₁.chain 0]
          | succ n => simp [r, unionTr₁, hrun₁.chain (n + 1)]
        · cases n with
          | zero => exact hrun₁.sym 0
          | succ n => exact hrun₁.sym (n + 1)
        · cases n with
          | zero => exact Or.inl (Or.inr ⟨r₁ 0, ⟨hrun₁.mem 0, hrun₁.init⟩, rfl⟩)
          | succ n => exact Or.inl (Or.inl (Or.inl ⟨r₁ (n + 1), hrun₁.mem (n + 1), rfl⟩))
      refine ⟨r, hrun, ⟨i, hipos, ?_, ?_⟩, ?_⟩
      · cases i with
        | zero => omega
        | succ n => exact Or.inl ⟨runState r₁ (n + 1), hiacc₁, rfl⟩
      · rw [(union_parikh_left (r := r) (r₁ := r₁) rfl (fun _ ↦ rfl)).1 i hipos]
        refine Or.inl ?_
        rw [unionVec₁, fin_append_mem_setVecConcat_iff, fin_append_mem_setVecConcat_iff]
        exact ⟨⟨hipi₁, rfl⟩, rfl⟩
      · rw [Filter.frequently_atTop] at hinf₁ ⊢
        intro N
        rcases hinf₁ (N + 1) with ⟨m, hm, hmacc⟩
        cases m with
        | zero => omega
        | succ n => exact ⟨n + 1, by omega, Or.inl ⟨runState r₁ (n + 1), hmacc, rfl⟩⟩
    · let r : ωSequence (LabeledTransition (Option (Q₁ ⊕ Q₂)) α (d₁ + d₂ + 2)) :=
        ⟨fun n ↦ match n with | 0 => unionInit₂ (r₂ 0) | n + 1 => unionTr₂ (r₂ (n + 1))⟩
      have hrun : OmegaRun A.transitions none w r := by
        refine ⟨rfl, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
        · cases n with
          | zero => simp [r, unionInit₂, unionTr₂, hrun₂.chain 0]
          | succ n => simp [r, unionTr₂, hrun₂.chain (n + 1)]
        · cases n with
          | zero => exact hrun₂.sym 0
          | succ n => exact hrun₂.sym (n + 1)
        · cases n with
          | zero => exact Or.inr ⟨r₂ 0, ⟨hrun₂.mem 0, hrun₂.init⟩, rfl⟩
          | succ n => exact Or.inl (Or.inl (Or.inr ⟨r₂ (n + 1), hrun₂.mem (n + 1), rfl⟩))
      refine ⟨r, hrun, ⟨i, hipos, ?_, ?_⟩, ?_⟩
      · cases i with
        | zero => omega
        | succ n => exact Or.inr ⟨runState r₂ (n + 1), hiacc₂, rfl⟩
      · rw [(union_parikh_right (r := r) (r₂ := r₂) rfl (fun _ ↦ rfl)).1 i hipos]
        refine Or.inr ?_
        rw [unionVec₂, fin_append_mem_setVecConcat_iff, fin_append_mem_setVecConcat_iff]
        exact ⟨⟨rfl, hipi₂⟩, rfl⟩
      · rw [Filter.frequently_atTop] at hinf₂ ⊢
        intro N
        rcases hinf₂ (N + 1) with ⟨m, hm, hmacc⟩
        cases m with
        | zero => omega
        | succ n => exact ⟨n + 1, by omega, Or.inr ⟨runState r₂ (n + 1), hmacc, rfl⟩⟩

/-- Concatenation of a Parikh-recognizable language and an $\omega$-regular language is
simultaneously LPBA- and RPBA-recognizable via the exact same underlying transition system
(`main.tex:483-501`). -/
private theorem exists_pa_concat_buchi {α : Type*} [Finite α]
    {U : Language α} {W : ωLanguage α}
    (hU : IsParikhRecognizable U) (hW : W.IsRegular) :
    ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : ParikhAutomaton Q α d),
      A.rpbaLanguage = U * W ∧
      ({ init := A.init
         transitions := A.transitions
         finite_transitions := A.finite_transitions
         accept := A.accept
         target := vecNatCastHom d '' A.target
         semilinear_target := isSemilinearSet_vecNatCast_image A.semilinear_target } :
        LimitParikhAutomaton Q α d).lpbaLanguage = U * W := by
  classical
  rw [isParikhRecognizable_iff] at hU
  rcases hU with ⟨Q₁, hQ₁, d, A₁, rfl⟩
  rcases hW with ⟨Q₂, hQ₂, na, rfl⟩
  let lift₁ (t : LabeledTransition Q₁ α d) : LabeledTransition (Q₁ ⊕ Q₂) α d :=
    ⟨Sum.inl t.src, t.sym, t.vec, Sum.inl t.dst⟩
  let transitions : Set (LabeledTransition (Q₁ ⊕ Q₂) α d) :=
    (lift₁ '' A₁.transitions) ∪
      { t | t.vec = 0 ∧
        match t.src, t.dst with
        | Sum.inr p, Sum.inr q => na.Tr p t.sym q
        | Sum.inl f, Sum.inr q => f ∈ A₁.accept ∧ ∃ s ∈ na.start, na.Tr s t.sym q
        | _, _ => False }
  have hfin : transitions.Finite := by
    have : Finite ((Q₁ ⊕ Q₂) × α × (Q₁ ⊕ Q₂)) := inferInstance
    let f : (Q₁ ⊕ Q₂) × α × (Q₁ ⊕ Q₂) → LabeledTransition (Q₁ ⊕ Q₂) α d :=
      fun x ↦ ⟨x.1, x.2.1, 0, x.2.2⟩
    refine (A₁.finite_transitions.image lift₁).union ((Set.finite_range f).subset ?_)
    rintro ⟨p, a, v, q⟩ ⟨rfl, _⟩
    exact ⟨(p, a, q), rfl⟩
  let A : ParikhAutomaton (Q₁ ⊕ Q₂) α d := {
    init := Sum.inl A₁.init
    transitions := transitions
    finite_transitions := hfin
    accept := Sum.inr '' na.accept
    target := A₁.target
    semilinear_target := A₁.semilinear_target
  }
  let L_A : LimitParikhAutomaton (Q₁ ⊕ Q₂) α d := {
    init := A.init
    transitions := A.transitions
    finite_transitions := A.finite_transitions
    accept := A.accept
    target := vecNatCastHom d '' A.target
    semilinear_target := isSemilinearSet_vecNatCast_image A.semilinear_target
  }
  have hlift_run : ∀ {p q : Q₁} {u : List α} {trs : List (LabeledTransition Q₁ α d)},
      FinRunFrom A₁.transitions p q u trs →
      FinRunFrom transitions (Sum.inl p) (Sum.inl q) u (trs.map lift₁) := by
    intro p q u trs h
    induction h with
    | nil p => exact FinRunFrom.nil _
    | cons hmem _ ih => exact FinRunFrom.cons (Or.inl ⟨_, hmem, rfl⟩) ih
  have hpi_lift : ∀ trs : List (LabeledTransition Q₁ α d),
      parikhImage (trs.map lift₁) = parikhImage trs := fun trs ↦
    parikhImage_map_hom trs Sum.inl (AddMonoidHom.id _)
  have hsplit : ∀ {w : ωSequence α} {r : ωSequence (LabeledTransition (Q₁ ⊕ Q₂) α d)},
      OmegaRun transitions (Sum.inl A₁.init) w r →
      (∃ᶠ i in atTop, runState r i ∈ Sum.inr '' na.accept) →
      ∃ (j : ℕ) (f : Q₁) (trs₁ : List (LabeledTransition Q₁ α d)) (ss : ωSequence Q₂),
        FinRunFrom A₁.transitions A₁.init f (w.extract 0 j) trs₁ ∧
        f ∈ A₁.accept ∧
        r.extract 0 j = trs₁.map lift₁ ∧
        (∀ i ≥ j, (r i).vec = 0) ∧
        (∀ i ≤ j, ∃ q₁, runState r i = Sum.inl q₁) ∧
        na.Run (w.drop j) ss ∧
        (∃ᶠ k in atTop, ss k ∈ na.accept) := by
    intro w r hrun hinf
    have hex_inr : ∃ k, ∃ q₂, runState r k = Sum.inr q₂ := by
      rcases (Filter.frequently_atTop.mp hinf) 0 with ⟨k, _, q₂, _, hkq⟩
      exact ⟨k, q₂, hkq.symm⟩
    let k₀ := Nat.find hex_inr
    have hk₀_spec : ∃ q₂, runState r k₀ = Sum.inr q₂ := Nat.find_spec hex_inr
    have hk₀_pos : 0 < k₀ := by
      by_contra h0
      have hk0 : k₀ = 0 := by omega
      rcases hk₀_spec with ⟨q₂, hq₂⟩
      rw [hk0, hrun.runState_zero] at hq₂
      cases hq₂
    let j := k₀ - 1
    have hj_succ : j + 1 = k₀ := by omega
    have hpre_inl : ∀ i ≤ j, ∃ q₁, runState r i = Sum.inl q₁ := by
      intro i hi
      cases hst : runState r i with
      | inl q₁ => exact ⟨q₁, rfl⟩
      | inr q₂ => exact (Nat.find_min hex_inr (show i < k₀ by omega) ⟨q₂, hst⟩).elim
    have hpre_lift : ∀ i < j, ∃ t ∈ A₁.transitions, r i = lift₁ t := by
      intro i hi
      rcases hpre_inl (i + 1) (by omega) with ⟨q₁, hq₁⟩
      have hdst : (r i).dst = Sum.inl q₁ := (hrun.chain i).trans hq₁
      rcases hrun.mem i with ⟨t, ht, hteq⟩ | ⟨_, hmatch⟩
      · exact ⟨t, ht, hteq.symm⟩
      · cases hsrc : (r i).src <;> rw [hsrc, hdst] at hmatch <;> exact hmatch.elim
    have hj_mem : ∃ f q₂ s, runState r j = Sum.inl f ∧ (r j).dst = Sum.inr q₂ ∧
        (r j).vec = 0 ∧ f ∈ A₁.accept ∧ s ∈ na.start ∧ na.Tr s (w j) q₂ := by
      rcases hpre_inl j le_rfl with ⟨f, hf⟩
      rcases hk₀_spec with ⟨q₂, hq₂⟩
      have hdst : (r j).dst = Sum.inr q₂ := by rw [hrun.chain j, hj_succ]; exact hq₂
      rcases hrun.mem j with ⟨t, _, hteq⟩ | ⟨hv0, hmatch⟩
      · rw [← hteq] at hdst; cases hdst
      · have hsrc : (r j).src = Sum.inl f := hf
        rw [hsrc, hdst] at hmatch
        rcases hmatch with ⟨hfacc, s, hs, htr⟩
        rw [hrun.sym j] at htr
        exact ⟨f, q₂, s, hf, hdst, hv0, hfacc, hs, htr⟩
    rcases hj_mem with ⟨f, q₂, s₀, hfj, hdstj, hvj0, hfacc, hs₀, htrs₀⟩
    have hpost_inr : ∀ m, ∃ q, (r (j + m)).dst = Sum.inr q ∧ (r (j + m)).vec = 0 := by
      intro m
      induction m with
      | zero => exact ⟨q₂, by simpa using hdstj, by simpa using hvj0⟩
      | succ m ih =>
        rcases ih with ⟨q', hq', _⟩
        have hsrc : (r (j + (m + 1))).src = Sum.inr q' := by
          rw [← Nat.add_assoc, ← hrun.chain (j + m)]
          exact hq'
        rcases hrun.mem (j + (m + 1)) with ⟨t, _, hteq⟩ | ⟨hv0, hmatch⟩
        · rw [← hteq] at hsrc; cases hsrc
        · cases hdst : (r (j + (m + 1))).dst with
          | inl _ => rw [hsrc, hdst] at hmatch; exact hmatch.elim
          | inr q'' => exact ⟨q'', rfl, hv0⟩
    have hvec0 : ∀ i ≥ j, (r i).vec = 0 := by
      intro i hi
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
      rcases hpost_inr m with ⟨_, _, hv⟩
      exact hv
    have hfin_pre : ∀ m ≤ j, ∀ p, runState r m = Sum.inl p →
        ∃ trs₁, FinRunFrom A₁.transitions p f (w.extract m j) trs₁ ∧
          r.extract m j = trs₁.map lift₁ := by
      intro m hmj
      obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le hmj
      induction d' generalizing m with
      | zero =>
        intro p hp
        have hmj' : m = j := by omega
        subst hmj'
        have hpf : p = f := Sum.inl.inj (hp.symm.trans hfj)
        subst hpf
        exact ⟨[], by simpa [extract_eq_nil] using FinRunFrom.nil p, by simp [extract_eq_nil]⟩
      | succ d' ih =>
        intro p hp
        have hlt : m < j := by omega
        rcases hpre_lift m hlt with ⟨t, ht, hteq⟩
        have htsrc : t.src = p := by
          have : (r m).src = Sum.inl t.src := by rw [hteq]
          exact Sum.inl.inj (this.symm.trans hp)
        have htsym : t.sym = w m := by
          have := hrun.sym m; rw [hteq] at this; exact this
        have hnext : runState r (m + 1) = Sum.inl t.dst := by
          rw [runState_apply, ← hrun.chain m, hteq]
        rcases ih (m + 1) (by omega) (by omega) t.dst hnext with ⟨trs₁, htrs₁, hmap⟩
        have hw_ext : w.extract m j = w m :: w.extract (m + 1) j := by
          refine List.ext_getElem (by simp [length_extract]; omega) fun i hi₁ hi₂ ↦ ?_
          rw [get_extract (by simpa [length_extract] using hi₁)]
          cases i with
          | zero => simp
          | succ i =>
            simp only [List.getElem_cons_succ]
            rw [get_extract (by simp [length_extract] at hi₂ ⊢; omega)]
            congr 1; omega
        have hr_ext : r.extract m j = r m :: r.extract (m + 1) j := by
          refine List.ext_getElem (by simp [length_extract]; omega) fun i hi₁ hi₂ ↦ ?_
          rw [get_extract (by simpa [length_extract] using hi₁)]
          cases i with
          | zero => simp
          | succ i =>
            simp only [List.getElem_cons_succ]
            rw [get_extract (by simp [length_extract] at hi₂ ⊢; omega)]
            congr 1; omega
        have ht' : LabeledTransition.mk p (w m) t.vec t.dst ∈ A₁.transitions := by
          have : LabeledTransition.mk p (w m) t.vec t.dst = t := by
            ext <;> simp [htsrc, htsym]
          rw [this]; exact ht
        refine ⟨⟨p, w m, t.vec, t.dst⟩ :: trs₁, ?_, ?_⟩
        · rw [hw_ext]; exact FinRunFrom.cons ht' htrs₁
        · rw [hr_ext, List.map_cons, hmap, hteq]
          congr 1; ext <;> simp [lift₁, htsrc, htsym]
    rcases hfin_pre 0 (Nat.zero_le j) A₁.init hrun.runState_zero with ⟨trs₁, htrs₁, hmap⟩
    let ss : ωSequence Q₂ := ⟨fun n ↦ match n with
      | 0 => s₀
      | m + 1 => Classical.choose (hpost_inr m)⟩
    have hss_succ : ∀ m, (r (j + m)).dst = Sum.inr (ss (m + 1)) :=
      fun m ↦ (Classical.choose_spec (hpost_inr m)).1
    have hnarun : na.Run (w.drop j) ss := by
      refine ⟨hs₀, fun n ↦ ?_⟩
      cases n with
      | zero =>
        have h1 : ss 1 = q₂ := Sum.inr.inj ((hss_succ 0).symm.trans (by simpa using hdstj))
        change na.Tr s₀ ((w.drop j) 0) (ss 1)
        rw [h1]
        simpa [ωSequence.drop] using htrs₀
      | succ m =>
        have hsrc : (r (j + (m + 1))).src = Sum.inr (ss (m + 1)) := by
          rw [← Nat.add_assoc, ← hrun.chain (j + m), hss_succ m]
        have hdst : (r (j + (m + 1))).dst = Sum.inr (ss (m + 2)) := hss_succ (m + 1)
        rcases hrun.mem (j + (m + 1)) with ⟨t, _, hteq⟩ | ⟨_, hmatch⟩
        · rw [← hteq] at hsrc; cases hsrc
        · rw [hsrc, hdst, hrun.sym (j + (m + 1))] at hmatch
          have hsym_eq : (w.drop j) (m + 1) = w (j + (m + 1)) := by
            simp [ωSequence.drop, Nat.add_comm]
          rw [hsym_eq]
          exact hmatch
    have hnainf : ∃ᶠ k in atTop, ss k ∈ na.accept := by
      rw [Filter.frequently_atTop] at hinf ⊢
      intro N
      rcases hinf (j + N + 1) with ⟨i, hi, q, hq, hqeq⟩
      have hsub : i = j + (i - j - 1) + 1 := by omega
      have hdst : (r (j + (i - j - 1))).dst = Sum.inr q := by
        rw [hrun.chain, ← hsub]
        exact hqeq.symm
      rw [hss_succ (i - j - 1)] at hdst
      have hq' : ss (i - j - 1 + 1) = q := Sum.inr.inj hdst
      exact ⟨i - j - 1 + 1, by omega, hq'.symm ▸ hq⟩
    exact ⟨j, f, trs₁, ss, htrs₁, hfacc, hmap, hvec0, hpre_inl, hnarun, hnainf⟩
  have hbuild : ∀ {u : List α} {β : ωSequence α} {f : Q₁}
      {trs₁ : List (LabeledTransition Q₁ α d)} {ss : ωSequence Q₂},
      FinRunFrom A₁.transitions A₁.init f u trs₁ → f ∈ A₁.accept →
      na.Run β ss → (∃ᶠ k in atTop, ss k ∈ na.accept) →
      ∃ r, OmegaRun transitions (Sum.inl A₁.init) (u ++ω β) r ∧
        (∃ᶠ i in atTop, runState r i ∈ Sum.inr '' na.accept) ∧
        (∀ i ≥ trs₁.length, parikhImage (r.extract 0 i) = parikhImage trs₁) ∧
        (limitParikhImage r = vecNatCastHom d (parikhImage trs₁)) ∧
        (∃ i, 0 < i ∧ runState r i ∈ Sum.inr '' na.accept ∧
          parikhImage (r.extract 0 i) = parikhImage trs₁) := by
    intro u β f trs₁ ss htrs₁ hfacc hnarun hnainf
    have hfinLift : FinRunFrom transitions (Sum.inl A₁.init) (Sum.inl f) u (trs₁.map lift₁) :=
      hlift_run htrs₁
    let rTail : ωSequence (LabeledTransition (Q₁ ⊕ Q₂) α d) :=
      ⟨fun n ↦ match n with
        | 0 => ⟨Sum.inl f, β 0, 0, Sum.inr (ss 1)⟩
        | n + 1 => ⟨Sum.inr (ss (n + 1)), β (n + 1), 0, Sum.inr (ss (n + 2))⟩⟩
    have hrTail : OmegaRun transitions (Sum.inl f) β rTail := by
      refine ⟨rfl, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
      · cases n <;> rfl
      · cases n <;> rfl
      · cases n with
        | zero => exact Or.inr ⟨rfl, hfacc, ss 0, hnarun.start, hnarun.trans 0⟩
        | succ n => exact Or.inr ⟨rfl, hnarun.trans (n + 1)⟩
    let r := (trs₁.map lift₁) ++ω rTail
    have hr : OmegaRun transitions (Sum.inl A₁.init) (u ++ω β) r :=
      hfinLift.prepend_omegaRun hrTail
    have hlen : (trs₁.map lift₁).length = trs₁.length := List.length_map _
    have hvecTail : ∀ n, (rTail n).vec = 0 := by intro n; cases n <;> rfl
    have hvec0 : ∀ i ≥ trs₁.length, (r i).vec = 0 := by
      intro i hi
      have hget : r i = rTail (i - trs₁.length) := by
        simpa [r, hlen] using get_append_of_le (trs₁.map lift₁) rTail (by simpa [hlen] using hi)
      rw [hget]
      exact hvecTail _
    have hpi_ge : ∀ i ≥ trs₁.length, parikhImage (r.extract 0 i) = parikhImage trs₁ := by
      intro i hi
      rw [show r.extract 0 i = (trs₁.map lift₁) ++ rTail.extract 0 (i - trs₁.length) by
        rw [extract_append_zero_right (by simpa [hlen] using hi), hlen]]
      rw [parikhImage_append, hpi_lift trs₁]
      have hzero : parikhImage (rTail.extract 0 (i - trs₁.length)) = 0 := by
        ext j
        rw [parikhImage_apply]
        apply List.sum_eq_zero
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨t, ht, rfl⟩
        rw [List.mem_iff_getElem] at ht
        rcases ht with ⟨m, hm, rfl⟩
        have hlt : m < i - trs₁.length - 0 := by simpa [length_extract] using hm
        rw [get_extract hlt, Nat.zero_add, hvecTail]
        rfl
      rw [hzero, add_zero]
    have hlim : limitParikhImage r = vecNatCastHom d (parikhImage trs₁) := by
      ext j
      rw [limitParikhImage_eq_natCast_of_forall_zero r j trs₁.length
        (fun n hn ↦ by rw [hvec0 n hn]; rfl), hpi_ge trs₁.length le_rfl, vecNatCastHom_apply]
    have hinf' : ∃ᶠ i in atTop, runState r i ∈ Sum.inr '' na.accept := by
      rw [Filter.frequently_atTop] at hnainf ⊢
      intro N
      rcases hnainf (N + 1) with ⟨k, hk, hkacc⟩
      cases k with
      | zero => omega
      | succ m =>
        refine ⟨trs₁.length + (m + 1), by omega, ss (m + 1), hkacc, ?_⟩
        have hget : r (trs₁.length + (m + 1)) = rTail (m + 1) := by
          have := get_append_of_le (trs₁.map lift₁) rTail (i := trs₁.length + (m + 1))
            (by rw [hlen]; omega)
          simpa [r, hlen] using this
        rw [runState_apply, hget]
        rfl
    rcases (Filter.frequently_atTop.mp hinf') (trs₁.length + 1) with ⟨i, hi, hiacc⟩
    exact ⟨r, hr, hinf', hpi_ge, hlim, ⟨i, by omega, hiacc, hpi_ge i (by omega)⟩⟩
  refine ⟨Q₁ ⊕ Q₂, inferInstance, d, A, ?_, ?_⟩
  · apply ωLanguage.mem_ext
    intro w
    rw [ParikhAutomaton.mem_rpbaLanguage_iff]
    simp_rw [ParikhAutomaton.rpbaAccepts_iff]
    rw [ωLanguage.hmul_def, ωLanguage.mem_def]
    constructor
    · rintro ⟨r, hrun, ⟨i, _, hiacc, hipi⟩, hinf⟩
      rcases hsplit hrun hinf with ⟨j, f, trs₁, ss, htrs₁, hfacc, hmap, hvec0, hpre, hnarun, hnainf⟩
      have hij : j < i := by
        by_contra hle
        rcases hpre i (by omega) with ⟨q₁, hq₁⟩
        rcases hiacc with ⟨q₂, _, hq₂⟩
        rw [hq₁] at hq₂; cases hq₂
      have hpi_eq : parikhImage (r.extract 0 i) = parikhImage trs₁ := by
        rw [parikhImage_extract_split r (Nat.zero_le j) (le_of_lt hij), hmap, hpi_lift trs₁]
        have hzero : parikhImage (r.extract j i) = 0 := by
          ext c
          rw [parikhImage_apply]
          apply List.sum_eq_zero
          intro x hx
          rw [List.mem_map] at hx
          rcases hx with ⟨t, ht, rfl⟩
          rw [List.mem_iff_getElem] at ht
          rcases ht with ⟨m, hm, rfl⟩
          have hlt : m < i - j := by simpa [length_extract] using hm
          rw [get_extract hlt, hvec0 (j + m) (Nat.le_add_right j m)]
          rfl
        rw [hzero, add_zero]
      rw [hpi_eq] at hipi
      refine ⟨w.extract 0 j, (ParikhAutomaton.mem_language_iff A₁ _).mpr ⟨f, trs₁, htrs₁, hfacc,
        hipi⟩, w.drop j, ⟨ss, hnarun, hnainf⟩, ωSequence.append_extract_drop⟩
    · rintro ⟨u, hu, β, ⟨ss, hnarun, hnainf⟩, rfl⟩
      change u ∈ A₁.language at hu
      rw [ParikhAutomaton.mem_language_iff] at hu
      rcases hu with ⟨f, trs₁, htrs₁, hfacc, hpi⟩
      rcases hbuild htrs₁ hfacc hnarun hnainf with
        ⟨r, hrun, hinf', _, _, ⟨i, hipos, hiacc, hipi⟩⟩
      exact ⟨r, hrun, ⟨i, hipos, hiacc, hipi ▸ hpi⟩, hinf'⟩
  · apply ωLanguage.mem_ext
    intro w
    rw [LimitParikhAutomaton.mem_lpbaLanguage_iff]
    simp_rw [LimitParikhAutomaton.lpbaAccepts_iff]
    rw [ωLanguage.hmul_def, ωLanguage.mem_def]
    constructor
    · rintro ⟨r, hrun, hinf, hlim⟩
      rcases hsplit hrun hinf with ⟨j, f, trs₁, ss, htrs₁, hfacc, hmap, hvec0, _, hnarun, hnainf⟩
      have hlim_eq : limitParikhImage r = vecNatCastHom d (parikhImage trs₁) := by
        ext c
        rw [limitParikhImage_eq_natCast_of_forall_zero r c j (fun n hn ↦ by rw [hvec0 n hn]; rfl),
          hmap, hpi_lift trs₁, vecNatCastHom_apply]
      rw [hlim_eq] at hlim
      rcases hlim with ⟨v, hv, hveq⟩
      have hv_eq : v = parikhImage trs₁ := by
        ext c
        have hc := congrFun hveq c
        rw [vecNatCastHom_apply, vecNatCastHom_apply] at hc
        exact Nat.cast_injective hc
      refine ⟨w.extract 0 j, (ParikhAutomaton.mem_language_iff A₁ _).mpr
        ⟨f, trs₁, htrs₁, hfacc, hv_eq ▸ hv⟩, w.drop j, ⟨ss, hnarun, hnainf⟩,
        ωSequence.append_extract_drop⟩
    · rintro ⟨u, hu, β, ⟨ss, hnarun, hnainf⟩, rfl⟩
      change u ∈ A₁.language at hu
      rw [ParikhAutomaton.mem_language_iff] at hu
      rcases hu with ⟨f, trs₁, htrs₁, hfacc, hpi⟩
      rcases hbuild htrs₁ hfacc hnarun hnainf with ⟨r, hrun, hinf', _, hlim, _⟩
      exact ⟨r, hrun, hinf', hlim ▸ ⟨parikhImage trs₁, hpi, rfl⟩⟩

/-- **Lemma 4.2** (`main.tex:476-496`): if `L ∈ 𝓛_{PA, Reg}^ω`, then `L` is LPBA-recognizable. -/
theorem isLLPBA_of_isLPAReg {α : Type*} [Finite α] [Inhabited α] {L : ωLanguage α}
    (hL : IsLPAReg L) : IsLLPBA L := by
  rw [isLPAReg_iff, isBuchiForm_iff] at hL
  rcases hL with ⟨n, U, V, hUV, rfl⟩
  induction n with
  | zero =>
    have heq : (⨆ i : Fin 0, U i * (V i)^ω) = ⊥ := by
      apply ωLanguage.mem_ext; intro w; simp
    rw [heq]
    exact isLLPBA_bot
  | succ n ih =>
    have heq : (⨆ i : Fin (n + 1), U i * (V i)^ω) =
        (U 0 * (V 0)^ω) ⊔ (⨆ i : Fin n, U i.succ * (V i.succ)^ω) := by
      apply ωLanguage.mem_ext
      intro w
      rw [ωLanguage.mem_sup, ωLanguage.mem_iSup, ωLanguage.mem_iSup, Fin.exists_fin_succ]
    rw [heq]
    refine isLLPBA_sup ?_ (ih (fun i ↦ U i.succ) (fun i ↦ V i.succ) (fun i ↦ hUV i.succ))
    rcases exists_pa_concat_buchi (hUV 0).1 (Cslib.ωLanguage.IsRegular.omegaPow (hUV 0).2) with
      ⟨Q, hQ, d, A, _, hLPBA⟩
    exact (isLLPBA_iff _).mpr ⟨Q, hQ, d, _, hLPBA⟩

/-- **Corollary 4.1** (`main.tex:499-501`): if `L ∈ 𝓛_{PA, Reg}^ω`, then `L` is
RPBA-recognizable. -/
theorem isLRPBA_of_isLPAReg {α : Type*} [Finite α] [Inhabited α] {L : ωLanguage α}
    (hL : IsLPAReg L) : IsLRPBA L := by
  rw [isLPAReg_iff, isBuchiForm_iff] at hL
  rcases hL with ⟨n, U, V, hUV, rfl⟩
  induction n with
  | zero =>
    have heq : (⨆ i : Fin 0, U i * (V i)^ω) = ⊥ := by
      apply ωLanguage.mem_ext; intro w; simp
    rw [heq]
    exact isLRPBA_bot
  | succ n ih =>
    have heq : (⨆ i : Fin (n + 1), U i * (V i)^ω) =
        (U 0 * (V 0)^ω) ⊔ (⨆ i : Fin n, U i.succ * (V i.succ)^ω) := by
      apply ωLanguage.mem_ext
      intro w
      rw [ωLanguage.mem_sup, ωLanguage.mem_iSup, ωLanguage.mem_iSup, Fin.exists_fin_succ]
    rw [heq]
    refine isLRPBA_sup ?_ (ih (fun i ↦ U i.succ) (fun i ↦ V i.succ) (fun i ↦ hUV i.succ))
    rcases exists_pa_concat_buchi (hUV 0).1 (Cslib.ωLanguage.IsRegular.omegaPow (hUV 0).2) with
      ⟨Q, hQ, d, A, hRPBA, _⟩
    exact (isLRPBA_iff _).mpr ⟨Q, hQ, d, A, hRPBA⟩

/-! ### Lemma 4.4 (`𝓛_LPBA ⊆ 𝓛_{PA, Reg}^ω`) and Lemma 4.5 (`𝓛_RPBA ⊆ 𝓛_{PA, Reg}^ω`) -/

/-- **Lemma 4.4** (`main.tex:526-561`): every LPBA-recognizable $\omega$-language belongs to
`𝓛_{PA, Reg}^ω`. -/
theorem isLPAReg_of_isLLPBA {α : Type*} [Finite α] [Inhabited α] {L : ωLanguage α}
    (hL : IsLLPBA L) : IsLPAReg L := by
  classical
  rw [isLLPBA_iff] at hL
  rcases hL with ⟨Q, hQfin, d, A, rfl⟩
  let I := Finset (Fin d) × { q // q ∈ A.accept }
  have hIfin : Finite I := inferInstance
  let PAof (p : I) : ParikhAutomaton Q α d := {
    init := A.init
    transitions := A.transitions
    finite_transitions := A.finite_transitions
    accept := {p.2.1}
    target := replaceInfEq A.target (p.1 : Set (Fin d))
    semilinear_target := isSemilinearSet_replaceInfEq A.semilinear_target _
  }
  let ΔD (D : Finset (Fin d)) : Set (LabeledTransition Q α d) :=
    { t ∈ A.transitions | ∀ i ∉ D, t.vec i = 0 }
  have hΔD_fin : ∀ D, (ΔD D).Finite := fun D ↦ A.finite_transitions.subset (Set.sep_subset _ _)
  let nD (D : Finset (Fin d)) : ℕ := Nat.card { t // t ∈ ΔD D }
  let eD (D : Finset (Fin d)) : { t // t ∈ ΔD D } ≃ Fin (nD D) :=
    @Finite.equivFin _ (hΔD_fin D).to_subtype
  let GBAof (p : I) : GeneralizedBuchiAutomaton (Option (Fin (nD p.1))) α := {
    init := none
    transitions := { e | match e.src, e.dst with
      | none, some idx => ((eD p.1).symm idx).1.src = p.2.1 ∧ ((eD p.1).symm idx).1.sym = e.sym
      | some i₁, some i₂ =>
          ((eD p.1).symm i₁).1.dst = ((eD p.1).symm i₂).1.src ∧
            ((eD p.1).symm i₂).1.sym = e.sym
      | _, none => False }
    acceptSets := insert { x | ∃ idx, x = some idx ∧ ((eD p.1).symm idx).1.dst ∈ A.accept }
      ((fun i : Fin d ↦ { x | ∃ idx, x = some idx ∧ ((eD p.1).symm idx).1.vec i ≠ 0 }) ''
        (p.1 : Set (Fin d)))
  }
  have hU : ∀ p : I, IsParikhRecognizable (PAof p).language := fun p ↦
    (isParikhRecognizable_iff _).mpr ⟨Q, hQfin, d, PAof p, rfl⟩
  have hW : ∀ p : I, (GBAof p).language.IsRegular := by
    intro p
    rw [← isGBARecognizable_iff_isRegular, isGBARecognizable_iff]
    exact ⟨Option (Fin (nD p.1)), inferInstance, GBAof p,
      (p.1.finite_toSet.image _).insert _, rfl⟩
  have heq : A.lpbaLanguage = ⨆ p : I, (PAof p).language * (GBAof p).language := by
    apply ωLanguage.mem_ext
    intro w
    rw [LimitParikhAutomaton.mem_lpbaLanguage_iff, ωLanguage.mem_iSup]
    simp_rw [LimitParikhAutomaton.lpbaAccepts_iff, ωLanguage.hmul_def, ωLanguage.mem_def]
    constructor
    · rintro ⟨r, hrun, hinf, hlim⟩
      let D : Finset (Fin d) := Finset.univ.filter (fun i ↦ limitParikhImage r i = ⊤)
      have hfin_ev : ∀ i, i ∉ D → ∃ N, ∀ n ≥ N, (r n).vec i = 0 := by
        intro i hi
        have hne : limitParikhImage r i ≠ ⊤ := by
          intro htop
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, htop⟩)
        exact Filter.eventually_atTop.mp ((limitParikhImage_ne_top_iff r i).mp hne)
      let N₀ : ℕ := Finset.univ.sup fun i : Fin d ↦
        if hi : i ∈ D then 0 else Classical.choose (hfin_ev i hi)
      have hN₀ : ∀ i ∉ D, ∀ n ≥ N₀, (r n).vec i = 0 := by
        intro i hi n hn
        have hle : Classical.choose (hfin_ev i hi) ≤ N₀ := by
          have h := Finset.le_sup (f := fun i : Fin d ↦
            if hi : i ∈ D then 0 else Classical.choose (hfin_ev i hi)) (Finset.mem_univ i)
          simpa [hi] using h
        exact Classical.choose_spec (hfin_ev i hi) n (le_trans hle hn)
      rcases (Filter.frequently_atTop.mp hinf) N₀ with ⟨ℓ, hℓN₀, hℓacc⟩
      let p : I := (D, ⟨runState r ℓ, hℓacc⟩)
      refine ⟨p, w.extract 0 ℓ, ?_, w.drop ℓ, ?_, ωSequence.append_extract_drop⟩
      · change w.extract 0 ℓ ∈ (PAof p).language
        rw [ParikhAutomaton.mem_language_iff]
        refine ⟨runState r ℓ, r.extract 0 ℓ, ?_, rfl, ?_⟩
        · have h := hrun.extract_finRunFrom (Nat.zero_le ℓ)
          rwa [hrun.runState_zero] at h
        · rw [mem_replaceInfEq_iff]
          refine ⟨limitParikhImage r, hlim, fun i ↦ by simp [p, D], fun i hiD ↦ ?_⟩
          have hiD' : i ∉ D := hiD
          exact (limitParikhImage_eq_natCast_of_forall_zero r i ℓ
            (fun n hn ↦ hN₀ i hiD' n (le_trans hℓN₀ hn))).symm
      · change w.drop ℓ ∈ (GBAof p).language
        rw [GeneralizedBuchiAutomaton.mem_language_iff]
        have hdrop_mem : ∀ n, r (n + ℓ) ∈ ΔD D := fun n ↦
          ⟨hrun.mem (n + ℓ), fun i hiD ↦ hN₀ i hiD (n + ℓ) (by omega)⟩
        let idxOf : ℕ → Fin (nD D) := fun n ↦ eD D ⟨r (n + ℓ), hdrop_mem n⟩
        let r' : ωSequence (Transition (Option (Fin (nD D))) α) :=
          ⟨fun n ↦ match n with
            | 0 => ⟨none, w ℓ, some (idxOf 0)⟩
            | n + 1 => ⟨some (idxOf n), w (n + 1 + ℓ), some (idxOf (n + 1))⟩⟩
        have hr' : UnlabeledOmegaRun (GBAof p).transitions none (w.drop ℓ) r' := by
          refine ⟨rfl, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
          · cases n <;> rfl
          · cases n <;> simp [r', ωSequence.drop, Nat.add_comm]
          · cases n with
            | zero =>
              change ((eD D).symm (idxOf 0)).1.src = runState r ℓ ∧
                ((eD D).symm (idxOf 0)).1.sym = w ℓ
              simp [idxOf, runState_apply, hrun.sym ℓ]
            | succ n =>
              change ((eD D).symm (idxOf n)).1.dst = ((eD D).symm (idxOf (n + 1))).1.src ∧
                ((eD D).symm (idxOf (n + 1))).1.sym = w (n + 1 + ℓ)
              simp only [idxOf, Equiv.symm_apply_apply]
              refine ⟨?_, hrun.sym (n + 1 + ℓ)⟩
              have hc := hrun.chain (n + ℓ)
              rwa [Nat.add_right_comm] at hc
        refine ⟨r', hr', ?_⟩
        rintro F (rfl | ⟨i, hiD, rfl⟩)
        · rw [Filter.frequently_atTop] at hinf ⊢
          intro N
          rcases hinf (N + ℓ + 1) with ⟨k, hk, hkacc⟩
          refine ⟨k - ℓ - 1, by omega, idxOf (k - ℓ - 1), ?_, ?_⟩
          · cases k - ℓ - 1 <;> simp [r']
          · change ((eD D).symm (idxOf (k - ℓ - 1))).1.dst ∈ A.accept
            simp only [idxOf, Equiv.symm_apply_apply]
            have hk' : k - ℓ - 1 + ℓ + 1 = k := by omega
            rw [hrun.chain, hk']
            exact hkacc
        · have htop : limitParikhImage r i = ⊤ := (Finset.mem_filter.mp hiD).2
          have hfreq := (limitParikhImage_eq_top_iff r i).mp htop
          rw [Filter.frequently_atTop] at hfreq ⊢
          intro N
          rcases hfreq (N + ℓ) with ⟨k, hk, hknz⟩
          refine ⟨k - ℓ, by omega, idxOf (k - ℓ), ?_, ?_⟩
          · cases k - ℓ <;> simp [r']
          · change ((eD D).symm (idxOf (k - ℓ))).1.vec i ≠ 0
            simp only [idxOf, Equiv.symm_apply_apply]
            simpa [Nat.sub_add_cancel (show ℓ ≤ k by omega)] using hknz
    · rintro ⟨⟨D, ⟨f, hfacc⟩⟩, u, hu, β, hβ, rfl⟩
      change u ∈ (PAof (D, ⟨f, hfacc⟩)).language at hu
      rw [ParikhAutomaton.mem_language_iff] at hu
      rcases hu with ⟨q, trs₁, htrs₁, hqf, hpi₁⟩
      have hqf' : q = f := hqf
      rw [hqf'] at htrs₁
      rw [mem_replaceInfEq_iff] at hpi₁
      rcases hpi₁ with ⟨v, hvC, hvInf, hvFin⟩
      change β ∈ (GBAof (D, ⟨f, hfacc⟩)).language at hβ
      rw [GeneralizedBuchiAutomaton.mem_language_iff] at hβ
      rcases hβ with ⟨r', hr', hinf'⟩
      have hmem_none : ∀ n idx, (r' n).src = none → (r' n).dst = some idx →
          ((eD D).symm idx).1.src = f ∧ ((eD D).symm idx).1.sym = (r' n).sym := by
        intro n idx hs hd
        have hm := hr'.mem n
        simpa [GBAof, hs, hd] using hm
      have hmem_some : ∀ n i₁ i₂, (r' n).src = some i₁ → (r' n).dst = some i₂ →
          ((eD D).symm i₁).1.dst = ((eD D).symm i₂).1.src ∧
            ((eD D).symm i₂).1.sym = (r' n).sym := by
        intro n i₁ i₂ hs hd
        have hm := hr'.mem n
        simpa [GBAof, hs, hd] using hm
      have hsome : ∀ n, ∃ idx : Fin (nD D), (r' n).dst = some idx := by
        intro n
        have hm := hr'.mem n
        cases hsrc : (r' n).src <;> cases hdst : (r' n).dst
        · simp [GBAof, hsrc, hdst] at hm
        · exact ⟨_, rfl⟩
        · simp [GBAof, hsrc, hdst] at hm
        · exact ⟨_, rfl⟩
      let idxOf : ℕ → Fin (nD D) := fun n ↦ Classical.choose (hsome n)
      have hdst_eq : ∀ n, (r' n).dst = some (idxOf n) := fun n ↦ Classical.choose_spec (hsome n)
      let rTail : ωSequence (LabeledTransition Q α d) :=
        ⟨fun n ↦ ((eD D).symm (idxOf n)).1⟩
      have hrTail : OmegaRun A.transitions f β rTail := by
        refine ⟨?_, ?_, ?_, fun n ↦ ((eD D).symm (idxOf n)).2.1⟩
        · exact (hmem_none 0 (idxOf 0) hr'.init (hdst_eq 0)).1
        · intro n
          have hsrc : (r' (n + 1)).src = some (idxOf n) := (hr'.chain n).symm.trans (hdst_eq n)
          exact (hmem_some (n + 1) (idxOf n) (idxOf (n + 1)) hsrc (hdst_eq (n + 1))).1
        · intro n
          cases n with
          | zero =>
            rw [← hr'.sym 0]
            exact (hmem_none 0 (idxOf 0) hr'.init (hdst_eq 0)).2
          | succ n =>
            have hsrc : (r' (n + 1)).src = some (idxOf n) := (hr'.chain n).symm.trans (hdst_eq n)
            rw [← hr'.sym (n + 1)]
            exact (hmem_some (n + 1) (idxOf n) (idxOf (n + 1)) hsrc (hdst_eq (n + 1))).2
      let r := trs₁ ++ω rTail
      have hr : OmegaRun A.transitions A.init (u ++ω β) r :=
        htrs₁.prepend_omegaRun hrTail
      have hlim_eq : limitParikhImage r = v := by
        ext i
        rw [limitParikhImage_append]
        by_cases hi : i ∈ D
        · have hfreq := hinf' { x | ∃ idx, x = some idx ∧ ((eD D).symm idx).1.vec i ≠ 0 }
            (Or.inr ⟨i, hi, rfl⟩)
          have htop_tail : limitParikhImage rTail i = ⊤ := by
            rw [limitParikhImage_eq_top_iff]
            refine hfreq.mono fun n hn ↦ ?_
            rcases hn with ⟨idx, hidx, hidxnz⟩
            rw [hdst_eq n] at hidx
            have heq : idx = idxOf n := (Option.some.inj hidx).symm
            change ((eD D).symm (idxOf n)).1.vec i ≠ 0
            rw [← heq]
            exact hidxnz
          rw [htop_tail, add_top, (hvInf i).mpr hi]
        · have hz : ∀ n ≥ 0, (rTail n).vec i = 0 := fun n _ ↦
            ((eD D).symm (idxOf n)).2.2 i hi
          rw [limitParikhImage_eq_natCast_of_forall_zero rTail i 0 hz, extract_eq_nil,
            parikhImage_nil, Pi.zero_apply, Nat.cast_zero, add_zero]
          exact hvFin i hi
      have hinf_acc : ∃ᶠ k in atTop, runState r k ∈ A.accept := by
        have hfreq := hinf' { x | ∃ idx, x = some idx ∧ ((eD D).symm idx).1.dst ∈ A.accept }
          (Or.inl rfl)
        rw [Filter.frequently_atTop] at hfreq ⊢
        intro N
        rcases hfreq N with ⟨n, hn, idx, hidx, hidxacc⟩
        rw [hdst_eq n] at hidx
        have heq : idx = idxOf n := (Option.some.inj hidx).symm
        have hdst_acc : (rTail n).dst ∈ A.accept := by
          change ((eD D).symm (idxOf n)).1.dst ∈ A.accept
          rw [← heq]
          exact hidxacc
        refine ⟨trs₁.length + (n + 1), by omega, ?_⟩
        have hget : r (trs₁.length + (n + 1)) = rTail (n + 1) := by
          simp [r]
        rw [runState_apply, hget, ← hrTail.chain n]
        exact hdst_acc
      exact ⟨r, hr, hinf_acc, hlim_eq.symm ▸ hvC⟩
  rw [heq]
  exact isLPAReg_of_pa_omegaRegular hU hW

/-- **Lemma 4.5** (`main.tex:564-583`): every RPBA-recognizable $\omega$-language belongs to
`𝓛_{PA, Reg}^ω`. -/
theorem isLPAReg_of_isLRPBA {α : Type*} [Finite α] [Inhabited α] {L : ωLanguage α}
    (hL : IsLRPBA L) : IsLPAReg L := by
  classical
  rw [isLRPBA_iff] at hL
  rcases hL with ⟨Q, hQfin, d, A, rfl⟩
  let I := { q // q ∈ A.accept }
  have hIfin : Finite I := inferInstance
  let PAof (f : I) : ParikhAutomaton Q α d := {
    init := A.init
    transitions := A.transitions
    finite_transitions := A.finite_transitions
    accept := {f.1}
    target := A.target
    semilinear_target := A.semilinear_target
  }
  let BAof (f : I) : NA.Buchi Q α := {
    Tr p a q := ∃ v, ⟨p, a, v, q⟩ ∈ A.transitions
    start := {f.1}
    accept := A.accept
  }
  have hU : ∀ f : I, IsParikhRecognizable ((PAof f).language - 1) := fun f ↦
    isParikhRecognizable_sdiff_one ((isParikhRecognizable_iff _).mpr ⟨Q, hQfin, d, PAof f, rfl⟩)
  have hW : ∀ f : I, (ωAcceptor.language (BAof f)).IsRegular := fun f ↦
    ⟨Q, hQfin, BAof f, rfl⟩
  have heq : A.rpbaLanguage =
      ⨆ f : I, ((PAof f).language - 1) * ωAcceptor.language (BAof f) := by
    apply ωLanguage.mem_ext
    intro w
    rw [ParikhAutomaton.mem_rpbaLanguage_iff, ωLanguage.mem_iSup]
    simp_rw [ParikhAutomaton.rpbaAccepts_iff, ωLanguage.hmul_def, ωLanguage.mem_def]
    constructor
    · rintro ⟨r, hrun, ⟨k, hkpos, hkacc, hkpi⟩, hinf⟩
      let f : I := ⟨runState r k, hkacc⟩
      refine ⟨f, w.extract 0 k, ?_, w.drop k, ?_, ωSequence.append_extract_drop⟩
      · refine ⟨(ParikhAutomaton.mem_language_iff (PAof f) _).mpr ⟨f.1, r.extract 0 k, ?_, rfl,
          hkpi⟩, ?_⟩
        · have h := hrun.extract_finRunFrom (Nat.zero_le k)
          rwa [hrun.runState_zero] at h
        · intro hemp
          have hlen := congrArg List.length hemp
          simp [length_extract] at hlen
          omega
      · let ss : ωSequence Q := ⟨fun n ↦ runState r (n + k)⟩
        refine ⟨ss, ⟨by simp [ss, f, BAof], fun n ↦ ?_⟩, ?_⟩
        · refine ⟨(r (n + k)).vec, ?_⟩
          have hEq : LabeledTransition.mk (ss n) ((w.drop k) n) (r (n + k)).vec (ss (n + 1)) =
              r (n + k) := by
            ext
            · rfl
            · exact (hrun.sym (n + k)).symm
            · rfl
            · change runState r (n + 1 + k) = (r (n + k)).dst
              rw [Nat.add_right_comm]
              exact (hrun.chain (n + k)).symm
          rw [hEq]
          exact hrun.mem (n + k)
        · rw [Filter.frequently_atTop] at hinf ⊢
          intro N
          rcases hinf (N + k) with ⟨j, hj, hjacc⟩
          refine ⟨j - k, by omega, ?_⟩
          simpa [ss, Nat.sub_add_cancel (show k ≤ j by omega)] using hjacc
    · rintro ⟨f, u, ⟨hu, hune⟩, β, ⟨ss, hnarun, hnainf⟩, rfl⟩
      change u ∈ (PAof f).language at hu
      rw [ParikhAutomaton.mem_language_iff] at hu
      rcases hu with ⟨q, trs₁, htrs₁, hqf, hpi₁⟩
      have hqf' : q = f.1 := hqf
      subst hqf'
      let rTail : ωSequence (LabeledTransition Q α d) :=
        ⟨fun n ↦ ⟨ss n, β n, Classical.choose (hnarun.trans n), ss (n + 1)⟩⟩
      have hrTail : OmegaRun A.transitions f.1 β rTail :=
        ⟨hnarun.start, fun _ ↦ rfl, fun _ ↦ rfl, fun n ↦ Classical.choose_spec (hnarun.trans n)⟩
      let r := trs₁ ++ω rTail
      have hr : OmegaRun A.transitions A.init (u ++ω β) r := htrs₁.prepend_omegaRun hrTail
      have hlen_pos : 0 < trs₁.length := by
        rw [htrs₁.length_eq]
        exact List.length_pos_of_ne_nil hune
      have hhit : 0 < trs₁.length ∧ runState r trs₁.length ∈ A.accept ∧
          parikhImage (r.extract 0 trs₁.length) ∈ A.target := by
        refine ⟨hlen_pos, ?_, ?_⟩
        · have hget : r trs₁.length = rTail 0 := by
            simp [r]
          rw [runState_apply, hget, hrTail.init]
          exact f.2
        · have hext : r.extract 0 trs₁.length = trs₁ := by
            rw [extract_append_zero_right le_rfl, Nat.sub_self, extract_eq_nil, List.append_nil]
          rw [hext]
          exact hpi₁
      have hinf_acc : ∃ᶠ j in atTop, runState r j ∈ A.accept := by
        rw [Filter.frequently_atTop] at hnainf ⊢
        intro N
        rcases hnainf N with ⟨n, hn, hnacc⟩
        refine ⟨trs₁.length + n, by omega, ?_⟩
        have hget : r (trs₁.length + n) = rTail n := by
          simp [r]
        rw [runState_apply, hget]
        exact hnacc
      exact ⟨r, hr, ⟨trs₁.length, hhit⟩, hinf_acc⟩
  rw [heq]
  exact isLPAReg_of_pa_omegaRegular hU hW

/-! ### Theorem 4.1 (`thm:LimitEqualsReach`) -/

/-- **Theorem 4.1** (`thm:LimitEqualsReach`, `main.tex:440-448`), part 1:
`L ∈ 𝓛_{PA, Reg}^ω` iff `L` is LPBA-recognizable. -/
theorem isLPAReg_iff_isLLPBA {α : Type*} [Finite α] [Inhabited α] (L : ωLanguage α) :
    IsLPAReg L ↔ IsLLPBA L :=
  ⟨isLLPBA_of_isLPAReg, isLPAReg_of_isLLPBA⟩

/-- **Theorem 4.1** (`thm:LimitEqualsReach`, `main.tex:440-448`), part 2:
`L ∈ 𝓛_{PA, Reg}^ω` iff `L` is RPBA-recognizable. -/
theorem isLPAReg_iff_isLRPBA {α : Type*} [Finite α] [Inhabited α] (L : ωLanguage α) :
    IsLPAReg L ↔ IsLRPBA L :=
  ⟨isLRPBA_of_isLPAReg, isLPAReg_of_isLRPBA⟩

/-- **Theorem 4.1** (`thm:LimitEqualsReach`, `main.tex:440-448`):
For all $\omega$-languages `L ⊆ Σ^ω` over a finite nonempty alphabet,
`L ∈ 𝓛_{PA, Reg}^ω ↔ L ∈ 𝓛_LPBA ↔ L ∈ 𝓛_RPBA`. -/
theorem limit_equals_reach {α : Type*} [Finite α] [Inhabited α] (L : ωLanguage α) :
    (IsLPAReg L ↔ IsLLPBA L) ∧ (IsLLPBA L ↔ IsLRPBA L) :=
  ⟨isLPAReg_iff_isLLPBA L,
   (isLPAReg_iff_isLLPBA L).symm.trans (isLPAReg_iff_isLRPBA L)⟩

end Papers.arxiv_2302_04087
