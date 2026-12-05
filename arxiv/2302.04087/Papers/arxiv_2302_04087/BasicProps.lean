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

public import Cslib.Computability.Languages.RegularLanguage
public import Papers.arxiv_2302_04087.Defs

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-!
# Vector Concatenation, Büchi's Theorem, PA Closures, and Pumping Helpers

This module develops the foundational toolkit used across Sections 2–6 of
`arXiv:2302.04087`:
- Semi-linear set closure under vector concatenation (`setVecConcat`), pointwise `ℕ → ℕ∞`
  coercion, and diagonal sets;
- **Theorem 2.1 (Büchi)** (`thm:buechi`, `main.tex:231-234`) via `Cslib.ωLanguage.IsRegular`;
- Closure of Parikh-recognizable languages under regularity embedding, empty language,
  empty-word removal (`L - 1`), union (`L₁ + L₂`), right concatenation with regular languages
  (`U * V`), and the `𝓛_{PA, Reg}^ω` reduction for `⋃_i U_i · W_i` (`W_i` $\omega$-regular);
- Every $\omega$-regular language is RPBA-recognizable (`isLRPBA_of_isOmegaRegular`);
- Cycle-repeating and cycle-insertion pumping helpers (`repeatCycle`, `insertCycle`,
  `alternatingBlocks`, `exists_cycle_in_window`).
-/

public section

namespace Papers.arxiv_2302_04087

open Filter Set Cslib Cslib.ωSequence Cslib.ωLanguage Cslib.Automata
open scoped Pointwise

/-! ### Vector concatenation and semi-linear set helpers -/

/-- Left injection `u ↦ Fin.append u 0` as an additive monoid homomorphism. -/
def vecLeftHom (M : Type*) [AddCommMonoid M] (c d : ℕ) :
    (Fin c → M) →+ (Fin (c + d) → M) where
  toFun u := Fin.append u (0 : Fin d → M)
  map_zero' := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [Fin.append_left, Fin.append_right]
  map_add' u₁ u₂ := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [Fin.append_left, Fin.append_right]

/-- Right injection `v ↦ Fin.append 0 v` as an additive monoid homomorphism. -/
def vecRightHom (M : Type*) [AddCommMonoid M] (c d : ℕ) :
    (Fin d → M) →+ (Fin (c + d) → M) where
  toFun v := Fin.append (0 : Fin c → M) v
  map_zero' := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [Fin.append_left, Fin.append_right]
  map_add' v₁ v₂ := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [Fin.append_left, Fin.append_right]

theorem vecLeftHom_add_vecRightHom {M : Type*} [AddCommMonoid M] {c d : ℕ}
    (u : Fin c → M) (v : Fin d → M) :
    vecLeftHom M c d u + vecRightHom M c d v = Fin.append u v := by
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
    simp [vecLeftHom, vecRightHom, Fin.append_left, Fin.append_right]

theorem fin_append_add {M : Type*} [AddCommMonoid M] {c d : ℕ}
    (u₁ u₂ : Fin c → M) (v₁ v₂ : Fin d → M) :
    Fin.append u₁ v₁ + Fin.append u₂ v₂ = Fin.append (u₁ + u₂) (v₁ + v₂) := by
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
    simp [Fin.append_left, Fin.append_right]

theorem fin_append_zero {M : Type*} [AddCommMonoid M] {c d : ℕ} :
    Fin.append (0 : Fin c → M) (0 : Fin d → M) = 0 := by
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;>
    simp [Fin.append_left, Fin.append_right]

/-- Concatenation `C · D = { u · v | u ∈ C, v ∈ D }` of two vector sets (Section 2.3). -/
def setVecConcat {M : Type*} {c d : ℕ}
    (C : Set (Fin c → M)) (D : Set (Fin d → M)) : Set (Fin (c + d) → M) :=
  { w | ∃ u ∈ C, ∃ v ∈ D, w = Fin.append u v }

theorem mem_setVecConcat_iff {M : Type*} {c d : ℕ}
    {C : Set (Fin c → M)} {D : Set (Fin d → M)} {w : Fin (c + d) → M} :
    w ∈ setVecConcat C D ↔ ∃ u ∈ C, ∃ v ∈ D, w = Fin.append u v :=
  Iff.rfl

theorem fin_append_mem_setVecConcat_iff {M : Type*} {c d : ℕ}
    {C : Set (Fin c → M)} {D : Set (Fin d → M)} {u : Fin c → M} {v : Fin d → M} :
    Fin.append u v ∈ setVecConcat C D ↔ u ∈ C ∧ v ∈ D := by
  constructor
  · rintro ⟨u', hu', v', hv', heq⟩
    have hu : u = u' := by
      ext j
      have h := congrFun heq (Fin.castAdd d j)
      simpa [Fin.append_left] using h
    have hv : v = v' := by
      ext j
      have h := congrFun heq (Fin.natAdd c j)
      simpa [Fin.append_right] using h
    exact ⟨hu ▸ hu', hv ▸ hv'⟩
  · rintro ⟨hu, hv⟩
    exact ⟨u, hu, v, hv, rfl⟩

theorem isSemilinearSet_setVecConcat {M : Type*} [AddCommMonoid M] {c d : ℕ}
    {C : Set (Fin c → M)} {D : Set (Fin d → M)}
    (hC : IsSemilinearSet C) (hD : IsSemilinearSet D) :
    IsSemilinearSet (setVecConcat C D) := by
  have heq : setVecConcat C D = (vecLeftHom M c d '' C) + (vecRightHom M c d '' D) := by
    ext w
    constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      exact ⟨vecLeftHom M c d u, ⟨u, hu, rfl⟩, vecRightHom M c d v, ⟨v, hv, rfl⟩,
        vecLeftHom_add_vecRightHom u v⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨u, hu, v, hv, vecLeftHom_add_vecRightHom u v⟩
  rw [heq]
  exact (hC.image (vecLeftHom M c d)).add (hD.image (vecRightHom M c d))

/-- Pointwise coercion `(ℕ^d) →+ ((ℕ∞)^d)`. -/
def vecNatCastHom (d : ℕ) : (Fin d → ℕ) →+ (Fin d → ℕ∞) where
  toFun v j := (v j : ℕ∞)
  map_zero' := by ext j; simp
  map_add' u v := by ext j; simp

theorem vecNatCastHom_apply (d : ℕ) (v : Fin d → ℕ) (j : Fin d) :
    vecNatCastHom d v j = (v j : ℕ∞) := by
  rfl

theorem isSemilinearSet_vecNatCast_image {d : ℕ} {C : Set (Fin d → ℕ)}
    (hC : IsSemilinearSet C) :
    IsSemilinearSet (vecNatCastHom d '' C) :=
  hC.image (vecNatCastHom d)

/-- The diagonal set `{(n, n) | n ∈ ℕ} ⊆ ℕ²` is semi-linear. -/
theorem isSemilinearSet_diag_nat :
    IsSemilinearSet ({ v : Fin 2 → ℕ | v 0 = v 1 }) := by
  have heq : ({ v : Fin 2 → ℕ | v 0 = v 1 }) =
      (AddSubmonoid.closure ({(fun _ : Fin 2 ↦ (1 : ℕ))} : Set (Fin 2 → ℕ)) :
        Set (Fin 2 → ℕ)) := by
    ext v
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, AddSubmonoid.mem_closure_singleton]
    constructor
    · intro h
      refine ⟨v 0, ?_⟩
      ext i
      fin_cases i
      · simp
      · simp [h]
    · rintro ⟨n, rfl⟩
      simp
  rw [heq]
  exact IsSemilinearSet.closure_of_finite (Set.finite_singleton _)

/-- The positive diagonal set `{(n, n) | n ≥ 1} ⊆ ℕ²` is semi-linear. -/
theorem isSemilinearSet_diag_pos_nat :
    IsSemilinearSet ({ v : Fin 2 → ℕ | 1 ≤ v 0 ∧ v 0 = v 1 }) := by
  have heq : ({ v : Fin 2 → ℕ | 1 ≤ v 0 ∧ v 0 = v 1 }) =
      (fun _ : Fin 2 ↦ (1 : ℕ)) +ᵥ ({ v : Fin 2 → ℕ | v 0 = v 1 }) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨h1, h01⟩
      refine ⟨fun _ ↦ v 0 - 1, rfl, ?_⟩
      ext i
      fin_cases i <;> simp <;> omega
    · rintro ⟨u, hu, rfl⟩
      simp [hu]
  rw [heq]
  exact isSemilinearSet_diag_nat.vadd (fun _ ↦ 1)

theorem parikhImage_map_hom {Q₁ Q₂ α : Type*} {d₁ d₂ : ℕ}
    (trs : List (LabeledTransition Q₁ α d₁)) (fQ : Q₁ → Q₂)
    (fV : (Fin d₁ → ℕ) →+ (Fin d₂ → ℕ)) :
    parikhImage (trs.map fun t ↦ ⟨fQ t.src, t.sym, fV t.vec, fQ t.dst⟩) =
      fV (parikhImage trs) := by
  induction trs with
  | nil => simp
  | cons t ts ih => simp [ih, map_add]

theorem parikhImage_fin_append_left {Q α : Type*} {c d : ℕ}
    (trs : List (LabeledTransition Q α (c + d))) :
    (fun j : Fin c ↦ parikhImage trs (Fin.castAdd d j)) =
      (trs.map fun t j ↦ t.vec (Fin.castAdd d j)).sum := by
  induction trs with
  | nil => ext j; simp
  | cons t ts ih =>
    ext j
    have h := congrFun ih j
    simpa [parikhImage_cons, Pi.add_apply] using congrArg (t.vec (Fin.castAdd d j) + ·) h

theorem parikhImage_fin_append_right {Q α : Type*} {c d : ℕ}
    (trs : List (LabeledTransition Q α (c + d))) :
    (fun j : Fin d ↦ parikhImage trs (Fin.natAdd c j)) =
      (trs.map fun t j ↦ t.vec (Fin.natAdd c j)).sum := by
  induction trs with
  | nil => ext j; simp
  | cons t ts ih =>
    ext j
    have h := congrFun ih j
    simpa [parikhImage_cons, Pi.add_apply] using congrArg (t.vec (Fin.natAdd c j) + ·) h

/-! ### Theorem 2.1 (Büchi's Theorem) and basic regular/PA bridges -/

/-- **Theorem 2.1 (Büchi)** (`thm:buechi`, `main.tex:231-234`): an $\omega$-language
`L ⊆ Σ^ω` is $\omega$-regular iff there exist `n ≥ 1` and regular languages
`U₁, V₁, ..., Uₙ, Vₙ ⊆ Σ*` such that `L = U₁ V₁^ω ∪ ... ∪ Uₙ Vₙ^ω`. -/
theorem buechi_theorem {α : Type*} [Inhabited α] (L : ωLanguage α) :
    L.IsRegular ↔
      ∃ (n : ℕ), 1 ≤ n ∧ ∃ U V : Fin n → Language α,
        (∀ i, (U i).IsRegular ∧ (V i).IsRegular) ∧ L = ⨆ i, U i * (V i)^ω := by
  rw [Cslib.ωLanguage.IsRegular.eq_fin_iSup_hmul_omegaPow]
  constructor
  · rintro ⟨n, U, V, hreg, rfl⟩
    cases n with
    | zero =>
      refine ⟨1, le_rfl, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ ⟨Language.IsRegular.zero,
        Language.IsRegular.zero⟩, ?_⟩
      apply ωLanguage.mem_ext
      intro w
      rw [ωLanguage.mem_iSup, ωLanguage.mem_iSup]
      simp only [IsEmpty.exists_iff, false_iff, not_exists]
      intro _ hw
      rw [ωLanguage.hmul_def, ωLanguage.mem_def] at hw
      rcases hw with ⟨_, hu, _, _, _⟩
      exact hu
    | succ n =>
      exact ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), U, V, hreg, rfl⟩
  · rintro ⟨n, _, U, V, hreg, rfl⟩
    exact ⟨n, U, V, hreg, rfl⟩

/-- `𝓛_{Reg, Reg}^ω` coincides with the class of $\omega$-regular languages. -/
theorem isLRegReg_iff_isRegular {α : Type*} [Inhabited α] (L : ωLanguage α) :
    IsLRegReg L ↔ L.IsRegular := by
  rw [isLRegReg_iff, isBuchiForm_iff, Cslib.ωLanguage.IsRegular.eq_fin_iSup_hmul_omegaPow]

/-- Every regular language over a finite alphabet is Parikh-recognizable. -/
theorem isParikhRecognizable_of_isRegular {α : Type*} [Finite α] {L : Language α}
    (hL : L.IsRegular) : IsParikhRecognizable L := by
  rw [isParikhRecognizable_iff]
  rw [Cslib.Language.IsRegular.iff_dfa] at hL
  rcases hL with ⟨Q, hQfin, ⟨⟨flts, q₀⟩, acc⟩, rfl⟩
  let transitions : Set (LabeledTransition Q α 1) :=
    { t | t.vec = 0 ∧ t.dst = flts.tr t.src t.sym }
  have hfin : transitions.Finite := by
    let f : Q × α → LabeledTransition Q α 1 := fun p ↦ ⟨p.1, p.2, 0, flts.tr p.1 p.2⟩
    refine (Set.finite_range f).subset ?_
    rintro ⟨p, a, v, q⟩ ⟨hv, hq⟩
    dsimp only at hv hq
    subst hv; subst hq
    exact ⟨(p, a), rfl⟩
  let A : ParikhAutomaton Q α 1 := {
    init := q₀
    transitions := transitions
    finite_transitions := hfin
    accept := acc
    target := {0}
    semilinear_target := IsSemilinearSet.singleton 0
  }
  refine ⟨Q, hQfin, 1, A, ?_⟩
  ext w
  rw [ParikhAutomaton.mem_language_iff]
  change (∃ q trs, FinRunFrom transitions q₀ q w trs ∧ q ∈ acc ∧ parikhImage trs = 0) ↔
    flts.mtr q₀ w ∈ acc
  have hrun : ∀ (p : Q) (u : List α),
      (∃ trs, FinRunFrom transitions p (flts.mtr p u) u trs ∧ parikhImage trs = 0) ∧
      (∀ q trs, FinRunFrom transitions p q u trs → q = flts.mtr p u ∧ parikhImage trs = 0) := by
    intro p u
    induction u generalizing p with
    | nil =>
      refine ⟨⟨[], FinRunFrom.nil p, rfl⟩, fun q trs h ↦ ?_⟩
      cases h
      exact ⟨rfl, rfl⟩
    | cons a u ih =>
      rcases ih (flts.tr p a) with ⟨⟨trs, htrs, hsum⟩, huniq⟩
      constructor
      · refine ⟨⟨p, a, 0, flts.tr p a⟩ :: trs, FinRunFrom.cons ⟨rfl, rfl⟩ htrs, ?_⟩
        simp [hsum]
      · intro q trs' h
        cases h with
        | cons hmem hrest =>
          rcases hmem with ⟨hv, hq⟩
          dsimp only at hv hq
          subst hv; subst hq
          rcases huniq q _ hrest with ⟨rfl, hsum'⟩
          exact ⟨rfl, by simp [hsum']⟩
  constructor
  · rintro ⟨q, trs, htrs, hq, _⟩
    rcases (hrun q₀ w).2 q trs htrs with ⟨rfl, _⟩
    exact hq
  · intro hacc
    rcases (hrun q₀ w).1 with ⟨trs, htrs, hsum⟩
    exact ⟨flts.mtr q₀ w, trs, htrs, hacc, hsum⟩

/-- The empty language is Parikh-recognizable. -/
theorem isParikhRecognizable_zero {α : Type*} :
    IsParikhRecognizable (0 : Language α) := by
  rw [isParikhRecognizable_iff]
  let A : ParikhAutomaton Unit α 1 := {
    init := ()
    transitions := ∅
    finite_transitions := Set.finite_empty
    accept := ∅
    target := ∅
    semilinear_target := IsSemilinearSet.empty
  }
  refine ⟨Unit, inferInstance, 1, A, ?_⟩
  ext w
  rw [ParikhAutomaton.mem_language_iff]
  simp [A]

/-- Removing the empty word from a Parikh-recognizable language yields a Parikh-recognizable
language. -/
theorem isParikhRecognizable_sdiff_one {α : Type*} {L : Language α}
    (hL : IsParikhRecognizable L) : IsParikhRecognizable (L - 1) := by
  rw [isParikhRecognizable_iff] at hL ⊢
  rcases hL with ⟨Q, hQfin, d, A, rfl⟩
  let embed : LabeledTransition Q α d → LabeledTransition (Option Q) α d :=
    fun t ↦ ⟨some t.src, t.sym, t.vec, some t.dst⟩
  let startEdge : LabeledTransition Q α d → LabeledTransition (Option Q) α d :=
    fun t ↦ ⟨none, t.sym, t.vec, some t.dst⟩
  let transitions' : Set (LabeledTransition (Option Q) α d) :=
    (embed '' A.transitions) ∪
      (startEdge '' { t ∈ A.transitions | t.src = A.init })
  have hfin' : transitions'.Finite :=
    (A.finite_transitions.image embed).union
      ((A.finite_transitions.subset (Set.sep_subset _ _)).image startEdge)
  let A' : ParikhAutomaton (Option Q) α d := {
    init := none
    transitions := transitions'
    finite_transitions := hfin'
    accept := some '' A.accept
    target := A.target
    semilinear_target := A.semilinear_target
  }
  refine ⟨Option Q, inferInstance, d, A', ?_⟩
  have hfromSome : ∀ (p q : Q) (w : List α) (trs : List (LabeledTransition Q α d)),
      FinRunFrom A.transitions p q w trs →
      FinRunFrom transitions' (some p) (some q) w (trs.map embed) := by
    intro p q w trs h
    induction h with
    | nil p => exact FinRunFrom.nil (some p)
    | cons hmem _ ih => exact FinRunFrom.cons (Or.inl ⟨_, hmem, rfl⟩) ih
  have hbackSome : ∀ (p : Q) (q' : Option Q) (w : List α)
      (trs' : List (LabeledTransition (Option Q) α d)),
      FinRunFrom transitions' (some p) q' w trs' →
      ∃ q trs, q' = some q ∧ trs' = trs.map embed ∧ FinRunFrom A.transitions p q w trs := by
    intro p q' w trs' h
    generalize hp : some p = p' at h
    induction h generalizing p with
    | nil _ => exact ⟨p, [], hp.symm, rfl, FinRunFrom.nil p⟩
    | @cons p₁ q₁ r₁ a v w₁ trs₁ hmem hrest ih =>
      subst hp
      rcases hmem with ⟨t, ht, hteq⟩ | ⟨t, ht, hteq⟩
      · cases t with
        | mk s b u d' =>
          simp only [embed, LabeledTransition.mk.injEq, Option.some.injEq] at hteq
          rcases hteq with ⟨rfl, rfl, rfl, rfl⟩
          rcases ih d' rfl with ⟨q, trs, rfl, rfl, hrun⟩
          exact ⟨q, ⟨s, b, u, d'⟩ :: trs, rfl, rfl, FinRunFrom.cons ht hrun⟩
      · simp only [startEdge, LabeledTransition.mk.injEq] at hteq
        cases hteq.1
  ext w
  rw [ParikhAutomaton.mem_language_iff]
  change (∃ q' trs', FinRunFrom transitions' none q' w trs' ∧ q' ∈ some '' A.accept ∧
      parikhImage trs' ∈ A.target) ↔ w ∈ A.language ∧ w ≠ []
  constructor
  · rintro ⟨q', trs', hrun, ⟨q, hq, rfl⟩, hsum⟩
    cases hrun with
    | @cons _ q₁ _ a v w₁ trs₁ hmem hrest =>
      rcases hmem with ⟨t, _, hteq⟩ | ⟨t, ⟨ht, htsrc⟩, hteq⟩
      · simp only [embed, LabeledTransition.mk.injEq] at hteq
        cases hteq.1
      · cases t with
        | mk s b u d' =>
          simp only [startEdge, LabeledTransition.mk.injEq] at hteq
          rcases hteq with ⟨_, rfl, rfl, rfl⟩
          simp only at htsrc
          subst htsrc
          rcases hbackSome d' (some q) w₁ trs₁ hrest with ⟨q₂, trs₂, hqeq, rfl, hrun₂⟩
          have hq₂ : q₂ = q := Option.some.inj hqeq.symm
          subst hq₂
          refine ⟨(ParikhAutomaton.mem_language_iff A _).mpr
            ⟨q₂, ⟨A.init, b, u, d'⟩ :: trs₂, FinRunFrom.cons ht hrun₂, hq, ?_⟩,
            List.cons_ne_nil b w₁⟩
          have hpi : parikhImage (trs₂.map embed) = parikhImage trs₂ :=
            parikhImage_map_hom trs₂ some (AddMonoidHom.id _)
          simpa [parikhImage_cons, hpi] using hsum
  · rintro ⟨hw, hne⟩
    rw [ParikhAutomaton.mem_language_iff] at hw
    rcases hw with ⟨q, trs, hrun, hq, hsum⟩
    cases hrun with
    | nil => exact (hne rfl).elim
    | @cons _ q₁ _ a v w₁ trs₁ hmem hrest =>
      refine ⟨some q, ⟨none, a, v, some q₁⟩ :: trs₁.map embed,
        FinRunFrom.cons (Or.inr ⟨⟨A.init, a, v, q₁⟩, ⟨hmem, rfl⟩, rfl⟩)
          (hfromSome q₁ q w₁ trs₁ hrest), ⟨q, hq, rfl⟩, ?_⟩
      have hpi : parikhImage (trs₁.map embed) = parikhImage trs₁ :=
        parikhImage_map_hom trs₁ some (AddMonoidHom.id _)
      simpa [parikhImage_cons, hpi] using hsum

/-- Parikh-recognizable languages are closed under binary union. -/
theorem isParikhRecognizable_union {α : Type*} {L₁ L₂ : Language α}
    (h₁ : IsParikhRecognizable L₁) (h₂ : IsParikhRecognizable L₂) :
    IsParikhRecognizable (L₁ + L₂) := by
  classical
  rw [isParikhRecognizable_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨Q₁, hQ₁, d₁, A₁, rfl⟩
  rcases h₂ with ⟨Q₂, hQ₂, d₂, A₂, rfl⟩
  let Q := Option (Q₁ ⊕ Q₂)
  let d := d₁ + d₂ + 2
  let vec₁ (v : Fin d₁ → ℕ) (b : ℕ) : Fin d → ℕ :=
    Fin.append (Fin.append v (0 : Fin d₂ → ℕ)) (fun i : Fin 2 ↦ if i = 0 then b else 0)
  let vec₂ (v : Fin d₂ → ℕ) (b : ℕ) : Fin d → ℕ :=
    Fin.append (Fin.append (0 : Fin d₁ → ℕ) v) (fun i : Fin 2 ↦ if i = 1 then b else 0)
  let tr₁ (t : LabeledTransition Q₁ α d₁) : LabeledTransition Q α d :=
    ⟨some (Sum.inl t.src), t.sym, vec₁ t.vec 0, some (Sum.inl t.dst)⟩
  let tr₂ (t : LabeledTransition Q₂ α d₂) : LabeledTransition Q α d :=
    ⟨some (Sum.inr t.src), t.sym, vec₂ t.vec 0, some (Sum.inr t.dst)⟩
  let init₁ (t : LabeledTransition Q₁ α d₁) : LabeledTransition Q α d :=
    ⟨none, t.sym, vec₁ t.vec 1, some (Sum.inl t.dst)⟩
  let init₂ (t : LabeledTransition Q₂ α d₂) : LabeledTransition Q α d :=
    ⟨none, t.sym, vec₂ t.vec 1, some (Sum.inr t.dst)⟩
  let transitions : Set (LabeledTransition Q α d) :=
    (tr₁ '' A₁.transitions) ∪ (tr₂ '' A₂.transitions) ∪
      (init₁ '' { t ∈ A₁.transitions | t.src = A₁.init }) ∪
      (init₂ '' { t ∈ A₂.transitions | t.src = A₂.init })
  have hfin : transitions.Finite :=
    (((A₁.finite_transitions.image tr₁).union (A₂.finite_transitions.image tr₂)).union
      ((A₁.finite_transitions.subset (Set.sep_subset _ _)).image init₁)).union
      ((A₂.finite_transitions.subset (Set.sep_subset _ _)).image init₂)
  let C₁ : Set (Fin d → ℕ) :=
    setVecConcat (setVecConcat A₁.target {0}) {fun i : Fin 2 ↦ if i = 0 then 1 else 0}
  let C₂ : Set (Fin d → ℕ) :=
    setVecConcat (setVecConcat {0} A₂.target) {fun i : Fin 2 ↦ if i = 1 then 1 else 0}
  let C0 : Set (Fin d → ℕ) :=
    if ([] ∈ A₁.language ∨ [] ∈ A₂.language) then {0} else ∅
  let target : Set (Fin d → ℕ) := C₁ ∪ C₂ ∪ C0
  have hC₁ : IsSemilinearSet C₁ :=
    isSemilinearSet_setVecConcat
      (isSemilinearSet_setVecConcat A₁.semilinear_target (IsSemilinearSet.singleton 0))
      (IsSemilinearSet.singleton _)
  have hC₂ : IsSemilinearSet C₂ :=
    isSemilinearSet_setVecConcat
      (isSemilinearSet_setVecConcat (IsSemilinearSet.singleton 0) A₂.semilinear_target)
      (IsSemilinearSet.singleton _)
  have hC0 : IsSemilinearSet C0 := by
    by_cases h : [] ∈ A₁.language ∨ [] ∈ A₂.language <;> simp [C0, h]
  let acc : Set Q :=
    (fun q ↦ some (Sum.inl q)) '' A₁.accept ∪ (fun q ↦ some (Sum.inr q)) '' A₂.accept ∪
      (if ([] ∈ A₁.language ∨ [] ∈ A₂.language) then {none} else ∅)
  let A : ParikhAutomaton Q α d := {
    init := none
    transitions := transitions
    finite_transitions := hfin
    accept := acc
    target := target
    semilinear_target := (hC₁.union hC₂).union hC0
  }
  refine ⟨Q, inferInstance, d, A, ?_⟩
  let fV₁ : (Fin d₁ → ℕ) →+ (Fin d → ℕ) :=
    (vecLeftHom ℕ (d₁ + d₂) 2).comp (vecLeftHom ℕ d₁ d₂)
  let fV₂ : (Fin d₂ → ℕ) →+ (Fin d → ℕ) :=
    (vecLeftHom ℕ (d₁ + d₂) 2).comp (vecRightHom ℕ d₁ d₂)
  have hfV₁ : ∀ v, fV₁ v = vec₁ v 0 := by
    intro v
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j <;>
        simp [fV₁, vecLeftHom, vec₁, Fin.append_left, Fin.append_right]
    · simp [fV₁, vecLeftHom, vec₁, Fin.append_right]
  have hfV₂ : ∀ v, fV₂ v = vec₂ v 0 := by
    intro v
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j <;>
        simp [fV₂, vecLeftHom, vecRightHom, vec₂, Fin.append_left, Fin.append_right]
    · simp [fV₂, vecLeftHom, vecRightHom, vec₂, Fin.append_right]
  have hrun₁ : ∀ p q w trs, FinRunFrom A₁.transitions p q w trs →
      FinRunFrom transitions (some (Sum.inl p)) (some (Sum.inl q)) w (trs.map tr₁) := by
    intro p q w trs h
    induction h with
    | nil p => exact FinRunFrom.nil _
    | cons hmem _ ih => exact FinRunFrom.cons (Or.inl (Or.inl (Or.inl ⟨_, hmem, rfl⟩))) ih
  have hrun₂ : ∀ p q w trs, FinRunFrom A₂.transitions p q w trs →
      FinRunFrom transitions (some (Sum.inr p)) (some (Sum.inr q)) w (trs.map tr₂) := by
    intro p q w trs h
    induction h with
    | nil p => exact FinRunFrom.nil _
    | cons hmem _ ih => exact FinRunFrom.cons (Or.inl (Or.inl (Or.inr ⟨_, hmem, rfl⟩))) ih
  have hback₁ : ∀ p q' w trs', FinRunFrom transitions (some (Sum.inl p)) q' w trs' →
      ∃ q trs, q' = some (Sum.inl q) ∧ trs' = trs.map tr₁ ∧
        FinRunFrom A₁.transitions p q w trs := by
    intro p q' w trs' h
    generalize hp : some (Sum.inl p) = p' at h
    induction h generalizing p with
    | nil _ => exact ⟨p, [], hp.symm, rfl, FinRunFrom.nil p⟩
    | @cons _ _ _ a v w₁ trs₁ hmem hrest ih =>
      subst hp
      rcases hmem with ((⟨t, ht, hteq⟩ | ⟨t, _, hteq⟩) | ⟨t, _, hteq⟩) | ⟨t, _, hteq⟩
      · cases t with | mk s b u d' =>
        simp only [tr₁, LabeledTransition.mk.injEq] at hteq
        rcases hteq with ⟨hs, rfl, rfl, rfl⟩
        have hs' : s = p := Sum.inl.inj (Option.some.inj hs)
        subst hs'
        rcases ih d' rfl with ⟨q, trs, rfl, rfl, hr⟩
        exact ⟨q, ⟨s, b, u, d'⟩ :: trs, rfl, rfl, FinRunFrom.cons ht hr⟩
      · simp only [tr₂, LabeledTransition.mk.injEq] at hteq; cases hteq.1
      · simp only [init₁, LabeledTransition.mk.injEq] at hteq; cases hteq.1
      · simp only [init₂, LabeledTransition.mk.injEq] at hteq; cases hteq.1
  have hback₂ : ∀ p q' w trs', FinRunFrom transitions (some (Sum.inr p)) q' w trs' →
      ∃ q trs, q' = some (Sum.inr q) ∧ trs' = trs.map tr₂ ∧
        FinRunFrom A₂.transitions p q w trs := by
    intro p q' w trs' h
    generalize hp : some (Sum.inr p) = p' at h
    induction h generalizing p with
    | nil _ => exact ⟨p, [], hp.symm, rfl, FinRunFrom.nil p⟩
    | @cons _ _ _ a v w₁ trs₁ hmem hrest ih =>
      subst hp
      rcases hmem with ((⟨t, _, hteq⟩ | ⟨t, ht, hteq⟩) | ⟨t, _, hteq⟩) | ⟨t, _, hteq⟩
      · simp only [tr₁, LabeledTransition.mk.injEq] at hteq; cases hteq.1
      · cases t with | mk s b u d' =>
        simp only [tr₂, LabeledTransition.mk.injEq] at hteq
        rcases hteq with ⟨hs, rfl, rfl, rfl⟩
        have hs' : s = p := Sum.inr.inj (Option.some.inj hs)
        subst hs'
        rcases ih d' rfl with ⟨q, trs, rfl, rfl, hr⟩
        exact ⟨q, ⟨s, b, u, d'⟩ :: trs, rfl, rfl, FinRunFrom.cons ht hr⟩
      · simp only [init₁, LabeledTransition.mk.injEq] at hteq; cases hteq.1
      · simp only [init₂, LabeledTransition.mk.injEq] at hteq; cases hteq.1
  ext w
  rw [ParikhAutomaton.mem_language_iff]
  change (∃ q' trs', FinRunFrom transitions none q' w trs' ∧ q' ∈ acc ∧
      parikhImage trs' ∈ target) ↔ w ∈ A₁.language ∨ w ∈ A₂.language
  constructor
  · rintro ⟨q', trs', hrun, hacc, hsum⟩
    cases hrun with
    | nil =>
      by_cases h0 : [] ∈ A₁.language ∨ [] ∈ A₂.language
      · exact h0
      · simp [acc, h0] at hacc
    | @cons _ q₁ _ a v w₁ trs₁ hmem hrest =>
      rcases hmem with ((⟨t, _, hteq⟩ | ⟨t, _, hteq⟩) | ⟨t, ⟨ht, htsrc⟩, hteq⟩) |
        ⟨t, ⟨ht, htsrc⟩, hteq⟩
      · simp only [tr₁, LabeledTransition.mk.injEq] at hteq; cases hteq.1
      · simp only [tr₂, LabeledTransition.mk.injEq] at hteq; cases hteq.1
      · cases t with | mk s b u d' =>
        simp only [init₁, LabeledTransition.mk.injEq] at hteq
        rcases hteq with ⟨_, rfl, rfl, rfl⟩
        simp only at htsrc; subst htsrc
        rcases hback₁ d' q' w₁ trs₁ hrest with ⟨q, trs₂, rfl, rfl, hr₂⟩
        have hq : q ∈ A₁.accept := by
          rcases hacc with (⟨q₀, hq₀, hqeq⟩ | ⟨_, _, hqeq⟩) | h0
          · cases hqeq; exact hq₀
          · cases hqeq
          · by_cases he : [] ∈ A₁.language ∨ [] ∈ A₂.language <;> simp [he] at h0
        have hpi : parikhImage (trs₂.map tr₁) = fV₁ (parikhImage trs₂) := by
          have : trs₂.map tr₁ = trs₂.map (fun t ↦ ⟨some (Sum.inl t.src), t.sym, fV₁ t.vec,
              some (Sum.inl t.dst)⟩) := List.map_congr_left fun t _ ↦ by
            simp only [tr₁, hfV₁]
          rw [this]
          exact parikhImage_map_hom trs₂ (fun q ↦ some (Sum.inl q)) fV₁
        have hsum' : vec₁ (u + parikhImage trs₂) 1 ∈ target := by
          have heq : vec₁ u 1 + fV₁ (parikhImage trs₂) = vec₁ (u + parikhImage trs₂) 1 := by
            rw [hfV₁]; ext i
            refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
            · refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j <;>
                simp [vec₁, Fin.append_left, Fin.append_right]
            · fin_cases j <;> simp [vec₁, Fin.append_right]
          simpa [parikhImage_cons, hpi, heq] using hsum
        have hmem₁ : u + parikhImage trs₂ ∈ A₁.target := by
          rcases hsum' with (h₁ | h₂) | h0
          · rw [fin_append_mem_setVecConcat_iff, fin_append_mem_setVecConcat_iff] at h₁
            exact h₁.1.1
          · rw [fin_append_mem_setVecConcat_iff] at h₂
            have h01 := congrFun h₂.2 0
            simp at h01
          · by_cases he : [] ∈ A₁.language ∨ [] ∈ A₂.language
            · simp only [C0, he, ↓reduceIte, mem_singleton_iff] at h0
              have h01 := congrFun h0 (Fin.natAdd (d₁ + d₂) 0)
              simp [vec₁, Fin.append_right] at h01
            · simp [C0, he] at h0
        exact Or.inl ((ParikhAutomaton.mem_language_iff A₁ _).mpr
          ⟨q, ⟨A₁.init, b, u, d'⟩ :: trs₂, FinRunFrom.cons ht hr₂, hq, hmem₁⟩)
      · cases t with | mk s b u d' =>
        simp only [init₂, LabeledTransition.mk.injEq] at hteq
        rcases hteq with ⟨_, rfl, rfl, rfl⟩
        simp only at htsrc; subst htsrc
        rcases hback₂ d' q' w₁ trs₁ hrest with ⟨q, trs₂, rfl, rfl, hr₂⟩
        have hq : q ∈ A₂.accept := by
          rcases hacc with (⟨_, _, hqeq⟩ | ⟨q₀, hq₀, hqeq⟩) | h0
          · cases hqeq
          · cases hqeq; exact hq₀
          · by_cases he : [] ∈ A₁.language ∨ [] ∈ A₂.language <;> simp [he] at h0
        have hpi : parikhImage (trs₂.map tr₂) = fV₂ (parikhImage trs₂) := by
          have : trs₂.map tr₂ = trs₂.map (fun t ↦ ⟨some (Sum.inr t.src), t.sym, fV₂ t.vec,
              some (Sum.inr t.dst)⟩) := List.map_congr_left fun t _ ↦ by
            simp only [tr₂, hfV₂]
          rw [this]
          exact parikhImage_map_hom trs₂ (fun q ↦ some (Sum.inr q)) fV₂
        have hsum' : vec₂ (u + parikhImage trs₂) 1 ∈ target := by
          have heq : vec₂ u 1 + fV₂ (parikhImage trs₂) = vec₂ (u + parikhImage trs₂) 1 := by
            rw [hfV₂]; ext i
            refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
            · refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j <;>
                simp [vec₂, Fin.append_left, Fin.append_right]
            · fin_cases j <;> simp [vec₂, Fin.append_right]
          simpa [parikhImage_cons, hpi, heq] using hsum
        have hmem₂ : u + parikhImage trs₂ ∈ A₂.target := by
          rcases hsum' with (h₁ | h₂) | h0
          · rw [fin_append_mem_setVecConcat_iff] at h₁
            have h01 := congrFun h₁.2 1
            simp at h01
          · rw [fin_append_mem_setVecConcat_iff, fin_append_mem_setVecConcat_iff] at h₂
            exact h₂.1.2
          · by_cases he : [] ∈ A₁.language ∨ [] ∈ A₂.language
            · simp only [C0, he, ↓reduceIte, mem_singleton_iff] at h0
              have h01 := congrFun h0 (Fin.natAdd (d₁ + d₂) 1)
              simp [vec₂, Fin.append_right] at h01
            · simp [C0, he] at h0
        exact Or.inr ((ParikhAutomaton.mem_language_iff A₂ _).mpr
          ⟨q, ⟨A₂.init, b, u, d'⟩ :: trs₂, FinRunFrom.cons ht hr₂, hq, hmem₂⟩)
  · intro hw
    cases w with
    | nil =>
      refine ⟨none, [], FinRunFrom.nil none, ?_, ?_⟩
      · exact Or.inr (by simp [hw])
      · exact Or.inr (by simp [C0, hw])
    | cons a w₁ =>
      rcases hw with hw₁ | hw₂
      · rw [ParikhAutomaton.mem_language_iff] at hw₁
        rcases hw₁ with ⟨q, trs, hrun, hq, hsum⟩
        cases hrun with
        | @cons _ q₁ _ _ v _ trs₁ hmem hrest =>
          refine ⟨some (Sum.inl q), init₁ ⟨A₁.init, a, v, q₁⟩ :: trs₁.map tr₁,
            FinRunFrom.cons (Or.inl (Or.inr ⟨⟨A₁.init, a, v, q₁⟩, ⟨hmem, rfl⟩, rfl⟩))
              (hrun₁ q₁ q w₁ trs₁ hrest), Or.inl (Or.inl ⟨q, hq, rfl⟩), ?_⟩
          have hpi : parikhImage (trs₁.map tr₁) = fV₁ (parikhImage trs₁) := by
            have : trs₁.map tr₁ = trs₁.map (fun t ↦ ⟨some (Sum.inl t.src), t.sym, fV₁ t.vec,
                some (Sum.inl t.dst)⟩) := List.map_congr_left fun t _ ↦ by
              simp only [tr₁, hfV₁]
            rw [this]
            exact parikhImage_map_hom trs₁ (fun q ↦ some (Sum.inl q)) fV₁
          have heq : vec₁ v 1 + fV₁ (parikhImage trs₁) = vec₁ (v + parikhImage trs₁) 1 := by
            rw [hfV₁]; ext i
            refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
            · refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j <;>
                simp [vec₁, Fin.append_left, Fin.append_right]
            · fin_cases j <;> simp [vec₁, Fin.append_right]
          refine Or.inl (Or.inl ?_)
          rw [parikhImage_cons, hpi, show (init₁ ⟨A₁.init, a, v, q₁⟩).vec = vec₁ v 1 from rfl, heq]
          rw [fin_append_mem_setVecConcat_iff, fin_append_mem_setVecConcat_iff]
          exact ⟨⟨hsum, rfl⟩, rfl⟩
      · rw [ParikhAutomaton.mem_language_iff] at hw₂
        rcases hw₂ with ⟨q, trs, hrun, hq, hsum⟩
        cases hrun with
        | @cons _ q₁ _ _ v _ trs₁ hmem hrest =>
          refine ⟨some (Sum.inr q), init₂ ⟨A₂.init, a, v, q₁⟩ :: trs₁.map tr₂,
            FinRunFrom.cons (Or.inr ⟨⟨A₂.init, a, v, q₁⟩, ⟨hmem, rfl⟩, rfl⟩)
              (hrun₂ q₁ q w₁ trs₁ hrest), Or.inl (Or.inr ⟨q, hq, rfl⟩), ?_⟩
          have hpi : parikhImage (trs₁.map tr₂) = fV₂ (parikhImage trs₁) := by
            have : trs₁.map tr₂ = trs₁.map (fun t ↦ ⟨some (Sum.inr t.src), t.sym, fV₂ t.vec,
                some (Sum.inr t.dst)⟩) := List.map_congr_left fun t _ ↦ by
              simp only [tr₂, hfV₂]
            rw [this]
            exact parikhImage_map_hom trs₁ (fun q ↦ some (Sum.inr q)) fV₂
          have heq : vec₂ v 1 + fV₂ (parikhImage trs₁) = vec₂ (v + parikhImage trs₁) 1 := by
            rw [hfV₂]; ext i
            refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
            · refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j <;>
                simp [vec₂, Fin.append_left, Fin.append_right]
            · fin_cases j <;> simp [vec₂, Fin.append_right]
          refine Or.inl (Or.inr ?_)
          rw [parikhImage_cons, hpi, show (init₂ ⟨A₂.init, a, v, q₁⟩).vec = vec₂ v 1 from rfl, heq]
          rw [fin_append_mem_setVecConcat_iff, fin_append_mem_setVecConcat_iff]
          exact ⟨⟨rfl, hsum⟩, rfl⟩

/-- The concatenation of a Parikh-recognizable language and a regular language (over a finite
alphabet) is Parikh-recognizable (used in Section 4, comment below Theorem 4.1). -/
theorem isParikhRecognizable_mul_regular {α : Type*} [Finite α] {U V : Language α}
    (hU : IsParikhRecognizable U) (hV : V.IsRegular) :
    IsParikhRecognizable (U * V) := by
  classical
  rw [isParikhRecognizable_iff] at hU ⊢
  rcases hU with ⟨Q₁, hQ₁, d, A₁, rfl⟩
  rw [Cslib.Language.IsRegular.iff_dfa] at hV
  rcases hV with ⟨Q₂, hQ₂, ⟨⟨flts, q₂⟩, acc₂⟩, rfl⟩
  let lift₁ (t : LabeledTransition Q₁ α d) : LabeledTransition (Q₁ ⊕ Q₂) α d :=
    ⟨Sum.inl t.src, t.sym, t.vec, Sum.inl t.dst⟩
  let step₂ (p : Q₂ × α) : LabeledTransition (Q₁ ⊕ Q₂) α d :=
    ⟨Sum.inr p.1, p.2, 0, Sum.inr (flts.tr p.1 p.2)⟩
  let bridge (p : Q₁ × α) : LabeledTransition (Q₁ ⊕ Q₂) α d :=
    ⟨Sum.inl p.1, p.2, 0, Sum.inr (flts.tr q₂ p.2)⟩
  let transitions : Set (LabeledTransition (Q₁ ⊕ Q₂) α d) :=
    (lift₁ '' A₁.transitions) ∪ (Set.range step₂) ∪
      (bridge '' (A₁.accept ×ˢ Set.univ))
  have hfin : transitions.Finite :=
    ((A₁.finite_transitions.image lift₁).union (Set.finite_range step₂)).union
      ((Set.toFinite _).image bridge)
  let acc : Set (Q₁ ⊕ Q₂) :=
    (Sum.inr '' acc₂) ∪ (if q₂ ∈ acc₂ then Sum.inl '' A₁.accept else ∅)
  let A : ParikhAutomaton (Q₁ ⊕ Q₂) α d := {
    init := Sum.inl A₁.init
    transitions := transitions
    finite_transitions := hfin
    accept := acc
    target := A₁.target
    semilinear_target := A₁.semilinear_target
  }
  refine ⟨Q₁ ⊕ Q₂, inferInstance, d, A, ?_⟩
  have hrun₁ : ∀ p q u trs, FinRunFrom A₁.transitions p q u trs →
      FinRunFrom transitions (Sum.inl p) (Sum.inl q) u (trs.map lift₁) := by
    intro p q u trs h
    induction h with
    | nil p => exact FinRunFrom.nil _
    | cons hmem _ ih => exact FinRunFrom.cons (Or.inl (Or.inl ⟨_, hmem, rfl⟩)) ih
  have hrun₂ : ∀ p v,
      (∃ trs, FinRunFrom transitions (Sum.inr p) (Sum.inr (flts.mtr p v)) v trs ∧
        parikhImage trs = 0) ∧
      (∀ q' trs, FinRunFrom transitions (Sum.inr p) q' v trs →
        q' = Sum.inr (flts.mtr p v) ∧ parikhImage trs = 0) := by
    intro p v
    induction v generalizing p with
    | nil =>
      refine ⟨⟨[], FinRunFrom.nil _, rfl⟩, fun q' trs h ↦ ?_⟩
      cases h
      exact ⟨rfl, rfl⟩
    | cons a v ih =>
      rcases ih (flts.tr p a) with ⟨⟨trs, htrs, hsum⟩, huniq⟩
      constructor
      · refine ⟨step₂ (p, a) :: trs, FinRunFrom.cons (Or.inl (Or.inr ⟨(p, a), rfl⟩)) htrs, ?_⟩
        simp [step₂, hsum]
      · intro q' trs' h
        cases h with
        | cons hmem hrest =>
          rcases hmem with (⟨t, _, hteq⟩ | ⟨⟨p', a'⟩, hteq⟩) | ⟨⟨p', a'⟩, _, hteq⟩
          · simp only [lift₁, LabeledTransition.mk.injEq] at hteq; cases hteq.1
          · simp only [step₂, LabeledTransition.mk.injEq, Sum.inr.injEq] at hteq
            rcases hteq with ⟨rfl, rfl, rfl, rfl⟩
            rcases huniq q' _ hrest with ⟨rfl, hsum'⟩
            exact ⟨rfl, by simp [hsum']⟩
          · simp only [bridge, LabeledTransition.mk.injEq] at hteq; cases hteq.1
  have hdecomp : ∀ (p : Q₁) (q' : Q₁ ⊕ Q₂) (w : List α)
      (trs : List (LabeledTransition (Q₁ ⊕ Q₂) α d)),
      FinRunFrom transitions (Sum.inl p) q' w trs →
      (∃ q trs₁, q' = Sum.inl q ∧ trs = trs₁.map lift₁ ∧ FinRunFrom A₁.transitions p q w trs₁) ∨
      (∃ u v f trs₁, w = u ++ v ∧ v ≠ [] ∧ f ∈ A₁.accept ∧
        FinRunFrom A₁.transitions p f u trs₁ ∧
        q' = Sum.inr (flts.mtr q₂ v) ∧ parikhImage trs = parikhImage trs₁) := by
    intro p q' w trs h
    generalize hp : Sum.inl p = p' at h
    induction h generalizing p with
    | nil _ => exact Or.inl ⟨p, [], hp.symm, rfl, FinRunFrom.nil p⟩
    | @cons _ q₁ r₁ a v w₁ trs₁ hmem hrest ih =>
      subst hp
      rcases hmem with (⟨t, ht, hteq⟩ | ⟨⟨p', a'⟩, hteq⟩) | ⟨⟨p', a'⟩, ⟨hp', _⟩, hteq⟩
      · cases t with | mk s b u d' =>
        simp only [lift₁, LabeledTransition.mk.injEq, Sum.inl.injEq] at hteq
        rcases hteq with ⟨rfl, rfl, rfl, rfl⟩
        rcases ih d' rfl with ⟨q, trs₂, rfl, rfl, hr₂⟩ |
          ⟨u', v', f, trs₂, hw₁, hv', hf, hr₂, rfl, hpi⟩
        · exact Or.inl ⟨q, ⟨s, b, u, d'⟩ :: trs₂, rfl, rfl, FinRunFrom.cons ht hr₂⟩
        · refine Or.inr ⟨b :: u', v', f, ⟨s, b, u, d'⟩ :: trs₂, by simp [hw₁], hv', hf,
            FinRunFrom.cons ht hr₂, rfl, ?_⟩
          simp [parikhImage_cons, hpi]
      · simp only [step₂, LabeledTransition.mk.injEq] at hteq; cases hteq.1
      · simp only [bridge, LabeledTransition.mk.injEq, Sum.inl.injEq] at hteq
        rcases hteq with ⟨rfl, rfl, rfl, rfl⟩
        rcases (hrun₂ (flts.tr q₂ a') w₁).2 r₁ trs₁ hrest with ⟨rfl, hsum₁⟩
        refine Or.inr ⟨[], a' :: w₁, p', [], rfl, List.cons_ne_nil a' w₁, hp', FinRunFrom.nil p',
          rfl, ?_⟩
        simp [parikhImage_cons, hsum₁]
  ext w
  rw [ParikhAutomaton.mem_language_iff, Language.mem_mul]
  constructor
  · rintro ⟨q', trs, hrun, hacc, hsum⟩
    rcases hdecomp A₁.init q' w trs hrun with
      ⟨q, trs₁, rfl, rfl, hr₁⟩ | ⟨u, v, f, trs₁, rfl, _, hf, hr₁, rfl, hpi⟩
    · have hq₂ : q₂ ∈ acc₂ ∧ q ∈ A₁.accept := by
        rcases hacc with ⟨_, _, hqeq⟩ | hif
        · cases hqeq
        · by_cases h2 : q₂ ∈ acc₂
          · simp only [h2, ↓reduceIte, mem_image, Sum.inl.injEq] at hif
            rcases hif with ⟨q₀, hq₀, rfl⟩
            exact ⟨h2, hq₀⟩
          · simp [h2] at hif
      have hpi : parikhImage (trs₁.map lift₁) = parikhImage trs₁ :=
        parikhImage_map_hom trs₁ Sum.inl (AddMonoidHom.id _)
      refine ⟨w, (ParikhAutomaton.mem_language_iff A₁ w).mpr ⟨q, trs₁, hr₁, hq₂.2, hpi ▸ hsum⟩,
        [], hq₂.1, by simp⟩
    · have hv : flts.mtr q₂ v ∈ acc₂ := by
        rcases hacc with ⟨q₀, hq₀, hqeq⟩ | hif
        · cases hqeq; exact hq₀
        · by_cases h2 : q₂ ∈ acc₂
          · simp only [h2, ↓reduceIte, mem_image] at hif
            rcases hif with ⟨_, _, hqeq⟩
            cases hqeq
          · simp [h2] at hif
      exact ⟨u, (ParikhAutomaton.mem_language_iff A₁ u).mpr ⟨f, trs₁, hr₁, hf, hpi ▸ hsum⟩,
        v, hv, rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    rw [ParikhAutomaton.mem_language_iff] at hu
    rcases hu with ⟨f, trs₁, hr₁, hf, hsum₁⟩
    cases v with
    | nil =>
      refine ⟨Sum.inl f, trs₁.map lift₁, by simpa using hrun₁ A₁.init f u trs₁ hr₁,
        Or.inr (by simp only [show q₂ ∈ acc₂ from hv, ↓reduceIte]; exact ⟨f, hf, rfl⟩), ?_⟩
      have hpi : parikhImage (trs₁.map lift₁) = parikhImage trs₁ :=
        parikhImage_map_hom trs₁ Sum.inl (AddMonoidHom.id _)
      simpa [hpi] using hsum₁
    | cons a v₁ =>
      rcases (hrun₂ (flts.tr q₂ a) v₁).1 with ⟨trs₂, hr₂, hsum₂⟩
      refine ⟨Sum.inr (flts.mtr q₂ (a :: v₁)), trs₁.map lift₁ ++ (bridge (f, a) :: trs₂),
        (hrun₁ A₁.init f u trs₁ hr₁).append
          (FinRunFrom.cons (Or.inr ⟨(f, a), ⟨hf, trivial⟩, rfl⟩) hr₂),
        Or.inl ⟨flts.mtr q₂ (a :: v₁), hv, rfl⟩, ?_⟩
      have hpi : parikhImage (trs₁.map lift₁) = parikhImage trs₁ :=
        parikhImage_map_hom trs₁ Sum.inl (AddMonoidHom.id _)
      simpa [parikhImage_append, parikhImage_cons, bridge, hpi, hsum₂] using hsum₁

/-- Helper for Section 4 (comment below Theorem 4.1): any finite union `⋃_i U_i · W_i` with
`U_i` Parikh-recognizable and `W_i` $\omega$-regular lies in `𝓛_{PA, Reg}^ω`. -/
theorem isLPAReg_of_pa_omegaRegular {α : Type*} [Finite α] [Inhabited α]
    {I : Type*} [Finite I] {U : I → Language α} {W : I → ωLanguage α}
    (hU : ∀ i, IsParikhRecognizable (U i)) (hW : ∀ i, (W i).IsRegular) :
    IsLPAReg (⨆ i, U i * W i) := by
  classical
  have hsingle : ∀ i, IsLPAReg (U i * W i) := by
    intro i
    rw [isLPAReg_iff, isBuchiForm_iff]
    rcases (Cslib.ωLanguage.IsRegular.eq_fin_iSup_hmul_omegaPow (W i)).mp (hW i) with
      ⟨n, X, Y, hXY, hWi⟩
    refine ⟨n, fun j ↦ U i * X j, Y,
      fun j ↦ ⟨isParikhRecognizable_mul_regular (hU i) (hXY j).1, (hXY j).2⟩, ?_⟩
    have happ : ∀ (u x : List α) (z : ωSequence α), (u ++ x) ++ω z = u ++ω (x ++ω z) := by
      intro u x z
      induction u with
      | nil => rfl
      | cons a u ih => simp [ωSequence.appendωSequence, ih]
    rw [hWi]
    apply ωLanguage.mem_ext
    intro w
    rw [ωLanguage.mem_iSup]
    constructor
    · intro hw
      rw [ωLanguage.hmul_def, ωLanguage.mem_def] at hw
      rcases hw with ⟨u, hu, y, hy, rfl⟩
      change y ∈ ⨆ j, X j * (Y j)^ω at hy
      rw [ωLanguage.mem_iSup] at hy
      rcases hy with ⟨j, hyj⟩
      rw [ωLanguage.hmul_def, ωLanguage.mem_def] at hyj
      rcases hyj with ⟨x, hx, z, hz, rfl⟩
      refine ⟨j, ?_⟩
      rw [ωLanguage.hmul_def, ωLanguage.mem_def]
      exact ⟨u ++ x, Language.mem_mul.mpr ⟨u, hu, x, hx, rfl⟩, z, hz, happ u x z⟩
    · rintro ⟨j, hwj⟩
      rw [ωLanguage.hmul_def, ωLanguage.mem_def] at hwj ⊢
      rcases hwj with ⟨ux, hux, z, hz, rfl⟩
      rcases Language.mem_mul.mp hux with ⟨u, hu, x, hx, rfl⟩
      refine ⟨u, hu, x ++ω z, ?_, (happ u x z).symm⟩
      change x ++ω z ∈ ⨆ j, X j * (Y j)^ω
      rw [ωLanguage.mem_iSup]
      refine ⟨j, ?_⟩
      rw [ωLanguage.hmul_def, ωLanguage.mem_def]
      exact ⟨x, hx, z, hz, rfl⟩
  have hclosed : ∀ (s : Finset I), IsLPAReg (⨆ i ∈ s, U i * W i) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      rw [isLPAReg_iff, isBuchiForm_iff]
      refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, ?_⟩
      apply ωLanguage.mem_ext
      intro w
      simp
    | @insert a s ha ih =>
      have ha' := hsingle a
      rw [isLPAReg_iff, isBuchiForm_iff] at ha' ih ⊢
      rcases ha' with ⟨n₁, U₁, V₁, h₁, heq₁⟩
      rcases ih with ⟨n₂, U₂, V₂, h₂, heq₂⟩
      refine ⟨n₁ + n₂, Fin.append U₁ U₂, Fin.append V₁ V₂, fun j ↦ ?_, ?_⟩
      · refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j
        · simpa [Fin.append_left] using h₁ k
        · simpa [Fin.append_right] using h₂ k
      · apply ωLanguage.mem_ext
        intro w
        simp only [Finset.mem_insert, ωLanguage.mem_iSup]
        constructor
        · rintro ⟨i, rfl | his, hw⟩
          · rw [heq₁, ωLanguage.mem_iSup] at hw
            rcases hw with ⟨k, hk⟩
            exact ⟨Fin.castAdd n₂ k, by simpa [Fin.append_left] using hk⟩
          · have hw₂ : w ∈ ⨆ i ∈ s, U i * W i := by
              simp only [ωLanguage.mem_iSup]
              exact ⟨i, his, hw⟩
            rw [heq₂, ωLanguage.mem_iSup] at hw₂
            rcases hw₂ with ⟨k, hk⟩
            exact ⟨Fin.natAdd n₁ k, by simpa [Fin.append_right] using hk⟩
        · rintro ⟨j, hj⟩
          refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j hj
          · intro hk
            have hw₁ : w ∈ U a * W a := by
              rw [heq₁, ωLanguage.mem_iSup]
              exact ⟨k, by simpa [Fin.append_left] using hk⟩
            exact ⟨a, Or.inl rfl, hw₁⟩
          · intro hk
            have hw₂ : w ∈ ⨆ i ∈ s, U i * W i := by
              rw [heq₂, ωLanguage.mem_iSup]
              exact ⟨k, by simpa [Fin.append_right] using hk⟩
            simp only [ωLanguage.mem_iSup] at hw₂
            rcases hw₂ with ⟨i, his, hwi⟩
            exact ⟨i, Or.inr his, hwi⟩
  have : Fintype I := Fintype.ofFinite I
  have heq : (⨆ i : I, U i * W i) = ⨆ i ∈ (Finset.univ : Finset I), U i * W i := by
    apply ωLanguage.mem_ext
    intro w
    simp
  rw [heq]
  exact hclosed Finset.univ

/-- Every $\omega$-regular language over a finite alphabet is RPBA-recognizable (Section 3,
remark after the definition of RPBA). -/
theorem isLRPBA_of_isOmegaRegular {α : Type*} [Finite α] {L : ωLanguage α}
    (hL : L.IsRegular) : IsLRPBA L := by
  rw [isLRPBA_iff]
  rcases hL with ⟨Q, hQfin, na, rfl⟩
  let transitions : Set (LabeledTransition (Option Q) α 1) :=
    { t | t.vec = 0 ∧
      match t.src, t.dst with
      | some p, some q => na.Tr p t.sym q
      | none, some q => ∃ s ∈ na.start, na.Tr s t.sym q
      | _, none => False }
  have hfin : transitions.Finite := by
    have : Finite (Option Q) := inferInstance
    let f : Option Q × α × Option Q → LabeledTransition (Option Q) α 1 :=
      fun x ↦ ⟨x.1, x.2.1, 0, x.2.2⟩
    refine (Set.finite_range f).subset ?_
    rintro ⟨p, a, v, q⟩ ⟨rfl, _⟩
    exact ⟨(p, a, q), rfl⟩
  let A : ParikhAutomaton (Option Q) α 1 := {
    init := none
    transitions := transitions
    finite_transitions := hfin
    accept := some '' na.accept
    target := {0}
    semilinear_target := IsSemilinearSet.singleton 0
  }
  refine ⟨Option Q, inferInstance, 1, A, ?_⟩
  apply ωLanguage.mem_ext
  intro w
  rw [ParikhAutomaton.mem_rpbaLanguage_iff]
  simp_rw [ParikhAutomaton.rpbaAccepts_iff]
  change (∃ r, OmegaRun transitions none w r ∧
      (∃ i, 0 < i ∧ runState r i ∈ some '' na.accept ∧ parikhImage (r.extract 0 i) = 0) ∧
      ∃ᶠ j in atTop, runState r j ∈ some '' na.accept) ↔
    ∃ ss, na.Run w ss ∧ ∃ᶠ k in atTop, ss k ∈ na.accept
  constructor
  · rintro ⟨r, hrun, ⟨_, _, _, _⟩, hinf⟩
    rcases hrun.mem 0 with ⟨_, htr0⟩
    rw [show (r 0).src = none from hrun.init] at htr0
    cases hdst0 : (r 0).dst with
    | none => simp [hdst0] at htr0
    | some q₁ =>
      simp only [hdst0] at htr0
      rcases htr0 with ⟨s₀, hs₀, htrs₀⟩
      have hsome : ∀ n, ∃ q, (r n).dst = some q := by
        intro n
        rcases hrun.mem n with ⟨_, htr⟩
        cases hsrc : (r n).src <;> cases hdst : (r n).dst
        · simp [hsrc, hdst] at htr
        · exact ⟨_, rfl⟩
        · simp [hsrc, hdst] at htr
        · exact ⟨_, rfl⟩
      let ss : ωSequence Q := ⟨fun n ↦ match n with
        | 0 => s₀
        | n + 1 => ((r n).dst).getD s₀⟩
      have hss_succ : ∀ n, some (ss (n + 1)) = (r n).dst := by
        intro n
        rcases hsome n with ⟨q, hq⟩
        simp [ss, hq]
      refine ⟨ss, ⟨hs₀, fun n ↦ ?_⟩, ?_⟩
      · cases n with
        | zero =>
          have hq₁ : ss 1 = q₁ := by simp [ss, hdst0]
          rw [hq₁, ← hrun.sym 0]
          exact htrs₀
        | succ n =>
          have hm := (hrun.mem (n + 1)).2
          have hsrc' : (r (n + 1)).src = some (ss (n + 1)) := by
            rw [← hrun.chain n, hss_succ n]
          have hdst' : (r (n + 1)).dst = some (ss (n + 2)) := (hss_succ (n + 1)).symm
          rw [hsrc', hdst', hrun.sym (n + 1)] at hm
          exact hm
      · rw [Filter.frequently_atTop] at hinf ⊢
        intro N
        rcases hinf (N + 1) with ⟨j, hj, hjacc⟩
        cases j with
        | zero => omega
        | succ m =>
          refine ⟨m + 1, by omega, ?_⟩
          rcases hjacc with ⟨q, hq, hqeq⟩
          have h1 : runState r (m + 1) = (r m).dst := (hrun.chain m).symm
          rw [h1, ← hss_succ m] at hqeq
          have : q = ss (m + 1) := Option.some.inj hqeq
          exact this ▸ hq
  · rintro ⟨ss, hrun, hinf⟩
    let r : ωSequence (LabeledTransition (Option Q) α 1) :=
      ⟨fun n ↦ match n with
        | 0 => ⟨none, w 0, 0, some (ss 1)⟩
        | n + 1 => ⟨some (ss (n + 1)), w (n + 1), 0, some (ss (n + 2))⟩⟩
    have hOrun : OmegaRun transitions none w r := by
      refine ⟨rfl, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
      · cases n <;> rfl
      · cases n <;> rfl
      · cases n with
        | zero => exact ⟨rfl, ss 0, hrun.start, hrun.trans 0⟩
        | succ n => exact ⟨rfl, hrun.trans (n + 1)⟩
    have hinf' : ∃ᶠ j in atTop, runState r j ∈ some '' na.accept := by
      rw [Filter.frequently_atTop] at hinf ⊢
      intro N
      rcases hinf (N + 1) with ⟨k, hk, hkacc⟩
      cases k with
      | zero => omega
      | succ m =>
        refine ⟨m + 1, by omega, ss (m + 1), hkacc, rfl⟩
    rcases (Filter.frequently_atTop.mp hinf') 1 with ⟨i, hi, hiacc⟩
    have hsum0 : parikhImage (r.extract 0 i) = 0 := by
      ext j
      rw [parikhImage_apply]
      apply List.sum_eq_zero
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨t, ht, rfl⟩
      rw [List.mem_iff_getElem] at ht
      rcases ht with ⟨m, hm, rfl⟩
      have hlt : m < i - 0 := by simpa [length_extract] using hm
      rw [get_extract hlt, Nat.zero_add]
      have h0 := (hOrun.mem m).1
      simpa using congrFun h0 j
    exact ⟨r, hOrun, ⟨i, hi, hiacc, hsum0⟩, hinf'⟩

/-! ### Pumping helpers for infinite runs -/

/-- Given a cycle `c < d` with `runState r c = runState r d`, build the infinite run
`r[0..c) ++ (r[c..d))^\omega`. -/
@[expose]
def repeatCycle {β : Type*} (r : ωSequence β) (c d : ℕ) : ωSequence β :=
  ⟨fun n ↦ if n < c then r n else r (c + (n - c) % (d - c))⟩

@[simp]
theorem repeatCycle_apply {β : Type*} (r : ωSequence β) (c d n : ℕ) :
    repeatCycle r c d n = if n < c then r n else r (c + (n - c) % (d - c)) :=
  rfl

theorem repeatCycle_eq_of_lt {β : Type*} (r : ωSequence β) {c d n : ℕ} (hn : n < c) :
    repeatCycle r c d n = r n := by
  simp [repeatCycle_apply, hn]

theorem repeatCycle_extract_eq_of_le {β : Type*} (r : ωSequence β) {c d i : ℕ} (hi : i ≤ c) :
    (repeatCycle r c d).extract 0 i = r.extract 0 i := by
  refine List.ext_getElem (by simp [length_extract]) fun m hm₁ hm₂ ↦ ?_
  have hlt : m < i := by simpa [length_extract] using hm₁
  rw [get_extract (by simpa [length_extract] using hm₁),
    get_extract (by simpa [length_extract] using hm₂), Nat.zero_add]
  exact repeatCycle_eq_of_lt r (lt_of_lt_of_le hlt hi)

theorem repeatCycle_omegaRun {Q α : Type*} {d₀ : ℕ}
    {transitions : Set (LabeledTransition Q α d₀)} {q₀ : Q}
    {w : ωSequence α} {r : ωSequence (LabeledTransition Q α d₀)}
    (hrun : OmegaRun transitions q₀ w r) {c d : ℕ} (hcd : c < d)
    (heq : runState r c = runState r d) :
    OmegaRun transitions q₀ (repeatCycle w c d) (repeatCycle r c d) := by
  have hpos : 0 < d - c := Nat.sub_pos_of_lt hcd
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases c with
    | zero =>
      simp only [repeatCycle_apply, lt_self_iff_false, ↓reduceIte, Nat.sub_zero, Nat.zero_mod,
        Nat.add_zero]
      exact hrun.init
    | succ c' =>
      simp only [repeatCycle_apply, Nat.zero_lt_succ, ↓reduceIte]
      exact hrun.init
  · intro n
    by_cases h1 : n + 1 < c
    · have h0 : n < c := by omega
      simp only [repeatCycle_apply, h0, h1, ↓reduceIte]
      exact hrun.chain n
    · by_cases h0 : n < c
      · have hnc : n + 1 = c := by omega
        simp only [repeatCycle_apply, h0, ↓reduceIte, hnc, lt_self_iff_false, Nat.sub_self,
          Nat.zero_mod, Nat.add_zero]
        have := hrun.chain n
        simpa [hnc] using this
      · simp only [repeatCycle_apply, h0, h1, ↓reduceIte]
        have hstep : n + 1 - c = (n - c) + 1 := by omega
        rw [hstep]
        by_cases hwrap : (n - c) % (d - c) + 1 = d - c
        · have hmod : ((n - c) + 1) % (d - c) = 0 := by
            rw [Nat.add_mod, show 1 % (d - c) = if d - c = 1 then 0 else 1 by
              split_ifs with h1'
              · simp [h1']
              · exact Nat.mod_eq_of_lt (by omega)]
            split_ifs with h1'
            · simp [h1', Nat.mod_one]
            · rw [hwrap, Nat.mod_self]
          rw [hmod, Nat.add_zero]
          have hidx : c + (n - c) % (d - c) + 1 = d := by omega
          calc (r (c + (n - c) % (d - c))).dst
              = (r (c + (n - c) % (d - c) + 1)).src := hrun.chain _
            _ = (r d).src := by rw [hidx]
            _ = (r c).src := heq.symm
        · have hlt : (n - c) % (d - c) + 1 < d - c := by
            have := Nat.mod_lt (n - c) hpos
            omega
          have hmod : ((n - c) + 1) % (d - c) = (n - c) % (d - c) + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < d - c by omega), Nat.mod_eq_of_lt hlt]
          rw [hmod, ← Nat.add_assoc]
          exact hrun.chain _
  · intro n
    by_cases hn : n < c
    · simp [repeatCycle_apply, hn, hrun.sym]
    · simp [repeatCycle_apply, hn, hrun.sym]
  · intro n
    by_cases hn : n < c
    · simp [repeatCycle_apply, hn, hrun.mem]
    · simp [repeatCycle_apply, hn, hrun.mem]

/-- Insert one extra copy of the cycle `r[c..d)` at position `c`. -/
@[expose]
def insertCycle {β : Type*} (r : ωSequence β) (c d : ℕ) : ωSequence β :=
  ⟨fun n ↦ if n < d then r n else r (n - (d - c))⟩

@[simp]
theorem insertCycle_apply {β : Type*} (r : ωSequence β) (c d n : ℕ) :
    insertCycle r c d n = if n < d then r n else r (n - (d - c)) :=
  rfl

theorem insertCycle_omegaRun {Q α : Type*} {d₀ : ℕ}
    {transitions : Set (LabeledTransition Q α d₀)} {q₀ : Q}
    {w : ωSequence α} {r : ωSequence (LabeledTransition Q α d₀)}
    (hrun : OmegaRun transitions q₀ w r) {c d : ℕ} (hcd : c < d)
    (heq : runState r c = runState r d) :
    OmegaRun transitions q₀ (insertCycle w c d) (insertCycle r c d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hd : 0 < d := by omega
    simp [insertCycle_apply, hd, hrun.init]
  · intro n
    by_cases h1 : n + 1 < d
    · have h0 : n < d := by omega
      simp only [insertCycle_apply, h0, h1, ↓reduceIte]
      exact hrun.chain n
    · by_cases h0 : n < d
      · have hnd : n + 1 = d := by omega
        simp only [insertCycle_apply, h0, h1, ↓reduceIte]
        have hsub : n + 1 - (d - c) = c := by omega
        rw [hsub]
        calc (r n).dst = (r (n + 1)).src := hrun.chain n
          _ = (r d).src := by rw [hnd]
          _ = (r c).src := heq.symm
      · simp only [insertCycle_apply, h0, h1, ↓reduceIte]
        have hsub : n + 1 - (d - c) = (n - (d - c)) + 1 := by omega
        rw [hsub]
        exact hrun.chain _
  · intro n
    by_cases hn : n < d <;> simp [insertCycle_apply, hn, hrun.sym]
  · intro n
    by_cases hn : n < d <;> simp [insertCycle_apply, hn, hrun.mem]

/-- Periodic word `(1^n 0^n)^\omega` over `Fin 2` (`1 = a`, `0 = b`), for `n ≥ 1`. -/
@[expose]
def alternatingBlocks (n : ℕ) : ωSequence (Fin 2) :=
  ⟨fun k ↦ if k % (2 * n) < n then (1 : Fin 2) else 0⟩

@[simp]
theorem alternatingBlocks_apply (n k : ℕ) :
    alternatingBlocks n k = if k % (2 * n) < n then (1 : Fin 2) else 0 :=
  rfl

/-- Pigeonhole principle on `n + 1` consecutive states of an infinite run over a finite state
space of size `n = Nat.card Q`. -/
theorem exists_cycle_in_window {Q α : Type*} [Finite Q] {d₀ : ℕ}
    (r : ωSequence (LabeledTransition Q α d₀)) (start : ℕ) :
    ∃ c d, start ≤ c ∧ c < d ∧ d ≤ start + Nat.card Q ∧ runState r c = runState r d := by
  have : Fintype Q := Fintype.ofFinite Q
  let f : Fin (Fintype.card Q + 1) → Q := fun i ↦ runState r (start + i.val)
  have hnot : ¬ Function.Injective f := by
    intro hinj
    have hle := Fintype.card_le_of_injective f hinj
    simp at hle
  rw [Function.Injective] at hnot
  push Not at hnot
  rcases hnot with ⟨i, j, hij, hne⟩
  have hcard : Fintype.card Q = Nat.card Q := (Nat.card_eq_fintype_card).symm
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact ⟨start + i.val, start + j.val, Nat.le_add_right _ _, by omega,
      by rw [← hcard]; omega, hij⟩
  · exact ⟨start + j.val, start + i.val, Nat.le_add_right _ _, by omega,
      by rw [← hcard]; omega, hij.symm⟩

end Papers.arxiv_2302_04087
