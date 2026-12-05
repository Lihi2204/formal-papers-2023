module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Raya, "Combinatory Array Logic with
   Sums", arXiv:2311.06582, https://arxiv.org/abs/2311.06582. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Computability.Halting
public import Papers.arxiv_2311_06582.DiophantineMPCP
import Mathlib.Tactic.Linarith

/-!
# Unconditional Undecidability of Elementary Diophantine Systems

This module compiles any univariate `Dioph` set into a fixed `DiophSystem` template with one
parameter equation (`dioph_to_fixed_template`) and proves `hilbert_tenth_undecidable`
(`¬ ComputablePred DiophSat`) unconditionally under standard Lean axioms by reducing the halting
problem via `Cslib.PostCorrespondence.mReduction` and `mpcp_fixed_dominoes_dioph` (from
`DiophantineMPCP.lean`).

## Main results

* `dioph_to_fixed_template`: compilation of any univariate `Dioph` set to a fixed `DiophSystem`.
* `hilbert_tenth_undecidable`: `¬ ComputablePred DiophSat`.
-/

open Finset

namespace Papers.arxiv_2311_06582

public section

/-! ### 5. Compiling any `Poly (Unit ⊕ β)` to a fixed `DiophSystem` and Hilbert's 10th Problem -/

private lemma isPoly_depends_finset {α : Type} {f : (α → ℕ) → ℤ} (hf : IsPoly f) :
    ∃ s : Finset α, ∀ v w : α → ℕ, (∀ a ∈ s, v a = w a) → f v = f w := by
  classical
  induction hf with
  | proj i => exact ⟨{i}, fun v w h => congrArg Int.ofNat (h i (Finset.mem_singleton_self i))⟩
  | const c => exact ⟨∅, fun _ _ _ => rfl⟩
  | sub _ _ ih₁ ih₂ =>
    obtain ⟨s₁, hs₁⟩ := ih₁
    obtain ⟨s₂, hs₂⟩ := ih₂
    exact ⟨s₁ ∪ s₂, fun v w h => by
      dsimp only
      rw [hs₁ v w fun a ha => h a (Finset.mem_union_left _ ha),
        hs₂ v w fun a ha => h a (Finset.mem_union_right _ ha)]⟩
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨s₁, hs₁⟩ := ih₁
    obtain ⟨s₂, hs₂⟩ := ih₂
    exact ⟨s₁ ∪ s₂, fun v w h => by
      dsimp only
      rw [hs₁ v w fun a ha => h a (Finset.mem_union_left _ ha),
        hs₂ v w fun a ha => h a (Finset.mem_union_right _ ha)]⟩

private lemma isPoly_compile_fin {M : ℕ} {f : (Unit ⊕ Fin M → ℕ) → ℤ} (hf : IsPoly f) :
    ∀ N₀ : ℕ, 1 + M ≤ N₀ →
      ∃ (N₁ : ℕ) (atoms : List DiophAtom) (posV negV : ℕ),
        N₀ ≤ N₁ ∧ posV < N₁ ∧ negV < N₁ ∧ (∀ a ∈ atoms, a.WellFormed N₁) ∧
        (∀ (n : ℕ) (t : Fin M → ℕ) (σ₀ : ℕ → ℕ),
          σ₀ 0 = n → (∀ k : Fin M, σ₀ (1 + k.1) = t k) →
          ∃ σ : ℕ → ℕ, (∀ v < N₀, σ v = σ₀ v) ∧ (∀ a ∈ atoms, a.Holds σ) ∧
            (σ posV : ℤ) - (σ negV : ℤ) = f (Sum.elim (fun _ => n) t)) ∧
        (∀ (n : ℕ) (t : Fin M → ℕ) (σ : ℕ → ℕ),
          σ 0 = n → (∀ k : Fin M, σ (1 + k.1) = t k) → (∀ a ∈ atoms, a.Holds σ) →
          (σ posV : ℤ) - (σ negV : ℤ) = f (Sum.elim (fun _ => n) t)) := by
  induction hf with
  | proj idx =>
    intro N₀ hN₀
    let vIdx : ℕ := match idx with | .inl () => 0 | .inr k => 1 + k.1
    refine ⟨N₀ + 1, [.const N₀ 0], vIdx, N₀, by omega, ?_, by omega, ?_, ?_, ?_⟩
    · cases idx with
      | inl u => cases u; dsimp only [vIdx]; omega
      | inr k => dsimp only [vIdx]; omega
    · intro a ha; simp only [List.mem_singleton] at ha; subst ha
      simp [DiophAtom.wellFormed_const]
    · intro n t σ₀ h0 ht
      refine ⟨fun v => if v = N₀ then 0 else σ₀ v, fun v hv => by simp [show v ≠ N₀ by omega],
        fun a ha => by
          simp only [List.mem_singleton] at ha; subst ha; simp [DiophAtom.holds_const], ?_⟩
      cases idx with
      | inl u => cases u; simp [vIdx, show (0 : ℕ) ≠ N₀ by omega, h0]
      | inr k => simp [vIdx, show 1 + k.1 ≠ N₀ by omega, ht k]
    · intro n t σ h0 ht ha
      have hz : σ N₀ = 0 := ha (.const N₀ 0) (List.mem_singleton_self _)
      cases idx with
      | inl u => cases u; simp [vIdx, h0, hz]
      | inr k => simp [vIdx, ht k, hz]
  | const c =>
    intro N₀ hN₀
    refine ⟨N₀ + 2, [.const N₀ c.toNat, .const (N₀ + 1) (-c).toNat], N₀, N₀ + 1,
      by omega, by omega, by omega, ?_, ?_, ?_⟩
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> simp [DiophAtom.wellFormed_const]
    · intro n t σ₀ _ _
      refine ⟨fun v => if v = N₀ then c.toNat else if v = N₀ + 1 then (-c).toNat else σ₀ v,
        fun v hv => by simp [show v ≠ N₀ by omega, show v ≠ N₀ + 1 by omega], ?_, ?_⟩
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl <;> simp [DiophAtom.holds_const]
      · simp only [↓reduceIte, show N₀ + 1 ≠ N₀ by omega]; omega
    · intro n t σ _ _ ha
      have h1 : σ N₀ = c.toNat := ha _ (List.mem_cons_self ..)
      have h2 : σ (N₀ + 1) = (-c).toNat :=
        ha _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
      dsimp only; rw [h1, h2]; omega
  | sub _ _ ih₁ ih₂ =>
    intro N₀ hN₀
    obtain ⟨N₁, a₁, p₁, n₁, h01, hp₁, hn₁, hwf₁, hex₁, hsd₁⟩ := ih₁ N₀ hN₀
    obtain ⟨N₂, a₂, p₂, n₂, h12, hp₂, hn₂, hwf₂, hex₂, hsd₂⟩ := ih₂ N₁ (by omega)
    have hwf_mono : ∀ {N N'} {a : DiophAtom}, N ≤ N' → a.WellFormed N → a.WellFormed N' := by
      intro N N' a hle hw
      cases a <;> simp only [DiophAtom.wellFormed_const, DiophAtom.wellFormed_add,
        DiophAtom.wellFormed_mul] at hw ⊢ <;> omega
    have hhold_agree : ∀ {N} {a : DiophAtom} {σ₁ σ₂ : ℕ → ℕ},
        a.WellFormed N → (∀ v < N, σ₂ v = σ₁ v) → a.Holds σ₁ → a.Holds σ₂ := by
      intro N a σ₁ σ₂ hw hag hh
      cases a <;> simp only [DiophAtom.wellFormed_const, DiophAtom.wellFormed_add,
        DiophAtom.wellFormed_mul, DiophAtom.holds_const, DiophAtom.holds_add,
        DiophAtom.holds_mul] at hw hh ⊢
      · rw [hag _ hw]; exact hh
      · rw [hag _ hw.1, hag _ hw.2.1, hag _ hw.2.2]; exact hh
      · rw [hag _ hw.1, hag _ hw.2.1, hag _ hw.2.2]; exact hh
    refine ⟨N₂ + 2, a₁ ++ a₂ ++ [.add p₁ n₂ N₂, .add n₁ p₂ (N₂ + 1)], N₂, N₂ + 1,
      by omega, by omega, by omega, ?_, ?_, ?_⟩
    · intro a ha
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with (h1 | h2) | (rfl | rfl)
      · exact hwf_mono (by omega) (hwf₁ a h1)
      · exact hwf_mono (by omega) (hwf₂ a h2)
      · exact ⟨by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega⟩
    · intro n t σ₀ h0 ht
      obtain ⟨σ₁, hag₁, ha₁, hev₁⟩ := hex₁ n t σ₀ h0 ht
      have h0₁ : σ₁ 0 = n := (hag₁ 0 (by omega)).trans h0
      have ht₁ : ∀ k : Fin M, σ₁ (1 + k.1) = t k :=
        fun k => (hag₁ (1 + k.1) (by omega)).trans (ht k)
      obtain ⟨σ₂, hag₂, ha₂, hev₂⟩ := hex₂ n t σ₁ h0₁ ht₁
      let σ : ℕ → ℕ := fun v =>
        if v = N₂ then σ₂ p₁ + σ₂ n₂ else if v = N₂ + 1 then σ₂ n₁ + σ₂ p₂ else σ₂ v
      have hag_final : ∀ v < N₂, σ v = σ₂ v := fun v hv => by
        simp [σ, show v ≠ N₂ by omega, show v ≠ N₂ + 1 by omega]
      refine ⟨σ, fun v hv => (hag_final v (by omega)).trans ((hag₂ v (by omega)).trans (hag₁ v hv)),
        ?_, ?_⟩
      · intro a ha
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with (h1 | h2) | (rfl | rfl)
        · exact hhold_agree (hwf₁ a h1)
            (fun v hv => (hag_final v (by omega)).trans (hag₂ v hv)) (ha₁ a h1)
        · exact hhold_agree (hwf₂ a h2) hag_final (ha₂ a h2)
        · simp [DiophAtom.holds_add, σ, show p₁ ≠ N₂ by omega, show p₁ ≠ N₂ + 1 by omega,
            show n₂ ≠ N₂ by omega, show n₂ ≠ N₂ + 1 by omega]
        · simp [DiophAtom.holds_add, σ, show n₁ ≠ N₂ by omega, show n₁ ≠ N₂ + 1 by omega,
            show p₂ ≠ N₂ by omega, show p₂ ≠ N₂ + 1 by omega]
      · have hp1 : σ₂ p₁ = σ₁ p₁ := hag₂ p₁ hp₁
        have hn1 : σ₂ n₁ = σ₁ n₁ := hag₂ n₁ hn₁
        simp only [σ, ↓reduceIte, show N₂ + 1 ≠ N₂ by omega]
        push_cast; rw [hp1, hn1]; linarith
    · intro n t σ h0 ht ha
      have h1 := hsd₁ n t σ h0 ht fun a h =>
        ha a (List.mem_append_left _ (List.mem_append_left _ h))
      have h2 := hsd₂ n t σ h0 ht fun a h =>
        ha a (List.mem_append_left _ (List.mem_append_right _ h))
      have h3 : σ p₁ + σ n₂ = σ N₂ :=
        ha _ (List.mem_append_right _ (List.mem_cons_self ..))
      have h4 : σ n₁ + σ p₂ = σ (N₂ + 1) :=
        ha _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
      rw [← h3, ← h4]; push_cast; linarith
  | mul _ _ ih₁ ih₂ =>
    intro N₀ hN₀
    obtain ⟨N₁, a₁, p₁, n₁, h01, hp₁, hn₁, hwf₁, hex₁, hsd₁⟩ := ih₁ N₀ hN₀
    obtain ⟨N₂, a₂, p₂, n₂, h12, hp₂, hn₂, hwf₂, hex₂, hsd₂⟩ := ih₂ N₁ (by omega)
    have hwf_mono : ∀ {N N'} {a : DiophAtom}, N ≤ N' → a.WellFormed N → a.WellFormed N' := by
      intro N N' a hle hw
      cases a <;> simp only [DiophAtom.wellFormed_const, DiophAtom.wellFormed_add,
        DiophAtom.wellFormed_mul] at hw ⊢ <;> omega
    have hhold_agree : ∀ {N} {a : DiophAtom} {σ₁ σ₂ : ℕ → ℕ},
        a.WellFormed N → (∀ v < N, σ₂ v = σ₁ v) → a.Holds σ₁ → a.Holds σ₂ := by
      intro N a σ₁ σ₂ hw hag hh
      cases a <;> simp only [DiophAtom.wellFormed_const, DiophAtom.wellFormed_add,
        DiophAtom.wellFormed_mul, DiophAtom.holds_const, DiophAtom.holds_add,
        DiophAtom.holds_mul] at hw hh ⊢
      · rw [hag _ hw]; exact hh
      · rw [hag _ hw.1, hag _ hw.2.1, hag _ hw.2.2]; exact hh
      · rw [hag _ hw.1, hag _ hw.2.1, hag _ hw.2.2]; exact hh
    let newAtoms : List DiophAtom :=
      [.mul p₁ p₂ N₂, .mul n₁ n₂ (N₂ + 1), .mul p₁ n₂ (N₂ + 2), .mul n₁ p₂ (N₂ + 3),
       .add N₂ (N₂ + 1) (N₂ + 4), .add (N₂ + 2) (N₂ + 3) (N₂ + 5)]
    refine ⟨N₂ + 6, a₁ ++ a₂ ++ newAtoms, N₂ + 4, N₂ + 5,
      by omega, by omega, by omega, ?_, ?_, ?_⟩
    · intro a ha
      simp only [List.mem_append, newAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with (h1 | h2) | (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact hwf_mono (by omega) (hwf₁ a h1)
      · exact hwf_mono (by omega) (hwf₂ a h2)
      all_goals exact ⟨by omega, by omega, by omega⟩
    · intro n t σ₀ h0 ht
      obtain ⟨σ₁, hag₁, ha₁, hev₁⟩ := hex₁ n t σ₀ h0 ht
      have h0₁ : σ₁ 0 = n := (hag₁ 0 (by omega)).trans h0
      have ht₁ : ∀ k : Fin M, σ₁ (1 + k.1) = t k :=
        fun k => (hag₁ (1 + k.1) (by omega)).trans (ht k)
      obtain ⟨σ₂, hag₂, ha₂, hev₂⟩ := hex₂ n t σ₁ h0₁ ht₁
      let σ : ℕ → ℕ := fun v =>
        if v = N₂ then σ₂ p₁ * σ₂ p₂
        else if v = N₂ + 1 then σ₂ n₁ * σ₂ n₂
        else if v = N₂ + 2 then σ₂ p₁ * σ₂ n₂
        else if v = N₂ + 3 then σ₂ n₁ * σ₂ p₂
        else if v = N₂ + 4 then σ₂ p₁ * σ₂ p₂ + σ₂ n₁ * σ₂ n₂
        else if v = N₂ + 5 then σ₂ p₁ * σ₂ n₂ + σ₂ n₁ * σ₂ p₂
        else σ₂ v
      have hag_final : ∀ v < N₂, σ v = σ₂ v := fun v hv => by
        simp [σ, show v ≠ N₂ by omega, show v ≠ N₂ + 1 by omega, show v ≠ N₂ + 2 by omega,
          show v ≠ N₂ + 3 by omega, show v ≠ N₂ + 4 by omega, show v ≠ N₂ + 5 by omega]
      refine ⟨σ, fun v hv => (hag_final v (by omega)).trans ((hag₂ v (by omega)).trans (hag₁ v hv)),
        ?_, ?_⟩
      · intro a ha
        simp only [List.mem_append, newAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with (h1 | h2) | (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact hhold_agree (hwf₁ a h1)
            (fun v hv => (hag_final v (by omega)).trans (hag₂ v hv)) (ha₁ a h1)
        · exact hhold_agree (hwf₂ a h2) hag_final (ha₂ a h2)
        · simp only [DiophAtom.holds_mul, hag_final p₁ (by omega), hag_final p₂ (by omega), σ,
            ↓reduceIte]
        · simp only [DiophAtom.holds_mul, hag_final n₁ (by omega), hag_final n₂ (by omega), σ,
            show N₂ + 1 ≠ N₂ by omega, ↓reduceIte]
        · simp only [DiophAtom.holds_mul, hag_final p₁ (by omega), hag_final n₂ (by omega), σ,
            show N₂ + 2 ≠ N₂ by omega, show N₂ + 2 ≠ N₂ + 1 by omega, ↓reduceIte]
        · simp only [DiophAtom.holds_mul, hag_final n₁ (by omega), hag_final p₂ (by omega), σ,
            show N₂ + 3 ≠ N₂ by omega, show N₂ + 3 ≠ N₂ + 1 by omega,
            show N₂ + 3 ≠ N₂ + 2 by omega, ↓reduceIte]
        · simp only [DiophAtom.holds_add, σ, show N₂ + 1 ≠ N₂ by omega, show N₂ + 4 ≠ N₂ by omega,
            show N₂ + 4 ≠ N₂ + 1 by omega, show N₂ + 4 ≠ N₂ + 2 by omega,
            show N₂ + 4 ≠ N₂ + 3 by omega, ↓reduceIte]
        · simp only [DiophAtom.holds_add, σ, show N₂ + 2 ≠ N₂ by omega,
            show N₂ + 2 ≠ N₂ + 1 by omega, show N₂ + 3 ≠ N₂ by omega,
            show N₂ + 3 ≠ N₂ + 1 by omega, show N₂ + 3 ≠ N₂ + 2 by omega,
            show N₂ + 5 ≠ N₂ by omega, show N₂ + 5 ≠ N₂ + 1 by omega,
            show N₂ + 5 ≠ N₂ + 2 by omega, show N₂ + 5 ≠ N₂ + 3 by omega,
            show N₂ + 5 ≠ N₂ + 4 by omega, ↓reduceIte]
      · have hp1 : σ₂ p₁ = σ₁ p₁ := hag₂ p₁ hp₁
        have hn1 : σ₂ n₁ = σ₁ n₁ := hag₂ n₁ hn₁
        simp only [σ, show N₂ + 4 ≠ N₂ by omega, show N₂ + 4 ≠ N₂ + 1 by omega,
          show N₂ + 4 ≠ N₂ + 2 by omega, show N₂ + 4 ≠ N₂ + 3 by omega,
          show N₂ + 5 ≠ N₂ by omega, show N₂ + 5 ≠ N₂ + 1 by omega,
          show N₂ + 5 ≠ N₂ + 2 by omega, show N₂ + 5 ≠ N₂ + 3 by omega,
          show N₂ + 5 ≠ N₂ + 4 by omega, ↓reduceIte]
        push_cast; rw [hp1, hn1, ← hev₁, ← hev₂]; ring
    · intro n t σ h0 ht ha
      have h1 := hsd₁ n t σ h0 ht fun a h =>
        ha a (List.mem_append_left _ (List.mem_append_left _ h))
      have h2 := hsd₂ n t σ h0 ht fun a h =>
        ha a (List.mem_append_left _ (List.mem_append_right _ h))
      have hm1 : σ p₁ * σ p₂ = σ N₂ :=
        ha (.mul p₁ p₂ N₂) (List.mem_append_right _ (by simp [newAtoms]))
      have hm2 : σ n₁ * σ n₂ = σ (N₂ + 1) :=
        ha (.mul n₁ n₂ (N₂ + 1)) (List.mem_append_right _ (by simp [newAtoms]))
      have hm3 : σ p₁ * σ n₂ = σ (N₂ + 2) :=
        ha (.mul p₁ n₂ (N₂ + 2)) (List.mem_append_right _ (by simp [newAtoms]))
      have hm4 : σ n₁ * σ p₂ = σ (N₂ + 3) :=
        ha (.mul n₁ p₂ (N₂ + 3)) (List.mem_append_right _ (by simp [newAtoms]))
      have ha1 : σ N₂ + σ (N₂ + 1) = σ (N₂ + 4) :=
        ha (.add N₂ (N₂ + 1) (N₂ + 4)) (List.mem_append_right _ (by simp [newAtoms]))
      have ha2 : σ (N₂ + 2) + σ (N₂ + 3) = σ (N₂ + 5) :=
        ha (.add (N₂ + 2) (N₂ + 3) (N₂ + 5)) (List.mem_append_right _ (by simp [newAtoms]))
      rw [← ha1, ← ha2, ← hm1, ← hm2, ← hm3, ← hm4]
      push_cast; rw [← h1, ← h2]; ring

/-- Any univariate Diophantine set `S ⊆ ℕ` compiles into a FIXED template `(numVars, fixedAtoms)`
such that `n ∈ S ↔ DiophSat ⟨numVars, .const 0 n :: fixedAtoms⟩`. -/
theorem dioph_to_fixed_template {S : Set (Unit → ℕ)} (hS : Dioph S) :
    ∃ (numVars : ℕ) (fixedAtoms : List DiophAtom),
      0 < numVars ∧ (∀ a ∈ fixedAtoms, a.WellFormed numVars) ∧
      ∀ n : ℕ, (fun _ : Unit => n) ∈ S ↔ DiophSat ⟨numVars, .const 0 n :: fixedAtoms⟩ := by
  classical
  obtain ⟨β, p, hp⟩ := hS
  obtain ⟨s, hs⟩ := isPoly_depends_finset p.2
  let sβ : Finset β := s.biUnion fun x => match x with | .inl _ => ∅ | .inr b => {b}
  let M := sβ.card
  let e : Fin M ≃ sβ := ((Fintype.equivFin sβ).trans (finCongr (Fintype.card_coe sβ))).symm
  let g : Unit ⊕ β → Unit ⊕ Fin M := fun x =>
    match x with
    | .inl u => .inl u
    | .inr b => if hb : b ∈ sβ then .inr (e.symm ⟨b, hb⟩) else .inl ()
  let q : Poly (Unit ⊕ Fin M) := p.map g
  have hq_iff : ∀ n : ℕ, (fun _ : Unit => n) ∈ S ↔ ∃ t : Fin M →
    ℕ, q (Sum.elim (fun _ => n) t) = 0 := by
    intro n
    rw [hp]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨fun k => t (e k).1, ?_⟩
      change p (Sum.elim (fun _ => n) (fun k => t (e k).1) ∘ g) = 0
      rw [← ht]
      refine hs _ _ fun a ha => ?_
      cases a with
      | inl u => cases u; rfl
      | inr b =>
        have hb : b ∈ sβ := Finset.mem_biUnion.mpr ⟨.inr b, ha, Finset.mem_singleton_self b⟩
        simp [g, hb]
    · rintro ⟨t, ht⟩
      let t' : β → ℕ := fun b => if hb : b ∈ sβ then t (e.symm ⟨b, hb⟩) else 0
      refine ⟨t', ?_⟩
      change p (Sum.elim (fun _ => n) t ∘ g) = 0 at ht
      rw [← ht]
      refine hs _ _ fun a ha => ?_
      cases a with
      | inl u => cases u; rfl
      | inr b =>
        have hb : b ∈ sβ := Finset.mem_biUnion.mpr ⟨.inr b, ha, Finset.mem_singleton_self b⟩
        simp [g, t', hb]
  obtain ⟨N₁, atoms, posV, negV, hle, hpos, hneg, hwf, hex, hsd⟩ :=
    isPoly_compile_fin q.2 (1 + M) le_rfl
  let finalAtoms : List DiophAtom := atoms ++ [.const N₁ 0, .add posV N₁ negV]
  refine ⟨N₁ + 1, finalAtoms, by omega, ?_, fun n => ?_⟩
  · intro a ha
    simp only [finalAtoms, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ha | rfl | rfl
    · have hw := hwf a ha
      cases a <;> simp only [DiophAtom.wellFormed_const, DiophAtom.wellFormed_add,
        DiophAtom.wellFormed_mul] at hw ⊢ <;> omega
    · exact Nat.lt_succ_self N₁
    · exact ⟨by omega, by omega, by omega⟩
  · rw [hq_iff n]
    constructor
    · rintro ⟨t, ht⟩
      let σ₀ : ℕ → ℕ := fun v =>
        if v = 0 then n else if h : v - 1 < M then t ⟨v - 1, h⟩ else 0
      obtain ⟨σ₁, hag₁, ha₁, hev₁⟩ := hex n t σ₀ (by simp [σ₀]) (fun k => by
        simp [σ₀, k.2])
      let σ : ℕ → ℕ := fun v => if v = N₁ then 0 else σ₁ v
      have hwf_all : ∀ a ∈ (DiophAtom.const 0 n :: finalAtoms), a.WellFormed (N₁ + 1) := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact Nat.zero_lt_succ N₁
        · simp only [finalAtoms, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha'
          rcases ha' with h1 | rfl | rfl
          · have hw := hwf a h1
            cases a <;> simp only [DiophAtom.wellFormed_const, DiophAtom.wellFormed_add,
              DiophAtom.wellFormed_mul] at hw ⊢ <;> omega
          · exact Nat.lt_succ_self N₁
          · exact ⟨by omega, by omega, by omega⟩
      refine ⟨hwf_all, σ, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha'
      · simp only [DiophAtom.holds_const, σ, show (0 : ℕ) ≠ N₁ by omega, ↓reduceIte]
        exact (hag₁ 0 (by omega)).trans (by simp [σ₀])
      · simp only [finalAtoms, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha'
        rcases ha' with h1 | rfl | rfl
        · have hw := hwf a h1
          have hh := ha₁ a h1
          cases a with
          | const i k =>
            simp only [DiophAtom.wellFormed_const, DiophAtom.holds_const] at hw hh ⊢
            simp [σ, show i ≠ N₁ by omega, hh]
          | add i j k =>
            simp only [DiophAtom.wellFormed_add, DiophAtom.holds_add] at hw hh ⊢
            simp [σ, show i ≠ N₁ by omega, show j ≠ N₁ by omega, show k ≠ N₁ by omega, hh]
          | mul i j k =>
            simp only [DiophAtom.wellFormed_mul, DiophAtom.holds_mul] at hw hh ⊢
            simp [σ, show i ≠ N₁ by omega, show j ≠ N₁ by omega, show k ≠ N₁ by omega, hh]
        · simp [DiophAtom.holds_const, σ]
        · simp only [DiophAtom.holds_add, σ, show posV ≠ N₁ by omega, show negV ≠ N₁ by omega,
            ↓reduceIte, add_zero]
          have : (σ₁ posV : ℤ) - (σ₁ negV : ℤ) = 0 := hev₁.trans ht
          omega
    · rintro ⟨_, σ, hσ⟩
      have h0 : σ 0 = n := hσ (.const 0 n) (List.mem_cons_self ..)
      have ha : ∀ a ∈ atoms, a.Holds σ := fun a h =>
        hσ a (List.mem_cons_of_mem _ (List.mem_append_left _ h))
      have hz : σ N₁ = 0 :=
        hσ _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)))
      have heq : σ posV + σ N₁ = σ negV :=
        hσ _ (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_singleton_self _))))
      let t : Fin M → ℕ := fun k => σ (1 + k.1)
      refine ⟨t, ?_⟩
      have hq0 := hsd n t σ h0 (fun _ => rfl) ha
      change (σ posV : ℤ) - (σ negV : ℤ) = q (Sum.elim (fun _ => n) t) at hq0
      omega

section FixedUniversalMPCP

open Relation Turing TM0 Cslib.PostCorrespondence Cslib.PostCorrespondence.OfTM0
  Cslib.PostCorrespondence.OfTM0.Letter

private def tm0Word {Γ Λ : Type*} (x : Letter Γ Λ) (L R : List Γ) : List (Letter Γ Λ) :=
  lb :: (L.reverse.map sym ++ x :: (R.map sym ++ [rb]))

private def tm0IsActive {Γ Λ : Type*} : Letter Γ Λ → Prop
  | cell _ _ => True
  | halt => True
  | _ => False

private theorem tm0SplitActive {Γ Λ : Type*} {x y : Letter Γ Λ} (hy : tm0IsActive y) :
    ∀ {p s u v : List (Letter Γ Λ)}, (∀ z ∈ u, ¬tm0IsActive z) → (∀ z ∈ v, ¬tm0IsActive z) →
      p ++ y :: s = u ++ x :: v → p = u ∧ y = x ∧ s = v
  | [], s, [], v, _, _, h => ⟨rfl, List.cons.inj h⟩
  | [], s, z :: u, v, hu, _, h => by
    obtain ⟨rfl, -⟩ := List.cons.inj h
    exact absurd hy (hu y List.mem_cons_self)
  | z :: p, s, [], v, _, hv, h => by
    obtain ⟨-, h⟩ := List.cons.inj h
    exact absurd hy (hv y (h ▸ List.mem_append_right p List.mem_cons_self))
  | z :: p, s, z' :: u, v, hu, hv, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h₁, h₂, h₃⟩ := tm0SplitActive hy (fun w hw => hu w (List.mem_cons_of_mem _ hw)) hv h
    exact ⟨congrArg _ h₁, h₂, h₃⟩

private theorem tm0SplitWord {Γ Λ : Type*} {x y : Letter Γ Λ} {L R : List Γ}
    {p s : List (Letter Γ Λ)} (h : p ++ y :: s = tm0Word x L R) (hy : tm0IsActive y) :
    p = lb :: L.reverse.map sym ∧ y = x ∧ s = R.map sym ++ [rb] :=
  tm0SplitActive hy
    (fun _ hz => by
      rcases (List.mem_cons.mp hz).imp_right List.mem_map.mp with rfl | ⟨_, -, rfl⟩ <;> exact id)
    (fun _ hz => by
      rcases (List.mem_append.mp hz).imp List.mem_map.mp List.mem_singleton.mp with
        ⟨_, -, rfl⟩ | rfl <;> exact id)
    h

private theorem tm0Split1 {Γ Λ : Type*} {x y : Letter Γ Λ} {L R : List Γ}
    {p s : List (Letter Γ Λ)} (h : p ++ [y] ++ s = tm0Word x L R) (hy : tm0IsActive y) :
    p = lb :: L.reverse.map sym ∧ y = x ∧ s = R.map sym ++ [rb] :=
  tm0SplitWord (by rw [← h, List.append_assoc, List.singleton_append]) hy

private theorem tm0Split2 {Γ Λ : Type*} {x y z : Letter Γ Λ} {L R : List Γ}
    {p s : List (Letter Γ Λ)} (h : p ++ [y, z] ++ s = tm0Word x L R) (hy : tm0IsActive y) :
    p = lb :: L.reverse.map sym ∧ y = x ∧ z :: s = R.map sym ++ [rb] :=
  tm0SplitWord (by rw [← h]; simp only [List.append_assoc, List.cons_append, List.nil_append]) hy

private theorem tm0Split2' {Γ Λ : Type*} {x y z : Letter Γ Λ} {L R : List Γ}
    {p s : List (Letter Γ Λ)} (h : p ++ [z, y] ++ s = tm0Word x L R) (hy : tm0IsActive y) :
    p ++ [z] = lb :: L.reverse.map sym ∧ y = x ∧ s = R.map sym ++ [rb] :=
  tm0SplitWord (by rw [← h]; simp only [List.append_assoc, List.cons_append, List.nil_append]) hy

private theorem tm0Split3 {Γ Λ : Type*} {x y z w : Letter Γ Λ} {L R : List Γ}
    {p s : List (Letter Γ Λ)} (h : p ++ [z, y, w] ++ s = tm0Word x L R) (hy : tm0IsActive y) :
    p ++ [z] = lb :: L.reverse.map sym ∧ y = x ∧ w :: s = R.map sym ++ [rb] :=
  tm0SplitWord (by rw [← h]; simp only [List.append_assoc, List.cons_append, List.nil_append]) hy

private theorem tm0PeelRightSym {Γ Λ : Type*} {R : List Γ} {s : List (Letter Γ Λ)} {c : Γ}
    (h : sym c :: s = R.map sym ++ [rb]) : ∃ R', R = c :: R' ∧ s = R'.map sym ++ [rb] := by
  rcases R with _ | ⟨c', R'⟩ <;> cases h
  exact ⟨R', rfl, rfl⟩

private theorem tm0PeelRightRb {Γ Λ : Type*} {R : List Γ} {s : List (Letter Γ Λ)}
    (h : (rb : Letter Γ Λ) :: s = R.map sym ++ [rb]) : R = [] ∧ s = [] := by
  rcases R with _ | ⟨c', R'⟩ <;> cases h
  exact ⟨rfl, rfl⟩

private theorem tm0PeelLeftSym {Γ Λ : Type*} {L : List Γ} {p : List (Letter Γ Λ)} {c : Γ}
    (h : p ++ [sym c] = lb :: L.reverse.map sym) :
    ∃ L', L = c :: L' ∧ p = lb :: L'.reverse.map sym := by
  rcases L with _ | ⟨c', L'⟩
  · exact nomatch (List.append_inj' (s₂ := []) (t₂ := [lb]) h rfl).2
  · rw [List.reverse_cons, List.map_append, List.map_singleton, ← List.cons_append] at h
    obtain ⟨rfl, ⟨⟩⟩ := List.append_inj' h rfl
    exact ⟨L', rfl, rfl⟩

private theorem tm0PeelLeftLb {Γ Λ : Type*} {L : List Γ} {p : List (Letter Γ Λ)}
    (h : p ++ [lb] = lb :: L.reverse.map sym) : L = [] ∧ p = [] := by
  rcases L with _ | ⟨c', L'⟩
  · exact ⟨rfl, (List.append_inj' (s₂ := []) (t₂ := [lb]) h rfl).1⟩
  · rw [List.reverse_cons, List.map_append, List.map_singleton, ← List.cons_append] at h
    exact nomatch (List.append_inj' h rfl).2

private def tm0Good {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (l : List Γ) (w : List (Letter Γ Λ)) : Prop :=
  (∃ q a L R, StateTransition.Reaches (TM0.step M) (TM0.init l) (cfgOf q a L R) ∧
      w = tm0Word (cell q a) L R) ∨
    (Halts M l ∧ (w = [] ∨ ∃ L R, w = tm0Word halt L R))

private theorem tm0Good_of_rewrites {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    {M : TM0.Machine Γ Λ} {l : List Γ} {u v : List (Letter Γ Λ)}
    (hu : tm0Good M l u) (h : Rewrites (OfTM0.Rule M) u v) : tm0Good M l v := by
  obtain ⟨p, d, s, hd, rfl, rfl⟩ := h
  rcases hu with ⟨q, a, L, R, hr, hw⟩ | ⟨hh, hw | ⟨L, R, hw⟩⟩
  · cases hd with
    | stop hM =>
      obtain ⟨rfl, ⟨⟩, rfl⟩ := tm0Split1 hw trivial
      exact Or.inr ⟨⟨_, hr, step_of_eq_none hM L R⟩, Or.inr ⟨L, R, by simp [tm0Word]⟩⟩
    | @write _ _ q' b hM =>
      obtain ⟨rfl, ⟨⟩, rfl⟩ := tm0Split1 hw trivial
      exact Or.inl ⟨q', b, L, R, hr.tail (step_of_eq_write hM L R), by simp [tm0Word]⟩
    | @right _ _ q' c hM =>
      obtain ⟨rfl, ⟨⟩, hs⟩ := tm0Split2 hw trivial
      obtain ⟨R', rfl, rfl⟩ := tm0PeelRightSym hs
      exact Or.inl ⟨q', c, _ :: L, R', hr.tail (step_of_eq_right hM L (c :: R')),
        by simp [tm0Word]⟩
    | @rightEnd _ _ q' hM =>
      obtain ⟨rfl, ⟨⟩, hs⟩ := tm0Split2 hw trivial
      obtain ⟨rfl, rfl⟩ := tm0PeelRightRb hs
      exact Or.inl ⟨q', default, _ :: L, [], hr.tail (step_of_eq_right hM L []), by simp [tm0Word]⟩
    | @left _ _ q' c hM =>
      obtain ⟨hp, ⟨⟩, rfl⟩ := tm0Split2' hw trivial
      obtain ⟨L', rfl, rfl⟩ := tm0PeelLeftSym hp
      exact Or.inl ⟨q', c, L', _ :: R, hr.tail (step_of_eq_left hM (c :: L') R),
        by simp [tm0Word]⟩
    | @leftEnd _ _ q' hM =>
      obtain ⟨hp, ⟨⟩, rfl⟩ := tm0Split2' hw trivial
      obtain ⟨rfl, rfl⟩ := tm0PeelLeftLb hp
      exact Or.inl ⟨q', default, [], _ :: R, hr.tail (step_of_eq_left hM [] R), by simp [tm0Word]⟩
    | eatLeft _ => exact nomatch (tm0Split2' hw trivial).2.1
    | eatRight _ => exact nomatch (tm0Split2 hw trivial).2.1
    | finish => exact nomatch (tm0Split3 hw trivial).2.1
  · cases hd <;> simp at hw
  · cases hd with
    | stop _ | write _ => exact nomatch (tm0Split1 hw trivial).2.1
    | right _ _ | rightEnd _ => exact nomatch (tm0Split2 hw trivial).2.1
    | left _ _ | leftEnd _ => exact nomatch (tm0Split2' hw trivial).2.1
    | eatLeft _ =>
      obtain ⟨hp, -, rfl⟩ := tm0Split2' hw trivial
      obtain ⟨L', rfl, rfl⟩ := tm0PeelLeftSym hp
      exact Or.inr ⟨hh, Or.inr ⟨L', R, by simp [tm0Word]⟩⟩
    | eatRight _ =>
      obtain ⟨rfl, -, hs⟩ := tm0Split2 hw trivial
      obtain ⟨R', rfl, rfl⟩ := tm0PeelRightSym hs
      exact Or.inr ⟨hh, Or.inr ⟨L, R', by simp [tm0Word]⟩⟩
    | finish =>
      obtain ⟨hp, -, hs⟩ := tm0Split3 hw trivial
      obtain ⟨rfl, rfl⟩ := tm0PeelLeftLb hp
      obtain ⟨rfl, rfl⟩ := tm0PeelRightRb hs
      exact Or.inr ⟨hh, Or.inl rfl⟩

private theorem tm0Halt_reflTransGen {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    {M : TM0.Machine Γ Λ} :
    ∀ L R : List Γ, ReflTransGen (Rewrites (OfTM0.Rule M)) (tm0Word halt L R) []
  | c :: L, R => ReflTransGen.head ⟨lb :: L.reverse.map sym, ⟨[sym c, halt], [halt]⟩,
      R.map sym ++ [rb], OfTM0.Rule.eatLeft c, by simp [tm0Word], by simp [tm0Word]⟩
      (tm0Halt_reflTransGen L R)
  | [], c :: R => ReflTransGen.head ⟨[lb], ⟨[halt, sym c], [halt]⟩, R.map sym ++ [rb],
      OfTM0.Rule.eatRight c, by simp [tm0Word], by simp [tm0Word]⟩ (tm0Halt_reflTransGen [] R)
  | [], [] => ReflTransGen.single ⟨[], ⟨[lb, halt, rb], []⟩, [], OfTM0.Rule.finish, rfl, rfl⟩

private theorem tm0ReflTransGen_of_reaches {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    {M : TM0.Machine Γ Λ} {c c' : TM0.Cfg Γ Λ}
    (h : StateTransition.Reaches (TM0.step M) c c') (hc' : TM0.step M c' = none) :
    ∀ q a L R, c = cfgOf q a L R →
      ReflTransGen (Rewrites (OfTM0.Rule M)) (tm0Word (cell q a) L R) [] := by
  induction h using ReflTransGen.head_induction_on with
  | refl =>
    rintro q a L R rfl
    refine ReflTransGen.head ⟨lb :: L.reverse.map sym, ⟨[cell q a], [halt]⟩, R.map sym ++ [rb],
      OfTM0.Rule.stop (Option.map_eq_none_iff.mp hc'), by simp [tm0Word], by simp [tm0Word]⟩
      (tm0Halt_reflTransGen L R)
  | @head c₀ c₁ hstep _ ih =>
    rintro q a L R rfl
    rcases hM : M q a with _ | ⟨q', dir | b⟩
    · simp [Option.mem_def, step_of_eq_none hM] at hstep
    · cases dir with
      | left =>
        rw [Option.mem_def, step_of_eq_left hM, Option.some_inj] at hstep
        rcases L with _ | ⟨c', L'⟩
        · refine ReflTransGen.head ⟨[], ⟨[lb, cell q a], [lb, cell q' default, sym a]⟩,
            R.map sym ++ [rb], OfTM0.Rule.leftEnd hM, by simp [tm0Word], by simp [tm0Word]⟩
            (ih q' default [] (a :: R) hstep.symm)
        · refine ReflTransGen.head ⟨lb :: L'.reverse.map sym, ⟨[sym c', cell q a],
            [cell q' c', sym a]⟩, R.map sym ++ [rb], OfTM0.Rule.left c' hM, by simp [tm0Word],
            by simp [tm0Word]⟩ (ih q' c' L' (a :: R) hstep.symm)
      | right =>
        rw [Option.mem_def, step_of_eq_right hM, Option.some_inj] at hstep
        rcases R with _ | ⟨c', R'⟩
        · refine ReflTransGen.head ⟨lb :: L.reverse.map sym, ⟨[cell q a, rb],
            [sym a, cell q' default, rb]⟩, [], OfTM0.Rule.rightEnd hM, by simp [tm0Word],
            by simp [tm0Word]⟩ (ih q' default (a :: L) [] hstep.symm)
        · refine ReflTransGen.head ⟨lb :: L.reverse.map sym, ⟨[cell q a, sym c'],
            [sym a, cell q' c']⟩, R'.map sym ++ [rb], OfTM0.Rule.right c' hM, by simp [tm0Word],
            by simp [tm0Word]⟩ (ih q' c' (a :: L) R' hstep.symm)
    · rw [Option.mem_def, step_of_eq_write hM, Option.some_inj] at hstep
      refine ReflTransGen.head ⟨lb :: L.reverse.map sym, ⟨[cell q a], [cell q' b]⟩,
        R.map sym ++ [rb], OfTM0.Rule.write hM, by simp [tm0Word], by simp [tm0Word]⟩
        (ih q' b L R hstep.symm)

private theorem tm0_eval_dom_iff_fixed_mpcp {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    [Fintype Γ] [Fintype Λ] (M : TM0.Machine Γ Λ) (l : List Γ) :
    (TM0.eval M l).Dom ↔
      (⟨⟨[], tm0Word (cell default l.headI) [] l.tail⟩, OfTM0.dominoes M⟩ :
        MInstance (Letter Γ Λ)).Solvable := by
  rw [TM0.eval_dom_iff]
  constructor
  · rintro ⟨c, hr, hc⟩
    exact mSolvable_of_reflTransGen (fun d hd => OfTM0.mem_dominoes.mpr (Or.inl hd))
      (fun x => OfTM0.mem_dominoes.mpr (Or.inr ⟨x, rfl⟩))
      (tm0ReflTransGen_of_reaches hr hc _ _ _ _ (TM0.init_eq l))
  · intro h
    have hD (d : Domino (Letter Γ Λ)) (hd : d ∈ OfTM0.dominoes M) :
        OfTM0.Rule M d ∨ d.top = d.bottom :=
      (OfTM0.mem_dominoes.mp hd).imp_right fun ⟨_, hx⟩ => hx ▸ rfl
    have he (d : Domino (Letter Γ Λ)) (hd : d ∈ OfTM0.dominoes M) (hrb : rb ∈ d.top) :
        ∃ t, d.top = t ++ [rb] ∧ rb ∉ t := by
      rcases OfTM0.mem_dominoes.mp hd with hd | ⟨x, rfl⟩
      · cases hd with
        | rightEnd _ => exact ⟨[cell _ _], rfl, by simp⟩
        | finish => exact ⟨[lb, halt], rfl, by simp⟩
        | _ => simp at hrb
      · exact ⟨[], List.mem_singleton.mp hrb ▸ rfl, List.not_mem_nil⟩
    have hgood : ∀ w, ReflTransGen (Rewrites (OfTM0.Rule M))
        (tm0Word (cell default l.headI) [] l.tail) w → tm0Good M l w := fun w hw => by
      induction hw with
      | refl => exact Or.inl ⟨default, l.headI, [], l.tail, ReflTransGen.refl, rfl⟩
      | tail _ hstep ih => exact tm0Good_of_rewrites ih hstep
    have hrt := reflTransGen_of_mSolvable hD he (fun u hu => by
      rcases hgood u hu with ⟨q, a, L, R, -, rfl⟩ | ⟨-, rfl | ⟨L, R, rfl⟩⟩
      · exact Or.inr ⟨lb :: L.reverse.map sym ++ cell q a :: R.map sym, by simp [tm0Word], by simp⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨lb :: L.reverse.map sym ++ halt :: R.map sym, by simp [tm0Word], by simp⟩) h
    rcases hgood [] hrt with ⟨q, a, L, R, -, h⟩ | ⟨hh, -⟩
    · simp [tm0Word] at h
    · exact hh

private theorem flatMap_mpcp_solvable_iff {α : Type*} [Encodable α]
    (w : List α) (D : List (Domino α)) :
    (⟨⟨[], w.flatMap boolCode⟩,
      D.map fun d => ⟨d.top.flatMap boolCode, d.bottom.flatMap boolCode⟩⟩ :
        MInstance Bool).Solvable ↔
      (⟨⟨[], w⟩, D⟩ : MInstance α).Solvable := by
  have htops : ∀ ds : List (Domino α),
      tops (ds.map fun d => ⟨d.top.flatMap boolCode, d.bottom.flatMap boolCode⟩) =
        (tops ds).flatMap boolCode := fun ds => by
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      rw [List.map_cons, tops_cons, tops_cons, ih, List.flatMap_append]
  have hbots : ∀ ds : List (Domino α),
      bottoms (ds.map fun d => ⟨d.top.flatMap boolCode, d.bottom.flatMap boolCode⟩) =
        (bottoms ds).flatMap boolCode := fun ds => by
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      rw [List.map_cons, bottoms_cons, bottoms_cons, ih, List.flatMap_append]
  constructor
  · rintro ⟨es, hmem, heq⟩
    have hpre : ∀ l : List (Domino Bool),
        (∀ b ∈ l, b ∈ D.map fun d => ⟨d.top.flatMap boolCode, d.bottom.flatMap boolCode⟩) →
        ∃ l' : List (Domino α), (∀ a ∈ l', a ∈ D) ∧
          l'.map (fun d => ⟨d.top.flatMap boolCode, d.bottom.flatMap boolCode⟩) = l := by
      intro l
      induction l with
      | nil => intro _; exact ⟨[], fun _ h => absurd h List.not_mem_nil, rfl⟩
      | cons b tl ih =>
        intro h
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (h b List.mem_cons_self)
        obtain ⟨l', hl', rfl⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
        exact ⟨a :: l', List.forall_mem_cons.mpr ⟨ha, hl'⟩, rfl⟩
    obtain ⟨ds, hds, rfl⟩ := hpre es hmem
    refine ⟨ds, hds, flatMap_boolCode_injective ?_⟩
    simpa only [htops, hbots, List.nil_append, List.flatMap_append] using heq
  · rintro ⟨ds, hmem, heq⟩
    refine ⟨ds.map fun d => ⟨d.top.flatMap boolCode, d.bottom.flatMap boolCode⟩,
      List.forall_mem_map.mpr fun d hd => List.mem_map_of_mem (hmem d hd), ?_⟩
    simpa only [htops, hbots, List.nil_append, ← List.flatMap_append] using
      congrArg (fun l => l.flatMap boolCode) heq

end FixedUniversalMPCP

/-- **Hilbert's Tenth Problem is undecidable** (unconditional under standard Lean axioms):
no computable predicate decides satisfiability of elementary Diophantine systems over `ℕ`. -/
theorem hilbert_tenth_undecidable : ¬ ComputablePred DiophSat := by
  open Turing.TM0.Universal Cslib.PostCorrespondence Cslib.PostCorrespondence.OfTM0
    Cslib.PostCorrespondence.OfTM0.Letter in
  let D_univ : List (Domino Bool) :=
    (OfTM0.dominoes M₀').map fun d => ⟨d.top.flatMap boolCode, d.bottom.flatMap boolCode⟩
  let startBot : Nat.Partrec.Code → List Bool := fun c =>
    let l := input (Encodable.encode c)
    (tm0Word (cell (default : (S₀ : Set (Turing.TM1to0.Λ' M₁))) l.headI) [] l.tail).flatMap
      boolCode
  obtain ⟨numVars, fixedAtoms, _, _, hspec⟩ :=
    dioph_to_fixed_template (mpcp_fixed_dominoes_dioph D_univ)
  let red : Nat.Partrec.Code → DiophSystem := fun c =>
    ⟨numVars, .const 0 (base3Enc (startBot c)) :: fixedAtoms⟩
  have hprim : Primrec red := by
    let Γ₀ := Turing.TM2to1.Γ' Turing.PartrecToTM2.K' fun _ : Turing.PartrecToTM2.K' =>
      Turing.PartrecToTM2.Γ'
    let Λ₀ := (S₀ : Set (Turing.TM1to0.Λ' M₁))
    have hsym : Primrec (sym : Γ₀ → Letter Γ₀ Λ₀) := Primrec.dom_finite _
    have hcell : Primrec fun a : Γ₀ => (cell (default : Λ₀) a : Letter Γ₀ Λ₀) :=
      Primrec.dom_finite _
    have hw : Primrec fun l : List Γ₀ =>
        tm0Word (cell (default : Λ₀) l.headI) [] l.tail :=
      (Primrec.list_cons.comp (Primrec.const _) (Primrec.list_cons.comp
        (hcell.comp Primrec.list_headI) (Primrec.list_append.comp
          (Primrec.list_map Primrec.list_tail (hsym.comp Primrec.snd).to₂)
          (Primrec.const _)))).of_eq fun _ => rfl
    have hbot : Primrec startBot :=
      (Primrec.list_flatMap (hw.comp (primrec_input.comp Primrec.encode))
        (primrec_boolCode.comp Primrec.snd).to₂).of_eq fun _ => rfl
    have hhead : Primrec fun c : Nat.Partrec.Code => DiophAtom.const 0 (base3Enc (startBot c)) :=
      primrec_diophAtom_const.comp (Primrec.const 0) (primrec_base3Enc.comp hbot)
    exact (primrec_diophSystem_mk.comp (Primrec.const numVars)
      (Primrec.list_cons.comp hhead (Primrec.const fixedAtoms))).of_eq fun _ => rfl
  have hiff : ∀ c : Nat.Partrec.Code, (c.eval 0).Dom ↔ DiophSat (red c) := by
    intro c
    have hdom : (c.eval 0).Dom ↔ (⟨⟨[], startBot c⟩, D_univ⟩ : MInstance Bool).Solvable := by
      dsimp only [startBot, D_univ]
      rw [flatMap_mpcp_solvable_iff, ← tm0_eval_dom_iff_fixed_mpcp,
        Turing.TM0.Universal.eval_dom_iff, Denumerable.ofNat_encode]
    rw [hdom, ← hspec (base3Enc (startBot c))]
    simp only [Set.mem_ofPred_eq, MInstance.Solvable, List.nil_append]
    have hfold_top : ∀ ds : List (Fin D_univ.length),
        ds.foldl (fun acc j => 3 ^ D_univ[j.1].top.length * acc + base3Enc D_univ[j.1].top) 0 =
          base3Enc (tops (ds.map fun j => D_univ[j.1])) := by
      intro ds
      induction ds using List.reverseRecOn with
      | nil => rfl
      | append_singleton tl j ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, List.map_append,
          List.map_singleton, tops_append, tops_cons, tops_nil, List.append_nil, base3Enc_append]
    have hfold_bot : ∀ (w₀ : List Bool) (ds : List (Fin D_univ.length)),
        ds.foldl (fun acc j => 3 ^ D_univ[j.1].bottom.length * acc + base3Enc D_univ[j.1].bottom)
          (base3Enc w₀) =
          base3Enc (w₀ ++ bottoms (ds.map fun j => D_univ[j.1])) := by
      intro w₀ ds
      induction ds using List.reverseRecOn with
      | nil => simp [bottoms_nil]
      | append_singleton tl j ih =>
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, List.map_append,
          List.map_singleton, bottoms_append, bottoms_cons, bottoms_nil, List.append_nil,
          ← List.append_assoc, ← base3Enc_append]
    constructor
    · rintro ⟨ds, hmem, heq⟩
      have hex_idx : ∀ l : List (Domino Bool), (∀ d ∈ l, d ∈ D_univ) →
          ∃ is : List (Fin D_univ.length), is.map (fun j => D_univ[j.1]) = l := by
        intro l
        induction l with
        | nil => intro _; exact ⟨[], rfl⟩
        | cons d tl ih =>
          intro h
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (h d (List.mem_cons_self ..))
          obtain ⟨is, his⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
          exact ⟨⟨i, hi⟩ :: is, by simp [his]⟩
      obtain ⟨is, his⟩ := hex_idx ds hmem
      refine ⟨is, ?_⟩
      rw [hfold_top, hfold_bot, his, heq]
    · rintro ⟨is, his⟩
      rw [hfold_top, hfold_bot] at his
      exact ⟨is.map fun j => D_univ[j.1], fun d hd => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hd; exact List.getElem_mem j.2,
        base3Enc_injective his⟩
  intro hcomp
  exact ComputablePred.halting_problem 0
    (ComputablePred.computable_of_manyOneReducible ⟨red, hprim.to_comp, hiff⟩ hcomp)

end

end Papers.arxiv_2311_06582
