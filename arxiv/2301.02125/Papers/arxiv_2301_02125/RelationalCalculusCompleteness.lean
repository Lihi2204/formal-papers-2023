module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, David J. Pym,
   "Defining Logical Systems via Algebraic Constraints on Proofs", arXiv:2301.02125v3,
   https://arxiv.org/abs/2301.02125v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02125.RelationalCalculusTheory

import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Equiv.List
import Mathlib.ModelTheory.Encoding

/-!
# Completeness of Synthetic and Generated Relational Calculi

Proves completeness of $\mathrm{G3c}(\Omega)$ on atomic sequents for any tractable theory $\Omega$
via Herbrand saturation of hereditary decompositions (`G3cTheoryProves.of_metaConsequence`,
`g3cTheoryProves_iff_g3cProves`), and deduces the main soundness and completeness theorem for
generated relational calculi $\mathrm{R}(\Omega)$ (`relationalCalculus_sound_complete`) from
Section 5.2 of Alexander V. Gheorghiu and David J. Pym, *Defining Logical Systems via Algebraic
Constraints on Proofs* (`arXiv:2301.02125v3`).

## Main declarations

- `G3cTheoryProves.of_metaConsequence`: Herbrand completeness of $\mathrm{G3c}(\Omega)$ on atomic
  sequents for any tractable theory $\Omega$.
- `g3cTheoryProves_iff_g3cProves`: characterization $\Omega, \Pi \vdash_{\mathrm{G3c}} \Sigma
  \iff \Omega, \Pi \vdash_{\mathrm{G3c}(\Omega)} \Sigma$ for atomic multisets $\Pi, \Sigma$.
- `relationalCalculus_sound_complete`: soundness and completeness
  $\Gamma \vDash_{\mathcal{S}} \Delta \iff (x : \Gamma) \vdash_{\mathrm{R}(\Omega)} (x : \Delta)$
  for any tractable theory $\Omega$ defining a frame semantics $\mathcal{S}$.

## Source correspondence

- `main.tex` (Section 5.2, ,
  ): `G3cTheoryProves.of_metaConsequence`,
  `g3cTheoryProves_iff_g3cProves`, `relationalCalculus_sound_complete`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_02125

universe u v w u₁ u₂ u₃ u'

open FirstOrder Language Structure

/-! ### Herbrand Saturation and Completeness of $\mathrm{G3c}(\Omega)$ -/

section RelationalCalculusCompleteness

private theorem G3cTheoryProves.ax_of_mem {L : FirstOrder.Language.{u, v}} {V : Type w}
    {Ω Γ Δ : Multiset (MetaFormula L V)} {φ : MetaFormula L V}
    (hL : φ ∈ Γ) (hR : φ ∈ Δ) : G3cTheoryProves Ω Γ Δ := by
  obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hL
  obtain ⟨Δ', rfl⟩ := Multiset.exists_cons_of_mem hR; exact .ax φ Γ' Δ'

private theorem G3cTheoryProves.botL_of_mem {L : FirstOrder.Language.{u, v}} {V : Type w}
    {Ω Γ Δ : Multiset (MetaFormula L V)} (hL : .bot ∈ Γ) : G3cTheoryProves Ω Γ Δ := by
  obtain ⟨Γ', rfl⟩ := Multiset.exists_cons_of_mem hL; exact .botL Γ' Δ

private inductive DecompTree (L : FirstOrder.Language.{u, v}) (V : Type w) :
    Type (max u w) where
  | leaf : DecompTree L V
  | inst (t : L.Term V) (sub : DecompTree L V) : DecompTree L V
  | pair (l r : DecompTree L V) : DecompTree L V

private def encDecompTree {L : FirstOrder.Language.{u, v}} {V : Type w} :
    DecompTree L V → List (Option (Option (L.Term V)))
  | .leaf => [none]
  | .inst t s => some (some t) :: encDecompTree s
  | .pair l r => some none :: (encDecompTree l ++ encDecompTree r)

private theorem countable_decompTree {L : FirstOrder.Language.{u, v}} {V : Type w}
    [Countable (Σ n, L.Functions n)] [Countable V] : Countable (DecompTree L V) := by
  have hinj : Function.Injective (encDecompTree (L := L) (V := V)) := by
    have hpre : ∀ (t₁ t₂ : DecompTree L V) (r₁ r₂ : List (Option (Option (L.Term V)))),
        encDecompTree t₁ ++ r₁ = encDecompTree t₂ ++ r₂ → t₁ = t₂ ∧ r₁ = r₂ := by
      intro t₁; induction t₁ with
      | leaf =>
          intro t₂ r₁ r₂ h; cases t₂ with
          | leaf => simpa [encDecompTree] using h
          | inst _ _ | pair _ _ => simp [encDecompTree] at h
      | inst t s ih =>
          intro t₂ r₁ r₂ h; cases t₂ with
          | inst t' s' =>
              simp only [encDecompTree, List.cons_append, List.cons.injEq,
                Option.some.injEq] at h
              rcases h with ⟨rfl, hrest⟩; rcases ih s' r₁ r₂ hrest with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
          | leaf | pair _ _ => simp [encDecompTree] at h
      | pair l r ihl ihr =>
          intro t₂ r₁ r₂ h; cases t₂ with
          | pair l' r' =>
              simp only [encDecompTree, List.cons_append, List.cons.injEq, List.append_assoc,
                true_and] at h
              rcases ihl l' (encDecompTree r ++ r₁) (encDecompTree r' ++ r₂) h with ⟨rfl, hrest⟩
              rcases ihr r' r₁ r₂ hrest with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
          | leaf | inst _ _ => simp [encDecompTree] at h
    intro t₁ t₂ h; exact (hpre t₁ t₂ [] [] (by simpa using h)).1
  exact Function.Injective.countable hinj

private theorem exists_fresh_var {L : FirstOrder.Language.{u, v}} {V : Type w} [Infinite V]
    (Γ Δ : Multiset (MetaFormula L V)) : ∃ y : V, y ∉ sequentFreeVars Γ Δ := by
  classical
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (sequentFreeVarsFinset Γ Δ)
  exact ⟨y, by rwa [← coe_sequentFreeVarsFinset, Finset.mem_coe]⟩

private theorem polarity_substAll {L : FirstOrder.Language.{u, v}} {V : Type w}
    {k k' : ℕ} (ρ : V ⊕ Fin k → L.Term (V ⊕ Fin k')) (ψ : BoundedMetaFormula L V k) :
    (IsPositive (BoundedMetaFormula.substAll ρ ψ) ↔ IsPositive ψ) ∧
    (IsNegative (BoundedMetaFormula.substAll ρ ψ) ↔ IsNegative ψ) ∧
    polarityAlternation (BoundedMetaFormula.substAll ρ ψ) = polarityAlternation ψ := by
  induction ψ generalizing k' with
  | atom _ _ | bot => exact ⟨Iff.rfl, Iff.rfl, rfl⟩
  | and _ _ ih₁ ih₂ =>
      rcases ih₁ ρ with ⟨hp₁, hn₁, ha₁⟩; rcases ih₂ ρ with ⟨hp₂, hn₂, ha₂⟩
      refine ⟨and_congr hp₁ hp₂, and_congr hn₁ hn₂, ?_⟩
      change max _ _ = max _ _; rw [ha₁, ha₂]
  | or _ _ ih₁ ih₂ =>
      rcases ih₁ ρ with ⟨hp₁, _, ha₁⟩; rcases ih₂ ρ with ⟨hp₂, _, ha₂⟩
      refine ⟨and_congr hp₁ hp₂, Iff.rfl, ?_⟩
      change max _ _ = max _ _; rw [ha₁, ha₂]
  | imp _ _ ih₁ ih₂ =>
      rcases ih₁ ρ with ⟨hp₁, hn₁, ha₁⟩; rcases ih₂ ρ with ⟨hp₂, hn₂, ha₂⟩
      refine ⟨and_congr hn₁ hp₂, and_congr hp₁ hn₂, ?_⟩
      change 1 + max _ _ = 1 + max _ _; rw [ha₁, ha₂]
  | all _ ih =>
      rcases ih (BoundedMetaFormula.liftSubstMap ρ) with ⟨_, hn, ha⟩; exact ⟨Iff.rfl, hn, ha⟩
  | ex _ ih =>
      rcases ih (BoundedMetaFormula.liftSubstMap ρ) with ⟨hp, _, ha⟩; exact ⟨hp, Iff.rfl, ha⟩

private theorem isTractableClause_openZero {L : FirstOrder.Language.{u, v}} {V : Type w}
    {φ : BoundedMetaFormula L V 1} (t : L.Term V) (h : IsTractableClause φ) :
    IsTractableClause (φ.openZero t) := by
  suffices ∀ {k k' : ℕ} (ρ : V ⊕ Fin k → L.Term (V ⊕ Fin k')) (ψ : BoundedMetaFormula L V k),
      IsTractableClause ψ → IsTractableClause (BoundedMetaFormula.substAll ρ ψ) from this _ φ h
  intro k k' ρ ψ
  induction ψ generalizing k' with
  | atom _ _ | bot => intro _; exact ⟨trivial, rfl⟩
  | and _ _ ih₁ ih₂ => intro ⟨h₁, h₂⟩; exact ⟨ih₁ ρ h₁, ih₂ ρ h₂⟩
  | or ψ₁ ψ₂ _ _ =>
      intro ⟨hp, ha⟩; have hpol := polarity_substAll ρ (.or ψ₁ ψ₂)
      exact ⟨hpol.1.mpr hp, hpol.2.2.trans ha⟩
  | imp ψ₁ ψ₂ _ _ =>
      have h1 := polarity_substAll ρ ψ₁; have h2 := polarity_substAll ρ ψ₂
      rintro (⟨hp₁, ha₁, hn₂, ha₂⟩ | ⟨hn₁, ha₁, hp₂, ha₂⟩)
      · exact Or.inl ⟨h1.1.mpr hp₁, by simpa [h1.2.2] using ha₁,
          h2.2.1.mpr hn₂, by simpa [h2.2.2] using ha₂⟩
      · exact Or.inr ⟨h1.2.1.mpr hn₁, by simpa [h1.2.2] using ha₁,
          h2.1.mpr hp₂, by simpa [h2.2.2] using ha₂⟩
  | all _ ih => intro hψ; exact ih (BoundedMetaFormula.liftSubstMap ρ) hψ
  | ex ψ _ =>
      intro ⟨hp, ha⟩; have hpol := polarity_substAll ρ (.ex ψ)
      exact ⟨hpol.1.mpr hp, hpol.2.2.trans ha⟩

/-- Semantic matching predicate induced by a `DecompTree` witness on a formula `φ` placed on the
left (`side = true`) or right (`side = false`) relative to `(LSet, RSet)`. -/
private def MatchesTree {L : FirstOrder.Language.{u, v}} {V : Type w}
    (LSet RSet : Set (MetaFormula L V)) :
    Bool → MetaFormula L V → DecompTree L V → Prop
  | true, .atom R ts, _ => BoundedMetaFormula.atom R ts ∈ LSet
  | false, .atom R ts, _ => BoundedMetaFormula.atom R ts ∈ RSet
  | true, .bot, _ => .bot ∈ LSet
  | false, .bot, _ => .bot ∈ RSet
  | true, .and φ ψ, d =>
      match d with
      | .pair dl dr => MatchesTree LSet RSet true φ dl ∧ MatchesTree LSet RSet true ψ dr
      | .leaf => True
      | .inst _ _ => True
  | false, .and φ ψ, d =>
      match d with
      | .pair dl dr => MatchesTree LSet RSet false φ dl ∨ MatchesTree LSet RSet false ψ dr
      | .leaf => True
      | .inst _ _ => True
  | true, .or φ ψ, d =>
      match d with
      | .pair dl dr => MatchesTree LSet RSet true φ dl ∨ MatchesTree LSet RSet true ψ dr
      | .leaf => True
      | .inst _ _ => True
  | false, .or φ ψ, d =>
      match d with
      | .pair dl dr => MatchesTree LSet RSet false φ dl ∧ MatchesTree LSet RSet false ψ dr
      | .leaf => True
      | .inst _ _ => True
  | true, .imp φ ψ, d =>
      match d with
      | .pair dl dr => MatchesTree LSet RSet false φ dl ∨ MatchesTree LSet RSet true ψ dr
      | .leaf => True
      | .inst _ _ => True
  | false, .imp φ ψ, d =>
      match d with
      | .pair dl dr => MatchesTree LSet RSet true φ dl ∧ MatchesTree LSet RSet false ψ dr
      | .leaf => True
      | .inst _ _ => True
  | true, .all φ, d =>
      match d with
      | .inst t sub => MatchesTree LSet RSet true (φ.openZero t) sub
      | .leaf => True
      | .pair _ _ => True
  | false, .all φ, sub => ∃ y : V, MatchesTree LSet RSet false (φ.openZero (.var y)) sub
  | true, .ex φ, sub => ∃ y : V, MatchesTree LSet RSet true (φ.openZero (.var y)) sub
  | false, .ex φ, d =>
      match d with
      | .inst t sub => MatchesTree LSet RSet false (φ.openZero t) sub
      | .leaf => True
      | .pair _ _ => True
termination_by _ φ _ => φ.size

private theorem matchesTree_mono {L : FirstOrder.Language.{u, v}} {V : Type w}
    {L₁ L₂ R₁ R₂ : Set (MetaFormula L V)} (hL : L₁ ⊆ L₂) (hR : R₁ ⊆ R₂) :
    ∀ (k : ℕ) (b : Bool) (φ : MetaFormula L V) (d : DecompTree L V),
      φ.size ≤ k → MatchesTree L₁ R₁ b φ d → MatchesTree L₂ R₂ b φ d := by
  intro k; induction k with
  | zero => intro _ φ _ hsz; exfalso; have := φ.size_pos; omega
  | succ k ih =>
      intro b φ d hsz hm; cases b with
      | true =>
          cases φ with
          | atom _ _ | bot => rw [MatchesTree] at hm ⊢; exact hL hm
          | and ψ₁ ψ₂ =>
              cases d with
              | pair dl dr =>
                  rw [MatchesTree] at hm ⊢
                  exact ⟨ih true ψ₁ dl (by simp at hsz; omega) hm.1,
                    ih true ψ₂ dr (by simp at hsz; omega) hm.2⟩
              | leaf | inst _ _ => rw [MatchesTree]; trivial
          | or ψ₁ ψ₂ =>
              cases d with
              | pair dl dr =>
                  rw [MatchesTree] at hm ⊢
                  exact hm.imp (ih true ψ₁ dl (by simp at hsz; omega))
                    (ih true ψ₂ dr (by simp at hsz; omega))
              | leaf | inst _ _ => rw [MatchesTree]; trivial
          | imp ψ₁ ψ₂ =>
              cases d with
              | pair dl dr =>
                  rw [MatchesTree] at hm ⊢
                  exact hm.imp (ih false ψ₁ dl (by simp at hsz; omega))
                    (ih true ψ₂ dr (by simp at hsz; omega))
              | leaf | inst _ _ => rw [MatchesTree]; trivial
          | all ψ =>
              cases d with
              | inst t sub =>
                  rw [MatchesTree] at hm ⊢
                  exact ih true (ψ.openZero t) sub (by simp at hsz ⊢; omega) hm
              | leaf | pair _ _ => rw [MatchesTree]; trivial
          | ex ψ =>
              rw [MatchesTree] at hm ⊢; rcases hm with ⟨y, hy⟩
              exact ⟨y, ih true (ψ.openZero (.var y)) d (by simp at hsz ⊢; omega) hy⟩
      | false =>
          cases φ with
          | atom _ _ | bot => rw [MatchesTree] at hm ⊢; exact hR hm
          | and ψ₁ ψ₂ =>
              cases d with
              | pair dl dr =>
                  rw [MatchesTree] at hm ⊢
                  exact hm.imp (ih false ψ₁ dl (by simp at hsz; omega))
                    (ih false ψ₂ dr (by simp at hsz; omega))
              | leaf | inst _ _ => rw [MatchesTree]; trivial
          | or ψ₁ ψ₂ =>
              cases d with
              | pair dl dr =>
                  rw [MatchesTree] at hm ⊢
                  exact ⟨ih false ψ₁ dl (by simp at hsz; omega) hm.1,
                    ih false ψ₂ dr (by simp at hsz; omega) hm.2⟩
              | leaf | inst _ _ => rw [MatchesTree]; trivial
          | imp ψ₁ ψ₂ =>
              cases d with
              | pair dl dr =>
                  rw [MatchesTree] at hm ⊢
                  exact ⟨ih true ψ₁ dl (by simp at hsz; omega) hm.1,
                    ih false ψ₂ dr (by simp at hsz; omega) hm.2⟩
              | leaf | inst _ _ => rw [MatchesTree]; trivial
          | all ψ =>
              rw [MatchesTree] at hm ⊢; rcases hm with ⟨y, hy⟩
              exact ⟨y, ih false (ψ.openZero (.var y)) d (by simp at hsz ⊢; omega) hy⟩
          | ex ψ =>
              cases d with
              | inst t sub =>
                  rw [MatchesTree] at hm ⊢
                  exact ih false (ψ.openZero t) sub (by simp at hsz ⊢; omega) hm
              | leaf | pair _ _ => rw [MatchesTree]; trivial

private theorem HereditaryDecomp.add_inert {L : FirstOrder.Language.{u, v}} {V : Type w}
    {Γ Δ A B A₀ B₀ : Multiset (MetaFormula L V)}
    {ps : List (Multiset (MetaFormula L V) × Multiset (MetaFormula L V))}
    (hA₀ : AllMetaAtoms A₀) (hB₀ : AllMetaAtoms B₀)
    (hd : HereditaryDecomp (A₀ + Γ) (B₀ + Δ) A B ps) :
    HereditaryDecomp Γ Δ (A + A₀) (B + B₀) ps := by
  induction hd with
  | @done A' B' hA' hB' =>
      rw [← add_assoc A' A₀ Γ, ← add_assoc B' B₀ Δ]
      exact .done (fun φ hφ ↦ (Multiset.mem_add.mp hφ).elim (hA' φ) (hA₀ φ))
        (fun ψ hψ ↦ (Multiset.mem_add.mp hψ).elim (hB' ψ) (hB₀ ψ))
  | andL _ ih =>
      rw [Multiset.cons_add]; exact .andL (by simpa only [Multiset.cons_add] using ih)
  | andR _ _ ih₁ ih₂ =>
      rw [Multiset.cons_add]
      exact .andR (by simpa only [Multiset.cons_add] using ih₁)
        (by simpa only [Multiset.cons_add] using ih₂)
  | orL _ _ ih₁ ih₂ =>
      rw [Multiset.cons_add]
      exact .orL (by simpa only [Multiset.cons_add] using ih₁)
        (by simpa only [Multiset.cons_add] using ih₂)
  | orR _ ih =>
      rw [Multiset.cons_add]; exact .orR (by simpa only [Multiset.cons_add] using ih)
  | impL _ _ ih₁ ih₂ =>
      rw [Multiset.cons_add]
      exact .impL (by simpa only [Multiset.cons_add] using ih₁)
        (by simpa only [Multiset.cons_add] using ih₂)
  | impR _ ih =>
      rw [Multiset.cons_add]; exact .impR (by simpa only [Multiset.cons_add] using ih)
  | allL t _ ih =>
      rw [Multiset.cons_add]; exact .allL t (by simpa only [Multiset.cons_add] using ih)
  | @allR φ y A' B' ps hy _ ih =>
      rw [Multiset.cons_add]
      exact .allR y (by simpa only [add_assoc] using hy)
        (by simpa only [Multiset.cons_add] using ih)
  | @exL φ y A' B' ps hy _ ih =>
      rw [Multiset.cons_add]
      exact .exL y (by simpa only [add_assoc] using hy)
        (by simpa only [Multiset.cons_add] using ih)
  | exR t _ ih =>
      rw [Multiset.cons_add]; exact .exR t (by simpa only [Multiset.cons_add] using ih)

private def taskLeft {L : FirstOrder.Language.{u, v}} {V : Type w} :
    List (Bool × MetaFormula L V × DecompTree L V) → Multiset (MetaFormula L V)
  | [] => 0
  | (true, φ, _) :: ts => φ ::ₘ taskLeft ts
  | (false, _, _) :: ts => taskLeft ts

private def taskRight {L : FirstOrder.Language.{u, v}} {V : Type w} :
    List (Bool × MetaFormula L V × DecompTree L V) → Multiset (MetaFormula L V)
  | [] => 0
  | (true, _, _) :: ts => taskRight ts
  | (false, φ, _) :: ts => φ ::ₘ taskRight ts

private def taskSize {L : FirstOrder.Language.{u, v}} {V : Type w} :
    List (Bool × MetaFormula L V × DecompTree L V) → ℕ
  | [] => 0
  | (_, φ, _) :: ts => φ.size + taskSize ts

private theorem hereditaryDecomp_nil {L : FirstOrder.Language.{u, v}} {V : Type w}
    (Γ Δ : Multiset (MetaFormula L V)) :
    HereditaryDecomp Γ Δ (taskLeft ([] : List (Bool × MetaFormula L V × DecompTree L V)))
      (taskRight ([] : List (Bool × MetaFormula L V × DecompTree L V))) [(Γ, Δ)] := by
  have hd : HereditaryDecomp Γ Δ 0 0 [(0 + Γ, 0 + Δ)] :=
    HereditaryDecomp.done (fun _ h ↦ absurd h (Multiset.notMem_zero _))
      (fun _ h ↦ absurd h (Multiset.notMem_zero _))
  simpa [taskLeft, taskRight] using hd

private theorem exists_hereditaryDecomp_for_tasks {L : FirstOrder.Language.{u, v}} {V : Type w}
    [Infinite V] :
    ∀ (m : ℕ) (ts : List (Bool × MetaFormula L V × DecompTree L V))
      (Γ Δ : Multiset (MetaFormula L V)),
      taskSize ts ≤ m →
      ∃ ps, HereditaryDecomp Γ Δ (taskLeft ts) (taskRight ts) ps ∧
        ∀ p ∈ ps, Γ ⊆ p.1 ∧ Δ ⊆ p.2 ∧
          ∀ x ∈ ts, MatchesTree {χ | χ ∈ p.1} {ψ | ψ ∈ p.2} x.1 x.2.1 x.2.2 := by
  intro m; induction m with
  | zero =>
      intro ts Γ Δ hsz; cases ts with
      | nil =>
          refine ⟨[(Γ, Δ)], hereditaryDecomp_nil Γ Δ, fun p hp ↦ ?_⟩
          simp only [List.mem_singleton] at hp; subst hp
          exact ⟨fun _ h ↦ h, fun _ h ↦ h, fun _ hx ↦ absurd hx List.not_mem_nil⟩
      | cons x xs =>
          rcases x with ⟨_, φ, _⟩; simp only [taskSize] at hsz; have := φ.size_pos; omega
  | succ m ih =>
      intro ts Γ Δ hsz; cases ts with
      | nil =>
          refine ⟨[(Γ, Δ)], hereditaryDecomp_nil Γ Δ, fun p hp ↦ ?_⟩
          simp only [List.mem_singleton] at hp; subst hp
          exact ⟨fun _ h ↦ h, fun _ h ↦ h, fun _ hx ↦ absurd hx List.not_mem_nil⟩
      | cons x xs =>
          rcases x with ⟨b, φ, d⟩
          cases b with
          | true =>
              cases φ with
              | atom R ts' =>
                  rcases ih xs (.atom R ts' ::ₘ Γ) Δ (by simp [taskSize] at hsz; omega) with
                    ⟨ps, hhd, hinv⟩
                  have hhd' := HereditaryDecomp.add_inert (A₀ := {.atom R ts'}) (B₀ := 0)
                    (fun χ hχ ↦ by rw [Multiset.mem_singleton] at hχ; subst hχ; exact trivial)
                    (fun _ h ↦ absurd h (Multiset.notMem_zero _))
                    (by simpa [Multiset.singleton_add] using hhd)
                  rw [add_comm (taskLeft xs) _, Multiset.singleton_add, add_zero] at hhd'
                  refine ⟨ps, hhd', fun p hp ↦ ?_⟩
                  rcases hinv p hp with ⟨hΓ, hΔ, hall⟩
                  refine ⟨Multiset.Subset.trans (Multiset.subset_cons _ _) hΓ, hΔ, fun y hy ↦ ?_⟩
                  rcases List.mem_cons.mp hy with rfl | hy
                  · rw [MatchesTree]; exact hΓ (Multiset.mem_cons_self _ _)
                  · exact hall y hy
              | bot =>
                  rcases ih xs (.bot ::ₘ Γ) Δ (by simp [taskSize] at hsz; omega) with
                    ⟨ps, hhd, hinv⟩
                  have hhd' := HereditaryDecomp.add_inert (L := L) (V := V) (A₀ := {.bot}) (B₀ := 0)
                    (fun χ hχ ↦ by
                      rw [Multiset.mem_singleton] at hχ; subst hχ; exact isMetaAtom_bot)
                    (fun _ h ↦ absurd h (Multiset.notMem_zero _))
                    (by simpa [Multiset.singleton_add] using hhd)
                  rw [add_comm (taskLeft xs) _, Multiset.singleton_add, add_zero] at hhd'
                  refine ⟨ps, hhd', fun p hp ↦ ?_⟩
                  rcases hinv p hp with ⟨hΓ, hΔ, hall⟩
                  refine ⟨Multiset.Subset.trans (Multiset.subset_cons _ _) hΓ, hΔ, fun y hy ↦ ?_⟩
                  rcases List.mem_cons.mp hy with rfl | hy
                  · rw [MatchesTree]; exact hΓ (Multiset.mem_cons_self _ _)
                  · exact hall y hy
              | and ψ₁ ψ₂ =>
                  let dl := match d with | .pair l _ => l | _ => .leaf
                  let dr := match d with | .pair _ r => r | _ => .leaf
                  rcases ih ((true, ψ₁, dl) :: (true, ψ₂, dr) :: xs) Γ Δ
                    (by simp [taskSize] at hsz ⊢; omega) with ⟨ps, hhd, hinv⟩
                  refine ⟨ps, HereditaryDecomp.andL hhd, fun p hp ↦ ?_⟩
                  rcases hinv p hp with ⟨hΓ, hΔ, hall⟩
                  refine ⟨hΓ, hΔ, fun y hy ↦ (List.mem_cons.mp hy).elim
                    (fun h ↦ by
                      subst h; cases d with
                      | pair _ _ =>
                          rw [MatchesTree]
                          exact ⟨hall _ (List.mem_cons_self ..),
                            hall _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
                      | leaf | inst _ _ => rw [MatchesTree]; trivial)
                    (fun hy ↦ hall y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)))⟩
              | or ψ₁ ψ₂ =>
                  let dl := match d with | .pair l _ => l | _ => .leaf
                  let dr := match d with | .pair _ r => r | _ => .leaf
                  rcases ih ((true, ψ₁, dl) :: xs) Γ Δ (by simp [taskSize] at hsz ⊢; omega) with
                    ⟨ps₁, hhd₁, hinv₁⟩
                  rcases ih ((true, ψ₂, dr) :: xs) Γ Δ (by simp [taskSize] at hsz ⊢; omega) with
                    ⟨ps₂, hhd₂, hinv₂⟩
                  refine ⟨ps₁ ++ ps₂, HereditaryDecomp.orL hhd₁ hhd₂, fun p hp ↦ ?_⟩
                  rcases List.mem_append.mp hp with h1 | h2
                  · rcases hinv₁ p h1 with ⟨hΓ, hΔ, hall⟩
                    refine ⟨hΓ, hΔ, fun y hy ↦ (List.mem_cons.mp hy).elim
                      (fun h ↦ by
                        subst h; cases d with
                        | pair _ _ =>
                            rw [MatchesTree]; exact Or.inl (hall _ (List.mem_cons_self ..))
                        | leaf | inst _ _ => rw [MatchesTree]; trivial)
                      (fun hy ↦ hall y (List.mem_cons_of_mem _ hy))⟩
                  · rcases hinv₂ p h2 with ⟨hΓ, hΔ, hall⟩
                    refine ⟨hΓ, hΔ, fun y hy ↦ (List.mem_cons.mp hy).elim
                      (fun h ↦ by
                        subst h; cases d with
                        | pair _ _ =>
                            rw [MatchesTree]; exact Or.inr (hall _ (List.mem_cons_self ..))
                        | leaf | inst _ _ => rw [MatchesTree]; trivial)
                      (fun hy ↦ hall y (List.mem_cons_of_mem _ hy))⟩
              | imp ψ₁ ψ₂ =>
                  let dl := match d with | .pair l _ => l | _ => .leaf
                  let dr := match d with | .pair _ r => r | _ => .leaf
                  rcases ih ((false, ψ₁, dl) :: xs) Γ Δ (by simp [taskSize] at hsz ⊢; omega) with
                    ⟨ps₁, hhd₁, hinv₁⟩
                  rcases ih ((true, ψ₂, dr) :: xs) Γ Δ (by simp [taskSize] at hsz ⊢; omega) with
                    ⟨ps₂, hhd₂, hinv₂⟩
                  refine ⟨ps₁ ++ ps₂, HereditaryDecomp.impL hhd₁ hhd₂, fun p hp ↦ ?_⟩
                  rcases List.mem_append.mp hp with h1 | h2
                  · rcases hinv₁ p h1 with ⟨hΓ, hΔ, hall⟩
                    refine ⟨hΓ, hΔ, fun y hy ↦ (List.mem_cons.mp hy).elim
                      (fun h ↦ by
                        subst h; cases d with
                        | pair _ _ =>
                            rw [MatchesTree]; exact Or.inl (hall _ (List.mem_cons_self ..))
                        | leaf | inst _ _ => rw [MatchesTree]; trivial)
                      (fun hy ↦ hall y (List.mem_cons_of_mem _ hy))⟩
                  · rcases hinv₂ p h2 with ⟨hΓ, hΔ, hall⟩
                    refine ⟨hΓ, hΔ, fun y hy ↦ (List.mem_cons.mp hy).elim
                      (fun h ↦ by
                        subst h; cases d with
                        | pair _ _ =>
                            rw [MatchesTree]; exact Or.inr (hall _ (List.mem_cons_self ..))
                        | leaf | inst _ _ => rw [MatchesTree]; trivial)
                      (fun hy ↦ hall y (List.mem_cons_of_mem _ hy))⟩
              | all ψ =>
                  let t0 : L.Term V := match d with
                    | .inst t _ => t
                    | _ => .var (Classical.arbitrary V)
                  let sub := match d with | .inst _ s => s | _ => .leaf
                  rcases ih ((true, ψ.openZero t0, sub) :: xs) Γ Δ
                    (by simp [taskSize] at hsz ⊢; omega) with ⟨ps, hhd, hinv⟩
                  refine ⟨ps, HereditaryDecomp.allL t0 hhd, fun p hp ↦ ?_⟩
                  rcases hinv p hp with ⟨hΓ, hΔ, hall⟩
                  refine ⟨hΓ, hΔ, fun y hy ↦ (List.mem_cons.mp hy).elim
                    (fun h ↦ by
                      subst h; cases d with
                      | inst _ _ => rw [MatchesTree]; exact hall _ (List.mem_cons_self ..)
                      | leaf | pair _ _ => rw [MatchesTree]; trivial)
                    (fun hy ↦ hall y (List.mem_cons_of_mem _ hy))⟩
              | ex ψ =>
                  obtain ⟨y, hy⟩ := exists_fresh_var
                    (.ex ψ ::ₘ (taskLeft xs + Γ)) (taskRight xs + Δ)
                  rcases ih ((true, ψ.openZero (.var y), d) :: xs) Γ Δ
                    (by simp [taskSize] at hsz ⊢; omega) with ⟨ps, hhd, hinv⟩
                  refine ⟨ps, HereditaryDecomp.exL y hy hhd, fun p hp ↦ ?_⟩
                  rcases hinv p hp with ⟨hΓ, hΔ, hall⟩
                  refine ⟨hΓ, hΔ, fun z hz ↦ (List.mem_cons.mp hz).elim
                    (fun h ↦ by
                      subst h; rw [MatchesTree]; exact ⟨y, hall _ (List.mem_cons_self ..)⟩)
                    (fun hz ↦ hall z (List.mem_cons_of_mem _ hz))⟩
          | false =>
              cases φ with
              | atom R ts' =>
                  rcases ih xs Γ (.atom R ts' ::ₘ Δ) (by simp [taskSize] at hsz; omega) with
                    ⟨ps, hhd, hinv⟩
                  have hhd' := HereditaryDecomp.add_inert (A₀ := 0) (B₀ := {.atom R ts'})
                    (fun _ h ↦ absurd h (Multiset.notMem_zero _))
                    (fun χ hχ ↦ by rw [Multiset.mem_singleton] at hχ; subst hχ; exact trivial)
                    (by simpa [Multiset.singleton_add] using hhd)
                  rw [add_zero, add_comm (taskRight xs) _, Multiset.singleton_add] at hhd'
                  refine ⟨ps, hhd', fun p hp ↦ ?_⟩
                  rcases hinv p hp with ⟨hΓ, hΔ, hall⟩
                  refine ⟨hΓ, Multiset.Subset.trans (Multiset.subset_cons _ _) hΔ, fun y hy ↦ ?_⟩
                  rcases List.mem_cons.mp hy with rfl | hy
                  · rw [MatchesTree]; exact hΔ (Multiset.mem_cons_self _ _)
                  · exact hall y hy
              | bot =>
                  rcases ih xs Γ (.bot ::ₘ Δ) (by simp [taskSize] at hsz; omega) with
                    ⟨ps, hhd, hinv⟩
                  have hhd' := HereditaryDecomp.add_inert (L := L) (V := V) (A₀ := 0) (B₀ := {.bot})
                    (fun _ h ↦ absurd h (Multiset.notMem_zero _))
                    (fun χ hχ ↦ by
                      rw [Multiset.mem_singleton] at hχ; subst hχ; exact isMetaAtom_bot)
                    (by simpa [Multiset.singleton_add] using hhd)
                  rw [add_zero, add_comm (taskRight xs) _, Multiset.singleton_add] at hhd'
                  refine ⟨ps, hhd', fun p hp ↦ ?_⟩
                  rcases hinv p hp with ⟨hΓ, hΔ, hall⟩
                  refine ⟨hΓ, Multiset.Subset.trans (Multiset.subset_cons _ _) hΔ, fun y hy ↦ ?_⟩
                  rcases List.mem_cons.mp hy with rfl | hy
                  · rw [MatchesTree]; exact hΔ (Multiset.mem_cons_self _ _)
                  · exact hall y hy
              | and ψ₁ ψ₂ =>
                  let dl := match d with | .pair l _ => l | _ => .leaf
                  let dr := match d with | .pair _ r => r | _ => .leaf
                  rcases ih ((false, ψ₁, dl) :: xs) Γ Δ (by simp [taskSize] at hsz ⊢; omega) with
                    ⟨ps₁, hhd₁, hinv₁⟩
                  rcases ih ((false, ψ₂, dr) :: xs) Γ Δ (by simp [taskSize] at hsz ⊢; omega) with
                    ⟨ps₂, hhd₂, hinv₂⟩
                  refine ⟨ps₁ ++ ps₂, HereditaryDecomp.andR hhd₁ hhd₂, fun p hp ↦ ?_⟩
                  rcases List.mem_append.mp hp with h1 | h2
                  · rcases hinv₁ p h1 with ⟨hΓ, hΔ, hall⟩
                    refine ⟨hΓ, hΔ, fun y hy ↦ (List.mem_cons.mp hy).elim
                      (fun h ↦ by
                        subst h; cases d with
                        | pair _ _ =>
                            rw [MatchesTree]; exact Or.inl (hall _ (List.mem_cons_self ..))
                        | leaf | inst _ _ => rw [MatchesTree]; trivial)
                      (fun hy ↦ hall y (List.mem_cons_of_mem _ hy))⟩
                  · rcases hinv₂ p h2 with ⟨hΓ, hΔ, hall⟩
                    refine ⟨hΓ, hΔ, fun y hy ↦ (List.mem_cons.mp hy).elim
                      (fun h ↦ by
                        subst h; cases d with
                        | pair _ _ =>
                            rw [MatchesTree]; exact Or.inr (hall _ (List.mem_cons_self ..))
                        | leaf | inst _ _ => rw [MatchesTree]; trivial)
                      (fun hy ↦ hall y (List.mem_cons_of_mem _ hy))⟩
              | or ψ₁ ψ₂ =>
                  let dl := match d with | .pair l _ => l | _ => .leaf
                  let dr := match d with | .pair _ r => r | _ => .leaf
                  rcases ih ((false, ψ₁, dl) :: (false, ψ₂, dr) :: xs) Γ Δ
                    (by simp [taskSize] at hsz ⊢; omega) with ⟨ps, hhd, hinv⟩
                  refine ⟨ps, HereditaryDecomp.orR hhd, fun p hp ↦ ?_⟩
                  rcases hinv p hp with ⟨hΓ, hΔ, hall⟩
                  refine ⟨hΓ, hΔ, fun y hy ↦ (List.mem_cons.mp hy).elim
                    (fun h ↦ by
                      subst h; cases d with
                      | pair _ _ =>
                          rw [MatchesTree]
                          exact ⟨hall _ (List.mem_cons_self ..),
                            hall _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
                      | leaf | inst _ _ => rw [MatchesTree]; trivial)
                    (fun hy ↦ hall y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)))⟩
              | imp ψ₁ ψ₂ =>
                  let dl := match d with | .pair l _ => l | _ => .leaf
                  let dr := match d with | .pair _ r => r | _ => .leaf
                  rcases ih ((true, ψ₁, dl) :: (false, ψ₂, dr) :: xs) Γ Δ
                    (by simp [taskSize] at hsz ⊢; omega) with ⟨ps, hhd, hinv⟩
                  refine ⟨ps, HereditaryDecomp.impR hhd, fun p hp ↦ ?_⟩
                  rcases hinv p hp with ⟨hΓ, hΔ, hall⟩
                  refine ⟨hΓ, hΔ, fun y hy ↦ (List.mem_cons.mp hy).elim
                    (fun h ↦ by
                      subst h; cases d with
                      | pair _ _ =>
                          rw [MatchesTree]
                          exact ⟨hall _ (List.mem_cons_self ..),
                            hall _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
                      | leaf | inst _ _ => rw [MatchesTree]; trivial)
                    (fun hy ↦ hall y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)))⟩
              | all ψ =>
                  obtain ⟨y, hy⟩ := exists_fresh_var
                    (taskLeft xs + Γ) (.all ψ ::ₘ (taskRight xs + Δ))
                  rcases ih ((false, ψ.openZero (.var y), d) :: xs) Γ Δ
                    (by simp [taskSize] at hsz ⊢; omega) with ⟨ps, hhd, hinv⟩
                  refine ⟨ps, HereditaryDecomp.allR y hy hhd, fun p hp ↦ ?_⟩
                  rcases hinv p hp with ⟨hΓ, hΔ, hall⟩
                  refine ⟨hΓ, hΔ, fun z hz ↦ (List.mem_cons.mp hz).elim
                    (fun h ↦ by
                      subst h; rw [MatchesTree]; exact ⟨y, hall _ (List.mem_cons_self ..)⟩)
                    (fun hz ↦ hall z (List.mem_cons_of_mem _ hz))⟩
              | ex ψ =>
                  let t0 : L.Term V := match d with
                    | .inst t _ => t
                    | _ => .var (Classical.arbitrary V)
                  let sub := match d with | .inst _ s => s | _ => .leaf
                  rcases ih ((false, ψ.openZero t0, sub) :: xs) Γ Δ
                    (by simp [taskSize] at hsz ⊢; omega) with ⟨ps, hhd, hinv⟩
                  refine ⟨ps, HereditaryDecomp.exR t0 hhd, fun p hp ↦ ?_⟩
                  rcases hinv p hp with ⟨hΓ, hΔ, hall⟩
                  refine ⟨hΓ, hΔ, fun y hy ↦ (List.mem_cons.mp hy).elim
                    (fun h ↦ by
                      subst h; cases d with
                      | inst _ _ => rw [MatchesTree]; exact hall _ (List.mem_cons_self ..)
                      | leaf | pair _ _ => rw [MatchesTree]; trivial)
                    (fun hy ↦ hall y (List.mem_cons_of_mem _ hy))⟩

private theorem exists_synthetic_for_tree {L : FirstOrder.Language.{u, v}} {V : Type w}
    [Infinite V] (φ : MetaFormula L V) (d : DecompTree L V) (Γ Δ : Multiset (MetaFormula L V)) :
    ∃ ps, IsSyntheticRuleFor φ Γ Δ ps ∧
      ∀ p ∈ ps, Γ ⊆ p.1 ∧ Δ ⊆ p.2 ∧
        MatchesTree {χ | χ ∈ p.1} {ψ | ψ ∈ p.2} true φ d := by
  rcases exists_hereditaryDecomp_for_tasks φ.size [(true, φ, d)] Γ Δ (by simp [taskSize]) with
    ⟨ps, hhd, hinv⟩
  exact ⟨ps, (isSyntheticRuleFor_iff φ Γ Δ ps).mpr (by simpa [taskLeft, taskRight] using hhd),
    fun p hp ↦ let ⟨hΓ, hΔ, hall⟩ := hinv p hp; ⟨hΓ, hΔ, hall (true, φ, d) (List.mem_cons_self ..)⟩⟩

@[instance_reducible]
private def herbrandAtomStructure {L : FirstOrder.Language.{u, v}} {V : Type w}
    (LSet : Set (MetaFormula L V)) : L.Structure (ULift.{v} (L.Term V)) where
  funMap f ts := ULift.up (Term.func f fun i ↦ (ts i).down)
  RelMap R ts := BoundedMetaFormula.atom R (fun i ↦ (ts i).down.relabel Sum.inl) ∈ LSet

private abbrev herbrandVal {L : FirstOrder.Language.{u, v}} {V : Type w} :
    V → ULift.{v} (L.Term V) :=
  fun x ↦ ULift.up (Term.var x)

private theorem herbrandAtom_realize_term {L : FirstOrder.Language.{u, v}} {V : Type w}
    (LSet : Set (MetaFormula L V)) (t : L.Term V) :
    let _ : L.Structure (ULift.{v} (L.Term V)) := herbrandAtomStructure LSet
    t.realize (herbrandVal (L := L)) = ULift.up t := by
  let _ : L.Structure (ULift.{v} (L.Term V)) := herbrandAtomStructure LSet
  induction t with
  | var _ => rfl
  | func f ts ih =>
      change ULift.up (Term.func f fun i ↦ ((ts i).realize (herbrandVal (L := L))).down) = _
      simp only [ih]

private theorem herbrandAtom_realize_atom_iff {L : FirstOrder.Language.{u, v}} {V : Type w}
    (LSet : Set (MetaFormula L V)) {n : ℕ} (R : L.Relations n)
    (ts : Fin n → L.Term (V ⊕ Fin 0)) :
    let _ : L.Structure (ULift.{v} (L.Term V)) := herbrandAtomStructure LSet
    (BoundedMetaFormula.atom R ts).Realize (herbrandVal (L := L)) Fin.elim0 ↔
      BoundedMetaFormula.atom R ts ∈ LSet := by
  let _ : L.Structure (ULift.{v} (L.Term V)) := herbrandAtomStructure LSet
  have hts : ∀ i, ts i = ((ts i).relabel (Sum.elim id Fin.elim0)).relabel Sum.inl := by
    intro i; induction ts i with
    | var z => rcases z with x | j <;> [rfl; exact Fin.elim0 j]
    | func _ _ ihu =>
        simp only [Term.relabel, Term.func.injEq, heq_eq_eq, true_and]; exact funext ihu
  change BoundedMetaFormula.atom R
    (fun i ↦ (((ts i).realize (Sum.elim (herbrandVal (L := L)) Fin.elim0)).down).relabel
      Sum.inl) ∈ LSet ↔ _
  have harg : (fun i : Fin n ↦
      (((ts i).realize (Sum.elim (herbrandVal (L := L)) Fin.elim0)).down).relabel
        Sum.inl) = ts := by
    ext i
    have hterm : (ts i).realize (Sum.elim (herbrandVal (L := L)) Fin.elim0) =
        Term.realize (herbrandVal (L := L)) ((ts i).relabel (Sum.elim id Fin.elim0)) := by
      rw [Term.realize_relabel]; congr 1; ext z; rcases z with x | j <;> [rfl; exact Fin.elim0 j]
    rw [hterm, herbrandAtom_realize_term]; exact (hts i).symm
  rw [harg]

private def skeletonTree {L : FirstOrder.Language.{u, v}} {V : Type w} :
    ∀ {k : ℕ}, BoundedMetaFormula L V k → DecompTree L V
  | _, .atom _ _ | _, .bot => .leaf
  | _, .and φ ψ | _, .or φ ψ | _, .imp φ ψ => .pair (skeletonTree φ) (skeletonTree ψ)
  | _, .all φ | _, .ex φ => skeletonTree φ

private theorem skeletonTree_openZero {L : FirstOrder.Language.{u, v}} {V : Type w}
    (φ : BoundedMetaFormula L V 1) (t : L.Term V) :
    skeletonTree (φ.openZero t) = skeletonTree φ := by
  suffices ∀ {k k' : ℕ} (ρ : V ⊕ Fin k → L.Term (V ⊕ Fin k')) (ψ : BoundedMetaFormula L V k),
      skeletonTree (BoundedMetaFormula.substAll ρ ψ) = skeletonTree ψ from this _ φ
  intro k k' ρ ψ; induction ψ generalizing k' with
  | atom _ _ | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
      change DecompTree.pair (skeletonTree _) (skeletonTree _) =
        DecompTree.pair (skeletonTree _) (skeletonTree _)
      rw [ih₁, ih₂]
  | all _ ih | ex _ ih => exact ih (BoundedMetaFormula.liftSubstMap ρ)

private abbrev herbrandRealize {L : FirstOrder.Language.{u, v}} {V : Type w}
    (LSet : Set (MetaFormula L V)) (φ : MetaFormula L V) : Prop :=
  @BoundedMetaFormula.Realize L V (ULift.{v} (L.Term V)) (herbrandAtomStructure LSet)
    (herbrandVal (L := L)) 0 Fin.elim0 φ

private theorem matchesTree_pos0_skeleton_left {L : FirstOrder.Language.{u, v}} {V : Type w}
    {LSet RSet : Set (MetaFormula L V)} (hbot : .bot ∉ LSet) :
    ∀ (k : ℕ) (φ : MetaFormula L V), φ.size ≤ k →
      IsPositive φ → polarityAlternation φ = 0 →
      MatchesTree LSet RSet true φ (skeletonTree φ) →
      herbrandRealize LSet φ := by
  intro k; induction k with
  | zero => intro φ hsz; exfalso; have := φ.size_pos; omega
  | succ k ih =>
      intro φ hsz hpos hπ hm; cases φ with
      | atom R ts => rw [MatchesTree] at hm; exact (herbrandAtom_realize_atom_iff LSet R ts).mpr hm
      | bot => rw [MatchesTree] at hm; exact False.elim (hbot hm)
      | and ψ₁ ψ₂ =>
          change max (polarityAlternation ψ₁) (polarityAlternation ψ₂) = 0 at hπ
          rw [skeletonTree, MatchesTree] at hm
          exact ⟨ih ψ₁ (by simp at hsz; omega) hpos.1 (by omega) hm.1,
            ih ψ₂ (by simp at hsz; omega) hpos.2 (by omega) hm.2⟩
      | or ψ₁ ψ₂ =>
          change max (polarityAlternation ψ₁) (polarityAlternation ψ₂) = 0 at hπ
          rw [skeletonTree, MatchesTree] at hm
          exact hm.imp (ih ψ₁ (by simp at hsz; omega) hpos.1 (by omega))
            (ih ψ₂ (by simp at hsz; omega) hpos.2 (by omega))
      | imp ψ₁ ψ₂ =>
          change 1 + max (polarityAlternation ψ₁) (polarityAlternation ψ₂) = 0 at hπ; omega
      | all _ => exact False.elim hpos
      | ex ψ =>
          rw [skeletonTree, MatchesTree] at hm; rcases hm with ⟨y, hy⟩
          have hpol := polarity_substAll (L := L) (V := V)
            (Sum.elim (.var ∘ Sum.inl)
              (Fin.snoc (.var ∘ Sum.inr) ((Term.var y).relabel Sum.inl))) ψ
          let _ : L.Structure (ULift.{v} (L.Term V)) := herbrandAtomStructure LSet
          refine ⟨ULift.up (Term.var y), ?_⟩
          have hreal := ih (ψ.openZero (.var y)) (by simp at hsz ⊢; omega)
            (hpol.1.mpr hpos) (hpol.2.2.trans hπ) (by rwa [skeletonTree_openZero])
          exact (BoundedMetaFormula.realize_openZero ψ (.var y) _).mp hreal

private theorem matchesTree_neg1_skeleton_right {L : FirstOrder.Language.{u, v}} {V : Type w}
    {LSet RSet : Set (MetaFormula L V)}
    (hdisj : ∀ φ, φ ∈ LSet → φ ∉ RSet) (hbot : .bot ∉ LSet) :
    ∀ (k : ℕ) (φ : MetaFormula L V), φ.size ≤ k →
      IsNegative φ → polarityAlternation φ ≤ 1 →
      MatchesTree LSet RSet false φ (skeletonTree φ) →
      ¬ herbrandRealize LSet φ := by
  intro k; induction k with
  | zero => intro φ hsz; exfalso; have := φ.size_pos; omega
  | succ k ih =>
      intro φ hsz hneg hπ hm hsat; cases φ with
      | atom R ts =>
          rw [MatchesTree] at hm
          exact hdisj _ ((herbrandAtom_realize_atom_iff LSet R ts).mp hsat) hm
      | bot => exact hsat
      | and ψ₁ ψ₂ =>
          change max (polarityAlternation ψ₁) (polarityAlternation ψ₂) ≤ 1 at hπ
          rw [skeletonTree, MatchesTree] at hm
          exact hm.elim (fun h ↦ ih ψ₁ (by simp at hsz; omega) hneg.1 (by omega) h hsat.1)
            (fun h ↦ ih ψ₂ (by simp at hsz; omega) hneg.2 (by omega) h hsat.2)
      | or _ _ | ex _ => exact False.elim hneg
      | imp ψ₁ ψ₂ =>
          change 1 + max (polarityAlternation ψ₁) (polarityAlternation ψ₂) ≤ 1 at hπ
          rw [skeletonTree, MatchesTree] at hm
          have hsat₁ := matchesTree_pos0_skeleton_left hbot ψ₁.size ψ₁ le_rfl hneg.1 (by omega) hm.1
          exact ih ψ₂ (by simp at hsz; omega) hneg.2 (by omega) hm.2 (hsat hsat₁)
      | all ψ =>
          rw [skeletonTree, MatchesTree] at hm; rcases hm with ⟨y, hy⟩
          have hpol := polarity_substAll (L := L) (V := V)
            (Sum.elim (.var ∘ Sum.inl)
              (Fin.snoc (.var ∘ Sum.inr) ((Term.var y).relabel Sum.inl))) ψ
          have hπ' : polarityAlternation (ψ.openZero (.var y)) ≤ 1 := by
            change polarityAlternation (BoundedMetaFormula.substAll _ ψ) ≤ 1
            rw [hpol.2.2]; exact hπ
          let _ : L.Structure (ULift.{v} (L.Term V)) := herbrandAtomStructure LSet
          exact ih (ψ.openZero (.var y)) (by simp at hsz ⊢; omega) (hpol.2.1.mpr hneg) hπ'
            (by rwa [skeletonTree_openZero])
            ((BoundedMetaFormula.realize_openZero ψ (.var y) _).mpr (hsat (ULift.up (Term.var y))))

private theorem exists_tree_refute_neg0_left {L : FirstOrder.Language.{u, v}} {V : Type w}
    {LSet RSet : Set (MetaFormula L V)} (hbot : .bot ∉ LSet) :
    ∀ (k : ℕ) (φ : MetaFormula L V), φ.size ≤ k →
      IsNegative φ → polarityAlternation φ = 0 →
      ¬ herbrandRealize LSet φ →
      ∃ d : DecompTree L V, ¬ MatchesTree LSet RSet true φ d := by
  intro k; induction k with
  | zero => intro φ hsz; exfalso; have := φ.size_pos; omega
  | succ k ih =>
      intro φ hsz hneg hπ hnsat
      let _ : L.Structure (ULift.{v} (L.Term V)) := herbrandAtomStructure LSet
      cases φ with
      | atom R ts =>
          exact ⟨.leaf, fun h ↦ by
            rw [MatchesTree] at h; exact hnsat ((herbrandAtom_realize_atom_iff LSet R ts).mpr h)⟩
      | bot => exact ⟨.leaf, fun h ↦ hbot (by rwa [MatchesTree] at h)⟩
      | and ψ₁ ψ₂ =>
          change max (polarityAlternation ψ₁) (polarityAlternation ψ₂) = 0 at hπ
          by_cases h1 : herbrandRealize LSet ψ₁
          · rcases ih ψ₂ (by simp at hsz; omega) hneg.2 (by omega) (fun h2 ↦ hnsat ⟨h1, h2⟩) with
              ⟨d₂, hd₂⟩
            exact ⟨.pair .leaf d₂, fun h ↦ by rw [MatchesTree] at h; exact hd₂ h.2⟩
          · rcases ih ψ₁ (by simp at hsz; omega) hneg.1 (by omega) h1 with ⟨d₁, hd₁⟩
            exact ⟨.pair d₁ .leaf, fun h ↦ by rw [MatchesTree] at h; exact hd₁ h.1⟩
      | or _ _ | ex _ => exact False.elim hneg
      | imp ψ₁ ψ₂ =>
          change 1 + max (polarityAlternation ψ₁) (polarityAlternation ψ₂) = 0 at hπ; omega
      | all ψ =>
          have hex : ∃ a : ULift.{v} (L.Term V),
              ¬ ψ.Realize (herbrandVal (L := L)) (Fin.snoc Fin.elim0 a) := by
            by_contra hall; push Not at hall; exact hnsat hall
          rcases hex with ⟨⟨t⟩, ht⟩
          have hpol := polarity_substAll (L := L) (V := V)
            (Sum.elim (.var ∘ Sum.inl) (Fin.snoc (.var ∘ Sum.inr) (t.relabel Sum.inl))) ψ
          have hnt : ¬ herbrandRealize LSet (ψ.openZero t) := by
            intro hs
            have h := (BoundedMetaFormula.realize_openZero ψ t _).mp hs
            rw [herbrandAtom_realize_term] at h
            exact ht h
          rcases ih (ψ.openZero t) (by simp at hsz ⊢; omega) (hpol.2.1.mpr hneg)
            (hpol.2.2.trans hπ) hnt with ⟨d, hd⟩
          exact ⟨.inst t d, fun h ↦ by rw [MatchesTree] at h; exact hd h⟩

private theorem exists_tree_refute_pos1_right {L : FirstOrder.Language.{u, v}} {V : Type w}
    {LSet RSet : Set (MetaFormula L V)}
    (hdisj : ∀ φ, φ ∈ LSet → φ ∉ RSet) (hbot : .bot ∉ LSet) :
    ∀ (k : ℕ) (φ : MetaFormula L V), φ.size ≤ k →
      IsPositive φ → polarityAlternation φ ≤ 1 →
      herbrandRealize LSet φ →
      ∃ d : DecompTree L V, ¬ MatchesTree LSet RSet false φ d := by
  intro k; induction k with
  | zero => intro φ hsz; exfalso; have := φ.size_pos; omega
  | succ k ih =>
      intro φ hsz hpos hπ hsat
      let _ : L.Structure (ULift.{v} (L.Term V)) := herbrandAtomStructure LSet
      cases φ with
      | atom R ts =>
          exact ⟨.leaf, fun h ↦ by
            rw [MatchesTree] at h
            exact hdisj _ ((herbrandAtom_realize_atom_iff LSet R ts).mp hsat) h⟩
      | bot => exact False.elim hsat
      | and ψ₁ ψ₂ =>
          change max (polarityAlternation ψ₁) (polarityAlternation ψ₂) ≤ 1 at hπ
          rcases ih ψ₁ (by simp at hsz; omega) hpos.1 (by omega) hsat.1 with ⟨d₁, hd₁⟩
          rcases ih ψ₂ (by simp at hsz; omega) hpos.2 (by omega) hsat.2 with ⟨d₂, hd₂⟩
          exact ⟨.pair d₁ d₂, fun h ↦ by rw [MatchesTree] at h; exact h.elim hd₁ hd₂⟩
      | or ψ₁ ψ₂ =>
          change max (polarityAlternation ψ₁) (polarityAlternation ψ₂) ≤ 1 at hπ
          rcases hsat with h1 | h2
          · rcases ih ψ₁ (by simp at hsz; omega) hpos.1 (by omega) h1 with ⟨d₁, hd₁⟩
            exact ⟨.pair d₁ .leaf, fun h ↦ by rw [MatchesTree] at h; exact hd₁ h.1⟩
          · rcases ih ψ₂ (by simp at hsz; omega) hpos.2 (by omega) h2 with ⟨d₂, hd₂⟩
            exact ⟨.pair .leaf d₂, fun h ↦ by rw [MatchesTree] at h; exact hd₂ h.2⟩
      | imp ψ₁ ψ₂ =>
          change 1 + max (polarityAlternation ψ₁) (polarityAlternation ψ₂) ≤ 1 at hπ
          by_cases h1 : herbrandRealize LSet ψ₁
          · rcases ih ψ₂ (by simp at hsz; omega) hpos.2 (by omega) (hsat h1) with ⟨d₂, hd₂⟩
            exact ⟨.pair .leaf d₂, fun h ↦ by rw [MatchesTree] at h; exact hd₂ h.2⟩
          · rcases exists_tree_refute_neg0_left hbot ψ₁.size ψ₁ le_rfl hpos.1 (by omega) h1 with
              ⟨d₁, hd₁⟩
            exact ⟨.pair d₁ .leaf, fun h ↦ by rw [MatchesTree] at h; exact hd₁ h.1⟩
      | all _ => exact False.elim hpos
      | ex ψ =>
          rcases hsat with ⟨⟨t⟩, ht⟩
          have hpol := polarity_substAll (L := L) (V := V)
            (Sum.elim (.var ∘ Sum.inl) (Fin.snoc (.var ∘ Sum.inr) (t.relabel Sum.inl))) ψ
          have hst : herbrandRealize LSet (ψ.openZero t) :=
            (BoundedMetaFormula.realize_openZero ψ t _).mpr (by rwa [herbrandAtom_realize_term])
          have hπ' : polarityAlternation (ψ.openZero t) ≤ 1 := by
            change polarityAlternation (BoundedMetaFormula.substAll _ ψ) ≤ 1
            rw [hpol.2.2]; exact hπ
          rcases ih (ψ.openZero t) (by simp at hsz ⊢; omega) (hpol.1.mpr hpos) hπ' hst with
            ⟨d, hd⟩
          exact ⟨.inst t d, fun h ↦ by rw [MatchesTree] at h; exact hd h⟩

private theorem exists_tree_refute_neg1_left {L : FirstOrder.Language.{u, v}} {V : Type w}
    {LSet RSet : Set (MetaFormula L V)}
    (hdisj : ∀ φ, φ ∈ LSet → φ ∉ RSet) (hbot : .bot ∉ LSet) :
    ∀ (k : ℕ) (φ : MetaFormula L V), φ.size ≤ k →
      IsNegative φ → polarityAlternation φ ≤ 1 →
      ¬ herbrandRealize LSet φ →
      ∃ d : DecompTree L V, ¬ MatchesTree LSet RSet true φ d := by
  intro k; induction k with
  | zero => intro φ hsz; exfalso; have := φ.size_pos; omega
  | succ k ih =>
      intro φ hsz hneg hπ hnsat
      let _ : L.Structure (ULift.{v} (L.Term V)) := herbrandAtomStructure LSet
      cases φ with
      | atom R ts =>
          exact ⟨.leaf, fun h ↦ by
            rw [MatchesTree] at h; exact hnsat ((herbrandAtom_realize_atom_iff LSet R ts).mpr h)⟩
      | bot => exact ⟨.leaf, fun h ↦ hbot (by rwa [MatchesTree] at h)⟩
      | and ψ₁ ψ₂ =>
          change max (polarityAlternation ψ₁) (polarityAlternation ψ₂) ≤ 1 at hπ
          by_cases h1 : herbrandRealize LSet ψ₁
          · rcases ih ψ₂ (by simp at hsz; omega) hneg.2 (by omega) (fun h2 ↦ hnsat ⟨h1, h2⟩) with
              ⟨d₂, hd₂⟩
            exact ⟨.pair .leaf d₂, fun h ↦ by rw [MatchesTree] at h; exact hd₂ h.2⟩
          · rcases ih ψ₁ (by simp at hsz; omega) hneg.1 (by omega) h1 with ⟨d₁, hd₁⟩
            exact ⟨.pair d₁ .leaf, fun h ↦ by rw [MatchesTree] at h; exact hd₁ h.1⟩
      | or _ _ | ex _ => exact False.elim hneg
      | imp ψ₁ ψ₂ =>
          change 1 + max (polarityAlternation ψ₁) (polarityAlternation ψ₂) ≤ 1 at hπ
          have h1 : herbrandRealize LSet ψ₁ := by
            by_contra hn1; exact hnsat fun h ↦ False.elim (hn1 h)
          rcases exists_tree_refute_pos1_right hdisj hbot ψ₁.size ψ₁ le_rfl hneg.1 (by omega) h1
            with ⟨d₁, hd₁⟩
          rcases ih ψ₂ (by simp at hsz; omega) hneg.2 (by omega) (fun h2 ↦ hnsat fun _ ↦ h2) with
            ⟨d₂, hd₂⟩
          exact ⟨.pair d₁ d₂, fun h ↦ by rw [MatchesTree] at h; exact h.elim hd₁ hd₂⟩
      | all ψ =>
          have hex : ∃ a : ULift.{v} (L.Term V),
              ¬ ψ.Realize (herbrandVal (L := L)) (Fin.snoc Fin.elim0 a) := by
            by_contra hall; push Not at hall; exact hnsat hall
          rcases hex with ⟨⟨t⟩, ht⟩
          have hpol := polarity_substAll (L := L) (V := V)
            (Sum.elim (.var ∘ Sum.inl) (Fin.snoc (.var ∘ Sum.inr) (t.relabel Sum.inl))) ψ
          have hnt : ¬ herbrandRealize LSet (ψ.openZero t) := by
            intro hs
            have h := (BoundedMetaFormula.realize_openZero ψ t _).mp hs
            rw [herbrandAtom_realize_term] at h
            exact ht h
          have hπ' : polarityAlternation (ψ.openZero t) ≤ 1 := by
            change polarityAlternation (BoundedMetaFormula.substAll _ ψ) ≤ 1
            rw [hpol.2.2]; exact hπ
          rcases ih (ψ.openZero t) (by simp at hsz ⊢; omega) (hpol.2.1.mpr hneg) hπ' hnt with
            ⟨d, hd⟩
          exact ⟨.inst t d, fun h ↦ by rw [MatchesTree] at h; exact hd h⟩

private theorem tractableClause_realize_of_matchesAll {L : FirstOrder.Language.{u, v}} {V : Type w}
    {LSet RSet : Set (MetaFormula L V)}
    (hdisj : ∀ φ, φ ∈ LSet → φ ∉ RSet) (hbot : .bot ∉ LSet) :
    ∀ (k : ℕ) (φ : MetaFormula L V), φ.size ≤ k → IsTractableClause φ →
      (∀ d : DecompTree L V, MatchesTree LSet RSet true φ d) →
      herbrandRealize LSet φ := by
  intro k; induction k with
  | zero => intro φ hsz; exfalso; have := φ.size_pos; omega
  | succ k ih =>
      intro φ hsz htc hm
      let _ : L.Structure (ULift.{v} (L.Term V)) := herbrandAtomStructure LSet
      cases φ with
      | atom R ts =>
          have h0 := hm .leaf; rw [MatchesTree] at h0
          exact (herbrandAtom_realize_atom_iff LSet R ts).mpr h0
      | bot => have h0 := hm .leaf; rw [MatchesTree] at h0; exact False.elim (hbot h0)
      | and ψ₁ ψ₂ =>
          exact ⟨ih ψ₁ (by simp at hsz; omega) htc.1 fun d₁ ↦ by
              have h := hm (.pair d₁ .leaf); rw [MatchesTree] at h; exact h.1,
            ih ψ₂ (by simp at hsz; omega) htc.2 fun d₂ ↦ by
              have h := hm (.pair .leaf d₂); rw [MatchesTree] at h; exact h.2⟩
      | or _ _ | ex _ =>
          exact matchesTree_pos0_skeleton_left hbot _ _ le_rfl htc.1 htc.2 (hm (skeletonTree _))
      | all ψ =>
          intro ⟨t⟩
          have hreal := ih (ψ.openZero t) (by simp at hsz ⊢; omega)
            (isTractableClause_openZero t htc) (fun d ↦ by
              have h := hm (.inst t d); rw [MatchesTree] at h; exact h)
          have hopen := (BoundedMetaFormula.realize_openZero ψ t _).mp hreal
          rwa [herbrandAtom_realize_term] at hopen
      | imp ψ₁ ψ₂ =>
          intro hsat₁
          rcases htc with ⟨hp₁, hπ₁, hn₂, hπ₂⟩ | ⟨hn₁, hπ₁, hp₂, hπ₂⟩
          · rcases exists_tree_refute_pos1_right hdisj hbot ψ₁.size ψ₁ le_rfl hp₁ hπ₁ hsat₁ with
              ⟨d₁, hd₁⟩
            by_contra hnsat₂
            rcases exists_tree_refute_neg1_left hdisj hbot ψ₂.size ψ₂ le_rfl hn₂ hπ₂ hnsat₂ with
              ⟨d₂, hd₂⟩
            have h := hm (.pair d₁ d₂); rw [MatchesTree] at h; exact h.elim hd₁ hd₂
          · have hd₁ : ¬ MatchesTree LSet RSet false ψ₁ (skeletonTree ψ₁) := fun hm₁ ↦
              matchesTree_neg1_skeleton_right hdisj hbot ψ₁.size ψ₁ le_rfl hn₁ hπ₁ hm₁ hsat₁
            have h := hm (.pair (skeletonTree ψ₁) (skeletonTree ψ₂)); rw [MatchesTree] at h
            exact matchesTree_pos0_skeleton_left hbot ψ₂.size ψ₂ le_rfl hp₂
              (Nat.le_zero.mp hπ₂) (h.resolve_left hd₁)

private noncomputable def theoryStep {L : FirstOrder.Language.{u, v}} {V : Type w} [Infinite V]
    (Ω : Multiset (MetaFormula L V)) (task : MetaFormula L V × DecompTree L V)
    (st : { p : Multiset (MetaFormula L V) × Multiset (MetaFormula L V) //
      ¬ G3cTheoryProves Ω p.1 p.2 }) :
    { p : Multiset (MetaFormula L V) × Multiset (MetaFormula L V) //
      ¬ G3cTheoryProves Ω p.1 p.2 } := by
  classical
  exact if hφ : task.1 ∈ Ω then
    let ex := exists_synthetic_for_tree task.1 task.2 st.1.1 st.1.2
    let ps := Classical.choose ex
    have hspec := Classical.choose_spec ex
    have hex_unp : ∃ p ∈ ps, ¬ G3cTheoryProves Ω p.1 p.2 := by
      by_contra hall; push Not at hall
      exact st.2 (G3cTheoryProves.synthetic hφ hspec.1 hall)
    ⟨Classical.choose hex_unp, (Classical.choose_spec hex_unp).2⟩
  else st

private theorem theoryStep_spec {L : FirstOrder.Language.{u, v}} {V : Type w} [Infinite V]
    (Ω : Multiset (MetaFormula L V)) (task : MetaFormula L V × DecompTree L V)
    (st : { p : Multiset (MetaFormula L V) × Multiset (MetaFormula L V) //
      ¬ G3cTheoryProves Ω p.1 p.2 }) :
    st.1.1 ⊆ (theoryStep Ω task st).1.1 ∧ st.1.2 ⊆ (theoryStep Ω task st).1.2 ∧
    (task.1 ∈ Ω → MatchesTree {χ | χ ∈ (theoryStep Ω task st).1.1}
      {ψ | ψ ∈ (theoryStep Ω task st).1.2} true task.1 task.2) := by
  classical
  unfold theoryStep
  split_ifs with hφ
  · set ex := exists_synthetic_for_tree task.1 task.2 st.1.1 st.1.2
    set ps := Classical.choose ex
    have hspec := Classical.choose_spec ex
    have hex_unp : ∃ p ∈ ps, ¬ G3cTheoryProves Ω p.1 p.2 := by
      by_contra hall; push Not at hall
      exact st.2 (G3cTheoryProves.synthetic hφ hspec.1 hall)
    have hinv := hspec.2 _ (Classical.choose_spec hex_unp).1
    exact ⟨hinv.1, hinv.2.1, fun _ ↦ hinv.2.2⟩
  · exact ⟨fun _ h ↦ h, fun _ h ↦ h, fun h ↦ absurd h hφ⟩

private noncomputable def theoryChain {L : FirstOrder.Language.{u, v}} {V : Type w} [Infinite V]
    (Ω : Multiset (MetaFormula L V)) (sched : ℕ → MetaFormula L V × DecompTree L V)
    (Γ₀ Δ₀ : Multiset (MetaFormula L V)) (h₀ : ¬ G3cTheoryProves Ω Γ₀ Δ₀) :
    ℕ → { p : Multiset (MetaFormula L V) × Multiset (MetaFormula L V) //
      ¬ G3cTheoryProves Ω p.1 p.2 }
  | 0 => ⟨(Γ₀, Δ₀), h₀⟩
  | n + 1 => theoryStep Ω (sched n) (theoryChain Ω sched Γ₀ Δ₀ h₀ n)

private theorem theoryChain_mono {L : FirstOrder.Language.{u, v}} {V : Type w} [Infinite V]
    (Ω : Multiset (MetaFormula L V)) (sched : ℕ → MetaFormula L V × DecompTree L V)
    (Γ₀ Δ₀ : Multiset (MetaFormula L V)) (h₀ : ¬ G3cTheoryProves Ω Γ₀ Δ₀)
    {m n : ℕ} (hmn : m ≤ n) :
    (theoryChain Ω sched Γ₀ Δ₀ h₀ m).1.1 ⊆ (theoryChain Ω sched Γ₀ Δ₀ h₀ n).1.1 ∧
    (theoryChain Ω sched Γ₀ Δ₀ h₀ m).1.2 ⊆ (theoryChain Ω sched Γ₀ Δ₀ h₀ n).1.2 := by
  induction hmn with
  | refl => exact ⟨fun _ h ↦ h, fun _ h ↦ h⟩
  | @step k _ ih =>
      have hs := theoryStep_spec Ω (sched k) (theoryChain Ω sched Γ₀ Δ₀ h₀ k)
      exact ⟨Multiset.Subset.trans ih.1 hs.1, Multiset.Subset.trans ih.2 hs.2.1⟩

/-- Completeness of $\mathrm{G3c}(\Omega)$ on atomic sequents for any tractable theory `Ω`:
if `Ω + Γ ⊩ Δ` and `Γ, Δ` consist of meta-atoms, then `G3cTheoryProves Ω Γ Δ`. -/
theorem G3cTheoryProves.of_metaConsequence {L : FirstOrder.Language.{u, v}} {V : Type w}
    [Countable (Σ n, L.Functions n)] [Countable (Σ n, L.Relations n)]
    [Countable V] [Infinite V] {Ω Γ Δ : Multiset (MetaFormula L V)}
    (hΩ : IsTractableTheory Ω) (hΓ : AllMetaAtoms Γ) (hΔ : AllMetaAtoms Δ)
    (h : MetaConsequence (Ω + Γ) Δ) : G3cTheoryProves Ω Γ Δ := by
  classical
  have : Countable (DecompTree L V) := countable_decompTree
  by_contra hnot
  let _ : Nonempty (MetaFormula L V × DecompTree L V) := ⟨(.bot, .leaf)⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat (MetaFormula L V × DecompTree L V)
  let chain := theoryChain Ω enum Γ Δ hnot
  let LSet : Set (MetaFormula L V) := { χ | ∃ n, χ ∈ (chain n).1.1 }
  let RSet : Set (MetaFormula L V) := { ψ | ∃ n, ψ ∈ (chain n).1.2 }
  have hdisj : ∀ χ, χ ∈ LSet → χ ∉ RSet := by
    rintro χ ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩
    exact (chain (max m₁ m₂)).2 (G3cTheoryProves.ax_of_mem
      ((theoryChain_mono Ω enum Γ Δ hnot (Nat.le_max_left m₁ m₂)).1 hm₁)
      ((theoryChain_mono Ω enum Γ Δ hnot (Nat.le_max_right m₁ m₂)).2 hm₂))
  have hbot : .bot ∉ LSet := fun ⟨n, hn⟩ ↦ (chain n).2 (G3cTheoryProves.botL_of_mem hn)
  let M := ULift.{v} (L.Term V)
  let _ : Nonempty M := ⟨ULift.up (Term.var (Classical.arbitrary V))⟩
  let _ : L.Structure M := herbrandAtomStructure LSet
  have hsat_all : ∀ φ ∈ Ω + Γ, φ.Realize (herbrandVal (L := L)) Fin.elim0 := by
    intro φ hφ
    rcases Multiset.mem_add.mp hφ with hφΩ | hφΓ
    · refine tractableClause_realize_of_matchesAll hdisj hbot φ.size φ le_rfl
        (hΩ φ hφΩ).1 fun d ↦ ?_
      obtain ⟨n, hn⟩ := henum (φ, d)
      have hs : MatchesTree {χ | χ ∈ (chain (n + 1)).1.1}
          {ψ | ψ ∈ (chain (n + 1)).1.2} true (enum n).1 (enum n).2 :=
        (theoryStep_spec Ω (enum n) (chain n)).2.2 (by rwa [hn])
      rw [hn] at hs
      have hsubL : {χ | χ ∈ (chain (n + 1)).1.1} ⊆ LSet := fun χ hχ ↦ ⟨n + 1, hχ⟩
      have hsubR : {ψ | ψ ∈ (chain (n + 1)).1.2} ⊆ RSet := fun ψ hψ ↦ ⟨n + 1, hψ⟩
      exact matchesTree_mono hsubL hsubR φ.size true φ d le_rfl hs
    · have hat := hΓ φ hφΓ
      cases φ with
      | atom R ts => exact (herbrandAtom_realize_atom_iff LSet R ts).mpr ⟨0, hφΓ⟩
      | bot => exact False.elim (hbot ⟨0, hφΓ⟩)
      | _ => exact False.elim hat
  rcases (metaConsequence_def _ _).mp h M (herbrandVal (L := L)) hsat_all with ⟨ψ, hψ, hψ_sat⟩
  have hat := hΔ ψ hψ
  cases ψ with
  | atom R ts => exact hdisj _ ((herbrandAtom_realize_atom_iff LSet R ts).mp hψ_sat) ⟨0, hψ⟩
  | bot => exact hψ_sat
  | _ => exact False.elim hat

/-- Characterization of $\mathrm{G3c}(\Omega)$ on atomic sequents:
for a tractable theory `Ω` and atomic multisets `Γ, Δ`,
`G3cProves (Ω + Γ) Δ ↔ G3cTheoryProves Ω Γ Δ`. -/
theorem g3cTheoryProves_iff_g3cProves {L : FirstOrder.Language.{u, v}} {V : Type w}
    [Countable (Σ n, L.Functions n)] [Countable (Σ n, L.Relations n)]
    [Countable V] [Infinite V] {Ω Γ Δ : Multiset (MetaFormula L V)}
    (hΩ : IsTractableTheory Ω) (hΓ : AllMetaAtoms Γ) (hΔ : AllMetaAtoms Δ) :
    G3cProves (Ω + Γ) Δ ↔ G3cTheoryProves Ω Γ Δ :=
  ⟨fun h ↦ G3cTheoryProves.of_metaConsequence hΩ hΓ hΔ h.sound,
    fun h ↦ h.to_g3cProves fun φ hφ ↦ (hΩ φ hφ).2⟩

/-- Main soundness and completeness theorem for generated relational calculi:
for any tractable theory `Ω` defining a frame semantics `sem` over a standard alphabet `P`,
`sem.Valid Γ Δ` holds iff `RelationalCalculusProves Ω` derives `(x : Γ) ▷ (x : Δ)`. -/
theorem relationalCalculus_sound_complete
    {F : FirstOrder.Language.{u, v}} {P : PropAlphabet.{u₁, u₂, u₃}} {V : Type w}
    [Countable (Σ n, F.Functions n)] [Countable (Σ n, F.Relations n)]
    [P.IsStandard] [Countable V] [Infinite V]
    {τ : FrameType} {sem : FrameSemantics.{u₁, u₂, u₃, u'} τ P}
    {Ω : Multiset (MetaFormula (fusionLang F P) V)}
    (hΩ : IsTractableTheory Ω) (hdef : DefinesSemantics Ω sem)
    (x : V) (Γ Δ : PropContext P) :
    sem.Valid Γ Δ ↔
      RelationalCalculusProves Ω
        {satAtom (F := F) (.var x) Γ.toFusionTerm}
        {satAtom (F := F) (.var x) Δ.toFusionTerm} := by
  have _ : Countable (Σ n, (fusionLang F P).Functions n) := instCountableFusionFunc F P
  have _ : Countable (Σ n, (fusionLang F P).Relations n) := instCountableFusionRel F P
  have h1 : sem.Valid Γ Δ ↔
      MetaConsequence (Ω + {satAtom (F := F) (.var x) Γ.toFusionTerm})
        {satAtom (F := F) (.var x) Δ.toFusionTerm} := (hdef.2 x Γ Δ).symm
  have h2 : MetaConsequence (Ω + {satAtom (F := F) (.var x) Γ.toFusionTerm})
        {satAtom (F := F) (.var x) Δ.toFusionTerm} ↔
      G3cProves (Ω + {satAtom (F := F) (.var x) Γ.toFusionTerm})
        {satAtom (F := F) (.var x) Δ.toFusionTerm} :=
    (g3cProves_iff_metaConsequence _ _).symm
  have hΓ : AllMetaAtoms ({satAtom (F := F) (.var x) Γ.toFusionTerm} :
      Multiset (MetaFormula (fusionLang F P) V)) := fun φ hφ ↦ by
    rw [Multiset.mem_singleton] at hφ; subst hφ; trivial
  have hΔ : AllMetaAtoms ({satAtom (F := F) (.var x) Δ.toFusionTerm} :
      Multiset (MetaFormula (fusionLang F P) V)) := fun φ hφ ↦ by
    rw [Multiset.mem_singleton] at hφ; subst hφ; trivial
  rw [h1, h2, g3cTheoryProves_iff_g3cProves hΩ hΓ hΔ,
    relationalCalculusProves_iff_g3cTheoryProves]

end RelationalCalculusCompleteness

end Papers.arxiv_2301_02125
