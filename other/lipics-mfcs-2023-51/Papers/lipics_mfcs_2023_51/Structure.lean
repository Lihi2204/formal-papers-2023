module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Ziyi Guan, and Tiberiu Mosnoi,
   "Depth-3 Circuits for Inner Product", lipics-mfcs-2023-51, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2023.51. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2023_51.Defs
public import CslibFrontier.Logics.Propositional.CNF.Restrict
public import CslibFrontier.Logics.Propositional.CNF.TwoCNF

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Relation

/-!
# Structure lemma for 2-CNFs consistent with inner product (Section 3.2–3.3)

This module formalizes the structural characterization of 2-CNFs consistent with `ipFun n` or
`¬ ipFun n`:

* `ipFun_comp_toPerm`: `IPSymmetry n` preserves `ipFun n` and hence `ConsistentSigned2CNF n`.
* `singleton_scc_implies` (**Lemma 10**): if `y₁` lies in a singleton strongly connected component
  of the implication graph of a satisfiable `φ ∈ Φ_n`, then `φ ⊨ x₁ → y₁` or `φ ⊨ x₁ → ¬y₁`.
* `structure_lemma` (**Lemma 7**): every satisfiable `φ ∈ Φ_n` (`n ≥ 1`) semantically entails
  some structured 2-CNF `ψ ∈ S_n` (`StructuredFormula n`).
-/

@[expose] public section

namespace Papers.lipics_mfcs_2023_51

open Cslib Cslib.Logic.PL Cslib.BitString
open Finset

/-! ### 1. Symmetries of `IP_n` and preservation of `ConsistentSigned2CNF` -/

theorem IPSymmetry.toPerm_fst_and_snd {n : ℕ} (g : IPSymmetry n) (z : BitString (n + n))
    (i : Fin n) :
    (fstBits (z ∘ g.toPerm) i && sndBits (z ∘ g.toPerm) i) =
      (fstBits z (g.perm i) && sndBits z (g.perm i)) := by
  simp only [fstBits_apply, sndBits_apply, Function.comp_apply, g.toPerm_castAdd, g.toPerm_natAdd]
  cases g.swap i
  · rfl
  · simp [Bool.and_comm]

theorem ipFun_comp_toPerm {n : ℕ} (g : IPSymmetry n) (z : BitString (n + n)) :
    ipFun n (z ∘ g.toPerm) = ipFun n z := by
  rw [ipFun_eq_decide_odd, ipFun_eq_decide_odd]
  have hcard :
      #{i : Fin n | fstBits (z ∘ g.toPerm) i = true ∧ sndBits (z ∘ g.toPerm) i = true} =
        #{j : Fin n | fstBits z j = true ∧ sndBits z j = true} := by
    refine Finset.card_bij (fun i _ => g.perm i) (fun i hi => ?_)
      (fun i₁ _ i₂ _ h => g.perm.injective h) (fun j hj => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hi ⊢
      have hand : (fstBits (z ∘ g.toPerm) i && sndBits (z ∘ g.toPerm) i) = true := by
        rw [hi.1, hi.2]; rfl
      rw [g.toPerm_fst_and_snd] at hand
      simpa [Bool.and_eq_true] using hand
    · refine ⟨g.perm.symm j, mem_filter.2 ⟨mem_univ _, ?_⟩, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hj
      have hand : (fstBits z j && sndBits z j) = true := by
        rw [hj.1, hj.2]; rfl
      have hand' : (fstBits (z ∘ g.toPerm) (g.perm.symm j) &&
          sndBits (z ∘ g.toPerm) (g.perm.symm j)) = true := by
        rw [g.toPerm_fst_and_snd, Equiv.apply_symm_apply]
        exact hand
      simpa [Bool.and_eq_true] using hand'
  rw [hcard]

theorem ipFun_comp_toPerm_symm {n : ℕ} (g : IPSymmetry n) (z : BitString (n + n)) :
    ipFun n (z ∘ g.toPerm.symm) = ipFun n z := by
  have h := ipFun_comp_toPerm g (z ∘ g.toPerm.symm)
  have hcomp : (z ∘ g.toPerm.symm) ∘ g.toPerm = z := by
    funext v
    simp
  rw [hcomp] at h
  exact h.symm

theorem ConsistentSigned2CNF.relabel_toPerm {n : ℕ} (g : IPSymmetry n) {φ : CNF (Fin (n + n))}
    (hφ : ConsistentSigned2CNF n φ) : ConsistentSigned2CNF n (φ.relabel g.toPerm) := by
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    rw [Clause.length_relabel]
    exact hφ.1 c₀ hc₀
  · rcases hφ.2 with h1 | h2
    · left
      intro z hz
      rw [CNF.eval_relabel] at hz
      simpa [ipFun_comp_toPerm] using h1 (z ∘ g.toPerm) hz
    · right
      intro z hz
      rw [CNF.eval_relabel] at hz
      simpa [ipFun_comp_toPerm] using h2 (z ∘ g.toPerm) hz

theorem ConsistentSigned2CNF.relabel_toPerm_symm {n : ℕ} (g : IPSymmetry n)
    {φ : CNF (Fin (n + n))} (hφ : ConsistentSigned2CNF n φ) :
    ConsistentSigned2CNF n (φ.relabel g.toPerm.symm) := by
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.1 hc
    rw [Clause.length_relabel]
    exact hφ.1 c₀ hc₀
  · rcases hφ.2 with h1 | h2
    · left
      intro z hz
      rw [CNF.eval_relabel] at hz
      simpa [ipFun_comp_toPerm_symm] using h1 (z ∘ g.toPerm.symm) hz
    · right
      intro z hz
      rw [CNF.eval_relabel] at hz
      simpa [ipFun_comp_toPerm_symm] using h2 (z ∘ g.toPerm.symm) hz

/-! ### 2. Semantic entailment, coordinate partners, and implication-graph helpers -/

/-- Semantic entailment between CNFs: `φ ⊨ ψ` iff every assignment satisfying `φ` satisfies `ψ`. -/
def Entails {V : Type*} (φ ψ : CNF V) : Prop :=
  ∀ σ : V → Bool, φ.eval σ = true → ψ.eval σ = true

/-- Pointwise characterization of semantic entailment. -/
theorem entails_iff_forall {V : Type*} (φ ψ : CNF V) :
    Entails φ ψ ↔ ∀ σ : V → Bool, φ.eval σ = true → ψ.eval σ = true := Iff.rfl

theorem Entails.refl {V : Type*} (φ : CNF V) : Entails φ φ := fun _ h => h

theorem Entails.trans {V : Type*} {φ ψ χ : CNF V} (h1 : Entails φ ψ) (h2 : Entails ψ χ) :
    Entails φ χ := fun σ hσ => h2 σ (h1 σ hσ)

theorem Entails.append {V : Type*} {φ ψ₁ ψ₂ : CNF V}
    (h1 : Entails φ ψ₁) (h2 : Entails φ ψ₂) : Entails φ (ψ₁ ++ ψ₂) := by
  intro σ hσ
  rw [CNF.eval_append, h1 σ hσ, h2 σ hσ]
  rfl

theorem Entails.flatMap {V ι : Type*} {φ : CNF V} {l : List ι} {f : ι → CNF V}
    (hf : ∀ i ∈ l, Entails φ (f i)) : Entails φ (l.flatMap f) := by
  intro σ hσ
  rw [CNF.eval_flatMap_eq_true_iff]
  exact fun i hi => hf i hi σ hσ

theorem Entails.relabel {V W : Type*} {φ ψ : CNF V} (f : V → W) (h : Entails φ ψ) :
    Entails (φ.relabel f) (ψ.relabel f) := by
  intro σ hσ
  rw [CNF.eval_relabel] at hσ ⊢
  exact h (σ ∘ f) hσ

theorem Entails.relabel_symm {V : Type*} {φ ψ : CNF V} (e : Equiv.Perm V)
    (h : Entails (φ.relabel e.symm) ψ) : Entails φ (ψ.relabel e) := by
  intro σ hσ
  rw [CNF.eval_relabel]
  refine h (σ ∘ e) ?_
  rw [CNF.eval_relabel]
  have hid : (σ ∘ e) ∘ e.symm = σ := by funext v; simp
  rwa [hid]

/-- Reachability `ℓ₁ →* ℓ₂` in `G_φ` implies semantic entailment `φ ⊨ (ℓ₁ → ℓ₂)`. -/
theorem entails_impClause_of_reach {V : Type*} {φ : CNF V} {l₁ l₂ : Literal V}
    (h : Relation.ReflTransGen φ.Implies l₁ l₂) :
    Entails φ [[l₁.negate, l₂]] := by
  intro σ hσ
  rw [CNF.eval_eq_true_iff]
  intro c hc
  rw [List.mem_singleton] at hc
  subst hc
  rw [Clause.eval_eq_true_iff]
  by_cases hl : σ l₁.1 = l₁.2
  · exact ⟨l₂, by simp, CNF.eval_of_reach hσ h hl⟩
  · exact ⟨l₁.negate, by simp, (holds_negate σ l₁).2 hl⟩

/-- Bidirectional reachability in `G_φ` gives `φ ⊨ equivCNF l₁ l₂`. -/
theorem entails_equivCNF_of_reach {V : Type*} {φ : CNF V} {l₁ l₂ : Literal V}
    (h12 : Relation.ReflTransGen φ.Implies l₁ l₂)
    (h21 : Relation.ReflTransGen φ.Implies l₂ l₁) :
    Entails φ (equivCNF l₁ l₂) := by
  intro σ hσ
  rw [equivCNF_eq_clauses, CNF.eval_cons, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
    Bool.and_eq_true]
  exact ⟨by simpa using entails_impClause_of_reach h12 σ hσ,
    by simpa using entails_impClause_of_reach h21 σ hσ⟩

/-- If variable `v` is fixed to `false` (path `(v, true) →* (v, false)`), then `φ` entails
every implication from `(v, true)`. -/
theorem entails_of_reach_false {V : Type*} {φ : CNF V} {v : V}
    (h : Relation.ReflTransGen φ.Implies (v, true) (v, false)) (l : Literal V) :
    Entails φ [[(v, false), l]] := by
  intro σ hσ
  have hv : σ v = false := by
    by_contra hne
    have hvt : σ v = true := by cases h' : σ v <;> simp_all
    have hvf : σ v = false := CNF.eval_of_reach hσ h hvt
    simp_all
  simp [CNF.eval, Clause.eval, hv]

/-- If variable `v` is fixed to `true` (path `(v, false) →* (v, true)`), then `φ` entails
every implication `l → (v, true)`. -/
theorem entails_of_reach_true {V : Type*} {φ : CNF V} {v : V}
    (h : Relation.ReflTransGen φ.Implies (v, false) (v, true)) (l : Literal V) :
    Entails φ [[l.negate, (v, true)]] := by
  intro σ hσ
  have hv : σ v = true := by
    by_contra hne
    have hvf : σ v = false := by cases h' : σ v <;> simp_all
    have hvt : σ v = true := CNF.eval_of_reach hσ h hvf
    simp_all
  simp [CNF.eval, Clause.eval, hv]

/-- Coordinate pairing in `Fin (n + n)`: partner of `(Fin.castAdd n i)` is `(Fin.natAdd n i)` and
vice versa. -/
def partnerLit {n : ℕ} (v : Fin (n + n)) : Fin (n + n) :=
  if h : v.1 < n then Fin.natAdd n ⟨v.1, h⟩ else Fin.castAdd n ⟨v.1 - n, by omega⟩

theorem partnerLit_castAdd {n : ℕ} (i : Fin n) :
    partnerLit (Fin.castAdd n i) = Fin.natAdd n i := by
  simp [partnerLit, i.isLt]

theorem partnerLit_natAdd {n : ℕ} (i : Fin n) :
    partnerLit (Fin.natAdd n i) = Fin.castAdd n i := by
  have hnot : ¬ (Fin.natAdd n i : Fin (n + n)).1 < n := by simp [Fin.natAdd]
  simp [partnerLit]

theorem partnerLit_involutive {n : ℕ} (v : Fin (n + n)) :
    partnerLit (partnerLit v) = v := by
  by_cases h : v.1 < n
  · have hv : partnerLit v = Fin.natAdd n ⟨v.1, h⟩ := by rw [partnerLit, dite_eq_left h]
    rw [hv, partnerLit_natAdd]
    exact Fin.ext rfl
  · have hv : partnerLit v = Fin.castAdd n ⟨v.1 - n, by omega⟩ := by
      rw [partnerLit, dite_eq_right h]
    rw [hv, partnerLit_castAdd]
    exact Fin.ext (by simp [Fin.natAdd]; omega)

theorem partnerLit_ne {n : ℕ} (v : Fin (n + n)) : partnerLit v ≠ v := by
  intro heq
  have hval := congrArg Fin.val heq
  by_cases h : v.1 < n
  · simp only [partnerLit, h, dite_true, Fin.val_natAdd] at hval
    omega
  · simp only [partnerLit, h, dite_false, Fin.val_castAdd] at hval
    omega

theorem ipFun_xor_flip_eq {n : ℕ} (z : BitString (n + n)) (v : Fin (n + n)) :
    ipFun n (Function.update z v (!z v)) =
      xor (ipFun n z) (z (partnerLit v)) := by
  by_cases hv : v.1 < n
  · let i : Fin n := ⟨v.1, hv⟩
    have hvi : Fin.castAdd n i = v := Fin.ext rfl
    have hpart : partnerLit v = Fin.natAdd n i := by rw [← hvi, partnerLit_castAdd]
    rw [hpart]
    have hfst : fstBits (Function.update z v (!z v)) =
        Function.update (fstBits z) i (!(fstBits z i)) := by
      funext j
      by_cases hji : j = i
      · subst hji; simp [fstBits_apply, hvi]
      · have hne : Fin.castAdd n j ≠ v := fun h => hji (Fin.ext (by
          have := congrArg Fin.val h; rw [← hvi] at this; simpa using this))
        simp only [fstBits_apply, Function.update_of_ne hne, Function.update_of_ne hji]
    have hsnd : sndBits (Function.update z v (!z v)) = sndBits z := by
      funext j
      have hne : Fin.natAdd n j ≠ v := by
        intro h; have := congrArg Fin.val h; simp [Fin.natAdd] at this; omega
      simp only [sndBits_apply]
      exact Function.update_of_ne hne (!z v) z
    simp only [ipFun_eq_dotProduct, hfst, hsnd]
    rw [dotProduct, dotProduct, ← Finset.add_sum_erase univ _ (mem_univ i),
      ← Finset.add_sum_erase univ (fun j => fstBits z j * sndBits z j) (mem_univ i)]
    have hrest :
        ∑ j ∈ univ.erase i, Function.update (fstBits z) i (!(fstBits z i)) j * sndBits z j =
          ∑ j ∈ univ.erase i, fstBits z j * sndBits z j := by
      refine sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (mem_erase.1 hj).1]
    rw [hrest, Function.update_self]
    have hfst_i : fstBits z i = z v := by simp [fstBits_apply, hvi]
    have hsnd_i : sndBits z i = z (Fin.natAdd n i) := by simp [sndBits_apply]
    rw [hfst_i, hsnd_i]
    cases z v <;> cases z (Fin.natAdd n i) <;>
      cases (∑ j ∈ univ.erase i, fstBits z j * sndBits z j) <;> rfl
  · let i : Fin n := ⟨v.1 - n, by omega⟩
    have hvi : Fin.natAdd n i = v := by ext; simp [i, Fin.natAdd]; omega
    have hpart : partnerLit v = Fin.castAdd n i := by rw [← hvi, partnerLit_natAdd]
    rw [hpart]
    have hfst : fstBits (Function.update z v (!z v)) = fstBits z := by
      funext j
      have hne : Fin.castAdd n j ≠ v := by
        intro h; have := congrArg Fin.val h; simp [Fin.val_castAdd] at this; omega
      simp only [fstBits_apply]
      exact Function.update_of_ne hne (!z v) z
    have hsnd : sndBits (Function.update z v (!z v)) =
        Function.update (sndBits z) i (!(sndBits z i)) := by
      funext j
      by_cases hji : j = i
      · subst hji; simp only [sndBits_apply, hvi, Function.update_self]
      · have hne : Fin.natAdd n j ≠ v := fun h => hji (Fin.ext (by
          have := congrArg Fin.val h; rw [← hvi] at this; simp at this; omega))
        simp only [sndBits_apply]
        change Function.update z v (!z v) (Fin.natAdd n j) =
          Function.update (sndBits z) i (!(sndBits z i)) j
        rw [Function.update_of_ne hne, Function.update_of_ne hji, sndBits_apply]
    simp only [ipFun_eq_dotProduct, hfst, hsnd]
    rw [dotProduct, dotProduct, ← Finset.add_sum_erase univ _ (mem_univ i),
      ← Finset.add_sum_erase univ (fun j => fstBits z j * sndBits z j) (mem_univ i)]
    have hrest :
        ∑ j ∈ univ.erase i, fstBits z j * Function.update (sndBits z) i (!(sndBits z i)) j =
          ∑ j ∈ univ.erase i, fstBits z j * sndBits z j := by
      refine sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (mem_erase.1 hj).1]
    rw [hrest, Function.update_self]
    have hsnd_i : sndBits z i = z v := by
      change z (Fin.natAdd n i) = z v
      rw [hvi]
    have hfst_i : fstBits z i = z (Fin.castAdd n i) := by simp [fstBits_apply]
    rw [hsnd_i, hfst_i]
    cases z (Fin.castAdd n i) <;> cases z v <;>
      cases (∑ j ∈ univ.erase i, fstBits z j * sndBits z j) <;> rfl

/-! ### 3. Singleton strongly connected components (Lemma 10) -/

/-- Direct witness construction for **Lemma 10** (following the paper's proof):
suppose `φ ∈ Φ_n` is satisfiable and `v`'s strongly connected component in `G_φ` is a singleton
(no other variable `w ≠ v` is bidirectionally connected to `(v, true)`). Then either
`φ ⊨ partnerLit v → ¬ v` or `φ ⊨ partnerLit v → v`. -/
theorem singleton_scc_implies {n : ℕ} {φ : CNF (Fin (n + n))}
    (hφ : ConsistentSigned2CNF n φ) (_hsat : φ.Satisfiable) (v : Fin (n + n))
    (hscc : ∀ ℓ : Literal (Fin (n + n)),
      Relation.ReflTransGen φ.Implies (v, true) ℓ →
      Relation.ReflTransGen φ.Implies ℓ (v, true) → ℓ.1 = v) :
    Entails φ [[(partnerLit v, false), (v, false)]] ∨
      Entails φ [[(partnerLit v, false), (v, true)]] := by
  classical
  by_cases hfp : Relation.ReflTransGen φ.Implies (v, true) (v, false)
  · left
    intro σ hσ
    have h1 := entails_of_reach_false hfp (partnerLit v, false) σ hσ
    simpa [CNF.eval, Clause.eval, Bool.or_comm] using h1
  by_cases htp : Relation.ReflTransGen φ.Implies (v, false) (v, true)
  · exact Or.inr (entails_of_reach_true htp (partnerLit v, true))
  by_cases hnand : Entails φ [[(partnerLit v, false), (v, false)]]
  · exact Or.inl hnand
  right
  simp only [Entails, not_forall, Bool.not_eq_true] at hnand
  obtain ⟨z, hzφ, hznand⟩ := hnand
  have hpartner : z (partnerLit v) = true := by
    by_contra h
    have hf : z (partnerLit v) = false := by cases h' : z (partnerLit v) <;> simp_all
    have heval : CNF.eval z [[(partnerLit v, false), (v, false)]] = true := by
      simp [CNF.eval, Clause.eval, hf]
    rw [heval] at hznand
    exact Bool.noConfusion hznand
  have hv_true : z v = true := by
    by_contra h
    have hf : z v = false := by cases h' : z v <;> simp_all
    have heval : CNF.eval z [[(partnerLit v, false), (v, false)]] = true := by
      simp [CNF.eval, Clause.eval, hf]
    rw [heval] at hznand
    exact Bool.noConfusion hznand
  have hreach_neg : ∀ ℓ : Literal (Fin (n + n)),
      Relation.ReflTransGen φ.Implies ℓ (v, true) →
      Relation.ReflTransGen φ.Implies ℓ.negate (v, true) → False := by
    intro ℓ h1 h2
    have h1n : Relation.ReflTransGen φ.Implies (v, false) ℓ.negate := by
      simpa [Std.Sat.Literal.negate] using CNF.reach_negate h1
    exact htp (h1n.trans h2)
  let N_in (ℓ : Literal (Fin (n + n))) : Prop := Relation.ReflTransGen φ.Implies ℓ (v, true)
  let z'' : BitString (n + n) := fun w =>
    if w = v then true else if N_in (w, z w) then !(z w) else z w
  have hz''_of_not_in : ∀ ℓ : Literal (Fin (n + n)), ℓ.1 ≠ v →
      ¬ N_in ℓ → ¬ N_in ℓ.negate → z'' ℓ.1 = z ℓ.1 := by
    intro ⟨w, b⟩ hwv h1 h2
    have hnot : ¬ N_in (w, z w) := by
      cases b <;> cases hzw : z w <;> simp_all [Std.Sat.Literal.negate]
    simp only [z'', ite_eq_right hwv, ite_eq_right hnot]
  have hz''_of_in : ∀ ℓ : Literal (Fin (n + n)), ℓ.1 ≠ v → N_in ℓ → z'' ℓ.1 = !ℓ.2 := by
    intro ⟨w, b⟩ hwv hN
    simp only [z'', ite_eq_right hwv]
    by_cases hzw : z w = b
    · have hNzw : N_in (w, z w) := by simpa [hzw] using hN
      rw [ite_eq_left hNzw, hzw]
    · have hzw_eq : z w = !b := by cases b <;> cases h : z w <;> simp_all
      have hnot : ¬ N_in (w, z w) := fun hNneg =>
        hreach_neg (w, b) hN (by simpa [Std.Sat.Literal.negate, hzw_eq] using hNneg)
      rw [ite_eq_right hnot, hzw_eq]
  have heval_both (b_v : Bool) : φ.eval (Function.update z'' v b_v) = true := by
    rw [CNF.eval_eq_true_iff]
    intro c hc
    have hcz := (CNF.eval_eq_true_iff z φ).1 hzφ c hc
    have hc_len : c.length ≤ 2 := hφ.1 c hc
    have hsat_ne (m : Literal (Fin (n + n))) (hm : m.1 ≠ v)
        (hs : z'' m.1 = m.2) : Function.update z'' v b_v m.1 = m.2 := by
      rwa [Function.update_of_ne hm]
    rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨d, t⟩⟩⟩
    · simp [Clause.eval] at hcz
    · have ha_arc : φ.Implies a.negate a :=
        ⟨[a], hc, by simp, by simp, fun y hy => Or.inr (List.mem_singleton.1 hy)⟩
      have ha_not_v : a.1 ≠ v := by
        intro h
        rcases a with ⟨av, ab⟩
        dsimp at h
        rw [h] at ha_arc
        cases ab
        · exact hfp (.single ha_arc)
        · exact htp (.single ha_arc)
      have ha_not_in : ¬ N_in a := fun hN => hreach_neg a hN (.head ha_arc hN)
      have haz : z a.1 = a.2 := by simpa [Clause.eval] using hcz
      refine (Clause.eval_eq_true_iff _ _).2 ⟨a, by simp, hsat_ne a ha_not_v ?_⟩
      by_cases hNa_neg : N_in a.negate
      · simpa [Std.Sat.Literal.negate] using hz''_of_in a.negate (by simpa) hNa_neg
      · rwa [hz''_of_not_in a ha_not_v ha_not_in hNa_neg]
    · have harc_ab : φ.Implies a.negate b := ⟨[a, b], hc, by simp, by simp, by simp⟩
      have harc_ba : φ.Implies b.negate a := ⟨[a, b], hc, by simp, by simp, by simp [or_comm]⟩
      have hcz' : z a.1 = a.2 ∨ z b.1 = b.2 := by
        rcases (Clause.eval_eq_true_iff z [a, b]).1 hcz with ⟨m, hm, hmz⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact Or.inl hmz
        · exact Or.inr hmz
      by_cases hNa_neg : N_in a.negate
      · by_cases hav : a.1 = v
        · rcases a with ⟨av, ab⟩
          dsimp at hav
          cases ab
          · have hbz : z b.1 = b.2 := by
              rcases hcz' with haz | hbz
              · simp [hav, hv_true] at haz
              · exact hbz
            by_cases hbv : b.1 = v
            · rcases b with ⟨bv, bb⟩
              dsimp at hbv
              cases bb
              · simp [hbv, hv_true] at hbz
              · by_cases hbv_eq : b_v = false
                · refine (Clause.eval_eq_true_iff _ _).2 ⟨(av, false), by simp, ?_⟩
                  simp [hav, hbv_eq]
                · have hbv_t : b_v = true := by cases b_v <;> simp_all
                  refine (Clause.eval_eq_true_iff _ _).2 ⟨(bv, true), by simp, ?_⟩
                  simp [hbv, hbv_t]
            · have ha_eq : (av, false) = (v, false) := Prod.ext hav rfl
              rw [ha_eq] at harc_ab
              have hNb : ¬ N_in b := fun hb =>
                hbv (hscc b (.single (by simpa [Std.Sat.Literal.negate] using harc_ab)) hb)
              refine (Clause.eval_eq_true_iff _ _).2 ⟨b, by simp, hsat_ne b hbv ?_⟩
              by_cases hNb_neg : N_in b.negate
              · have hbne : b.negate.1 ≠ v := by simpa [Std.Sat.Literal.negate] using hbv
                simpa [Std.Sat.Literal.negate] using hz''_of_in b.negate hbne hNb_neg
              · rwa [hz''_of_not_in b hbv hNb hNb_neg]
          · exfalso
            have ha_eq : Std.Sat.Literal.negate (av, true) = (v, false) := by rw [hav]; rfl
            rw [ha_eq] at hNa_neg
            exact htp hNa_neg
        · refine (Clause.eval_eq_true_iff _ _).2 ⟨a, by simp, hsat_ne a hav ?_⟩
          have hane : a.negate.1 ≠ v := by simpa [Std.Sat.Literal.negate] using hav
          simpa [Std.Sat.Literal.negate] using hz''_of_in a.negate hane hNa_neg
      · by_cases hNb_neg : N_in b.negate
        · by_cases hbv : b.1 = v
          · rcases b with ⟨bv, bb⟩
            dsimp at hbv
            cases bb
            · have haz : z a.1 = a.2 := by
                rcases hcz' with haz | hbz
                · exact haz
                · simp [hbv, hv_true] at hbz
              by_cases hav : a.1 = v
              · rcases a with ⟨av, ab⟩
                dsimp at hav
                cases ab
                · simp [hav, hv_true] at haz
                · by_cases hbv_eq : b_v = false
                  · refine (Clause.eval_eq_true_iff _ _).2 ⟨(bv, false), by simp, ?_⟩
                    simp [hbv, hbv_eq]
                  · have hbv_t : b_v = true := by cases b_v <;> simp_all
                    refine (Clause.eval_eq_true_iff _ _).2 ⟨(av, true), by simp, ?_⟩
                    simp [hav, hbv_t]
              · have hb_eq : (bv, false) = (v, false) := Prod.ext hbv rfl
                rw [hb_eq] at harc_ba
                have hNa : ¬ N_in a := fun ha =>
                  hav (hscc a (.single (by simpa [Std.Sat.Literal.negate] using harc_ba)) ha)
                refine (Clause.eval_eq_true_iff _ _).2 ⟨a, by simp, hsat_ne a hav ?_⟩
                rwa [hz''_of_not_in a hav hNa hNa_neg]
            · exfalso
              have hb_eq : Std.Sat.Literal.negate (bv, true) = (v, false) := by rw [hbv]; rfl
              rw [hb_eq] at hNb_neg
              exact htp hNb_neg
          · refine (Clause.eval_eq_true_iff _ _).2 ⟨b, by simp, hsat_ne b hbv ?_⟩
            have hbne : b.negate.1 ≠ v := by simpa [Std.Sat.Literal.negate] using hbv
            simpa [Std.Sat.Literal.negate] using hz''_of_in b.negate hbne hNb_neg
        · have hNa : ¬ N_in a := fun h => hNb_neg (.head harc_ba h)
          have hNb : ¬ N_in b := fun h => hNa_neg (.head harc_ab h)
          have hav_true : a ≠ (v, true) := by
            intro heq
            rw [heq] at harc_ba
            exact hNb_neg (.single harc_ba)
          have hbv_true : b ≠ (v, true) := by
            intro heq
            rw [heq] at harc_ab
            exact hNa_neg (.single harc_ab)
          rcases hcz' with haz | hbz
          · have hav : a.1 ≠ v := by
              intro h
              rcases a with ⟨av, ab⟩
              dsimp at h
              cases ab
              · simp [h, hv_true] at haz
              · exact hav_true (Prod.ext h rfl)
            refine (Clause.eval_eq_true_iff _ _).2 ⟨a, by simp, hsat_ne a hav ?_⟩
            rwa [hz''_of_not_in a hav hNa hNa_neg]
          · have hbv : b.1 ≠ v := by
              intro h
              rcases b with ⟨bv, bb⟩
              dsimp at h
              cases bb
              · simp [h, hv_true] at hbz
              · exact hbv_true (Prod.ext h rfl)
            refine (Clause.eval_eq_true_iff _ _).2 ⟨b, by simp, hsat_ne b hbv ?_⟩
            rwa [hz''_of_not_in b hbv hNb hNb_neg]
    · simp at hc_len
  have hflip_eval :
      ipFun n (Function.update (Function.update z'' v true) v (!(Function.update z'' v true v))) =
        ipFun n (Function.update z'' v true) := by
    have h1 := heval_both true
    have h2 : φ.eval (Function.update (Function.update z'' v true) v
        (!(Function.update z'' v true v))) = true := by
      have hsub : Function.update (Function.update z'' v true) v
          (!(Function.update z'' v true v)) = Function.update z'' v false := by
        funext w
        by_cases hw : w = v
        · subst hw; simp
        · simp [Function.update_of_ne hw]
      rw [hsub]
      exact heval_both false
    rcases hφ.2 with hcons | hcons
    · rw [hcons _ h1, hcons _ h2]
    · have hb1 : ipFun n (Function.update z'' v true) = false :=
        Eq.mp (Bool.not_eq_true' _) (hcons _ h1)
      have hb2 : ipFun n (Function.update (Function.update z'' v true) v
          (!(Function.update z'' v true v))) = false :=
        Eq.mp (Bool.not_eq_true' _) (hcons _ h2)
      rw [hb1, hb2]
  rw [ipFun_xor_flip_eq] at hflip_eval
  have hpartner_false : (Function.update z'' v true) (partnerLit v) = false := by
    cases h' : (Function.update z'' v true) (partnerLit v)
    · rfl
    · rw [h'] at hflip_eval
      exfalso
      cases h0 : ipFun n (Function.update z'' v true)
      · rw [h0] at hflip_eval; cases hflip_eval
      · rw [h0] at hflip_eval; cases hflip_eval
  have hpv : partnerLit v ≠ v := partnerLit_ne v
  rw [Function.update_of_ne hpv] at hpartner_false
  have hN_partner : N_in (partnerLit v, true) := by
    by_contra hnot
    have hz_eq : z'' (partnerLit v) = z (partnerLit v) := by
      dsimp only [z'']
      rw [ite_eq_right hpv]
      have hnot_zw : ¬ N_in (partnerLit v, z (partnerLit v)) := by
        simpa [hpartner] using hnot
      rw [ite_eq_right hnot_zw]
    rw [hz_eq, hpartner] at hpartner_false
    exact Bool.noConfusion hpartner_false
  exact entails_impClause_of_reach hN_partner

/-! ### 4. Structure lemma (Lemma 7) -/

/-- Bidirectional reachability in the implication graph `G_φ`. -/
def BiReach {V : Type*} (φ : CNF V) (l₁ l₂ : Literal V) : Prop :=
  Relation.ReflTransGen φ.Implies l₁ l₂ ∧ Relation.ReflTransGen φ.Implies l₂ l₁

theorem BiReach.symm {V : Type*} {φ : CNF V} {l₁ l₂ : Literal V} (h : BiReach φ l₁ l₂) :
    BiReach φ l₂ l₁ := ⟨h.2, h.1⟩

theorem BiReach.negate {V : Type*} {φ : CNF V} {l₁ l₂ : Literal V} (h : BiReach φ l₁ l₂) :
    BiReach φ l₁.negate l₂.negate := ⟨CNF.reach_negate h.2, CNF.reach_negate h.1⟩

theorem BiReach.entails_equivCNF {V : Type*} {φ : CNF V} {l₁ l₂ : Literal V}
    (h : BiReach φ l₁ l₂) : Entails φ (equivCNF l₁ l₂) :=
  entails_equivCNF_of_reach h.1 h.2

/-- Coordinate index `i : Fin n` of a variable `v : Fin (n + n)`. -/
def coordOf {n : ℕ} (v : Fin (n + n)) : Fin n :=
  if h : v.1 < n then ⟨v.1, h⟩ else ⟨v.1 - n, by omega⟩

/-- Branch formula for `coordOf`. -/
theorem coordOf_eq_dite {n : ℕ} (v : Fin (n + n)) :
    coordOf v = if h : v.1 < n then ⟨v.1, h⟩ else ⟨v.1 - n, by omega⟩ := rfl

/-- Whether `v : Fin (n + n)` is in the `y`-half (`n ≤ v.1`). -/
def isYVar {n : ℕ} (v : Fin (n + n)) : Bool :=
  decide (n ≤ v.1)

/-- Entry variable of an oriented coordinate `(i, sw)`: `x_i` if `sw = false`, `y_i` if `true`. -/
def coordEntry {n : ℕ} (c : Fin n × Bool) : Fin (n + n) :=
  if c.2 then Fin.natAdd n c.1 else Fin.castAdd n c.1

/-- Exit variable of an oriented coordinate `(i, sw)`: `y_i` if `sw = false`, `x_i` if `true`. -/
def coordExit {n : ℕ} (c : Fin n × Bool) : Fin (n + n) :=
  if c.2 then Fin.castAdd n c.1 else Fin.natAdd n c.1

theorem partnerLit_coordEntry {n : ℕ} (c : Fin n × Bool) :
    partnerLit (coordEntry c) = coordExit c := by
  rcases c with ⟨i, sw⟩
  cases sw
  · exact partnerLit_castAdd i
  · exact partnerLit_natAdd i

theorem partnerLit_coordExit {n : ℕ} (c : Fin n × Bool) :
    partnerLit (coordExit c) = coordEntry c := by
  rw [← partnerLit_coordEntry, partnerLit_involutive]

theorem coordOf_castAdd {n : ℕ} (i : Fin n) : coordOf (Fin.castAdd n i) = i := by
  simp [coordOf, i.isLt]

theorem coordOf_natAdd {n : ℕ} (i : Fin n) : coordOf (Fin.natAdd n i) = i := by
  have hnot : ¬ (Fin.natAdd n i : Fin (n + n)).1 < n := by simp [Fin.natAdd]
  simp only [coordOf, hnot, dite_false]
  ext; simp [Fin.natAdd]

theorem coordOf_coordEntry {n : ℕ} (c : Fin n × Bool) : coordOf (coordEntry c) = c.1 := by
  rcases c with ⟨i, sw⟩
  cases sw
  · exact coordOf_castAdd i
  · exact coordOf_natAdd i

theorem coordOf_coordExit {n : ℕ} (c : Fin n × Bool) : coordOf (coordExit c) = c.1 := by
  rcases c with ⟨i, sw⟩
  cases sw
  · exact coordOf_natAdd i
  · exact coordOf_castAdd i

theorem coordEntry_eq_of_var {n : ℕ} (v : Fin (n + n)) :
    coordEntry (coordOf v, isYVar v) = v := by
  by_cases h : v.1 < n
  · have hnot : ¬ n ≤ v.1 := by omega
    simp only [coordOf, h, dite_true, isYVar, decide_eq_false hnot, coordEntry, Bool.false_eq_true,
      ↓reduceIte]
    exact Fin.ext rfl
  · have hle : n ≤ v.1 := by omega
    simp only [coordOf, h, dite_false, isYVar, decide_eq_true hle, coordEntry, ↓reduceIte]
    exact Fin.ext (by simp [Fin.natAdd]; omega)

theorem coordExit_eq_of_var {n : ℕ} (v : Fin (n + n)) :
    coordExit (coordOf v, !isYVar v) = v := by
  by_cases h : v.1 < n
  · have hnot : ¬ n ≤ v.1 := by omega
    simp only [coordOf, h, dite_true, isYVar, decide_eq_false hnot, Bool.not_false, coordExit,
      ↓reduceIte]
    exact Fin.ext rfl
  · have hle : n ≤ v.1 := by omega
    simp only [coordOf, h, dite_false, isYVar, decide_eq_true hle, Bool.not_true, coordExit,
      Bool.false_eq_true, ↓reduceIte]
    exact Fin.ext (by simp [Fin.natAdd]; omega)

theorem eq_coordEntry_or_coordExit_of_coordOf_eq {n : ℕ} {v : Fin (n + n)} {c : Fin n × Bool}
    (h : coordOf v = c.1) : v = coordEntry c ∨ v = coordExit c := by
  rcases c with ⟨i, sw⟩
  dsimp at h
  by_cases hv : v.1 < n
  · have hv' : v = Fin.castAdd n i := by
      rw [← h]; ext; simp [coordOf, hv]
    cases sw
    · exact Or.inl (by simpa [coordEntry] using hv')
    · exact Or.inr (by simpa [coordExit] using hv')
  · have hv' : v = Fin.natAdd n i := by
      rw [← h]; ext; simp [coordOf, hv, Fin.natAdd]; omega
    cases sw
    · exact Or.inr (by simpa [coordExit] using hv')
    · exact Or.inl (by simpa [coordEntry] using hv')

theorem coordOf_partnerLit {n : ℕ} (v : Fin (n + n)) : coordOf (partnerLit v) = coordOf v := by
  by_cases hv : v.1 < n
  · have hv' : partnerLit v = Fin.natAdd n ⟨v.1, hv⟩ := by rw [partnerLit, dite_eq_left hv]
    rw [hv', coordOf_natAdd, coordOf, dite_eq_left hv]
  · have hv' : partnerLit v = Fin.castAdd n ⟨v.1 - n, by omega⟩ := by
      rw [partnerLit, dite_eq_right hv]
    rw [hv', coordOf_castAdd, coordOf, dite_eq_right hv]

/-- Extend an injective map `f : Fin k → Fin n` (`k ≤ n`) to a permutation of `Fin n`. -/
noncomputable def extendInjToPerm {n k : ℕ} (hkn : k ≤ n) (f : Fin k → Fin n)
    (hf : Function.Injective f) : Equiv.Perm (Fin n) := by
  classical
  let A : Finset (Fin n) := univ.filter fun j : Fin n => j.1 < k
  let B : Finset (Fin n) := univ.image f
  have hAcard : A.card = k := by
    have : A = (univ : Finset (Fin k)).image (Fin.castLE hkn) := by
      ext j
      simp only [A, mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun hj => ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.2⟩
    rw [this, card_image_of_injective _ (Fin.castLE_injective hkn), card_univ, Fintype.card_fin]
  have hBcard : B.card = k := by
    rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin]
  have hdiff : (univ \ A).card = (univ \ B).card := by
    rw [card_sdiff, card_sdiff, Finset.inter_univ, Finset.inter_univ, hAcard, hBcard]
  let eRest : ↥(univ \ A) ≃ ↥(univ \ B) := Finset.equivOfCardEq hdiff
  refine
    { toFun := fun j =>
        if h : j.1 < k then f ⟨j.1, h⟩
        else (eRest ⟨j, mem_sdiff.2 ⟨mem_univ j, by simp [A, h]⟩⟩).1
      invFun := fun j =>
        if h : j ∈ B then
          Fin.castLE hkn (Classical.choose (mem_image.1 h))
        else (eRest.symm ⟨j, mem_sdiff.2 ⟨mem_univ j, h⟩⟩).1
      left_inv := fun j => ?_
      right_inv := fun j => ?_ }
  · by_cases h : j.1 < k
    · simp only [dite_eq_left h]
      have hmem : f ⟨j.1, h⟩ ∈ B := mem_image.2 ⟨⟨j.1, h⟩, mem_univ _, rfl⟩
      rw [dite_eq_left hmem]
      have hch := (Classical.choose_spec (mem_image.1 hmem)).2
      have heq : Classical.choose (mem_image.1 hmem) = ⟨j.1, h⟩ := hf hch
      rw [heq]; exact Fin.ext rfl
    · simp only [dite_eq_right h]
      have hnot : (eRest ⟨j, mem_sdiff.2 ⟨mem_univ j, by simp [A, h]⟩⟩).1 ∉ B :=
        (mem_sdiff.1 (eRest ⟨j, mem_sdiff.2 ⟨mem_univ j, by simp [A, h]⟩⟩).2).2
      rw [dite_eq_right hnot]
      have := eRest.left_inv ⟨j, mem_sdiff.2 ⟨mem_univ j, by simp [A, h]⟩⟩
      exact congrArg Subtype.val this
  · by_cases h : j ∈ B
    · simp only [dite_eq_left h]
      have hlt : (Fin.castLE hkn (Classical.choose (mem_image.1 h))).1 < k :=
        (Classical.choose (mem_image.1 h)).2
      rw [dite_eq_left hlt]
      exact (Classical.choose_spec (mem_image.1 h)).2
    · simp only [dite_eq_right h]
      have hnot : ¬ (eRest.symm ⟨j, mem_sdiff.2 ⟨mem_univ j, h⟩⟩).1.1 < k := by
        have hm := (mem_sdiff.1 (eRest.symm ⟨j, mem_sdiff.2 ⟨mem_univ j, h⟩⟩).2).2
        simpa [A] using hm
      rw [dite_eq_right hnot]
      have := eRest.right_inv ⟨j, mem_sdiff.2 ⟨mem_univ j, h⟩⟩
      exact congrArg Subtype.val this

theorem extendInjToPerm_apply_lt {n k : ℕ} (hkn : k ≤ n) (f : Fin k → Fin n)
    (hf : Function.Injective f) (i : Fin k) :
    extendInjToPerm hkn f hf ⟨i.1, lt_of_lt_of_le i.2 hkn⟩ = f i := by
  simp [extendInjToPerm, i.2]

/-- Construct an `IPSymmetry n` placing a nodup list of oriented coordinates `coords` into the
first `coords.length` positions. -/
noncomputable def symmetryOfCoords {n : ℕ} (coords : List (Fin n × Bool))
    (hnd : (coords.map Prod.fst).Nodup) : IPSymmetry n :=
  have hkn : coords.length ≤ n := by
    have hlen : (coords.map Prod.fst).length ≤ Fintype.card (Fin n) :=
      List.Nodup.length_le_card hnd
    simpa using hlen
  let f : Fin coords.length → Fin n := fun i => (coords.get i).1
  have hf : Function.Injective f := by
    intro i j hij
    have hget : (coords.map Prod.fst)[i.1]'(by simp) = (coords.map Prod.fst)[j.1]'(by simp) := by
      simpa [f] using hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hget)
  { perm := extendInjToPerm hkn f hf
    swap := fun j => if h : j.1 < coords.length then (coords.get ⟨j.1, h⟩).2 else false }

theorem symmetryOfCoords_toPerm_castAdd {n : ℕ} (coords : List (Fin n × Bool))
    (hnd : (coords.map Prod.fst).Nodup) (i : Fin coords.length) :
    have hkn : coords.length ≤ n := by
      simpa using List.Nodup.length_le_card hnd
    (symmetryOfCoords coords hnd).toPerm (Fin.castAdd n ⟨i.1, lt_of_lt_of_le i.2 hkn⟩) =
      coordEntry (coords.get i) := by
  intro hkn
  rw [IPSymmetry.toPerm_castAdd]
  simp only [symmetryOfCoords, i.2, dite_true, extendInjToPerm_apply_lt]
  rfl

theorem symmetryOfCoords_toPerm_natAdd {n : ℕ} (coords : List (Fin n × Bool))
    (hnd : (coords.map Prod.fst).Nodup) (i : Fin coords.length) :
    have hkn : coords.length ≤ n := by
      simpa using List.Nodup.length_le_card hnd
    (symmetryOfCoords coords hnd).toPerm (Fin.natAdd n ⟨i.1, lt_of_lt_of_le i.2 hkn⟩) =
      coordExit (coords.get i) := by
  intro hkn
  rw [IPSymmetry.toPerm_natAdd]
  simp only [symmetryOfCoords, i.2, dite_true, extendInjToPerm_apply_lt]
  rfl

/-- Build a `.nand` structured formula witness from `φ ⊨ [[(partnerLit v, false), (v, false)]]`. -/
theorem exists_nand_of_entails {n : ℕ} {φ : CNF (Fin (n + n))} (hn : 1 ≤ n)
    (v : Fin (n + n)) (h : Entails φ [[(partnerLit v, false), (v, false)]]) :
    ∃ ψ : StructuredFormula n, ψ.template.kind = .nand ∧ Entails φ ψ.toCNF := by
  let c : Fin n × Bool := (coordOf v, !isYVar v)
  have hnd : ([c].map Prod.fst).Nodup := by simp
  let g := symmetryOfCoords [c] hnd
  refine ⟨⟨g, .nand hn⟩, rfl, ?_⟩
  intro σ hσ
  have hv_exit : g.toPerm (Fin.natAdd n ⟨0, hn⟩) = v := by
    have h1 := symmetryOfCoords_toPerm_natAdd [c] hnd ⟨0, by simp⟩
    simpa [g, c, coordExit_eq_of_var] using h1
  have hv_entry : g.toPerm (Fin.castAdd n ⟨0, hn⟩) = partnerLit v := by
    have h1 := symmetryOfCoords_toPerm_castAdd [c] hnd ⟨0, by simp⟩
    have h2 : coordEntry c = partnerLit v := by
      rw [← partnerLit_coordExit, coordExit_eq_of_var]
    simpa [g, h2] using h1
  have h0 := h σ hσ
  rw [StructuredFormula.toCNF_eq_relabel, StructuredTemplate.toCNF_nand, CNF.eval_relabel]
  rw [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_cons, Clause.eval_nil,
    Literal.eval, Literal.eval, Function.comp_apply, Function.comp_apply, hv_entry, hv_exit]
  exact h0

/-- Build a `.matching 1` structured formula witness from a coordinate-internal equivalence
`φ ⊨ equivCNF (v, b₁) (partnerLit v, b₂)`. -/
theorem exists_matching_one_of_entails {n : ℕ} {φ : CNF (Fin (n + n))} (hn : 1 ≤ n)
    (v : Fin (n + n)) (b₁ b₂ : Bool)
    (h : Entails φ (equivCNF (v, b₁) (partnerLit v, b₂))) :
    ∃ ψ : StructuredFormula n, ψ.template.kind = .matching ∧ Entails φ ψ.toCNF := by
  let c : Fin n × Bool := (coordOf v, isYVar v)
  have hnd : ([c].map Prod.fst).Nodup := by simp
  let g := symmetryOfCoords [c] hnd
  let M : TauCeti.PerfectMatching (Fin 1 ⊕ Fin 1) :=
    TauCeti.PerfectMatching.mk (Equiv.sumComm (Fin 1) (Fin 1))
      (fun x => by cases x <;> rfl) (fun x => by cases x <;> simp)
  let pol : Fin 1 ⊕ Fin 1 → Bool := Sum.elim (fun _ => b₁) (fun _ => b₂)
  refine ⟨⟨g, .matching 1 le_rfl hn pol M⟩, rfl, ?_⟩
  have hv_entry : g.toPerm (Fin.castAdd n ⟨0, hn⟩) = v := by
    have h1 := symmetryOfCoords_toPerm_castAdd [c] hnd ⟨0, by simp⟩
    simpa [g, c, coordEntry_eq_of_var] using h1
  have hv_exit : g.toPerm (Fin.natAdd n ⟨0, hn⟩) = partnerLit v := by
    have h1 := symmetryOfCoords_toPerm_natAdd [c] hnd ⟨0, by simp⟩
    have h2 : coordExit c = partnerLit v := by
      rw [← partnerLit_coordEntry, coordEntry_eq_of_var]
    simpa [g, h2] using h1
  intro σ hσ
  have h0 := h σ hσ
  have hM0 : M.val (Sum.inl (0 : Fin 1)) = Sum.inr 0 := by simp [M]
  have hM1 : M.val (Sum.inr (0 : Fin 1)) = Sum.inl 0 := by simp [M]
  rw [StructuredFormula.toCNF_eq_relabel, StructuredTemplate.toCNF_matching, CNF.eval_relabel]
  rw [show List.finRange 1 = [0] by decide, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    CNF.eval_append, hM0, hM1]
  dsimp only [templateLit_inl, templateLit_inr, pol, Sum.elim_inl, Sum.elim_inr,
    equivCNF_eq_clauses]
  rw [show (⟨(0 : Fin 1).1, lt_of_lt_of_le (0 : Fin 1).2 hn⟩ : Fin n) = ⟨0, hn⟩ from rfl]
  rw [CNF.eval_cons, CNF.eval_cons, CNF.eval_nil, CNF.eval_cons, CNF.eval_cons, CNF.eval_nil]
  simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval, Std.Sat.Literal.negate,
    Function.comp_apply]
  rw [hv_entry, hv_exit]
  simp only [equivCNF_eq_clauses, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
    Literal.eval, Std.Sat.Literal.negate] at h0
  cases h1 : σ v <;> cases h2 : σ (partnerLit v) <;> cases b₁ <;> cases b₂ <;> simp_all

/-- Chain of `k ≥ 2` distinct oriented coordinates linked by bidirectional implications
`(coordExit c_i, yPol_i) ↔ (coordEntry c_{i+1}, xPol_{i+1})`. -/
private structure Chain (n : ℕ) (φ : CNF (Fin (n + n))) where
  coords : List (Fin n × Bool)
  xPol : List Bool
  yPol : List Bool
  hLenX : xPol.length = coords.length
  hLenY : yPol.length = coords.length
  hPos : 2 ≤ coords.length
  hNodup : (coords.map Prod.fst).Nodup
  hRungs : ∀ (i : ℕ) (hi : i + 1 < coords.length),
    BiReach φ
      (coordExit (coords[i]'(by omega)), yPol[i]'(by omega))
      (coordEntry (coords[i + 1]'hi), xPol[i + 1]'(by omega))

private def Chain.lit {n : ℕ} {φ : CNF (Fin (n + n))} (C : Chain n φ) :
    Fin C.coords.length ⊕ Fin C.coords.length → Literal (Fin (n + n))
  | Sum.inl i => (coordEntry (C.coords[i.1]'i.2), C.xPol[i.1]'(by have := C.hLenX; omega))
  | Sum.inr i => (coordExit (C.coords[i.1]'i.2), C.yPol[i.1]'(by have := C.hLenY; omega))

/-- Right terminal condition on a `Chain`. -/
private inductive RightTerm {n : ℕ} {φ : CNF (Fin (n + n))} (C : Chain n φ) : Prop where
  | pos (h : Entails φ [[(coordEntry (C.coords[C.coords.length - 1]'(by have := C.hPos; omega)),
      false), (coordExit (C.coords[C.coords.length - 1]'(by have := C.hPos; omega)), true)]])
  | back (rIdx : Fin C.coords.length ⊕ Fin C.coords.length)
      (hrNe : rIdx ≠ Sum.inr ⟨C.coords.length - 1, by have := C.hPos; omega⟩)
      (h : BiReach φ
        (coordExit (C.coords[C.coords.length - 1]'(by have := C.hPos; omega)),
          C.yPol[C.coords.length - 1]'(by have := C.hPos; have := C.hLenY; omega))
        (C.lit rIdx))

/-- Left terminal condition on a `Chain`. -/
private inductive LeftTerm {n : ℕ} {φ : CNF (Fin (n + n))} (C : Chain n φ) : Prop where
  | pos (h : Entails φ [[(coordExit (C.coords[0]'(by have := C.hPos; omega)), false),
      (coordEntry (C.coords[0]'(by have := C.hPos; omega)), true)]])
  | back (lIdx : Fin C.coords.length ⊕ Fin C.coords.length)
      (hlNe : lIdx ≠ Sum.inl ⟨0, by have := C.hPos; omega⟩)
      (h : BiReach φ
        (coordEntry (C.coords[0]'(by have := C.hPos; omega)),
          C.xPol[0]'(by have := C.hPos; have := C.hLenX; omega))
        (C.lit lIdx))

/-- Convert a `Chain` with both `LeftTerm` and `RightTerm` into a `.ladder` structured formula
witness entailed by `φ`. -/
private theorem exists_ladder_of_chain {n : ℕ} {φ : CNF (Fin (n + n))}
    (C : Chain n φ) (hL : LeftTerm C) (hR : RightTerm C) :
    ∃ ψ : StructuredFormula n, ψ.template.kind = .ladder ∧ Entails φ ψ.toCNF := by
  let k := C.coords.length
  have hk2 : 2 ≤ k := C.hPos
  have hkn : k ≤ n := by
    have := List.Nodup.length_le_card C.hNodup
    simpa [k] using this
  let g := symmetryOfCoords C.coords C.hNodup
  let xPolF : Fin k → Bool := fun i => C.xPol[i.1]'(by have := C.hLenX; omega)
  let yPolF : Fin k → Bool := fun i => C.yPol[i.1]'(by have := C.hLenY; omega)
  let polF : Fin k ⊕ Fin k → Bool := Sum.elim xPolF yPolF
  have hlit_rel (idx : Fin k ⊕ Fin k) :
      (g.toPerm (templateLit hkn polF idx).1, (templateLit hkn polF idx).2) = C.lit idx := by
    rcases idx with i | i
    · simp only [templateLit_inl, polF, Sum.elim_inl, Chain.lit, xPolF]
      have h1 := symmetryOfCoords_toPerm_castAdd C.coords C.hNodup i
      exact Prod.ext (by simpa [g] using h1) rfl
    · simp only [templateLit_inr, polF, Sum.elim_inr, Chain.lit, yPolF]
      have h1 := symmetryOfCoords_toPerm_natAdd C.coords C.hNodup i
      exact Prod.ext (by simpa [g] using h1) rfl
  have hent_equiv (a b : Fin k ⊕ Fin k) (hb : BiReach φ (C.lit a) (C.lit b)) :
      Entails φ ((equivCNF (templateLit hkn polF a) (templateLit hkn polF b)).relabel g.toPerm) :=
  by
    intro σ hσ
    have h0 := hb.entails_equivCNF σ hσ
    have ha := hlit_rel a
    have hb' := hlit_rel b
    have ha1 : g.toPerm (templateLit hkn polF a).1 = (C.lit a).1 := congrArg Prod.fst ha
    have ha2 : (templateLit hkn polF a).2 = (C.lit a).2 := by simpa using congrArg Prod.snd ha
    have hb1 : g.toPerm (templateLit hkn polF b).1 = (C.lit b).1 := congrArg Prod.fst hb'
    have hb2 : (templateLit hkn polF b).2 = (C.lit b).2 := by simpa using congrArg Prod.snd hb'
    simp only [equivCNF_eq_clauses, CNF.eval_relabel, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons,
      Clause.eval_nil, Literal.eval, Std.Sat.Literal.negate, Function.comp_apply,
      ha1, ha2, hb1, hb2] at h0 ⊢
    exact h0
  have hL_choice : ∃ (L : TerminalType) (lTerm : Fin k ⊕ Fin k)
      (_ : lTerm ≠ Sum.inl ⟨0, by omega⟩),
      Entails φ ((match L with
        | .back => equivCNF (templateLit hkn polF (Sum.inl ⟨0, by omega⟩))
            (templateLit hkn polF lTerm)
        | .pos => [[(Fin.natAdd n ⟨0, by omega⟩, false),
            (Fin.castAdd n ⟨0, by omega⟩, true)]]).relabel g.toPerm) := by
    rcases hL with hpos | ⟨lIdx, hlNe, hback⟩
    · refine ⟨.pos, Sum.inr ⟨0, by omega⟩, by simp, ?_⟩
      intro σ hσ
      have h0 := hpos σ hσ
      have h1 := symmetryOfCoords_toPerm_castAdd C.coords C.hNodup ⟨0, by omega⟩
      have h2 := symmetryOfCoords_toPerm_natAdd C.coords C.hNodup ⟨0, by omega⟩
      have h1' : g.toPerm (Fin.castAdd n ⟨0, by omega⟩) = coordEntry (C.coords[0]'(by omega)) := by
        simpa [g] using h1
      have h2' : g.toPerm (Fin.natAdd n ⟨0, by omega⟩) = coordExit (C.coords[0]'(by omega)) := by
        simpa [g] using h2
      rw [CNF.eval_relabel, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_cons,
        Clause.eval_nil, Literal.eval, Literal.eval, Function.comp_apply, Function.comp_apply,
        h1', h2']
      exact h0
    · exact ⟨.back, lIdx, hlNe, hent_equiv (Sum.inl ⟨0, by omega⟩) lIdx hback⟩
  have hR_choice : ∃ (R : TerminalType) (rTerm : Fin k ⊕ Fin k)
      (_ : rTerm ≠ Sum.inr ⟨k - 1, by omega⟩),
      Entails φ ((match R with
        | .back => equivCNF (templateLit hkn polF (Sum.inr ⟨k - 1, by omega⟩))
            (templateLit hkn polF rTerm)
        | .pos => [[(Fin.castAdd n ⟨k - 1, by omega⟩, false),
            (Fin.natAdd n ⟨k - 1, by omega⟩, true)]]).relabel g.toPerm) := by
    rcases hR with hpos | ⟨rIdx, hrNe, hback⟩
    · refine ⟨.pos, Sum.inl ⟨0, by omega⟩, by simp, ?_⟩
      intro σ hσ
      have h0 := hpos σ hσ
      have h1 := symmetryOfCoords_toPerm_castAdd C.coords C.hNodup ⟨k - 1, by omega⟩
      have h2 := symmetryOfCoords_toPerm_natAdd C.coords C.hNodup ⟨k - 1, by omega⟩
      have h1' : g.toPerm (Fin.castAdd n ⟨k - 1, by omega⟩) =
          coordEntry (C.coords[k - 1]'(by omega)) := by
        simpa [g] using h1
      have h2' : g.toPerm (Fin.natAdd n ⟨k - 1, by omega⟩) =
          coordExit (C.coords[k - 1]'(by omega)) := by
        simpa [g] using h2
      rw [CNF.eval_relabel, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_cons,
        Clause.eval_nil, Literal.eval, Literal.eval, Function.comp_apply, Function.comp_apply,
        h1', h2']
      exact h0
    · exact ⟨.back, rIdx, hrNe, hent_equiv (Sum.inr ⟨k - 1, by omega⟩) rIdx hback⟩
  obtain ⟨L, lTerm, hlNe, hLent⟩ := hL_choice
  obtain ⟨R, rTerm, hrNe, hRent⟩ := hR_choice
  refine ⟨⟨g, .ladder k hk2 hkn L R xPolF yPolF lTerm hlNe rTerm hrNe⟩, rfl, ?_⟩
  intro σ hσ
  rw [StructuredFormula.toCNF_eq_relabel, StructuredTemplate.toCNF_ladder]
  rw [CNF.eval_relabel, CNF.eval_append, CNF.eval_append, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [CNF.eval_flatMap_eq_true_iff]
    intro i _
    have h1 := hent_equiv (Sum.inr ⟨i.1, by omega⟩) (Sum.inl ⟨i.1 + 1, by omega⟩)
      (C.hRungs i.1 (by omega)) σ hσ
    rwa [CNF.eval_relabel] at h1
  · cases L <;> { have h1 := hLent σ hσ; rwa [CNF.eval_relabel] at h1 }
  · cases R <;> { have h1 := hRent σ hσ; rwa [CNF.eval_relabel] at h1 }

/-- Helper: find the index in `C.coords` whose coordinate equals `coordOf v`. -/
private theorem Chain.exists_lit_of_mem {n : ℕ} {φ : CNF (Fin (n + n))} (C : Chain n φ)
    (v : Fin (n + n)) (hmem : coordOf v ∈ C.coords.map Prod.fst) :
    ∃ idx : Fin C.coords.length ⊕ Fin C.coords.length, (C.lit idx).1 = v := by
  obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.1 hmem
  have hi' : i < C.coords.length := by simpa using hi
  have hco : coordOf v = (C.coords[i]'hi').1 := by
    rw [List.getElem_map] at hci; exact hci.symm
  rcases eq_coordEntry_or_coordExit_of_coordOf_eq hco with hv | hv
  · exact ⟨Sum.inl ⟨i, hi'⟩, hv.symm⟩
  · exact ⟨Sum.inr ⟨i, hi'⟩, hv.symm⟩

/-- Replace the last `yPol` entry of a `Chain` without affecting any rung. -/
private def Chain.setLastYPol {n : ℕ} {φ : CNF (Fin (n + n))} (C : Chain n φ) (b : Bool) :
    Chain n φ where
  coords := C.coords
  xPol := C.xPol
  yPol := C.yPol.set (C.coords.length - 1) b
  hLenX := C.hLenX
  hLenY := by simp [C.hLenY]
  hPos := C.hPos
  hNodup := C.hNodup
  hRungs := fun i hi => by
    have hget : (C.yPol.set (C.coords.length - 1) b)[i]'(by simp [C.hLenY]; omega) =
        C.yPol[i]'(by have := C.hLenY; omega) :=
      List.getElem_set_ne (by omega) _
    rw [hget]; exact C.hRungs i hi

/-- Replace the first `xPol` entry (and optionally the last `yPol` entry) of a `Chain`. -/
private def Chain.setFirstXPol {n : ℕ} {φ : CNF (Fin (n + n))} (C : Chain n φ) (bx : Bool)
    (byLast : Bool) : Chain n φ where
  coords := C.coords
  xPol := C.xPol.set 0 bx
  yPol := C.yPol.set (C.coords.length - 1) byLast
  hLenX := by simp [C.hLenX]
  hLenY := by simp [C.hLenY]
  hPos := C.hPos
  hNodup := C.hNodup
  hRungs := fun i hi => by
    have hx : (C.xPol.set 0 bx)[i + 1]'(by simp [C.hLenX]; omega) =
        C.xPol[i + 1]'(by have := C.hLenX; omega) :=
      List.getElem_set_ne (by omega) _
    have hy : (C.yPol.set (C.coords.length - 1) byLast)[i]'(by simp [C.hLenY]; omega) =
        C.yPol[i]'(by have := C.hLenY; omega) :=
      List.getElem_set_ne (by omega) _
    rw [hx, hy]; exact C.hRungs i hi

/-- Helper: match polarities on `BiReach (v, true) l` when `l.1 = target.1`. -/
private theorem biReach_adjust_pol {V : Type*} {φ : CNF V} {v : V} {l target : Literal V}
    (hv : l.1 = target.1) (hreach : BiReach φ (v, true) l) :
    BiReach φ (v, if l.2 = target.2 then true else false) target := by
  rcases l with ⟨lv, lb⟩
  dsimp at hv ⊢
  have hteq : (lv, target.2) = target := Prod.ext hv rfl
  rw [← hteq]
  by_cases hpol : lb = target.2
  · simp only [hpol, ↓reduceIte]; rwa [← hpol]
  · simp only [hpol, ↓reduceIte]
    have hneg : (!lb) = target.2 := by cases lb <;> cases h' : target.2 <;> simp_all
    have hn' : BiReach φ (v, false) (lv, !lb) := hreach.negate
    rwa [hneg] at hn'

/-- Terminate the right side of a `Chain` given a back-edge inside `C`. -/
private theorem terminateRightBack {n : ℕ} {φ : CNF (Fin (n + n))} (C : Chain n φ)
    (l : Literal (Fin (n + n)))
    (hlv : l.1 ≠ coordExit (C.coords[C.coords.length - 1]'(by have := C.hPos; omega)))
    (hreach : BiReach φ (coordExit (C.coords[C.coords.length - 1]'(by have := C.hPos; omega)),
      true) l)
    (hmem : coordOf l.1 ∈ C.coords.map Prod.fst) : ∃ C' : Chain n φ, RightTerm C' := by
  obtain ⟨rIdx, hrEq⟩ := C.exists_lit_of_mem l.1 hmem
  have hrNe : rIdx ≠ Sum.inr ⟨C.coords.length - 1, by have := C.hPos; omega⟩ := by
    intro heq; rw [heq] at hrEq; exact hlv hrEq.symm
  let bNew : Bool := if l.2 = (C.lit rIdx).2 then true else false
  let C' : Chain n φ := C.setLastYPol bNew
  have hlit_eq : C'.lit rIdx = C.lit rIdx := by
    rcases rIdx with i | i
    · rfl
    · have hne : C.coords.length - 1 ≠ i.1 := fun h => hrNe (by congr 1; exact Fin.ext h.symm)
      exact Prod.ext rfl (List.getElem_set_ne hne _)
  have hlastY : C'.yPol[C'.coords.length - 1]'(by have := C'.hPos; have := C'.hLenY; omega) =
      bNew := by simp [C', Chain.setLastYPol]
  refine ⟨C', RightTerm.back rIdx hrNe ?_⟩
  rw [hlastY, hlit_eq]
  exact biReach_adjust_pol hrEq.symm hreach

/-- Right-unravelling of a `Chain`: either produces a `.nand` witness, or extends `C` to a chain
`C'` equipped with a `RightTerm C'`. -/
private theorem extendRight {n : ℕ} {φ : CNF (Fin (n + n))} (hn : 1 ≤ n)
    (hφ : ConsistentSigned2CNF n φ) (hsat : φ.Satisfiable) :
    ∀ (rem : ℕ) (C : Chain n φ), n - C.coords.length ≤ rem →
      (∃ ψ : StructuredFormula n, ψ.template.kind = .nand ∧ Entails φ ψ.toCNF) ∨
        ∃ C' : Chain n φ, RightTerm C' := by
  intro rem
  induction rem with
  | zero =>
    intro C hrem
    have hfull : C.coords.length = n := by
      have hle : C.coords.length ≤ n := by simpa using List.Nodup.length_le_card C.hNodup
      omega
    let v : Fin (n + n) := coordExit (C.coords[C.coords.length - 1]'(by have := C.hPos; omega))
    by_cases hbi : ∃ l : Literal (Fin (n + n)), l.1 ≠ v ∧ BiReach φ (v, true) l
    · obtain ⟨l, hlv, hreach⟩ := hbi
      have hmem : coordOf l.1 ∈ C.coords.map Prod.fst := by
        have hcard : (C.coords.map Prod.fst).toFinset = univ := by
          apply Finset.eq_univ_of_card
          rw [List.toFinset_card_of_nodup C.hNodup, List.length_map, hfull, Fintype.card_fin]
        exact List.mem_toFinset.1 (hcard ▸ mem_univ (coordOf l.1))
      exact Or.inr (terminateRightBack C l hlv hreach hmem)
    · push Not at hbi
      have hscc : ∀ ℓ : Literal (Fin (n + n)),
          Relation.ReflTransGen φ.Implies (v, true) ℓ →
          Relation.ReflTransGen φ.Implies ℓ (v, true) → ℓ.1 = v := by
        intro ℓ h1 h2; by_contra hne; exact hbi ℓ hne ⟨h1, h2⟩
      rcases singleton_scc_implies hφ hsat v hscc with hnand | hpos
      · exact Or.inl (exists_nand_of_entails hn v hnand)
      · exact Or.inr ⟨C, RightTerm.pos (by simpa [v, partnerLit_coordExit] using hpos)⟩
  | succ rem ih =>
    intro C hrem
    let v : Fin (n + n) := coordExit (C.coords[C.coords.length - 1]'(by have := C.hPos; omega))
    by_cases hbi : ∃ l : Literal (Fin (n + n)), l.1 ≠ v ∧ BiReach φ (v, true) l
    · obtain ⟨l, hlv, hreach⟩ := hbi
      by_cases hmem : coordOf l.1 ∈ C.coords.map Prod.fst
      · exact Or.inr (terminateRightBack C l hlv hreach hmem)
      · let cNew : Fin n × Bool := (coordOf l.1, isYVar l.1)
        let C0 : Chain n φ := C.setLastYPol true
        let C1 : Chain n φ :=
          { coords := C0.coords ++ [cNew]
            xPol := C0.xPol ++ [l.2]
            yPol := C0.yPol ++ [true]
            hLenX := by simp [C0.hLenX]
            hLenY := by simp [C0.hLenY]
            hPos := by simp; have := C0.hPos; omega
            hNodup := by
              rw [List.map_append, List.nodup_append]
              refine ⟨C0.hNodup, by simp, fun a ha b hb => ?_⟩
              simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
              subst hb; intro heq; subst heq; exact hmem ha
            hRungs := fun i hi => by
              simp only [List.length_append, List.length_singleton] at hi
              by_cases hlt : i + 1 < C0.coords.length
              · have h1 : (C0.coords ++ [cNew])[i]'(by omega) = C0.coords[i]'(by omega) :=
                  List.getElem_append_left (by omega)
                have h2 : (C0.yPol ++ [true])[i]'(by have := C0.hLenY; simp; omega) =
                    C0.yPol[i]'(by have := C0.hLenY; omega) :=
                  List.getElem_append_left (by have := C0.hLenY; omega)
                have h3 : (C0.coords ++ [cNew])[i + 1]'(by simp; omega) = C0.coords[i + 1]'hlt :=
                  List.getElem_append_left hlt
                have h4 : (C0.xPol ++ [l.2])[i + 1]'(by have := C0.hLenX; simp; omega) =
                    C0.xPol[i + 1]'(by have := C0.hLenX; omega) :=
                  List.getElem_append_left (by have := C0.hLenX; omega)
                rw [h1, h2, h3, h4]; exact C0.hRungs i hlt
              · have hi_eq : i = C0.coords.length - 1 := by omega
                have h1 : (C0.coords ++ [cNew])[i]'(by omega) =
                    C.coords[C.coords.length - 1]'(by have := C.hPos; omega) := by
                  rw [List.getElem_append_left (by omega)]
                  simp [C0, Chain.setLastYPol, hi_eq]
                have h2 : (C0.yPol ++ [true])[i]'(by have := C0.hLenY; simp; omega) = true := by
                  rw [List.getElem_append_left (by have := C0.hLenY; omega)]
                  simp [C0, Chain.setLastYPol, hi_eq]
                have h3 : (C0.coords ++ [cNew])[i + 1]'(by simp; omega) = cNew := by
                  have : i + 1 = C0.coords.length := by omega
                  simp [this]
                have h4 : (C0.xPol ++ [l.2])[i + 1]'(by have := C0.hLenX; simp; omega) = l.2 := by
                  have : i + 1 = C0.xPol.length := by have := C0.hLenX; omega
                  simp [this]
                rw [h1, h2, h3, h4]
                simpa [cNew, coordEntry_eq_of_var, v] using hreach }
        have hrem1 : n - C1.coords.length ≤ rem := by
          have hlen1 : C1.coords.length = C.coords.length + 1 := by simp [C1, C0, Chain.setLastYPol]
          omega
        exact ih C1 hrem1
    · push Not at hbi
      have hscc : ∀ ℓ : Literal (Fin (n + n)),
          Relation.ReflTransGen φ.Implies (v, true) ℓ →
          Relation.ReflTransGen φ.Implies ℓ (v, true) → ℓ.1 = v := by
        intro ℓ h1 h2; by_contra hne; exact hbi ℓ hne ⟨h1, h2⟩
      rcases singleton_scc_implies hφ hsat v hscc with hnand | hpos
      · exact Or.inl (exists_nand_of_entails hn v hnand)
      · exact Or.inr ⟨C, RightTerm.pos (by simpa [v, partnerLit_coordExit] using hpos)⟩

/-- Lift a `RightTerm C` across prepending a new coordinate on the left. -/
private def Chain.prepend {n : ℕ} {φ : CNF (Fin (n + n))} (C : Chain n φ)
    (cNew : Fin n × Bool) (bNew : Bool) (hnot : cNew.1 ∉ C.coords.map Prod.fst)
    (hlink : BiReach φ (coordExit cNew, bNew)
      (coordEntry (C.coords[0]'(by have := C.hPos; omega)),
        C.xPol[0]'(by have := C.hPos; have := C.hLenX; omega))) : Chain n φ where
  coords := cNew :: C.coords
  xPol := true :: C.xPol
  yPol := bNew :: C.yPol
  hLenX := by simp [C.hLenX]
  hLenY := by simp [C.hLenY]
  hPos := by simp; have := C.hPos; omega
  hNodup := by rw [List.map_cons, List.nodup_cons]; exact ⟨hnot, C.hNodup⟩
  hRungs := fun i hi => by
    cases i with
    | zero => simpa using hlink
    | succ j => simp only [List.length_cons] at hi; exact C.hRungs j (by omega)

private theorem getElem_cons_last {α : Type*} (a : α) (l : List α) (h : 1 ≤ l.length) :
    (a :: l)[(a :: l).length - 1]'(by simp) = l[l.length - 1]'(by omega) := by
  cases l with
  | nil => simp at h
  | cons x xs => simp

private theorem RightTerm.lift_prepend {n : ℕ} {φ : CNF (Fin (n + n))} (C : Chain n φ)
    (cNew : Fin n × Bool) (bNew : Bool) (hnot : cNew.1 ∉ C.coords.map Prod.fst)
    (hlink : BiReach φ (coordExit cNew, bNew)
      (coordEntry (C.coords[0]'(by have := C.hPos; omega)),
        C.xPol[0]'(by have := C.hPos; have := C.hLenX; omega)))
    (hR : RightTerm C) : RightTerm (C.prepend cNew bNew hnot hlink) := by
  let C' := C.prepend cNew bNew hnot hlink
  have hlast_c : C'.coords[C'.coords.length - 1]'(by have := C'.hPos; omega) =
      C.coords[C.coords.length - 1]'(by have := C.hPos; omega) :=
    getElem_cons_last cNew C.coords (by have := C.hPos; omega)
  have hlast_y : C'.yPol[C'.coords.length - 1]'(by have := C'.hPos; have := C'.hLenY; omega) =
      C.yPol[C.coords.length - 1]'(by have := C.hPos; have := C.hLenY; omega) := by
    have h1 := getElem_cons_last bNew C.yPol (by have := C.hPos; have := C.hLenY; omega)
    have hlen1 : C'.coords.length = (bNew :: C.yPol).length := by
      simp [C', Chain.prepend, C.hLenY]
    have hlen2 : C.coords.length = C.yPol.length := C.hLenY.symm
    simpa [C', Chain.prepend, hlen1, hlen2] using h1
  rcases hR with hpos | ⟨rIdx, hrNe, hback⟩
  · refine RightTerm.pos ?_
    change Entails φ [[(coordEntry (C'.coords[C'.coords.length - 1]'(by have := C'.hPos; omega)),
      false), (coordExit (C'.coords[C'.coords.length - 1]'(by have := C'.hPos; omega)), true)]]
    rw [hlast_c]; exact hpos
  · let rIdx' : Fin C'.coords.length ⊕ Fin C'.coords.length := match rIdx with
      | Sum.inl i => Sum.inl ⟨i.1 + 1, by simp [C', Chain.prepend]⟩
      | Sum.inr i => Sum.inr ⟨i.1 + 1, by simp [C', Chain.prepend]⟩
    have hrNe' : rIdx' ≠ Sum.inr ⟨C'.coords.length - 1, by have := C'.hPos; omega⟩ := by
      rcases rIdx with i | i
      · simp [rIdx']
      · intro heq
        simp only [rIdx', Sum.inr.injEq, Fin.ext_iff] at heq
        apply hrNe; congr 1
        have hlen' : C'.coords.length = C.coords.length + 1 := rfl
        rw [hlen'] at heq
        exact Fin.ext (by have := C.hPos; dsimp at heq ⊢; omega)
    have hlit' : C'.lit rIdx' = C.lit rIdx := by rcases rIdx with i | i <;> rfl
    refine RightTerm.back rIdx' hrNe' ?_
    change BiReach φ (coordExit (C'.coords[C'.coords.length - 1]'(by have := C'.hPos; omega)),
      C'.yPol[C'.coords.length - 1]'(by have := C'.hPos; have := C'.hLenY; omega)) (C'.lit rIdx')
    rw [hlast_c, hlast_y, hlit']; exact hback

/-- Terminate the left side of a `Chain` given a back-edge `BiReach (entry_0, true) l` where `l`
lies inside `C`, carefully preserving `RightTerm C` (including the case `rIdx = Sum.inl 0`). -/
private theorem terminateLeftBack {n : ℕ} {φ : CNF (Fin (n + n))} (C : Chain n φ)
    (hR : RightTerm C) (l : Literal (Fin (n + n)))
    (hlv : l.1 ≠ coordEntry (C.coords[0]'(by have := C.hPos; omega)))
    (hreach : BiReach φ (coordEntry (C.coords[0]'(by have := C.hPos; omega)), true) l)
    (hmem : coordOf l.1 ∈ C.coords.map Prod.fst) :
    ∃ C' : Chain n φ, LeftTerm C' ∧ RightTerm C' := by
  obtain ⟨lIdx, hlEq⟩ := C.exists_lit_of_mem l.1 hmem
  have hlNe : lIdx ≠ Sum.inl ⟨0, by have := C.hPos; omega⟩ := by
    intro heq; rw [heq] at hlEq; exact hlv hlEq.symm
  let k := C.coords.length
  have hk2 : 2 ≤ k := C.hPos
  let byLast : Bool := C.yPol[k - 1]'(by have := C.hLenY; omega)
  rcases hR with hRpos | ⟨rIdx, hrNe, hRback⟩
  · let bNew : Bool := if l.2 = (C.lit lIdx).2 then true else false
    let C' := C.setFirstXPol bNew byLast
    have hlit_eq : C'.lit lIdx = C.lit lIdx := by
      rcases lIdx with i | i
      · have hne : 0 ≠ i.1 := fun h => hlNe (by congr 1; exact Fin.ext h.symm)
        exact Prod.ext rfl (List.getElem_set_ne hne _)
      · by_cases hi : i.1 = k - 1
        · simp only [Chain.lit, C', Chain.setFirstXPol, hi, byLast]
          exact Prod.ext rfl (by simp [k])
        · exact Prod.ext rfl (List.getElem_set_ne (Ne.symm hi) _)
    have hx0 : C'.xPol[0]'(by have := C'.hPos; have := C'.hLenX; omega) = bNew := by
      simp [C', Chain.setFirstXPol]
    refine ⟨C', LeftTerm.back lIdx hlNe ?_, RightTerm.pos hRpos⟩
    rw [hx0, hlit_eq]
    exact biReach_adjust_pol hlEq.symm hreach
  · by_cases hr0 : rIdx = Sum.inl ⟨0, by omega⟩
    · subst hr0
      refine ⟨C, LeftTerm.back (Sum.inr ⟨k - 1, by omega⟩) (by simp) hRback.symm,
        RightTerm.back (Sum.inl ⟨0, by omega⟩) hrNe hRback⟩
    · let bNew : Bool := if l.2 = (C.lit lIdx).2 then true else false
      let C' := C.setFirstXPol bNew byLast
      have hlit_pres (idx : Fin k ⊕ Fin k) (hidx : idx ≠ Sum.inl ⟨0, by omega⟩) :
          C'.lit idx = C.lit idx := by
        rcases idx with i | i
        · have hne : 0 ≠ i.1 := fun h => hidx (by congr 1; exact Fin.ext h.symm)
          exact Prod.ext rfl (List.getElem_set_ne hne _)
        · by_cases hi : i.1 = k - 1
          · simp only [Chain.lit, C', Chain.setFirstXPol, hi, byLast]
            exact Prod.ext rfl (by simp [k])
          · exact Prod.ext rfl (List.getElem_set_ne (Ne.symm hi) _)
      have hx0 : C'.xPol[0]'(by have := C'.hPos; have := C'.hLenX; omega) = bNew := by
        simp [C', Chain.setFirstXPol]
      have hyLast :
          C'.yPol[k - 1]'(by have := C'.hLenY; have : C'.coords.length = k := rfl; omega) =
            byLast := by simp [C', Chain.setFirstXPol, k]
      refine ⟨C', LeftTerm.back lIdx hlNe ?_, RightTerm.back rIdx hrNe ?_⟩
      · rw [hx0, hlit_pres lIdx hlNe]
        exact biReach_adjust_pol hlEq.symm hreach
      · rw [hlit_pres rIdx hr0]
        simpa [C', Chain.setFirstXPol, hyLast, byLast] using hRback

/-- Left-unravelling of a `Chain` with a `RightTerm`: either produces a `.nand` witness, or
extends `C` on the left to a `Chain` with BOTH `LeftTerm` and `RightTerm`. -/
private theorem extendLeft {n : ℕ} {φ : CNF (Fin (n + n))} (hn : 1 ≤ n)
    (hφ : ConsistentSigned2CNF n φ) (hsat : φ.Satisfiable) :
    ∀ (rem : ℕ) (C : Chain n φ), n - C.coords.length ≤ rem → RightTerm C →
      (∃ ψ : StructuredFormula n, ψ.template.kind = .nand ∧ Entails φ ψ.toCNF) ∨
        ∃ C' : Chain n φ, LeftTerm C' ∧ RightTerm C' := by
  intro rem
  induction rem with
  | zero =>
    intro C hrem hR
    have hfull : C.coords.length = n := by
      have hle : C.coords.length ≤ n := by simpa using List.Nodup.length_le_card C.hNodup
      omega
    let v : Fin (n + n) := coordEntry (C.coords[0]'(by have := C.hPos; omega))
    by_cases hbi : ∃ l : Literal (Fin (n + n)), l.1 ≠ v ∧ BiReach φ (v, true) l
    · obtain ⟨l, hlv, hreach⟩ := hbi
      have hmem : coordOf l.1 ∈ C.coords.map Prod.fst := by
        have hcard : (C.coords.map Prod.fst).toFinset = univ := by
          apply Finset.eq_univ_of_card
          rw [List.toFinset_card_of_nodup C.hNodup, List.length_map, hfull, Fintype.card_fin]
        exact List.mem_toFinset.1 (hcard ▸ mem_univ (coordOf l.1))
      exact Or.inr (terminateLeftBack C hR l hlv hreach hmem)
    · push Not at hbi
      have hscc : ∀ ℓ : Literal (Fin (n + n)),
          Relation.ReflTransGen φ.Implies (v, true) ℓ →
          Relation.ReflTransGen φ.Implies ℓ (v, true) → ℓ.1 = v := by
        intro ℓ h1 h2
        by_contra hne
        exact hbi ℓ hne ⟨h1, h2⟩
      rcases singleton_scc_implies hφ hsat v hscc with hnand | hpos
      · exact Or.inl (exists_nand_of_entails hn v hnand)
      · exact Or.inr ⟨C, LeftTerm.pos (by simpa [v, partnerLit_coordEntry] using hpos), hR⟩
  | succ rem ih =>
    intro C hrem hR
    let v : Fin (n + n) := coordEntry (C.coords[0]'(by have := C.hPos; omega))
    by_cases hbi : ∃ l : Literal (Fin (n + n)), l.1 ≠ v ∧ BiReach φ (v, true) l
    · obtain ⟨l, hlv, hreach⟩ := hbi
      by_cases hmem : coordOf l.1 ∈ C.coords.map Prod.fst
      · exact Or.inr (terminateLeftBack C hR l hlv hreach hmem)
      · let cNew : Fin n × Bool := (coordOf l.1, !isYVar l.1)
        let bx0 : Bool := C.xPol[0]'(by have := C.hPos; have := C.hLenX; omega)
        let bNew : Bool := if bx0 then l.2 else !l.2
        have hlink : BiReach φ (coordExit cNew, bNew) (v, bx0) := by
          have hex : coordExit cNew = l.1 := coordExit_eq_of_var l.1
          rw [hex]
          cases hbx : bx0
          · simp only [bNew, hbx, Bool.false_eq_true, ↓reduceIte]
            exact hreach.negate.symm
          · simp only [bNew, hbx, ↓reduceIte]
            exact hreach.symm
        let C1 := C.prepend cNew bNew hmem hlink
        have hR1 : RightTerm C1 := RightTerm.lift_prepend C cNew bNew hmem hlink hR
        have hrem1 : n - C1.coords.length ≤ rem := by
          have hlen1 : C1.coords.length = C.coords.length + 1 := by simp [C1, Chain.prepend]
          omega
        exact ih C1 hrem1 hR1
    · push Not at hbi
      have hscc : ∀ ℓ : Literal (Fin (n + n)),
          Relation.ReflTransGen φ.Implies (v, true) ℓ →
          Relation.ReflTransGen φ.Implies ℓ (v, true) → ℓ.1 = v := by
        intro ℓ h1 h2
        by_contra hne
        exact hbi ℓ hne ⟨h1, h2⟩
      rcases singleton_scc_implies hφ hsat v hscc with hnand | hpos
      · exact Or.inl (exists_nand_of_entails hn v hnand)
      · exact Or.inr ⟨C, LeftTerm.pos (by simpa [v, partnerLit_coordEntry] using hpos), hR⟩

/-- From any cross-coordinate bidirectional implication `BiReach φ (v, true) l` with
`coordOf l.1 ≠ coordOf v`, unravelling yields a `.nand` or `.ladder` witness. -/
theorem exists_nand_or_ladder_of_cross_biReach {n : ℕ} {φ : CNF (Fin (n + n))}
    (hn : 1 ≤ n) (hφ : ConsistentSigned2CNF n φ) (hsat : φ.Satisfiable)
    (v : Fin (n + n)) (l : Literal (Fin (n + n)))
    (hdiff : coordOf l.1 ≠ coordOf v) (hreach : BiReach φ (v, true) l) :
    ∃ ψ : StructuredFormula n,
      (ψ.template.kind = .nand ∨ ψ.template.kind = .ladder) ∧ Entails φ ψ.toCNF := by
  let c0 : Fin n × Bool := (coordOf v, !isYVar v)
  let c1 : Fin n × Bool := (coordOf l.1, isYVar l.1)
  let C0 : Chain n φ :=
    { coords := [c0, c1]
      xPol := [true, l.2]
      yPol := [true, true]
      hLenX := rfl
      hLenY := rfl
      hPos := le_rfl
      hNodup := by simp [c0, c1, hdiff.symm]
      hRungs := fun i hi => by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        simpa [c0, c1, coordExit_eq_of_var, coordEntry_eq_of_var] using hreach }
  rcases extendRight hn hφ hsat (n - C0.coords.length) C0 le_rfl with
      ⟨ψ, hk, hent⟩ | ⟨C1, hR1⟩
  · exact ⟨ψ, Or.inl hk, hent⟩
  · rcases extendLeft hn hφ hsat (n - C1.coords.length) C1 le_rfl hR1 with
        ⟨ψ, hk, hent⟩ | ⟨C2, hL2, hR2⟩
    · exact ⟨ψ, Or.inl hk, hent⟩
    · obtain ⟨ψ, hk, hent⟩ := exists_ladder_of_chain C2 hL2 hR2
      exact ⟨ψ, Or.inr hk, hent⟩

/-- **Lemma 7 (Structure lemma)**: every satisfiable 2-CNF `φ ∈ Φ_n` (`n ≥ 1`) consistent with
`ipFun n` or `¬ipFun n` semantically entails some structured 2-CNF `ψ ∈ S_n`. -/
theorem structure_lemma {n : ℕ} (hn : 1 ≤ n) {φ : CNF (Fin (n + n))}
    (hφ : ConsistentSigned2CNF n φ) (hsat : φ.Satisfiable) :
    ∃ ψ : StructuredFormula n, Entails φ ψ.toCNF := by
  classical
  by_cases hnon : ∃ v : Fin (n + n), ∃ l : Literal (Fin (n + n)),
      l.1 ≠ v ∧ BiReach φ (v, true) l
  · -- Case 2: some strongly connected component has size ≥ 2
    obtain ⟨v, l, hlv, hreach⟩ := hnon
    by_cases hsame : coordOf l.1 = coordOf v
    · have hpart : l.1 = partnerLit v := by
        have h1 := eq_coordEntry_or_coordExit_of_coordOf_eq
          (v := l.1) (c := (coordOf v, isYVar v)) hsame
        rw [coordEntry_eq_of_var, ← partnerLit_coordEntry, coordEntry_eq_of_var] at h1
        exact h1.resolve_left hlv
      have hent : Entails φ (equivCNF (v, true) (partnerLit v, l.2)) := by
        rw [← hpart]
        exact hreach.entails_equivCNF
      obtain ⟨ψ, -, hψ⟩ := exists_matching_one_of_entails hn v true l.2 hent
      exact ⟨ψ, hψ⟩
    · obtain ⟨ψ, -, hψ⟩ := exists_nand_or_ladder_of_cross_biReach hn hφ hsat v l hsame hreach
      exact ⟨ψ, hψ⟩
  · -- Case 1: every strongly connected component has size 1
    push Not at hnon
    let x0 : Fin (n + n) := Fin.castAdd n ⟨0, hn⟩
    let y0 : Fin (n + n) := Fin.natAdd n ⟨0, hn⟩
    have hscc (w : Fin (n + n)) : ∀ ℓ : Literal (Fin (n + n)),
        Relation.ReflTransGen φ.Implies (w, true) ℓ →
        Relation.ReflTransGen φ.Implies ℓ (w, true) → ℓ.1 = w := by
      intro ℓ h1 h2; by_contra hne; exact hnon w ℓ hne ⟨h1, h2⟩
    rcases singleton_scc_implies hφ hsat y0 (hscc y0) with hnand | hxy
    · obtain ⟨ψ, -, hψ⟩ := exists_nand_of_entails hn y0 hnand
      exact ⟨ψ, hψ⟩
    · rcases singleton_scc_implies hφ hsat x0 (hscc x0) with hnand | hyx
      · obtain ⟨ψ, -, hψ⟩ := exists_nand_of_entails hn x0 hnand
        exact ⟨ψ, hψ⟩
      · have hent : Entails φ (equivCNF (x0, true) (partnerLit x0, true)) := by
          intro σ hσ
          have h1 := hxy σ hσ
          have h2 := hyx σ hσ
          have hpx : partnerLit x0 = y0 := partnerLit_castAdd ⟨0, hn⟩
          have hpy : partnerLit y0 = x0 := partnerLit_natAdd ⟨0, hn⟩
          rw [hpx]
          rw [hpy] at h1
          rw [hpx] at h2
          simp only [equivCNF_eq_clauses, CNF.eval_cons, CNF.eval_nil, Clause.eval_cons,
            Clause.eval_nil,
            Literal.eval, Std.Sat.Literal.negate, Bool.and_true, Bool.or_false,
            Bool.and_eq_true] at h1 h2 ⊢
          exact ⟨h1, h2⟩
        obtain ⟨ψ, -, hψ⟩ := exists_matching_one_of_entails hn x0 true true hent
        exact ⟨ψ, hψ⟩

end Papers.lipics_mfcs_2023_51
