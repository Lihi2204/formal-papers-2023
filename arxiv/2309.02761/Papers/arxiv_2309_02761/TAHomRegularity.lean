module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreea-Teodora Nász, "Solving the Weighted
   HOM-Problem With the Help of Unambiguity", arXiv:2309.02761,
   https://arxiv.org/abs/2309.02761, DOI: https://doi.org/10.4204/EPTCS.386.16. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02761.TAHomGraph
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Regularity Characterization and Decidability for Unambiguous `TAHom`

This module completes the self-contained proof (under standard Lean axioms) of the regularity
characterization and decidability theorem for unambiguous tree automata with homomorphic equality
constraints (`TAHom`), following the linearization/regularity criterion of Godoy, Giménez, Ramos,
and Àlvarez (2013, Section 7) as invoked in Section 4 of Nász (`arXiv:2309.02761`).

Specifically, for an unambiguous `TAHom` `U` over a finite ranked alphabet `Γ` and finite state
set `Q`, the following are equivalent:

1. `IsRegular U.language` (the tree language `L(U)` is regular);
2. `U.decideRegularity = true` (no rule reachable in an accepting run constrains a position
   labeled by a state with infinite state language);
3. `∃ h : ℕ, (U.linearize h).language = U.language` (some finite-height linearization of `U`
   already recognizes `L(U)`).

The necessity direction `(1) → (2)` is proved by contradiction via a monochromatic 4-clique Ramsey
argument (`ramsey_fin_color_four`) over a complete `DTA` (`exists_dta_of_isRegular`) and a
run-splicing construction contradicting unambiguity of `U`.

## Main results

* `Papers.arxiv_2309_02761.TAHom.decideRegularity_eq_true_of_isRegular`
* `Papers.arxiv_2309_02761.TAHom.isRegular_iff_decideRegularity`
* `Papers.arxiv_2309_02761.TAHom.isRegular_iff_exists_linearize_eq`
* `Papers.arxiv_2309_02761.TAHom.decidableIsRegular`

## References

* G. Godoy, O. Giménez, L. Ramos, C. Àlvarez, *The HOM problem is decidable*, J. ACM 60(4)
  (2013), Section 7.
* A.-T. Nász, *Solving the Weighted HOM-Problem With the Help of Unambiguity*, EPTCS 386 (2023),
  Section 4, `arXiv:2309.02761`.
-/

namespace Papers.arxiv_2309_02761

universe u v

public section

/-! ### Prefix, Substitution, and Pattern-Matching Helpers -/

private theorem prefix_or_prefix_of_prefix {α : Type*} :
    ∀ {l₁ l₂ l : List α}, l₁ <+: l → l₂ <+: l → l₁ <+: l₂ ∨ l₂ <+: l₁
  | [], _, _, _, _ => Or.inl List.nil_prefix
  | _, [], _, _, _ => Or.inr List.nil_prefix
  | a :: t₁, b :: t₂, [], h₁, _ => by cases h₁ with | intro _ h => cases h
  | a :: t₁, b :: t₂, c :: t, h₁, h₂ => by
    obtain ⟨r₁, hr₁⟩ := h₁
    obtain ⟨r₂, hr₂⟩ := h₂
    simp only [List.cons_append, List.cons.injEq] at hr₁ hr₂
    rcases hr₁ with ⟨rfl, hr₁⟩
    rcases hr₂ with ⟨rfl, hr₂⟩
    rcases prefix_or_prefix_of_prefix ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ with h | h
    · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
    · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, h⟩)

private theorem not_prefix_of_mem_posVar_ne {Γ : Type u} {rk : Γ → ℕ} {Z : Type*} :
    ∀ {t : RankedTree rk Z} {p₁ p₂ : Pos},
      p₁ ∈ t.posVar → p₂ ∈ t.posVar → p₁ ≠ p₂ → ¬ (p₁ <+: p₂)
  | .var _, p₁, p₂, h₁, h₂, hne, _ => by
    simp only [RankedTree.posVar_var, Finset.mem_singleton] at h₁ h₂
    exact (hne (h₁.trans h₂.symm)).elim
  | .node σ ch, [], _, h₁, _, _, _ => by simp at h₁
  | .node σ ch, _ :: _, [], _, h₂, _, _ => by simp at h₂
  | .node σ ch, a₁ :: q₁, a₂ :: q₂, h₁, h₂, hne, hpre => by
    obtain ⟨ha₁, hq₁⟩ := (RankedTree.cons_mem_posVar_node_iff σ ch a₁ q₁).mp h₁
    obtain ⟨ha₂, hq₂⟩ := (RankedTree.cons_mem_posVar_node_iff σ ch a₂ q₂).mp h₂
    obtain ⟨rfl, hqpre⟩ := List.cons_prefix_cons.mp hpre
    have hqne : q₁ ≠ q₂ := fun hq ↦ hne (congrArg (a₁ :: ·) hq)
    exact not_prefix_of_mem_posVar_ne hq₁ hq₂ hqne hqpre

private theorem substPos_substPos_append {Γ : Type u} {rk : Γ → ℕ} {Z : Type*} :
    ∀ (t u v : RankedTree rk Z) (p q : Pos),
      (t.substPos p u).substPos (p ++ q) v = t.substPos p (u.substPos q v)
  | t, u, v, [], q => by simp
  | .var _, _, _, _ :: _, _ => rfl
  | .node σ ch, u, v, a :: p, q => by
    simp only [List.cons_append, RankedTree.substPos_node_cons]
    congr 1; funext i
    by_cases hi : i.val = a
    · simp only [hi, ↓reduceIte]; exact substPos_substPos_append (ch i) u v p q
    · simp only [hi, ↓reduceIte]

private theorem substPos_substAtVarsDep {Γ : Type u} {rk : Γ → ℕ} {Z Z' : Type*} :
    ∀ (pat : RankedTree rk Z) (f : (p : Pos) → p ∈ pat.posVar → RankedTree rk Z')
      {p₀ : Pos} (_hp₀ : p₀ ∈ pat.posVar) (u : RankedTree rk Z'),
      (pat.substAtVarsDep f).substPos p₀ u =
        pat.substAtVarsDep fun p hp ↦ if p = p₀ then u else f p hp
  | .var _, f, [], _, u => by
    simp only [RankedTree.substAtVarsDep_var, RankedTree.substPos_nil, ↓reduceIte]
  | .var _, _, _ :: _, hp₀, _ => by simp at hp₀
  | .node _ _, _, [], hp₀, _ => by simp at hp₀
  | .node σ ch, f, a :: p₀, hp₀, u => by
    obtain ⟨ha, hp₀'⟩ := (RankedTree.cons_mem_posVar_node_iff σ ch a p₀).mp hp₀
    simp only [RankedTree.substAtVarsDep_node, RankedTree.substPos_node_cons]
    congr 1; funext i
    by_cases hi : i.val = a
    · simp only [hi, ↓reduceIte]
      have hieq : i = ⟨a, ha⟩ := Fin.ext hi
      subst hieq
      rw [substPos_substAtVarsDep (ch ⟨a, ha⟩) _ hp₀' u]
      refine RankedTree.substAtVarsDep_congr fun q hq ↦ ?_
      by_cases hqeq : q = p₀
      · simp [hqeq]
      · simp [hqeq]
    · simp only [hi, ↓reduceIte]
      refine RankedTree.substAtVarsDep_congr fun q hq ↦ ?_
      have hne : i.val :: q ≠ a :: p₀ := fun h ↦ hi (List.cons.inj h).1
      simp [hne]

private theorem subtree_substAtVarsDep_eq_of_eq_below {Γ : Type u} {rk : Γ → ℕ} {Z : Type*} :
    ∀ {pat : RankedTree rk Z}
      {f g : (p : Pos) → p ∈ pat.posVar → GroundTree rk} {y : Pos},
      (∀ p (hp : p ∈ pat.posVar), (p <+: y ∨ y <+: p) → f p hp = g p hp) →
      (pat.substAtVarsDep f).subtree y = (pat.substAtVarsDep g).subtree y
  | .var _, f, g, y, h => by
    simp only [RankedTree.substAtVarsDep_var]
    rw [h [] (Finset.mem_singleton_self []) (Or.inl List.nil_prefix)]
  | .node σ ch, f, g, [], h => by
    simp only [RankedTree.subtree_nil, Option.some.injEq]
    exact RankedTree.substAtVarsDep_congr fun p hp ↦ h p hp (Or.inr List.nil_prefix)
  | .node σ ch, f, g, a :: rest, h => by
    simp only [RankedTree.substAtVarsDep_node, RankedTree.subtree_node_cons]
    split_ifs with ha
    · refine subtree_substAtVarsDep_eq_of_eq_below fun q hq hor ↦ ?_
      have hmem := (RankedTree.cons_mem_posVar_node_iff σ ch a q).mpr ⟨ha, hq⟩
      refine h (a :: q) hmem ?_
      rcases hor with h1 | h2
      · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h1⟩)
      · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, h2⟩)
    · rfl

private theorem symAt_substAtVarsDep_eq_of_eq_prefix {Γ : Type u} {rk : Γ → ℕ} {Z : Type*} :
    ∀ {pat : RankedTree rk Z}
      {f g : (p : Pos) → p ∈ pat.posVar → GroundTree rk} {z : Pos},
      (∀ p (hp : p ∈ pat.posVar), p <+: z → f p hp = g p hp) →
      (pat.substAtVarsDep f).symAt z = (pat.substAtVarsDep g).symAt z
  | .var _, f, g, z, h => by
    simp only [RankedTree.substAtVarsDep_var]
    rw [h [] (Finset.mem_singleton_self []) List.nil_prefix]
  | .node σ ch, _, _, [], _ => by simp
  | .node σ ch, f, g, a :: rest, h => by
    simp only [RankedTree.substAtVarsDep_node, RankedTree.symAt_node_cons]
    split_ifs with ha
    · refine symAt_substAtVarsDep_eq_of_eq_prefix fun q hq hpre ↦ ?_
      exact h (a :: q) ((RankedTree.cons_mem_posVar_node_iff σ ch a q).mpr ⟨ha, hq⟩)
        (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩)
    · rfl

private theorem symAt_substPos_of_strict_prefix {Γ : Type u} {rk : Γ → ℕ} {Z : Type*} :
    ∀ {t u : RankedTree rk Z} {w y : Pos},
      y <+: w → y ≠ w → (t.substPos w u).symAt y = t.symAt y
  | _, _, [], [], _, hne => (hne rfl).elim
  | _, _, [], _ :: _, hpre, _ => by cases hpre with | intro _ h => cases h
  | .var _, _, _ :: _, _, _, _ => rfl
  | .node _ _, _, _ :: _, [], _, _ => rfl
  | .node σ ch, u, a :: w, b :: y, hpre, hne => by
    obtain ⟨rfl, hpre'⟩ := List.cons_prefix_cons.mp hpre
    have hne' : y ≠ w := fun h ↦ hne (congrArg (b :: ·) h)
    simp only [RankedTree.substPos_node_cons, RankedTree.symAt_node_cons]
    split_ifs with hb
    · simpa using symAt_substPos_of_strict_prefix (t := ch ⟨b, hb⟩) (u := u) hpre' hne'
    · rfl

private theorem symAt_eq_bind_subtree {Γ : Type u} {rk : Γ → ℕ} :
    ∀ (t : GroundTree rk) (p : Pos), t.symAt p = (t.subtree p).bind (·.symAt [])
  | .var e, _ => Empty.elim e
  | .node _ _, [] => rfl
  | .node σ ch, a :: rest => by
    simp only [RankedTree.symAt_node_cons, RankedTree.subtree_node_cons]
    split_ifs with ha
    · exact symAt_eq_bind_subtree (ch ⟨a, ha⟩) rest
    · rfl

private theorem symAt_eq_of_subtree_eq {Γ : Type u} {rk : Γ → ℕ}
    {t₁ t₂ : GroundTree rk} {p : Pos}
    (h : t₁.subtree p = t₂.subtree p) : t₁.symAt p = t₂.symAt p := by
  rw [symAt_eq_bind_subtree, symAt_eq_bind_subtree, h]

private theorem symAt_of_subtree_eq_some {Γ : Type u} {rk : Γ → ℕ} :
    ∀ {t s : GroundTree rk} {x q : Pos},
      t.subtree x = some s → s.symAt q = t.symAt (x ++ q)
  | .var e, _, _, _, _ => Empty.elim e
  | .node _ _, s, [], q, h => by
    simp only [RankedTree.subtree_nil, Option.some.injEq] at h
    subst h; rfl
  | .node σ ch, s, a :: x, q, h => by
    simp only [RankedTree.subtree_node_cons] at h
    split_ifs at h with ha
    simp only [List.cons_append, RankedTree.symAt_node_cons, ha, ↓reduceDIte]
    exact symAt_of_subtree_eq_some h

private theorem matches_of_symAt_eq_or {Γ : Type u} {rk : Γ → ℕ} {Z : Type*} :
    ∀ (pat : RankedTree rk Z) (t t₁ t₂ : GroundTree rk),
      pat.Matches t₁ → pat.Matches t₂ →
      (∀ q, t.symAt q = t₁.symAt q ∨ t.symAt q = t₂.symAt q) →
      pat.Matches t
  | .var _, _, _, _, _, _, _ => trivial
  | .node _ _, .var e, _, _, _, _, _ => Empty.elim e
  | .node _ _, _, .var e, _, _, _, _ => Empty.elim e
  | .node _ _, _, _, .var e, _, _, _ => Empty.elim e
  | .node σ ch, .node τ ch', .node τ₁ ch₁, .node τ₂ ch₂, ⟨h₁, hm₁⟩, ⟨h₂, hm₂⟩, hsym => by
    subst h₁; subst h₂
    have hστ : σ = τ := by
      rcases hsym [] with h | h <;> exact (Option.some.inj h).symm
    subst hστ
    refine ⟨rfl, fun i ↦ matches_of_symAt_eq_or (ch i) (ch' i) (ch₁ i) (ch₂ i) (hm₁ i) (hm₂ i)
      fun q ↦ ?_⟩
    simpa [i.isLt] using hsym (i.val :: q)

private theorem dta_eval_substAtVarsDep {Γ : Type u} {rk : Γ → ℕ} {P Z : Type*} (B : DTA rk P) :
    ∀ (pat : RankedTree rk Z)
      (f g : (p : Pos) → p ∈ pat.posVar → GroundTree rk),
      (∀ p (hp : p ∈ pat.posVar), B.eval (f p hp) = B.eval (g p hp)) →
      B.eval (pat.substAtVarsDep f) = B.eval (pat.substAtVarsDep g)
  | .var _, f, g, h => h [] (Finset.mem_singleton_self [])
  | .node σ ch, f, g, h => by
    simp only [RankedTree.substAtVarsDep_node, DTA.eval]
    refine congrArg (B.delta σ) (funext fun i ↦ ?_)
    exact dta_eval_substAtVarsDep B (ch i) _ _ fun p hp ↦
      h (i.val :: p) ((RankedTree.cons_mem_posVar_node_iff σ ch i.val p).mpr ⟨i.isLt, hp⟩)

/-! ### Subrun Extraction `PreRun.subrunAt` and `PreRun.ruleAt` -/

namespace PreRun

variable {Γ : Type u} {rk : Γ → ℕ} {Q : Type v}

/-- Subrun of `ρ` rooted at position `x` (if `x` is a rule-application position of `ρ`). -/
noncomputable def subrunAt : PreRun rk Q → Pos → Option (PreRun rk Q)
  | .mk r sub, [] => some (.mk r sub)
  | .mk r sub, a :: rest => by
    classical
    exact if h : ∃ p ∈ r.lhs.posVar, p <+: a :: rest then
      (sub h.choose h.choose_spec.1).subrunAt ((a :: rest).drop h.choose.length)
    else none

theorem subrunAt_nil (ρ : PreRun rk Q) : ρ.subrunAt [] = some ρ := by
  cases ρ; rfl

theorem subrunAt_mk_append (r : Rule rk Q) (sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q)
    {p : Pos} (hp : p ∈ r.lhs.posVar) (rest : Pos) :
    (PreRun.mk r sub).subrunAt (p ++ rest) = (sub p hp).subrunAt rest := by
  have hp_ne : p ≠ [] := fun hnil ↦ r.nil_notMem_posVar (hnil ▸ hp)
  rcases p with _ | ⟨a, p'⟩
  · exact (hp_ne rfl).elim
  · simp only [List.cons_append, subrunAt]
    have hex : ∃ p₀ ∈ r.lhs.posVar, p₀ <+: a :: (p' ++ rest) :=
      ⟨a :: p', hp, ⟨rest, rfl⟩⟩
    simp only [hex, ↓reduceDIte]
    have hpeq : hex.choose = a :: p' := by
      have h1 := hex.choose_spec.1
      have h2 := hex.choose_spec.2
      have h3 : a :: p' <+: a :: (p' ++ rest) := ⟨rest, rfl⟩
      by_contra hne
      rcases prefix_or_prefix_of_prefix h2 h3 with hlt | hgt
      · exact not_prefix_of_mem_posVar_ne h1 hp hne hlt
      · exact not_prefix_of_mem_posVar_ne hp h1 (Ne.symm hne) hgt
    have hdrop : (a :: (p' ++ rest)).drop (a :: p').length = rest := by
      simp
    have hsub_congr : ∀ {q₁ q₂ : Pos} (h₁ : q₁ ∈ r.lhs.posVar) (h₂ : q₂ ∈ r.lhs.posVar),
        q₁ = q₂ → sub q₁ h₁ = sub q₂ h₂ := by
      rintro q _ h₁ h₂ rfl; rfl
    rw [hsub_congr hex.choose_spec.1 hp hpeq, hpeq, hdrop]

theorem isValidRun_of_subrunAt_eq_some {R : Finset (Rule rk Q)} :
    ∀ {ρ σ : PreRun rk Q} {x : Pos},
      IsValidRun R ρ → ρ.subrunAt x = some σ → IsValidRun R σ
  | .mk r sub, σ, [], hval, h => by
    rw [subrunAt_nil] at h; cases h; exact hval
  | .mk r sub, σ, a :: rest, hval, h => by
    simp only [subrunAt] at h
    split_ifs at h with hex
    have hmk := (isValidRun_mk R r sub).mp hval
    exact isValidRun_of_subrunAt_eq_some (hmk.2.2.2 hex.choose hex.choose_spec.1) h

theorem yield_of_subrunAt_eq_some :
    ∀ {ρ σ : PreRun rk Q} {x : Pos},
      ρ.subrunAt x = some σ → ρ.yield.subtree x = some σ.yield
  | .mk r sub, σ, [], h => by
    rw [subrunAt_nil] at h; cases h; simp
  | .mk r sub, σ, a :: rest, h => by
    simp only [subrunAt] at h
    split_ifs at h with hex
    have hp := hex.choose_spec.1
    have hpre := hex.choose_spec.2
    obtain ⟨tail, htail⟩ := hpre
    have hdrop : (a :: rest).drop hex.choose.length = tail := by
      have hd := congrArg (List.drop hex.choose.length) htail.symm
      rwa [List.drop_left] at hd
    rw [hdrop] at h
    rw [← htail, RankedTree.subtree_append, yield_mk,
      RankedTree.subtree_substAtVarsDep_of_mem_posVar hp]
    exact yield_of_subrunAt_eq_some h

theorem subrunAt_append_of_eq_some :
    ∀ {ρ σ : PreRun rk Q} {x y : Pos},
      ρ.subrunAt x = some σ → ρ.subrunAt (x ++ y) = σ.subrunAt y
  | .mk r sub, σ, [], y, h => by
    rw [subrunAt_nil] at h; cases h; rfl
  | .mk r sub, σ, a :: rest, y, h => by
    simp only [subrunAt] at h
    split_ifs at h with hex
    have hp := hex.choose_spec.1
    obtain ⟨tail, htail⟩ := hex.choose_spec.2
    have hdrop : (a :: rest).drop hex.choose.length = tail := by
      have hd := congrArg (List.drop hex.choose.length) htail.symm
      rwa [List.drop_left] at hd
    rw [hdrop] at h
    rw [← htail, List.append_assoc, subrunAt_mk_append r sub hp]
    exact subrunAt_append_of_eq_some h

/-- Rule applied at position `x` in `ρ` (`none` if `x` is not a rule-application position). -/
noncomputable def ruleAt (ρ : PreRun rk Q) (x : Pos) : Option (Rule rk Q) :=
  (ρ.subrunAt x).map PreRun.rootRule

theorem ruleAt_nil (ρ : PreRun rk Q) : ρ.ruleAt [] = some ρ.rootRule := by
  simp [ruleAt, subrunAt_nil]

theorem ruleAt_mk_append (r : Rule rk Q) (sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q)
    {p : Pos} (hp : p ∈ r.lhs.posVar) (rest : Pos) :
    (PreRun.mk r sub).ruleAt (p ++ rest) = (sub p hp).ruleAt rest := by
  simp [ruleAt, subrunAt_mk_append r sub hp rest]

theorem ruleAt_append_of_subrunAt {ρ σ : PreRun rk Q} {x y : Pos} (h : ρ.subrunAt x = some σ) :
    ρ.ruleAt (x ++ y) = σ.ruleAt y := by
  simp [ruleAt, subrunAt_append_of_eq_some h]

theorem subtree_eq_of_ruleAt_eq_some {R : Finset (Rule rk Q)} {ρ : PreRun rk Q} {x : Pos}
    {r : Rule rk Q} (hval : IsValidRun R ρ) (hrule : ρ.ruleAt x = some r)
    {p₁ p₂ : Pos} (hrel : (p₁, p₂) ∈ r.equiv) :
    ρ.yield.subtree (x ++ p₁) = ρ.yield.subtree (x ++ p₂) := by
  simp only [ruleAt, Option.map_eq_some_iff] at hrule
  obtain ⟨σ, hsub, hroot⟩ := hrule
  cases σ with
  | mk r' sub =>
    rw [rootRule_mk] at hroot
    subst r'
    have hmk := (isValidRun_mk R r sub).mp (isValidRun_of_subrunAt_eq_some hval hsub)
    have hmem := r.equiv_mem (p₁, p₂) hrel
    have hy := yield_of_subrunAt_eq_some hsub
    rw [RankedTree.subtree_append, RankedTree.subtree_append, hy]
    dsimp only [Option.bind]
    rw [yield_mk, RankedTree.subtree_substAtVarsDep_of_mem_posVar hmem.1,
      RankedTree.subtree_substAtVarsDep_of_mem_posVar hmem.2,
      hmk.2.2.1 p₁ hmem.1 p₂ hmem.2 hrel]

end PreRun

/-! ### Minimal-Depth Unconstrained Context Above an Infinite-Constrained Rule -/

namespace TAHom

variable {Γ : Type u} {rk : Γ → ℕ} {Q : Type v}

private theorem exists_validRun_with_subrun_of_mem_visitedStates [DecidableEq Q] {U : TAHom rk Q} :
    ∀ {ρ : PreRun rk Q}, PreRun.IsValidRun U.rules ρ →
      ∀ {q : Q}, q ∈ ρ.visitedStates →
      ∀ {τ : PreRun rk Q}, PreRun.IsValidRun U.rules τ → τ.target = q →
      ∃ (ρ' : PreRun rk Q) (w : Pos),
        PreRun.IsValidRun U.rules ρ' ∧ ρ'.target = ρ.target ∧ ρ'.subrunAt w = some τ := by
  intro ρ
  induction ρ with
  | mk r sub ih =>
    intro hval q hq τ hτ_val hτ_tg
    have hmk := (PreRun.isValidRun_mk U.rules r sub).mp hval
    rw [PreRun.mem_visitedStates_mk] at hq
    rcases hq with rfl | ⟨p₀, hp₀, hq₀⟩
    · exact ⟨τ, [], hτ_val, hτ_tg, PreRun.subrunAt_nil τ⟩
    · obtain ⟨τ', w', hτ'_val, hτ'_tg, hτ'_sub⟩ :=
        ih p₀ hp₀ (hmk.2.2.2 p₀ hp₀) hq₀ hτ_val hτ_tg
      let sub' : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q := fun p hp ↦
        if (p₀, p) ∈ r.equiv then τ' else sub p hp
      refine ⟨PreRun.mk r sub', p₀ ++ w', ?_, rfl, ?_⟩
      · rw [PreRun.isValidRun_mk]
        refine ⟨hmk.1, ?_, ?_, ?_⟩
        · intro p hp
          dsimp only [sub']
          by_cases hrel : (p₀, p) ∈ r.equiv
          · simp only [hrel, ↓reduceIte, hτ'_tg]
            exact (U.hom_cond r hmk.1 p₀ p hrel).symm.trans (hmk.2.1 p₀ hp₀)
          · simp only [hrel, ↓reduceIte]; exact hmk.2.1 p hp
        · intro p₁ hp₁ p₂ hp₂ hrel
          dsimp only [sub']
          by_cases h1 : (p₀, p₁) ∈ r.equiv
          · have h2 : (p₀, p₂) ∈ r.equiv := r.equiv_trans p₀ p₁ p₂ h1 hrel
            simp [h1, h2]
          · have h2 : (p₀, p₂) ∉ r.equiv :=
              fun h2 ↦ h1 (r.equiv_trans p₀ p₂ p₁ h2 (r.equiv_symm p₁ p₂ hrel))
            simp only [h1, h2, ↓reduceIte]
            exact hmk.2.2.1 p₁ hp₁ p₂ hp₂ hrel
        · intro p hp
          dsimp only [sub']
          by_cases hrel : (p₀, p) ∈ r.equiv
          · simp [hrel, hτ'_val]
          · simp [hrel, hmk.2.2.2 p hp]
      · rw [PreRun.subrunAt_mk_append r sub' hp₀ w']
        simp only [sub', r.equiv_refl p₀ hp₀, ↓reduceIte, hτ'_sub]

private theorem target_infinite_of_child_infinite [Finite Γ] [Fintype Q] [DecidableEq Q]
    {U : TAHom rk Q} {r : Rule rk Q} {sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q}
    (hval : PreRun.IsValidRun U.rules (PreRun.mk r sub))
    {p₀ : Pos} (hp₀ : p₀ ∈ r.lhs.posVar)
    (hinf : (sub p₀ hp₀).target ∈ U.infiniteStates) :
    r.target ∈ U.infiniteStates := by
  classical
  have hmk := (PreRun.isValidRun_mk U.rules r sub).mp hval
  have hLinf : (U.stateLanguage (sub p₀ hp₀).target).Infinite :=
    (mem_infiniteStates_iff U _).mp hinf
  have hbuild : ∀ t ∈ U.stateLanguage (sub p₀ hp₀).target,
      ∃ t' ∈ U.stateLanguage r.target, t'.subtree p₀ = some t := by
    intro t ht
    obtain ⟨τ, hτ_val, hτ_y, hτ_tg⟩ := (mem_stateLanguage_iff U _ t).mp ht
    let sub' : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q := fun p hp ↦
      if (p₀, p) ∈ r.equiv then τ else sub p hp
    have hv' : PreRun.IsValidRun U.rules (PreRun.mk r sub') := by
      rw [PreRun.isValidRun_mk]
      refine ⟨hmk.1, ?_, ?_, ?_⟩
      · intro p hp
        dsimp only [sub']
        by_cases hrel : (p₀, p) ∈ r.equiv
        · simp only [hrel, ↓reduceIte, hτ_tg]
          exact (U.hom_cond r hmk.1 p₀ p hrel).symm.trans (hmk.2.1 p₀ hp₀)
        · simp only [hrel, ↓reduceIte]; exact hmk.2.1 p hp
      · intro p₁ hp₁ p₂ hp₂ hrel
        dsimp only [sub']
        by_cases h1 : (p₀, p₁) ∈ r.equiv
        · have h2 : (p₀, p₂) ∈ r.equiv := r.equiv_trans p₀ p₁ p₂ h1 hrel
          simp [h1, h2]
        · have h2 : (p₀, p₂) ∉ r.equiv :=
            fun h2 ↦ h1 (r.equiv_trans p₀ p₂ p₁ h2 (r.equiv_symm p₁ p₂ hrel))
          simp only [h1, h2, ↓reduceIte]
          exact hmk.2.2.1 p₁ hp₁ p₂ hp₂ hrel
      · intro p hp
        dsimp only [sub']
        by_cases hrel : (p₀, p) ∈ r.equiv
        · simp [hrel, hτ_val]
        · simp [hrel, hmk.2.2.2 p hp]
    refine ⟨(PreRun.mk r sub').yield,
      (mem_stateLanguage_iff U r.target _).mpr ⟨PreRun.mk r sub', hv', rfl, rfl⟩, ?_⟩
    rw [PreRun.yield_mk, RankedTree.subtree_substAtVarsDep_of_mem_posVar hp₀]
    simp only [sub', r.equiv_refl p₀ hp₀, ↓reduceIte, hτ_y]
  let f : GroundTree rk → GroundTree rk := fun t ↦
    if ht : t ∈ U.stateLanguage (sub p₀ hp₀).target then (hbuild t ht).choose else t
  have hinj : Set.InjOn f (U.stateLanguage (sub p₀ hp₀).target) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 : (f t₁).subtree p₀ = some t₁ := by
      simp only [f, ht₁, ↓reduceDIte]; exact (hbuild t₁ ht₁).choose_spec.2
    have h2 : (f t₂).subtree p₀ = some t₂ := by
      simp only [f, ht₂, ↓reduceDIte]; exact (hbuild t₂ ht₂).choose_spec.2
    rw [heq] at h1
    exact Option.some.inj (h1.symm.trans h2)
  have hsub : f '' U.stateLanguage (sub p₀ hp₀).target ⊆ U.stateLanguage r.target := by
    rintro _ ⟨t, ht, rfl⟩
    simp only [f, ht, ↓reduceDIte]
    exact (hbuild t ht).choose_spec.1
  exact (mem_infiniteStates_iff U r.target).mpr ((hLinf.image hinj).mono hsub)

/-- `HasInfConstrainedAt U d ρ` holds if `ρ` has a subrun at rule-depth `d` applying a rule with
a constrained position labeled by a state in `U.infiniteStates`. -/
private def HasInfConstrainedAt [Fintype Q] [DecidableEq Q] (U : TAHom rk Q) :
    ℕ → PreRun rk Q → Prop
  | 0, .mk r _ =>
    ∃ p ∈ r.constrainedPos, ∃ q ∈ U.infiniteStates, r.lhs.varAt p = some q
  | d + 1, .mk r sub =>
    ∃ (p : Pos) (hp : p ∈ r.lhs.posVar), HasInfConstrainedAt U d (sub p hp)

private theorem hasInfConstrainedAt_of_subrunAt [Fintype Q] [DecidableEq Q] {U : TAHom rk Q} :
    ∀ {ρ τ : PreRun rk Q} {w : Pos},
      ρ.subrunAt w = some τ → HasInfConstrainedAt U 0 τ → ∃ d, HasInfConstrainedAt U d ρ
  | .mk r sub, τ, [], hsub, h0 => by
    rw [PreRun.subrunAt_nil] at hsub; cases hsub; exact ⟨0, h0⟩
  | .mk r sub, τ, a :: rest, hsub, h0 => by
    simp only [PreRun.subrunAt] at hsub
    split_ifs at hsub with hex
    obtain ⟨d, hd⟩ := hasInfConstrainedAt_of_subrunAt hsub h0
    exact ⟨d + 1, hex.choose, hex.choose_spec.1, hd⟩

private theorem target_mem_infiniteStates_of_hasInfConstrainedAt [Finite Γ] [Fintype Q]
    [DecidableEq Q] {U : TAHom rk Q} :
    ∀ {d : ℕ} {ρ : PreRun rk Q},
      PreRun.IsValidRun U.rules ρ → HasInfConstrainedAt U d ρ → ρ.target ∈ U.infiniteStates
  | 0, .mk r sub, hval, ⟨p, hp, q, hq_inf, hv⟩ => by
    have hmk := (PreRun.isValidRun_mk U.rules r sub).mp hval
    have hp_v := r.constrainedPos_subset_posVar hp
    have htg : (sub p hp_v).target = q := Option.some.inj ((hmk.2.1 p hp_v).symm.trans hv)
    exact target_infinite_of_child_infinite hval hp_v (htg ▸ hq_inf)
  | d + 1, .mk r sub, hval, ⟨p, hp, hd⟩ => by
    have hmk := (PreRun.isValidRun_mk U.rules r sub).mp hval
    have hchild := target_mem_infiniteStates_of_hasInfConstrainedAt (hmk.2.2.2 p hp) hd
    exact target_infinite_of_child_infinite hval hp hchild

/-- An unconstrained upper run context plugging any valid run targeting `q_bot` into a single
hole `pos` of `tree` to produce a valid run targeting `q_top`. -/
private structure UnconstrainedCtx (U : TAHom rk Q) (q_bot q_top : Q) where
  pos : Pos
  tree : GroundTree rk
  pos_mem : pos ∈ tree.pos
  plugRun : ∀ τ : PreRun rk Q, PreRun.IsValidRun U.rules τ → τ.target = q_bot →
    ∃ ρ : PreRun rk Q, PreRun.IsValidRun U.rules ρ ∧ ρ.target = q_top ∧
      ρ.yield = tree.substPos pos τ.yield ∧ (∀ x, ρ.ruleAt (pos ++ x) = τ.ruleAt x)

private theorem exists_unconstrainedCtx_of_min_depth [Finite Γ] [Fintype Q] [DecidableEq Q]
    {U : TAHom rk Q} :
    ∀ {d : ℕ} {ρ : PreRun rk Q},
      PreRun.IsValidRun U.rules ρ → HasInfConstrainedAt U d ρ →
      (∀ k < d, ¬ HasInfConstrainedAt U k ρ) →
      ∃ (r : Rule rk Q) (sub : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q)
        (p₁ : Pos) (q₁ : Q) (_ctx : UnconstrainedCtx U r.target ρ.target),
        PreRun.IsValidRun U.rules (PreRun.mk r sub) ∧
        p₁ ∈ r.constrainedPos ∧ q₁ ∈ U.infiniteStates ∧ r.lhs.varAt p₁ = some q₁
  | 0, .mk r sub, hval, ⟨p₁, hp₁, q₁, hq₁, hv₁⟩, _ => by
    let ctx : UnconstrainedCtx U r.target (PreRun.mk r sub).target :=
      { pos := []
        tree := (PreRun.mk r sub).yield
        pos_mem := RankedTree.nil_mem_pos _
        plugRun := fun τ hτ htg ↦ ⟨τ, hτ, htg, by simp, by simp⟩ }
    exact ⟨r, sub, p₁, q₁, ctx, hval, hp₁, hq₁, hv₁⟩
  | d + 1, .mk r_top sub_top, hval, ⟨p_s, hp_s, hd⟩, hmin => by
    have hmk := (PreRun.isValidRun_mk U.rules r_top sub_top).mp hval
    have hchild_inf : (sub_top p_s hp_s).target ∈ U.infiniteStates :=
      target_mem_infiniteStates_of_hasInfConstrainedAt (hmk.2.2.2 p_s hp_s) hd
    have hnot_con : p_s ∉ r_top.constrainedPos := by
      intro hcon
      exact hmin 0 (Nat.zero_lt_succ d)
        ⟨p_s, hcon, (sub_top p_s hp_s).target, hchild_inf, hmk.2.1 p_s hp_s⟩
    have hmin_sub : ∀ k < d, ¬ HasInfConstrainedAt U k (sub_top p_s hp_s) := by
      intro k hkd hk
      exact hmin (k + 1) (Nat.succ_lt_succ hkd) ⟨p_s, hp_s, hk⟩
    obtain ⟨r, sub, p₁, q₁, ctx', hval_r, hp₁, hq₁, hv₁⟩ :=
      exists_unconstrainedCtx_of_min_depth (hmk.2.2.2 p_s hp_s) hd hmin_sub
    have hp_s_pos : p_s ∈ (PreRun.mk r_top sub_top).yield.pos := by
      rw [RankedTree.mem_pos_iff_isSome_subtree, PreRun.yield_mk,
        RankedTree.subtree_substAtVarsDep_of_mem_posVar hp_s]
      rfl
    have hpos_mem : p_s ++ ctx'.pos ∈
        ((PreRun.mk r_top sub_top).yield.substPos p_s ctx'.tree).pos := by
      rw [RankedTree.mem_pos_iff_isSome_subtree,
        RankedTree.subtree_substPos_append hp_s_pos,
        ← RankedTree.mem_pos_iff_isSome_subtree]
      exact ctx'.pos_mem
    have hEq_only_self : ∀ p, (p_s, p) ∈ r_top.equiv → p = p_s := by
      intro p hrel
      by_contra hne
      exact hnot_con ((Rule.mem_constrainedPos_iff r_top p_s).mpr
        ⟨hp_s, p, (r_top.equiv_mem (p_s, p) hrel).2, hne, hrel⟩)
    let ctx : UnconstrainedCtx U r.target (PreRun.mk r_top sub_top).target :=
      { pos := p_s ++ ctx'.pos
        tree := (PreRun.mk r_top sub_top).yield.substPos p_s ctx'.tree
        pos_mem := hpos_mem
        plugRun := fun τ hτ htg ↦ by
          obtain ⟨σ, hσ_val, hσ_tg, hσ_y, hσ_rule⟩ := ctx'.plugRun τ hτ htg
          let sub_new : (p : Pos) → p ∈ r_top.lhs.posVar → PreRun rk Q := fun p hp ↦
            if p = p_s then σ else sub_top p hp
          refine ⟨PreRun.mk r_top sub_new, ?_, rfl, ?_, ?_⟩
          · rw [PreRun.isValidRun_mk]
            refine ⟨hmk.1, ?_, ?_, ?_⟩
            · intro p hp
              dsimp only [sub_new]
              by_cases hp_eq : p = p_s
              · subst hp_eq; simp only [↓reduceIte, hσ_tg]; exact hmk.2.1 p hp
              · simp only [hp_eq, ↓reduceIte]; exact hmk.2.1 p hp
            · intro pa hpa pb hpb hrel
              dsimp only [sub_new]
              by_cases ha : pa = p_s
              · subst pa
                have hb : pb = p_s := hEq_only_self pb hrel
                subst pb; simp
              · have hb : pb ≠ p_s :=
                  fun h ↦ ha (hEq_only_self pa (h ▸ r_top.equiv_symm pa pb hrel))
                simp only [ha, hb, ↓reduceIte]
                exact hmk.2.2.1 pa hpa pb hpb hrel
            · intro p hp
              dsimp only [sub_new]
              by_cases hp_eq : p = p_s
              · simp [hp_eq, hσ_val]
              · simp [hp_eq, hmk.2.2.2 p hp]
          · rw [substPos_substPos_append, ← hσ_y, PreRun.yield_mk, PreRun.yield_mk,
              substPos_substAtVarsDep r_top.lhs _ hp_s σ.yield]
            refine RankedTree.substAtVarsDep_congr fun p hp ↦ ?_
            dsimp only [sub_new]
            by_cases hp_eq : p = p_s <;> simp [hp_eq]
          · intro x
            rw [List.append_assoc, PreRun.ruleAt_mk_append r_top sub_new hp_s]
            simp only [sub_new, ↓reduceIte, hσ_rule x] }
    exact ⟨r, sub, p₁, q₁, ctx, hval_r, hp₁, hq₁, hv₁⟩

/-! ### Main Necessity Proof via Ramsey 4-Clique and Run Splicing -/

private noncomputable def ruleAtInRules {R : Finset (Rule rk Q)}
    (ρ : PreRun rk Q) (hval : PreRun.IsValidRun R ρ) (x : Pos) : Option { r // r ∈ R } :=
  match h : ρ.subrunAt x with
  | none => none
  | some σ =>
    have hσ := PreRun.isValidRun_of_subrunAt_eq_some hval h
    some ⟨σ.rootRule, by cases σ with | mk r sub => exact ((PreRun.isValidRun_mk R r sub).mp hσ).1⟩

private theorem map_val_ruleAtInRules {R : Finset (Rule rk Q)}
    (ρ : PreRun rk Q) (hval : PreRun.IsValidRun R ρ) (x : Pos) :
    (ruleAtInRules ρ hval x).map Subtype.val = ρ.ruleAt x := by
  unfold ruleAtInRules PreRun.ruleAt
  split
  · rename_i h; rw [h]; rfl
  · rename_i σ h; dsimp only [Option.map]; conv_rhs => rw [h]; rfl

/-- Necessity direction: if an unambiguous `TAHom` `U` recognizes a regular tree language, then
`U.decideRegularity = true`. -/
theorem decideRegularity_eq_true_of_isRegular [Finite Γ] [Fintype Q]
    [DecidableEq Q] {U : TAHom rk Q}
    (hunamb : U.IsUnambiguous) (hreg : IsRegular U.language) :
    U.decideRegularity = true := by
  classical
  by_contra hnot_true
  have hnot : ¬ (∀ r ∈ U.rules, r.target ∈ U.coAccessibleStates →
      (∀ p ∈ r.lhs.posVar, ∃ q ∈ U.nonemptyStates, r.lhs.varAt p = some q) →
      ∀ p ∈ r.constrainedPos, ∃ q ∉ U.infiniteStates, r.lhs.varAt p = some q) := by
    intro hall
    exact hnot_true ((decideRegularity_eq_true_iff U).mpr hall)
  push Not at hnot
  obtain ⟨r₀, hr₀, hco₀, hlhs₀, p₀, hp₀, hinf₀_all⟩ := hnot
  obtain ⟨q₀, hq₀_ne, hvar₀⟩ := hlhs₀ p₀ (r₀.constrainedPos_subset_posVar hp₀)
  have hq₀_inf : q₀ ∈ U.infiniteStates := by
    by_contra hq₀_fin
    exact hinf₀_all q₀ hq₀_fin hvar₀
  -- Step 1: Build an accepting run of `U` applying `r₀`, and choose minimal depth `d₀`.
  have hstate_run : ∀ q' ∈ U.nonemptyStates,
      ∃ ρ : PreRun rk Q, PreRun.IsValidRun U.rules ρ ∧ ρ.target = q' := by
    intro q' hq'
    obtain ⟨t', ht'⟩ := (mem_nonemptyStates_iff U q').mp hq'
    obtain ⟨ρ, hv, _, htg⟩ := (mem_stateLanguage_iff U q' t').mp ht'
    exact ⟨ρ, hv, htg⟩
  let runOf : (q' : Q) → q' ∈ U.nonemptyStates → PreRun rk Q :=
    fun q' hq' ↦ (hstate_run q' hq').choose
  have hrunOf_eq : ∀ {qa qb : Q} (ha : qa ∈ U.nonemptyStates) (hb : qb ∈ U.nonemptyStates),
      qa = qb → runOf qa ha = runOf qb hb := by
    rintro qa _ ha hb rfl; rfl
  let sub₀ : (p : Pos) → p ∈ r₀.lhs.posVar → PreRun rk Q := fun p hp ↦
    runOf (hlhs₀ p hp).choose (hlhs₀ p hp).choose_spec.1
  have hval_τ₀ : PreRun.IsValidRun U.rules (PreRun.mk r₀ sub₀) := by
    rw [PreRun.isValidRun_mk]
    refine ⟨hr₀, ?_, ?_, fun p hp ↦
      (hstate_run (hlhs₀ p hp).choose (hlhs₀ p hp).choose_spec.1).choose_spec.1⟩
    · intro p hp
      exact ((hlhs₀ p hp).choose_spec.2).trans (congrArg some
        (hstate_run (hlhs₀ p hp).choose (hlhs₀ p hp).choose_spec.1).choose_spec.2.symm)
    · intro pa hpa pb hpb hrel
      have hv_eq := U.hom_cond r₀ hr₀ pa pb hrel
      have hq_eq : (hlhs₀ pa hpa).choose = (hlhs₀ pb hpb).choose :=
        Option.some.inj ((hlhs₀ pa hpa).choose_spec.2.symm.trans
          (hv_eq.trans (hlhs₀ pb hpb).choose_spec.2))
      exact congrArg PreRun.yield
        (hrunOf_eq (hlhs₀ pa hpa).choose_spec.1 (hlhs₀ pb hpb).choose_spec.1 hq_eq)
  obtain ⟨ρ_top, hval_top, hfin_top, hvis_top⟩ :=
    (mem_coAccessibleStates_iff U r₀.target).mp hco₀
  obtain ⟨ρ_init, w_init, hval_init, htg_init, hsub_init⟩ :=
    exists_validRun_with_subrun_of_mem_visitedStates hval_top hvis_top hval_τ₀ rfl
  have hex_d : ∃ d, HasInfConstrainedAt U d ρ_init :=
    hasInfConstrainedAt_of_subrunAt hsub_init ⟨p₀, hp₀, q₀, hq₀_inf, hvar₀⟩
  let d₀ := Nat.find hex_d
  have hd₀ : HasInfConstrainedAt U d₀ ρ_init := Nat.find_spec hex_d
  have hmin₀ : ∀ k < d₀, ¬ HasInfConstrainedAt U k ρ_init := fun k hk ↦ Nat.find_min hex_d hk
  obtain ⟨r, sub_r, p₁, q₁, ctx, hval_r, hp₁, hq₁_inf, hvar₁⟩ :=
    exists_unconstrainedCtx_of_min_depth hval_init hd₀ hmin₀
  have hfin_ctx : ρ_init.target ∈ U.final := htg_init ▸ hfin_top
  have hmk_r := (PreRun.isValidRun_mk U.rules r sub_r).mp hval_r
  have hp₁_v : p₁ ∈ r.lhs.posVar := r.constrainedPos_subset_posVar hp₁
  -- Step 2: Set up equivalence class `C`, slots `slot₁` and `slots₂`, and two-parameter trees `T`.
  let C : Finset Pos := r.equivClass p₁
  let C₂ : Finset Pos := C.erase p₁
  have hp₁_C : p₁ ∈ C := r.self_mem_equivClass hp₁_v
  have hC_sub : C ⊆ r.lhs.posVar := fun p hp ↦ ((Rule.mem_equivClass_iff r p₁ p).mp hp).1
  obtain ⟨p₂, hp₂_v, hp₂_ne, hp₁₂_rel⟩ := (Rule.mem_constrainedPos_iff r p₁).mp hp₁ |>.2
  have hp₂_C₂ : p₂ ∈ C₂ :=
    Finset.mem_erase.mpr ⟨hp₂_ne, (Rule.mem_equivClass_iff r p₁ p₂).mpr ⟨hp₂_v, hp₁₂_rel⟩⟩
  let w : Pos := ctx.pos
  let slot₁ : Pos := w ++ p₁
  let slots₂ : Finset Pos := C₂.image (w ++ ·)
  have hslot₂_mem : w ++ p₂ ∈ slots₂ := Finset.mem_image_of_mem (w ++ ·) hp₂_C₂
  let body : GroundTree rk → GroundTree rk → GroundTree rk := fun u v ↦
    r.lhs.substAtVarsDep fun p hp ↦
      if p = p₁ then u else if p ∈ C then v else (sub_r p hp).yield
  let T : GroundTree rk → GroundTree rk → GroundTree rk := fun u v ↦
    ctx.tree.substPos w (body u v)
  -- Basic subtree facts for `T u v`.
  have hT_slot₁ : ∀ u v, (T u v).subtree slot₁ = some u := by
    intro u v
    dsimp only [T, slot₁, body]
    rw [RankedTree.subtree_substPos_append ctx.pos_mem,
      RankedTree.subtree_substAtVarsDep_of_mem_posVar hp₁_v]
    simp
  have hT_slot₂ : ∀ u v {p : Pos}, p ∈ C₂ → (T u v).subtree (w ++ p) = some v := by
    intro u v p hp
    have hp_ne : p ≠ p₁ := (Finset.mem_erase.mp hp).1
    have hp_C : p ∈ C := (Finset.mem_erase.mp hp).2
    dsimp only [T, body]
    rw [RankedTree.subtree_substPos_append ctx.pos_mem,
      RankedTree.subtree_substAtVarsDep_of_mem_posVar (hC_sub hp_C)]
    simp [hp_ne, hp_C]
  -- Diagonal accepting run on `T u u` with rule `r` at `w`.
  have hdiag_run : ∀ u ∈ U.stateLanguage q₁,
      ∃ ρ : PreRun rk Q,
        PreRun.IsValidRun U.rules ρ ∧ ρ.target ∈ U.final ∧ ρ.yield = T u u ∧
        ρ.ruleAt w = some r := by
    intro u hu
    obtain ⟨τ, hτ_val, hτ_y, hτ_tg⟩ := (mem_stateLanguage_iff U q₁ u).mp hu
    let sub_u : (p : Pos) → p ∈ r.lhs.posVar → PreRun rk Q := fun p hp ↦
      if p ∈ C then τ else sub_r p hp
    have hval_u : PreRun.IsValidRun U.rules (PreRun.mk r sub_u) := by
      rw [PreRun.isValidRun_mk]
      refine ⟨hmk_r.1, ?_, ?_, ?_⟩
      · intro p hp
        dsimp only [sub_u]
        by_cases hpC : p ∈ C
        · simp only [hpC, ↓reduceIte, hτ_tg]
          have hrel := ((Rule.mem_equivClass_iff r p₁ p).mp hpC).2
          exact (U.hom_cond r hmk_r.1 p₁ p hrel).symm.trans hvar₁
        · simp only [hpC, ↓reduceIte]; exact hmk_r.2.1 p hp
      · intro pa hpa pb hpb hrel
        dsimp only [sub_u]
        have heqC : pa ∈ C ↔ pb ∈ C := by
          simp only [C, Rule.mem_equivClass_iff, hpa, hpb, true_and]
          exact ⟨fun h ↦ r.equiv_trans p₁ pa pb h hrel,
            fun h ↦ r.equiv_trans p₁ pb pa h (r.equiv_symm pa pb hrel)⟩
        by_cases ha : pa ∈ C
        · have hb : pb ∈ C := heqC.mp ha
          simp [ha, hb]
        · have hb : pb ∉ C := fun h ↦ ha (heqC.mpr h)
          simp only [ha, hb, ↓reduceIte]
          exact hmk_r.2.2.1 pa hpa pb hpb hrel
      · intro p hp
        dsimp only [sub_u]
        by_cases hpC : p ∈ C
        · simp [hpC, hτ_val]
        · simp [hpC, hmk_r.2.2.2 p hp]
    have hy_u : (PreRun.mk r sub_u).yield = body u u := by
      rw [PreRun.yield_mk]
      refine RankedTree.substAtVarsDep_congr fun p hp ↦ ?_
      dsimp only [sub_u]
      by_cases hp1 : p = p₁
      · subst hp1; simp [hp₁_C, hτ_y]
      · by_cases hpC : p ∈ C <;> simp [hp1, hpC, hτ_y]
    obtain ⟨ρ, hρ_val, hρ_tg, hρ_y, hρ_rule⟩ := ctx.plugRun (PreRun.mk r sub_u) hval_u rfl
    refine ⟨ρ, hρ_val, hρ_tg ▸ hfin_ctx, by rw [hρ_y, hy_u], ?_⟩
    have hrule_w := hρ_rule []
    rw [List.append_nil, PreRun.ruleAt_nil] at hrule_w
    exact hrule_w
  -- Step 3: Determinize `L(U)` to a complete `DTA` and pick an infinite same-state sequence `u`.
  obtain ⟨nB, B, hB_lang⟩ := exists_dta_of_isRegular hreg
  have hT_eval : ∀ u₁ u₂ v₁ v₂,
      B.eval u₁ = B.eval u₂ → B.eval v₁ = B.eval v₂ →
      B.eval (T u₁ v₁) = B.eval (T u₂ v₂) := by
    intro u₁ u₂ v₁ v₂ hu hv
    refine DTA.eval_substPos B ctx.tree w (body u₁ v₁) (body u₂ v₂) ?_
    refine dta_eval_substAtVarsDep B r.lhs _ _ fun p hp ↦ ?_
    by_cases hp1 : p = p₁
    · simp [hp1, hu]
    · by_cases hpC : p ∈ C <;> simp [hp1, hpC, hv]
  have hL_q₁_inf : (U.stateLanguage q₁).Infinite := (mem_infiniteStates_iff U q₁).mp hq₁_inf
  have hfib_ex : ∃ b_star : Finset (Fin nB),
      { t ∈ U.stateLanguage q₁ | B.eval t = b_star }.Infinite := by
    by_contra hall
    push Not at hall
    have hfin : (⋃ b : Finset (Fin nB), { t ∈ U.stateLanguage q₁ | B.eval t = b }).Finite :=
      Set.finite_iUnion hall
    have heq : U.stateLanguage q₁ =
        ⋃ b : Finset (Fin nB), { t ∈ U.stateLanguage q₁ | B.eval t = b } := by
      ext t; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun ht ↦ ⟨B.eval t, ht, rfl⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
    exact hL_q₁_inf (heq ▸ hfin)
  obtain ⟨b_star, hb_inf⟩ := hfib_ex
  have hnext : ∀ H : ℕ, ∃ t ∈ U.stateLanguage q₁, B.eval t = b_star ∧ H < t.height := by
    intro H
    have hfin_le : ({ t : GroundTree rk | t.height ≤ H }).Finite := by
      have : Fintype Γ := Fintype.ofFinite Γ
      refine (Finset.finite_toSet (RankedTree.treesOfHeightLe rk H)).subset fun t ht ↦ ?_
      rw [Finset.mem_coe, RankedTree.mem_treesOfHeightLe]
      exact ht
    obtain ⟨t, ht⟩ := (hb_inf.sdiff hfin_le).nonempty
    obtain ⟨⟨htL, hte⟩, htgt⟩ := ht
    simp only [Set.mem_ofPred_eq, not_le] at htgt
    exact ⟨t, htL, hte, htgt⟩
  let u : ℕ → GroundTree rk :=
    Nat.rec (hnext 0).choose fun _ prev ↦ (hnext prev.height).choose
  have hu_spec : ∀ k, u k ∈ U.stateLanguage q₁ ∧ B.eval (u k) = b_star := by
    intro k
    cases k with
    | zero => exact ⟨(hnext 0).choose_spec.1, (hnext 0).choose_spec.2.1⟩
    | succ k' => exact ⟨(hnext (u k').height).choose_spec.1, (hnext (u k').height).choose_spec.2.1⟩
  have hu_strict : ∀ k, (u k).height < (u (k + 1)).height :=
    fun k ↦ (hnext (u k).height).choose_spec.2.2
  have hu_lt_height : ∀ {a b : ℕ}, a < b → (u a).height < (u b).height := by
    intro a b hab
    induction hab with
    | refl => exact hu_strict a
    | step _ ih => exact ih.trans (hu_strict _)
  have hu_ne : ∀ {a b : ℕ}, a < b → u a ≠ u b :=
    fun hab heq ↦ (Nat.ne_of_lt (hu_lt_height hab)) (congrArg RankedTree.height heq)
  -- Step 4: Every `T (u a) (u b)` is in `U.language`, yielding accepting run `ρ_ab a b`.
  have hT_mem : ∀ a b, T (u a) (u b) ∈ U.language := by
    intro a b
    have h00 : T (u 0) (u 0) ∈ U.language := by
      obtain ⟨ρ₀, hv₀, hf₀, hy₀, _⟩ := hdiag_run (u 0) (hu_spec 0).1
      exact (mem_language_iff_exists_run U _).mpr ⟨ρ₀, hv₀, hy₀, hf₀⟩
    rw [← hB_lang, DTA.mem_language_iff] at h00 ⊢
    rw [hT_eval (u a) (u 0) (u b) (u 0) ((hu_spec a).2.trans (hu_spec 0).2.symm)
      ((hu_spec b).2.trans (hu_spec 0).2.symm)]
    exact h00
  have hrun_ex : ∀ a b, ∃ ρ : PreRun rk Q,
      PreRun.IsValidRun U.rules ρ ∧ ρ.yield = T (u a) (u b) ∧ ρ.target ∈ U.final :=
    fun a b ↦ (mem_language_iff_exists_run U _).mp (hT_mem a b)
  let ρ_ab : ℕ → ℕ → PreRun rk Q := fun a b ↦ (hrun_ex a b).choose
  have hρ_val : ∀ a b, PreRun.IsValidRun U.rules (ρ_ab a b) :=
    fun a b ↦ (hrun_ex a b).choose_spec.1
  have hρ_y : ∀ a b, (ρ_ab a b).yield = T (u a) (u b) :=
    fun a b ↦ (hrun_ex a b).choose_spec.2.1
  have hρ_fin : ∀ a b, (ρ_ab a b).target ∈ U.final :=
    fun a b ↦ (hrun_ex a b).choose_spec.2.2
  -- Step 5: Position classification (`inL`, `inR`, `depA`, `depB`, `inTop`) and independence.
  let hasL : Pos → Prop := fun y ↦ y <+: slot₁
  let inL : Pos → Prop := fun y ↦ slot₁ <+: y
  let hasR : Pos → Prop := fun y ↦ ∃ s ∈ slots₂, y <+: s
  let inR : Pos → Prop := fun y ↦ ∃ s ∈ slots₂, s <+: y
  let depA : Pos → Prop := fun y ↦ hasL y ∨ inL y
  let depB : Pos → Prop := fun y ↦ hasR y ∨ inR y
  let inTop : Pos → Prop := fun y ↦ ¬ inL y ∧ ¬ inR y
  have hslot_incomp : ∀ s ∈ slots₂, ¬ (slot₁ <+: s) ∧ ¬ (s <+: slot₁) := by
    intro s hs
    obtain ⟨p, hpC₂, rfl⟩ := Finset.mem_image.mp hs
    have hp_ne : p ≠ p₁ := (Finset.mem_erase.mp hpC₂).1
    have hp_v : p ∈ r.lhs.posVar := hC_sub (Finset.mem_erase.mp hpC₂).2
    refine ⟨fun h ↦ not_prefix_of_mem_posVar_ne hp₁_v hp_v (Ne.symm hp_ne)
        ((List.prefix_append_right_inj w).mp h),
      fun h ↦ not_prefix_of_mem_posVar_ne hp_v hp₁_v hp_ne
        ((List.prefix_append_right_inj w).mp h)⟩
  have hinL_not_depB : ∀ y, inL y → ¬ depB y := by
    intro y hy hB
    rcases hB with ⟨s, hs, hys⟩ | ⟨s, hs, hsy⟩
    · exact (hslot_incomp s hs).1 (hy.trans hys)
    · rcases prefix_or_prefix_of_prefix hy hsy with h | h
      · exact (hslot_incomp s hs).1 h
      · exact (hslot_incomp s hs).2 h
  have hinR_not_depA : ∀ y, inR y → ¬ depA y := by
    rintro y ⟨s, hs, hsy⟩ hA
    rcases hA with hy1 | h1y
    · exact (hslot_incomp s hs).2 (hsy.trans hy1)
    · rcases prefix_or_prefix_of_prefix h1y hsy with h | h
      · exact (hslot_incomp s hs).1 h
      · exact (hslot_incomp s hs).2 h
  have hT_indep_v : ∀ {y u₀ v₁ v₂}, ¬ depB y → (T u₀ v₁).subtree y = (T u₀ v₂).subtree y := by
    intro y u₀ v₁ v₂ hnd
    have hnot_yw : ¬ (y <+: w) := fun hyw ↦
      hnd (Or.inl ⟨w ++ p₂, hslot₂_mem, hyw.trans (List.prefix_append w p₂)⟩)
    by_cases hwy : w <+: y
    · obtain ⟨z, rfl⟩ := hwy
      dsimp only [T, body]
      rw [RankedTree.subtree_substPos_append ctx.pos_mem,
        RankedTree.subtree_substPos_append ctx.pos_mem]
      refine subtree_substAtVarsDep_eq_of_eq_below fun p hp hor ↦ ?_
      by_cases hp1 : p = p₁
      · simp [hp1]
      · by_cases hpC : p ∈ C
        · exfalso
          have hpC₂ : p ∈ C₂ := Finset.mem_erase.mpr ⟨hp1, hpC⟩
          have hs : w ++ p ∈ slots₂ := Finset.mem_image_of_mem (w ++ ·) hpC₂
          rcases hor with hpz | hzp
          · exact hnd (Or.inr ⟨w ++ p, hs, (List.prefix_append_right_inj w).mpr hpz⟩)
          · exact hnd (Or.inl ⟨w ++ p, hs, (List.prefix_append_right_inj w).mpr hzp⟩)
        · simp [hp1, hpC]
    · dsimp only [T]
      rw [RankedTree.subtree_substPos_of_not_prefix hwy hnot_yw,
        RankedTree.subtree_substPos_of_not_prefix hwy hnot_yw]
  have hT_indep_u : ∀ {y u₁ u₂ v₀}, ¬ depA y → (T u₁ v₀).subtree y = (T u₂ v₀).subtree y := by
    intro y u₁ u₂ v₀ hnd
    have hnot_yw : ¬ (y <+: w) := fun hyw ↦
      hnd (Or.inl (hyw.trans (List.prefix_append w p₁)))
    by_cases hwy : w <+: y
    · obtain ⟨z, rfl⟩ := hwy
      dsimp only [T, body]
      rw [RankedTree.subtree_substPos_append ctx.pos_mem,
        RankedTree.subtree_substPos_append ctx.pos_mem]
      refine subtree_substAtVarsDep_eq_of_eq_below fun p hp hor ↦ ?_
      by_cases hp1 : p = p₁
      · subst hp1; exfalso
        rcases hor with hpz | hzp
        · exact hnd (Or.inr ((List.prefix_append_right_inj w).mpr hpz))
        · exact hnd (Or.inl ((List.prefix_append_right_inj w).mpr hzp))
      · simp [hp1]
    · dsimp only [T]
      rw [RankedTree.subtree_substPos_of_not_prefix hwy hnot_yw,
        RankedTree.subtree_substPos_of_not_prefix hwy hnot_yw]
  have hT_symAt_inTop : ∀ {y u₁ u₂ v₁ v₂}, inTop y → (T u₁ v₁).symAt y = (T u₂ v₂).symAt y := by
    intro y u₁ u₂ v₁ v₂ hy
    by_cases hwy : w <+: y
    · obtain ⟨z, rfl⟩ := hwy
      have h1 := symAt_of_subtree_eq_some
        (RankedTree.subtree_substPos_self (t := ctx.tree) (t' := body u₁ v₁) ctx.pos_mem) (q := z)
      have h2 := symAt_of_subtree_eq_some
        (RankedTree.subtree_substPos_self (t := ctx.tree) (t' := body u₂ v₂) ctx.pos_mem) (q := z)
      rw [← h1, ← h2]
      refine symAt_substAtVarsDep_eq_of_eq_prefix fun p hp hpz ↦ ?_
      have hp1 : p ≠ p₁ := fun h ↦ by
        subst h; exact hy.1 ((List.prefix_append_right_inj w).mpr hpz)
      have hpC : p ∉ C := fun hC ↦
        hy.2 ⟨w ++ p, Finset.mem_image_of_mem (w ++ ·) (Finset.mem_erase.mpr ⟨hp1, hC⟩),
          (List.prefix_append_right_inj w).mpr hpz⟩
      simp [hp1, hpC]
    · by_cases hyw : y <+: w
      · have hne : y ≠ w := fun h ↦ hwy (h ▸ List.prefix_rfl)
        dsimp only [T]
        rw [symAt_substPos_of_strict_prefix hyw hne, symAt_substPos_of_strict_prefix hyw hne]
      · dsimp only [T]
        exact symAt_eq_of_subtree_eq (by
          rw [RankedTree.subtree_substPos_of_not_prefix hwy hyw,
            RankedTree.subtree_substPos_of_not_prefix hwy hyw])
  have hT_pos_inTop : ∀ {y u₁ u₂ v₁ v₂}, inTop y →
      (y ∈ (T u₁ v₁).pos ↔ y ∈ (T u₂ v₂).pos) := by
    intro y u₁ u₂ v₁ v₂ hy
    rw [RankedTree.mem_pos_iff_isSome_symAt_of_ground,
      RankedTree.mem_pos_iff_isSome_symAt_of_ground, hT_symAt_inTop hy]
  -- Step 6: Ramsey coloring of pairs on `Top`.
  let Top : Finset Pos := (T (u 0) (u 0)).pos.filter inTop
  let col : ℕ → ℕ → ({ x // x ∈ Top } → Option { r // r ∈ U.rules }) :=
    fun a b x ↦ ruleAtInRules (ρ_ab a b) (hρ_val a b) x.1
  obtain ⟨_, i, i', j, m, h_ii', h_i'j, h_jm, hc_ii', hc_ij, hc_im, hc_i'j, hc_i'm, hc_jm⟩ :=
    ramsey_fin_color_four col
  have h_ij : i < j := h_ii'.trans h_i'j
  have h_im : i < m := h_ij.trans h_jm
  have hrule_eq_on_Top : ∀ {a₁ b₁ a₂ b₂ : ℕ}, col a₁ b₁ = col a₂ b₂ →
      ∀ x ∈ Top, (ρ_ab a₁ b₁).ruleAt x = (ρ_ab a₂ b₂).ruleAt x := by
    intro a₁ b₁ a₂ b₂ hcol x hx
    rw [← map_val_ruleAtInRules (ρ_ab a₁ b₁) (hρ_val a₁ b₁) x,
      ← map_val_ruleAtInRules (ρ_ab a₂ b₂) (hρ_val a₂ b₂) x]
    exact congrArg (Option.map Subtype.val) (congrFun hcol ⟨x, hx⟩)
  have hrule_ij_jm : ∀ x ∈ Top, (ρ_ab i j).ruleAt x = (ρ_ab j m).ruleAt x :=
    hrule_eq_on_Top (hc_ij.trans hc_jm.symm)
  have hrule_i'j_jm : ∀ x ∈ Top, (ρ_ab i' j).ruleAt x = (ρ_ab j m).ruleAt x :=
    hrule_eq_on_Top (hc_i'j.trans hc_jm.symm)
  have hrule_im_jm : ∀ x ∈ Top, (ρ_ab i m).ruleAt x = (ρ_ab j m).ruleAt x :=
    hrule_eq_on_Top (hc_im.trans hc_jm.symm)
  -- Step 7: Ramsey 7-step chain for equality constraints at any `x ∈ Top`.
  have hpair_sub : ∀ {a b : ℕ} {x : Pos} {r_x : Rule rk Q} {p_a p_b : Pos},
      (ρ_ab a b).ruleAt x = some r_x → (p_a, p_b) ∈ r_x.equiv →
      (T (u a) (u b)).subtree (x ++ p_a) = (T (u a) (u b)).subtree (x ++ p_b) := by
    intro a b x r_x p_a p_b hr_x hrel
    have h := PreRun.subtree_eq_of_ruleAt_eq_some (hρ_val a b) hr_x hrel
    rwa [hρ_y a b] at h
  have hjj_eq_of_rule : ∀ {x : Pos} {r_x : Rule rk Q} {p_a p_b : Pos},
      x ∈ Top → (ρ_ab j m).ruleAt x = some r_x → (p_a, p_b) ∈ r_x.equiv →
      (T (u j) (u j)).subtree (x ++ p_a) = (T (u j) (u j)).subtree (x ++ p_b) := by
    intro x r_x p_a p_b hx_Top hr_jm hrel
    by_cases hpeq : p_a = p_b
    · subst hpeq; rfl
    have hmem := r_x.equiv_mem (p_a, p_b) hrel
    let y₁ := x ++ p_a
    let y₂ := x ++ p_b
    have hy_incomp : ¬ (y₁ <+: y₂) ∧ ¬ (y₂ <+: y₁) :=
      ⟨fun h ↦ not_prefix_of_mem_posVar_ne hmem.1 hmem.2 hpeq
          ((List.prefix_append_right_inj x).mp h),
        fun h ↦ not_prefix_of_mem_posVar_ne hmem.2 hmem.1 (Ne.symm hpeq)
          ((List.prefix_append_right_inj x).mp h)⟩
    have h_ij_eq : (T (u i) (u j)).subtree y₁ = (T (u i) (u j)).subtree y₂ :=
      hpair_sub ((hrule_ij_jm x hx_Top).trans hr_jm) hrel
    have h_i'j_eq : (T (u i') (u j)).subtree y₁ = (T (u i') (u j)).subtree y₂ :=
      hpair_sub ((hrule_i'j_jm x hx_Top).trans hr_jm) hrel
    have h_im_eq : (T (u i) (u m)).subtree y₁ = (T (u i) (u m)).subtree y₂ :=
      hpair_sub ((hrule_im_jm x hx_Top).trans hr_jm) hrel
    have h_jm_eq : (T (u j) (u m)).subtree y₁ = (T (u j) (u m)).subtree y₂ :=
      hpair_sub hr_jm hrel
    have hnot_both : ∀ {z₁ z₂ : Pos},
        ¬ (z₁ <+: z₂) → ¬ (z₂ <+: z₁) →
        (T (u i) (u j)).subtree z₁ = (T (u i) (u j)).subtree z₂ →
        (T (u i') (u j)).subtree z₁ = (T (u i') (u j)).subtree z₂ →
        ¬ (depA z₁ ∧ depB z₁) := by
      intro z₁ z₂ h12 h21 he1 he2 ⟨hA, hB⟩
      have hhasL : hasL z₁ := by
        rcases hA with h | h
        · exact h
        · exact (hinL_not_depB z₁ h hB).elim
      have hndA₂ : ¬ depA z₂ := by
        rintro (hz₂1 | h1z₂)
        · rcases prefix_or_prefix_of_prefix hhasL hz₂1 with h | h
          · exact h12 h
          · exact h21 h
        · exact h12 (hhasL.trans h1z₂)
      have hz1_eq : (T (u i) (u j)).subtree z₁ = (T (u i') (u j)).subtree z₁ :=
        he1.trans ((hT_indep_u hndA₂).trans he2.symm)
      obtain ⟨tail, htail⟩ := hhasL
      have hslot_eq : (T (u i) (u j)).subtree slot₁ = (T (u i') (u j)).subtree slot₁ := by
        rw [← htail, RankedTree.subtree_append, RankedTree.subtree_append, hz1_eq]
      rw [hT_slot₁, hT_slot₁, Option.some.injEq] at hslot_eq
      exact hu_ne h_ii' hslot_eq
    have h1_or : ¬ depA y₁ ∨ ¬ depB y₁ :=
      not_and_or.mp (hnot_both hy_incomp.1 hy_incomp.2 h_ij_eq h_i'j_eq)
    have h2_or : ¬ depA y₂ ∨ ¬ depB y₂ :=
      not_and_or.mp (hnot_both hy_incomp.2 hy_incomp.1 h_ij_eq.symm h_i'j_eq.symm)
    rcases h1_or with h1A | h1B <;> rcases h2_or with h2A | h2B
    · exact (hT_indep_u h1A).trans (h_ij_eq.trans (hT_indep_u h2A))
    · exact (hT_indep_u h1A).trans (h_ij_eq.trans ((hT_indep_v h2B).trans
        (h_im_eq.symm.trans ((hT_indep_u h1A).trans (h_jm_eq.trans (hT_indep_v h2B))))))
    · exact ((hT_indep_u h2A).trans (h_ij_eq.symm.trans ((hT_indep_v h1B).trans
        (h_im_eq.trans ((hT_indep_u h2A).trans (h_jm_eq.symm.trans (hT_indep_v h1B))))))).symm
    · exact (hT_indep_v h1B).trans (h_jm_eq.trans (hT_indep_v h2B))
  -- Step 8: Splice `ρ_ab j m` and `ρ_ab i j` into a valid accepting run on `T (u j) (u j)`.
  have hsplice : ∀ (σ_jm σ_ij : PreRun rk Q) (x : Pos),
      inTop x → (ρ_ab j m).subrunAt x = some σ_jm → (ρ_ab i j).subrunAt x = some σ_ij →
      ∃ ρ_s : PreRun rk Q,
        PreRun.IsValidRun U.rules ρ_s ∧
        ρ_s.target = σ_jm.target ∧
        (T (u j) (u j)).subtree x = some ρ_s.yield ∧
        (∀ z, inTop (x ++ z) → ρ_s.ruleAt z = σ_ij.ruleAt z) := by
    intro σ_jm
    induction σ_jm with
    | mk r_x sub_jm ih =>
      intro σ_ij x hx_top hsub_jm hsub_ij
      have hx_pos_jm : x ∈ (T (u j) (u m)).pos := by
        rw [RankedTree.mem_pos_iff_isSome_subtree, ← hρ_y j m,
          PreRun.yield_of_subrunAt_eq_some hsub_jm]
        rfl
      have hx_Top : x ∈ Top :=
        Finset.mem_filter.mpr ⟨(hT_pos_inTop hx_top).mp hx_pos_jm, hx_top⟩
      have hrule_jm : (ρ_ab j m).ruleAt x = some r_x := by
        simp [PreRun.ruleAt, hsub_jm, PreRun.rootRule_mk]
      have hrule_ij : (ρ_ab i j).ruleAt x = some r_x :=
        (hrule_ij_jm x hx_Top).trans hrule_jm
      cases σ_ij with
      | mk r_ij sub_ij =>
        have hr_eq : r_ij = r_x := by
          have h : (ρ_ab i j).ruleAt x = some r_ij := by
            simp [PreRun.ruleAt, hsub_ij, PreRun.rootRule_mk]
          exact Option.some.inj (h.symm.trans hrule_ij)
        subst r_ij
        have hmk_jm := (PreRun.isValidRun_mk U.rules r_x sub_jm).mp
          (PreRun.isValidRun_of_subrunAt_eq_some (hρ_val j m) hsub_jm)
        have hmk_ij := (PreRun.isValidRun_mk U.rules r_x sub_ij).mp
          (PreRun.isValidRun_of_subrunAt_eq_some (hρ_val i j) hsub_ij)
        have hchild : ∀ (p : Pos) (hp : p ∈ r_x.lhs.posVar),
            ∃ ρ_p : PreRun rk Q,
              PreRun.IsValidRun U.rules ρ_p ∧
              ρ_p.target = (sub_jm p hp).target ∧
              (T (u j) (u j)).subtree (x ++ p) = some ρ_p.yield ∧
              (∀ z, inTop ((x ++ p) ++ z) → ρ_p.ruleAt z = (sub_ij p hp).ruleAt z) := by
          intro p hp
          by_cases hL : inL (x ++ p)
          · refine ⟨sub_jm p hp, hmk_jm.2.2.2 p hp, rfl, ?_, fun z hz ↦ ?_⟩
            · rw [hT_indep_v (hinL_not_depB (x ++ p) hL) (v₂ := u m), ← hρ_y j m]
              have hsub_p : (ρ_ab j m).subrunAt (x ++ p) = some (sub_jm p hp) := by
                rw [PreRun.subrunAt_append_of_eq_some hsub_jm]
                simpa [List.append_nil, PreRun.subrunAt_nil] using
                  PreRun.subrunAt_mk_append r_x sub_jm hp []
              exact PreRun.yield_of_subrunAt_eq_some hsub_p
            · exact (hz.1 (hL.trans (List.prefix_append (x ++ p) z))).elim
          · by_cases hR : inR (x ++ p)
            · have htg_eq : (sub_ij p hp).target = (sub_jm p hp).target :=
                Option.some.inj ((hmk_ij.2.1 p hp).symm.trans (hmk_jm.2.1 p hp))
              refine ⟨sub_ij p hp, hmk_ij.2.2.2 p hp, htg_eq, ?_, fun z hz ↦ ?_⟩
              · rw [hT_indep_u (hinR_not_depA (x ++ p) hR) (u₂ := u i), ← hρ_y i j]
                have hsub_p : (ρ_ab i j).subrunAt (x ++ p) = some (sub_ij p hp) := by
                  rw [PreRun.subrunAt_append_of_eq_some hsub_ij]
                  simpa [List.append_nil, PreRun.subrunAt_nil] using
                    PreRun.subrunAt_mk_append r_x sub_ij hp []
                exact PreRun.yield_of_subrunAt_eq_some hsub_p
              · obtain ⟨s, hs, hs_pre⟩ := hR
                exact (hz.2 ⟨s, hs, hs_pre.trans (List.prefix_append (x ++ p) z)⟩).elim
            · have hsub_jm_p : (ρ_ab j m).subrunAt (x ++ p) = some (sub_jm p hp) := by
                rw [PreRun.subrunAt_append_of_eq_some hsub_jm]
                simpa [List.append_nil, PreRun.subrunAt_nil] using
                  PreRun.subrunAt_mk_append r_x sub_jm hp []
              have hsub_ij_p : (ρ_ab i j).subrunAt (x ++ p) = some (sub_ij p hp) := by
                rw [PreRun.subrunAt_append_of_eq_some hsub_ij]
                simpa [List.append_nil, PreRun.subrunAt_nil] using
                  PreRun.subrunAt_mk_append r_x sub_ij hp []
              exact ih p hp (sub_ij p hp) (x ++ p) ⟨hL, hR⟩ hsub_jm_p hsub_ij_p
        let sub_s : (p : Pos) → p ∈ r_x.lhs.posVar → PreRun rk Q :=
          fun p hp ↦ (hchild p hp).choose
        have hval_s : PreRun.IsValidRun U.rules (PreRun.mk r_x sub_s) := by
          rw [PreRun.isValidRun_mk]
          refine ⟨hmk_jm.1, ?_, ?_, fun p hp ↦ (hchild p hp).choose_spec.1⟩
          · intro p hp
            rw [(hchild p hp).choose_spec.2.1]
            exact hmk_jm.2.1 p hp
          · intro pa hpa pb hpb hrel
            have h1 := (hchild pa hpa).choose_spec.2.2.1
            have h2 := (hchild pb hpb).choose_spec.2.2.1
            have heq := hjj_eq_of_rule hx_Top hrule_jm hrel
            exact Option.some.inj (h1.symm.trans (heq.trans h2))
        have hx_pos_jj : x ∈ (T (u j) (u j)).pos := (hT_pos_inTop hx_top).mp hx_pos_jm
        obtain ⟨t_jj, ht_jj⟩ := Option.isSome_iff_exists.mp
          ((RankedTree.mem_pos_iff_isSome_subtree _ x).mp hx_pos_jj)
        have ht_jm : (T (u j) (u m)).subtree x = some (PreRun.mk r_x sub_jm).yield := by
          rw [← hρ_y j m]; exact PreRun.yield_of_subrunAt_eq_some hsub_jm
        have ht_ij : (T (u i) (u j)).subtree x = some (PreRun.mk r_x sub_ij).yield := by
          rw [← hρ_y i j]; exact PreRun.yield_of_subrunAt_eq_some hsub_ij
        have hm_jm : r_x.lhs.Matches (PreRun.mk r_x sub_jm).yield := by
          rw [PreRun.yield_mk]
          have hdep : (r_x.lhs.substAtVarsDep fun p hp ↦ (sub_jm p hp).yield) =
              r_x.lhs.substAtVars (fun p ↦
                if hp : p ∈ r_x.lhs.posVar then (sub_jm p hp).yield else t_jj) := by
            rw [← RankedTree.substAtVarsDep_eq_substAtVars]
            exact RankedTree.substAtVarsDep_congr fun p hp ↦ by simp [hp]
          rw [hdep]; exact RankedTree.matches_substAtVars r_x.lhs _
        have hm_ij : r_x.lhs.Matches (PreRun.mk r_x sub_ij).yield := by
          rw [PreRun.yield_mk]
          have hdep : (r_x.lhs.substAtVarsDep fun p hp ↦ (sub_ij p hp).yield) =
              r_x.lhs.substAtVars (fun p ↦
                if hp : p ∈ r_x.lhs.posVar then (sub_ij p hp).yield else t_jj) := by
            rw [← RankedTree.substAtVarsDep_eq_substAtVars]
            exact RankedTree.substAtVarsDep_congr fun p hp ↦ by simp [hp]
          rw [hdep]; exact RankedTree.matches_substAtVars r_x.lhs _
        have hm_jj : r_x.lhs.Matches t_jj := by
          refine matches_of_symAt_eq_or r_x.lhs t_jj (PreRun.mk r_x sub_jm).yield
            (PreRun.mk r_x sub_ij).yield hm_jm hm_ij fun q ↦ ?_
          rw [symAt_of_subtree_eq_some ht_jj, symAt_of_subtree_eq_some ht_jm,
            symAt_of_subtree_eq_some ht_ij]
          by_cases hLq : inL (x ++ q)
          · left; exact symAt_eq_of_subtree_eq (hT_indep_v (hinL_not_depB (x ++ q) hLq))
          · by_cases hRq : inR (x ++ q)
            · right; exact symAt_eq_of_subtree_eq (hT_indep_u (hinR_not_depA (x ++ q) hRq))
            · left; exact hT_symAt_inTop ⟨hLq, hRq⟩
        have hy_s : (PreRun.mk r_x sub_s).yield = t_jj := by
          rw [PreRun.yield_mk]
          have hdep : (r_x.lhs.substAtVarsDep fun p hp ↦ (sub_s p hp).yield) =
              r_x.lhs.substAtVars (fun p ↦
                if hp : p ∈ r_x.lhs.posVar then (sub_s p hp).yield else t_jj) := by
            rw [← RankedTree.substAtVarsDep_eq_substAtVars]
            exact RankedTree.substAtVarsDep_congr fun p hp ↦ by simp [hp]
          rw [hdep, RankedTree.substAtVars_eq_iff_matches]
          refine ⟨hm_jj, fun p hp ↦ ?_⟩
          simp only [hp, ↓reduceDIte]
          have h1 : (T (u j) (u j)).subtree (x ++ p) = t_jj.subtree p := by
            rw [RankedTree.subtree_append, ht_jj]; rfl
          exact h1.symm.trans (hchild p hp).choose_spec.2.2.1
        refine ⟨PreRun.mk r_x sub_s, hval_s, rfl, hy_s.symm ▸ ht_jj, fun z hz ↦ ?_⟩
        cases z with
        | nil => simp [PreRun.ruleAt_nil, PreRun.rootRule_mk]
        | cons a rest =>
          simp only [PreRun.ruleAt, PreRun.subrunAt]
          split_ifs with hex
          · have hp := hex.choose_spec.1
            obtain ⟨tail, htail⟩ := hex.choose_spec.2
            have hdrop : (a :: rest).drop hex.choose.length = tail := by
              have hd := congrArg (List.drop hex.choose.length) htail.symm
              rwa [List.drop_left] at hd
            rw [hdrop]
            have hz' : inTop ((x ++ hex.choose) ++ tail) := by
              rwa [List.append_assoc, htail]
            exact (hchild hex.choose hp).choose_spec.2.2.2 tail hz'
          · rfl
  -- Step 9: Apply `hsplice` at root `[]`, apply unambiguity on `T (u j) (u j)`, derive `u i = u j`.
  have hnil_top : inTop [] := by
    refine ⟨fun h ↦ ?_, fun ⟨s, hs, h⟩ ↦ ?_⟩
    · have hlen := h.length_le
      have hp₁_ne : p₁ ≠ [] := fun hn ↦ r.nil_notMem_posVar (hn ▸ hp₁_v)
      have hpos : 0 < p₁.length := List.length_pos_of_ne_nil hp₁_ne
      simp only [slot₁, List.length_append, List.length_nil] at hlen
      omega
    · obtain ⟨p, hpC₂, rfl⟩ := Finset.mem_image.mp hs
      have hp_ne : p ≠ [] := fun hn ↦ r.nil_notMem_posVar (hn ▸ hC_sub (Finset.mem_erase.mp hpC₂).2)
      have hpos : 0 < p.length := List.length_pos_of_ne_nil hp_ne
      have hlen := h.length_le
      simp only [List.length_append, List.length_nil] at hlen
      omega
  obtain ⟨ρ_s, hval_s, htg_s, hy_s, hrule_s⟩ :=
    hsplice (ρ_ab j m) (ρ_ab i j) [] hnil_top (PreRun.subrunAt_nil _) (PreRun.subrunAt_nil _)
  rw [RankedTree.subtree_nil, Option.some.injEq] at hy_s
  obtain ⟨ρ_d, hval_d, hfin_d, hy_d, hrule_d⟩ := hdiag_run (u j) (hu_spec j).1
  have hρ_eq : ρ_s = ρ_d :=
    (isUnambiguous_iff U).mp hunamb (T (u j) (u j)) ρ_s ρ_d hval_s hval_d
      (htg_s ▸ hρ_fin j m) hfin_d hy_s.symm hy_d
  have hw_top : inTop w := by
    refine ⟨fun h ↦ ?_, fun ⟨s, hs, h⟩ ↦ ?_⟩
    · have hlen := h.length_le
      have hp₁_ne : p₁ ≠ [] := fun hn ↦ r.nil_notMem_posVar (hn ▸ hp₁_v)
      have hpos : 0 < p₁.length := List.length_pos_of_ne_nil hp₁_ne
      simp only [slot₁, List.length_append] at hlen
      omega
    · obtain ⟨p, hpC₂, rfl⟩ := Finset.mem_image.mp hs
      have hp_ne : p ≠ [] := fun hn ↦ r.nil_notMem_posVar (hn ▸ hC_sub (Finset.mem_erase.mp hpC₂).2)
      have hpos : 0 < p.length := List.length_pos_of_ne_nil hp_ne
      have hlen := h.length_le
      simp only [List.length_append] at hlen
      omega
  have hij_rule_w : (ρ_ab i j).ruleAt w = some r := by
    have h1 := hrule_s w hw_top
    rw [hρ_eq, hrule_d] at h1
    exact h1.symm
  have hsub_ij := hpair_sub hij_rule_w hp₁₂_rel
  rw [hT_slot₁, hT_slot₂ (u i) (u j) hp₂_C₂, Option.some.injEq] at hsub_ij
  exact hu_ne h_ij hsub_ij

/-- Exact computable regularity characterization for unambiguous `TAHom`. -/
theorem isRegular_iff_decideRegularity [Finite Γ] [Fintype Q]
    [DecidableEq Q] {U : TAHom rk Q} (hunamb : U.IsUnambiguous) :
    IsRegular U.language ↔ U.decideRegularity = true :=
  ⟨decideRegularity_eq_true_of_isRegular hunamb, isRegular_of_decideRegularity⟩

/-- Regularity-linearization equivalence for unambiguous `TAHom` (Godoy et al. 2013, Section 7;
invoked in Nász `arXiv:2309.02761`, Theorem `thm:regularity`). -/
theorem isRegular_iff_exists_linearize_eq [Fintype Γ] [Finite Q]
    [DecidableEq Γ] [DecidableEq Q] {U : TAHom rk Q} (hunamb : U.IsUnambiguous) :
    IsRegular U.language ↔ ∃ h : ℕ, (U.linearize h).language = U.language := by
  have : Fintype Q := Fintype.ofFinite Q
  constructor
  · intro hreg
    exact ⟨Fintype.card Q * U.maxLhsHeight,
      language_linearize_eq_of_decideRegularity (decideRegularity_eq_true_of_isRegular hunamb hreg)⟩
  · rintro ⟨h, heq⟩
    rw [← heq]
    exact isRegular_linearize U h

/-- Computable `Decidable` instance for regularity of an unambiguous `TAHom`. -/
def decidableIsRegular [Finite Γ] [Fintype Q] [DecidableEq Q]
    (U : TAHom rk Q) (hunamb : U.IsUnambiguous) :
    Decidable (IsRegular U.language) :=
  decidable_of_iff (U.decideRegularity = true) (isRegular_iff_decideRegularity hunamb).symm

end TAHom

end

end Papers.arxiv_2309_02761
