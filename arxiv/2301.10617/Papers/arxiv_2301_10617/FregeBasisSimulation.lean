module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Krajíček, "Extended Nullstellensatz
   proof systems", arXiv:2301.10617v3, https://arxiv.org/abs/2301.10617, DOI:
   https://doi.org/10.1090/proc/16709. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10617.Prerequisites.Logic.ProofComplexity.FregeModP

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5 (Supplement): Implicational Completeness and Basis-Independent Frege Simulation

This module proves Cook–Reckhow schematic simulation between bounded-depth DeMorgan Frege
calculi (`ModPFregeProof`), supporting Lemma 5.1 of Jan Krajíček, *"Extended Nullstellensatz proof
systems"* (`arXiv:2301.10617v3`, `main.tex:805, 842–846`) across arbitrary implicationally
complete DeMorgan Frege systems `F_calc`:

1. **Schematic derivation & implicational completeness** (`SchemaDerives`,
   `IsImplicationallyComplete`).
2. **Implicational completeness of `demorganFrege`** (`demorganFrege_isImplicationallyComplete`).
3. **Basis-independent bounded-depth simulation** (`simulate_demorganFrege_of_complete`):
   every `ModPFregeProof demorganFrege p H ℓ₀` compiles into a `ModPFregeProof F_calc p H ℓ`
   at a constant depth `ℓ ≥ ℓ₀` depending only on `F_calc` and `ℓ₀` with quadratically bounded
   syntactic size `O_{F_calc}(π.size^2 + 1)`.
-/

public section

namespace Papers.arxiv_2301_10617

open ProofComplexity

section SchematicCompleteness

/-- Schematic substitution of `DeMorganSchema`s into a `DeMorganSchema`. -/
@[expose, nolint defsWithUnderscore]
def schemaInst (ρ : ℕ → DeMorganSchema) : DeMorganSchema → DeMorganSchema
  | .const b => .const b
  | .var n => ρ n
  | .neg s => (schemaInst ρ s).neg
  | .or s₁ s₂ => (schemaInst ρ s₁).or (schemaInst ρ s₂)
  | .and s₁ s₂ => (schemaInst ρ s₁).and (schemaInst ρ s₂)

/-- Raw syntax-tree depth of a `DeMorganSchema`. -/
@[expose, nolint defsWithUnderscore]
def schemaRawDepth : DeMorganSchema → ℕ
  | .const _ => 0
  | .var _ => 0
  | .neg s => schemaRawDepth s + 1
  | .or s₁ s₂ => max (schemaRawDepth s₁) (schemaRawDepth s₂) + 1
  | .and s₁ s₂ => max (schemaRawDepth s₁) (schemaRawDepth s₂) + 1

/-- Raw node count of a `DeMorganSchema`. -/
@[expose, nolint defsWithUnderscore]
def schemaNodeSize : DeMorganSchema → ℕ
  | .const _ => 1
  | .var _ => 1
  | .neg s => schemaNodeSize s + 1
  | .or s₁ s₂ => schemaNodeSize s₁ + schemaNodeSize s₂ + 1
  | .and s₁ s₂ => schemaNodeSize s₁ + schemaNodeSize s₂ + 1

/-- Strict upper bound on metavariable indices occurring in a `DeMorganSchema`. -/
@[expose, nolint defsWithUnderscore]
def schemaVarBound : DeMorganSchema → ℕ
  | .const _ => 0
  | .var n => n + 1
  | .neg s => schemaVarBound s
  | .or s₁ s₂ => max (schemaVarBound s₁) (schemaVarBound s₂)
  | .and s₁ s₂ => max (schemaVarBound s₁) (schemaVarBound s₂)

/-- Finite schematic derivation of `concl` from `prems` in a DeMorgan Frege calculus `F_calc`. -/
@[expose, nolint defsWithUnderscore]
def SchemaDerives (F_calc : FregeCalculus) (prems : List DeMorganSchema)
    (concl : DeMorganSchema) : Prop :=
  ∃ lines : List DeMorganSchema, concl ∈ lines ∧
    ∀ (k : ℕ) (hk : k < lines.length),
      lines[k] ∈ prems ∨
      ∃ r ∈ F_calc.rules, ∃ ρ : ℕ → DeMorganSchema,
        lines[k] = schemaInst ρ r.conclusion ∧
        ∀ s ∈ r.premises, ∃ (j : ℕ) (hjk : j < k), lines[j]'(lt_trans hjk hk) = schemaInst ρ s

/-- A DeMorgan Frege calculus `F_calc` is implicationally complete (Cook–Reckhow) if every
semantically valid schematic inference `prems ⊨ concl` admits a schematic derivation in
`F_calc`. -/
@[expose, nolint defsWithUnderscore]
def IsImplicationallyComplete (F_calc : FregeCalculus) : Prop :=
  ∀ (prems : List DeMorganSchema) (concl : DeMorganSchema),
    (∀ v : ℕ → Bool, (∀ s ∈ prems, s.eval v = true) → concl.eval v = true) →
    SchemaDerives F_calc prems concl

section CompletenessHelpers

private lemma schemaInst_inst {p : ℕ} {σ : Type*} (ρ₁ : ℕ → DeMorganSchema)
    (ρ₂ : ℕ → ModPFormula p σ) (s : DeMorganSchema) :
    (schemaInst ρ₁ s).inst ρ₂ = s.inst (fun n ↦ (ρ₁ n).inst ρ₂) := by
  induction s <;> simp [schemaInst, DeMorganSchema.inst, *]

private lemma schemaNodeSize_pos (s : DeMorganSchema) : 0 < schemaNodeSize s := by
  cases s <;> simp [schemaNodeSize]

private lemma mem_schemaDerives {F_calc : FregeCalculus} {prems : List DeMorganSchema}
    {s : DeMorganSchema} (hs : s ∈ prems) : SchemaDerives F_calc prems s :=
  ⟨[s], List.mem_singleton_self s, fun k hk ↦ by
    have hk0 : k = 0 := by simpa using hk
    subst hk0; exact Or.inl hs⟩

private lemma schemaDerives_append_rule {F_calc : FregeCalculus} {prems : List DeMorganSchema}
    {r : FregeRule} (hr : r ∈ F_calc.rules) (ρ : ℕ → DeMorganSchema)
    (hprems : ∀ s ∈ r.premises, SchemaDerives F_calc prems (schemaInst ρ s)) :
    SchemaDerives F_calc prems (schemaInst ρ r.conclusion) := by
  have stepList : ∀ (L : List DeMorganSchema),
      (∀ s ∈ L, SchemaDerives F_calc prems s) →
      ∃ lines : List DeMorganSchema, (∀ s ∈ L, s ∈ lines) ∧
        ∀ (k : ℕ) (hk : k < lines.length),
          lines[k] ∈ prems ∨
          ∃ r' ∈ F_calc.rules, ∃ ρ' : ℕ → DeMorganSchema,
            lines[k] = schemaInst ρ' r'.conclusion ∧
            ∀ s' ∈ r'.premises,
              ∃ (j : ℕ) (hjk : j < k), lines[j]'(lt_trans hjk hk) = schemaInst ρ' s' := by
    intro L hL
    induction L with
    | nil => exact ⟨[], fun _ h ↦ by simp at h, fun _ hk ↦ by simp at hk⟩
    | cons a t ih =>
      obtain ⟨l₁, ha₁, hv₁⟩ := hL a (by simp)
      obtain ⟨l₂, ht₂, hv₂⟩ := ih (fun s hs ↦ hL s (by simp [hs]))
      refine ⟨l₁ ++ l₂, fun s hs ↦ ?_, fun k hk ↦ ?_⟩
      · rcases List.mem_cons.mp hs with rfl | hs'
        · exact List.mem_append_left _ ha₁
        · exact List.mem_append_right _ (ht₂ s hs')
      · rw [List.length_append] at hk
        by_cases hk₁ : k < l₁.length
        · rw [List.getElem_append_left hk₁]
          rcases hv₁ k hk₁ with h | ⟨r', hr', ρ', hc, hp⟩
          · exact Or.inl h
          · refine Or.inr ⟨r', hr', ρ', hc, fun s' hs' ↦ ?_⟩
            obtain ⟨j, hjk, hj⟩ := hp s' hs'
            exact ⟨j, hjk, by rw [List.getElem_append_left (lt_trans hjk hk₁)]; exact hj⟩
        · rw [List.getElem_append_right (by omega)]
          rcases hv₂ (k - l₁.length) (by omega) with h | ⟨r', hr', ρ', hc, hp⟩
          · exact Or.inl h
          · refine Or.inr ⟨r', hr', ρ', hc, fun s' hs' ↦ ?_⟩
            obtain ⟨j, hjk, hj⟩ := hp s' hs'
            refine ⟨l₁.length + j, by omega, ?_⟩
            rw [List.getElem_append_right (Nat.le_add_right _ _)]
            simpa [Nat.add_sub_cancel_left] using hj
  obtain ⟨lines, hmem, hvalid⟩ :=
    stepList (r.premises.map (schemaInst ρ)) (fun s hs ↦ by
      obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
      exact hprems s₀ hs₀)
  refine ⟨lines ++ [schemaInst ρ r.conclusion], by simp, fun k hk ↦ ?_⟩
  rw [List.length_append, List.length_singleton] at hk
  by_cases hk₁ : k < lines.length
  · rw [List.getElem_append_left hk₁]
    rcases hvalid k hk₁ with h | ⟨r', hr', ρ', hc, hp⟩
    · exact Or.inl h
    · refine Or.inr ⟨r', hr', ρ', hc, fun s' hs' ↦ ?_⟩
      obtain ⟨j, hjk, hj⟩ := hp s' hs'
      exact ⟨j, hjk, by rw [List.getElem_append_left (lt_trans hjk hk₁)]; exact hj⟩
  · obtain rfl : k = lines.length := by omega
    rw [List.getElem_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    refine Or.inr ⟨r, hr, ρ, rfl, fun s hs ↦ ?_⟩
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp (hmem (schemaInst ρ s) (List.mem_map_of_mem hs))
    exact ⟨j, hj, by rw [List.getElem_append_left hj]; exact hget⟩

private lemma df_rule (idx : ℕ) (hidx : idx < demorganFrege.rules.length)
    {prems : List DeMorganSchema} (ρ : ℕ → DeMorganSchema)
    (hprems : ∀ s ∈ (demorganFrege.rules[idx]'hidx).premises,
      SchemaDerives demorganFrege prems (schemaInst ρ s)) :
    SchemaDerives demorganFrege prems
      (schemaInst ρ (demorganFrege.rules[idx]'hidx).conclusion) :=
  schemaDerives_append_rule (List.getElem_mem hidx) ρ hprems

private lemma df_rule0 {prems : List DeMorganSchema} (idx : ℕ)
    (hidx : idx < demorganFrege.rules.length) (ρ : ℕ → DeMorganSchema)
    (h0 : (demorganFrege.rules[idx]'hidx).premises = []) :
    SchemaDerives demorganFrege prems (schemaInst ρ (demorganFrege.rules[idx]'hidx).conclusion) :=
  df_rule idx hidx ρ (fun s hs ↦ by rw [h0] at hs; simp at hs)

private lemma df_rule1 {prems : List DeMorganSchema} (idx : ℕ)
    (hidx : idx < demorganFrege.rules.length) (ρ : ℕ → DeMorganSchema) {p₁ : DeMorganSchema}
    (h1 : (demorganFrege.rules[idx]'hidx).premises = [p₁])
    (hp₁ : SchemaDerives demorganFrege prems (schemaInst ρ p₁)) :
    SchemaDerives demorganFrege prems (schemaInst ρ (demorganFrege.rules[idx]'hidx).conclusion) :=
  df_rule idx hidx ρ (fun s hs ↦ by
    rw [h1] at hs; simp only [List.mem_singleton] at hs; subst hs; exact hp₁)

private lemma df_rule2 {prems : List DeMorganSchema} (idx : ℕ)
    (hidx : idx < demorganFrege.rules.length) (ρ : ℕ → DeMorganSchema) {p₁ p₂ : DeMorganSchema}
    (h2 : (demorganFrege.rules[idx]'hidx).premises = [p₁, p₂])
    (hp₁ : SchemaDerives demorganFrege prems (schemaInst ρ p₁))
    (hp₂ : SchemaDerives demorganFrege prems (schemaInst ρ p₂)) :
    SchemaDerives demorganFrege prems (schemaInst ρ (demorganFrege.rules[idx]'hidx).conclusion) :=
  df_rule idx hidx ρ (fun s hs ↦ by
    rw [h2] at hs
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact hp₁
    · simp only [List.mem_singleton] at hs'; subst hs'; exact hp₂)

private lemma df_rule3 {prems : List DeMorganSchema} (idx : ℕ)
    (hidx : idx < demorganFrege.rules.length) (ρ : ℕ → DeMorganSchema)
    {p₁ p₂ p₃ : DeMorganSchema}
    (h3 : (demorganFrege.rules[idx]'hidx).premises = [p₁, p₂, p₃])
    (hp₁ : SchemaDerives demorganFrege prems (schemaInst ρ p₁))
    (hp₂ : SchemaDerives demorganFrege prems (schemaInst ρ p₂))
    (hp₃ : SchemaDerives demorganFrege prems (schemaInst ρ p₃)) :
    SchemaDerives demorganFrege prems (schemaInst ρ (demorganFrege.rules[idx]'hidx).conclusion) :=
  df_rule idx hidx ρ (fun s hs ↦ by
    rw [h3] at hs
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact hp₁
    · rcases List.mem_cons.mp hs' with rfl | hs''
      · exact hp₂
      · simp only [List.mem_singleton] at hs''; subst hs''; exact hp₃)

private def rho2 (a b : DeMorganSchema) : ℕ → DeMorganSchema
  | 0 => a
  | 1 => b
  | _ => .const false

private def rho3 (a b c : DeMorganSchema) : ℕ → DeMorganSchema
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => .const false

private def rho4 (a b c d : DeMorganSchema) : ℕ → DeMorganSchema
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => .const false

private lemma df_const_true (prems : List DeMorganSchema) :
    SchemaDerives demorganFrege prems (.const true) :=
  df_rule0 0 (by decide) (fun _ ↦ .const false) rfl

private lemma df_neg_const_false (prems : List DeMorganSchema) :
    SchemaDerives demorganFrege prems (DeMorganSchema.const false).neg :=
  df_rule0 1 (by decide) (fun _ ↦ .const false) rfl

private lemma df_or_inl {prems : List DeMorganSchema} {A B : DeMorganSchema}
    (hA : SchemaDerives demorganFrege prems A) :
    SchemaDerives demorganFrege prems (A.or B) :=
  df_rule1 6 (by decide) (rho2 A B) rfl hA

private lemma df_or_inr {prems : List DeMorganSchema} {A B : DeMorganSchema}
    (hB : SchemaDerives demorganFrege prems B) :
    SchemaDerives demorganFrege prems (A.or B) :=
  df_rule1 7 (by decide) (rho2 A B) rfl hB

private lemma df_or_comm {prems : List DeMorganSchema} {A B : DeMorganSchema}
    (hAB : SchemaDerives demorganFrege prems (A.or B)) :
    SchemaDerives demorganFrege prems (B.or A) :=
  df_rule1 8 (by decide) (rho2 A B) rfl hAB

private lemma df_cut {prems : List DeMorganSchema} {A B C : DeMorganSchema}
    (hAB : SchemaDerives demorganFrege prems (A.or B))
    (hAC : SchemaDerives demorganFrege prems (A.neg.or C)) :
    SchemaDerives demorganFrege prems (B.or C) :=
  df_rule2 9 (by decide) (rho3 A B C) rfl hAB hAC

private lemma df_em {prems : List DeMorganSchema} (A : DeMorganSchema) :
    SchemaDerives demorganFrege prems (A.neg.or A) :=
  df_rule0 10 (by decide) (fun _ ↦ A) rfl

private lemma df_em_comm {prems : List DeMorganSchema} (A : DeMorganSchema) :
    SchemaDerives demorganFrege prems (A.or A.neg) :=
  df_or_comm (df_em A)

private lemma df_or_cases {prems : List DeMorganSchema} {A B C : DeMorganSchema}
    (hAB : SchemaDerives demorganFrege prems (A.or B))
    (hAC : SchemaDerives demorganFrege prems (A.neg.or C))
    (hBC : SchemaDerives demorganFrege prems (B.neg.or C)) :
    SchemaDerives demorganFrege prems C :=
  df_rule3 26 (by decide) (rho3 A B C) rfl hAB hAC hBC

private lemma df_or_elim_same {prems : List DeMorganSchema} {A B : DeMorganSchema}
    (hAB : SchemaDerives demorganFrege prems (A.or B))
    (hnAB : SchemaDerives demorganFrege prems (A.neg.or B)) :
    SchemaDerives demorganFrege prems B :=
  df_rule2 44 (by decide) (rho2 A B) rfl hAB hnAB

private lemma df_and_intro_left {prems : List DeMorganSchema} {A B C : DeMorganSchema}
    (hAB : SchemaDerives demorganFrege prems (A.or B))
    (hAC : SchemaDerives demorganFrege prems (A.or C)) :
    SchemaDerives demorganFrege prems (A.or (B.and C)) :=
  df_rule2 43 (by decide) (rho3 A B C) rfl hAB hAC

private lemma df_neg_and_inl_left {prems : List DeMorganSchema} {A B C : DeMorganSchema}
    (hAnB : SchemaDerives demorganFrege prems (A.or B.neg)) :
    SchemaDerives demorganFrege prems (A.or (B.and C).neg) :=
  df_rule1 41 (by decide) (rho3 A B C) rfl hAnB

private lemma df_neg_and_inr_left {prems : List DeMorganSchema} {A B C : DeMorganSchema}
    (hAnC : SchemaDerives demorganFrege prems (A.or C.neg)) :
    SchemaDerives demorganFrege prems (A.or (B.and C).neg) :=
  df_rule1 42 (by decide) (rho3 A B C) rfl hAnC

private lemma df_imp_or_right {prems : List DeMorganSchema} (A B : DeMorganSchema) :
    SchemaDerives demorganFrege prems (A.neg.or (A.or B)) :=
  df_rule0 45 (by decide) (rho2 A B) rfl

private lemma df_or_insert_mid {prems : List DeMorganSchema} {A B C : DeMorganSchema}
    (hAC : SchemaDerives demorganFrege prems (A.or C)) :
    SchemaDerives demorganFrege prems (A.or (B.or C)) :=
  df_rule1 46 (by decide) (rho3 A B C) rfl hAC

private lemma df_or_insert_right {prems : List DeMorganSchema} {A B C : DeMorganSchema}
    (hAB : SchemaDerives demorganFrege prems (A.or B)) :
    SchemaDerives demorganFrege prems (A.or (B.or C)) :=
  df_cut (df_or_comm hAB) (df_imp_or_right B C)

private lemma df_or_dup {prems : List DeMorganSchema} {A : DeMorganSchema}
    (hAA : SchemaDerives demorganFrege prems (A.or A)) :
    SchemaDerives demorganFrege prems A :=
  df_rule1 48 (by decide) (fun _ ↦ A) rfl hAA

private lemma df_or_dneg_left {prems : List DeMorganSchema} {A B : DeMorganSchema}
    (hAB : SchemaDerives demorganFrege prems (A.or B)) :
    SchemaDerives demorganFrege prems (A.or B.neg.neg) :=
  df_cut (df_or_comm hAB) (df_em_comm B.neg)

private lemma df_or_undneg_left {prems : List DeMorganSchema} {A B : DeMorganSchema}
    (hAnnB : SchemaDerives demorganFrege prems (A.or B.neg.neg)) :
    SchemaDerives demorganFrege prems (A.or B) :=
  df_rule3 37 (by decide) (rho4 A B.neg.neg B.neg B) rfl
    hAnnB hAnnB (df_or_inr (df_em B))

private lemma df_or_absorb_dup {prems : List DeMorganSchema} {X Y : DeMorganSchema}
    (h : SchemaDerives demorganFrege prems (X.or (Y.or X))) :
    SchemaDerives demorganFrege prems (Y.or X) :=
  df_or_elim_same h (df_or_insert_mid (df_em X))

private lemma df_or_neg_or_left {prems : List DeMorganSchema} {A B C : DeMorganSchema}
    (hAnB : SchemaDerives demorganFrege prems (A.or B.neg))
    (hAnC : SchemaDerives demorganFrege prems (A.or C.neg)) :
    SchemaDerives demorganFrege prems (A.or (B.or C).neg) := by
  have h1 : SchemaDerives demorganFrege prems (B.neg.or (A.or (B.or C).neg)) :=
    df_cut hAnB (df_imp_or_right A (B.or C).neg)
  have h2 : SchemaDerives demorganFrege prems (C.neg.or (A.or (B.or C).neg)) :=
    df_cut hAnC (df_imp_or_right A (B.or C).neg)
  have h3 : SchemaDerives demorganFrege prems ((B.or C).neg.or (A.or (B.or C).neg)) :=
    df_rule3 31 (by decide) (rho4 (B.or C) B C (A.or (B.or C).neg)) rfl
      (df_em (B.or C)) h2 h1
  exact df_or_absorb_dup h3

private lemma df_or_contra_left {prems : List DeMorganSchema} {A B C : DeMorganSchema}
    (hAB : SchemaDerives demorganFrege prems (A.or B))
    (hAnB : SchemaDerives demorganFrege prems (A.or B.neg)) :
    SchemaDerives demorganFrege prems (A.or C) := by
  have h1 : SchemaDerives demorganFrege prems (B.or A) := df_or_comm hAB
  have h2 : SchemaDerives demorganFrege prems (B.neg.or (A.or C)) :=
    df_cut hAnB (df_imp_or_right A C)
  have h3 : SchemaDerives demorganFrege prems (A.neg.or (A.or C)) :=
    df_imp_or_right A C
  exact df_or_cases h1 h2 h3

private lemma df_or_assoc_left {prems : List DeMorganSchema} {W M C : DeMorganSchema}
    (h : SchemaDerives demorganFrege prems (W.or (M.or C))) :
    SchemaDerives demorganFrege prems ((W.or M).or C) := by
  let T := (W.or M).or C
  have hW : SchemaDerives demorganFrege prems (W.neg.or T) :=
    df_cut (df_or_comm (df_imp_or_right W M)) (df_imp_or_right (W.or M) C)
  have hM0 : SchemaDerives demorganFrege prems (M.neg.or (W.or M)) :=
    df_or_insert_mid (df_em M)
  have hM : SchemaDerives demorganFrege prems (M.neg.or T) :=
    df_cut (df_or_comm hM0) (df_imp_or_right (W.or M) C)
  have hC : SchemaDerives demorganFrege prems (C.neg.or T) := df_or_insert_mid (df_em C)
  have hMC : SchemaDerives demorganFrege prems ((M.or C).neg.or T) :=
    df_rule3 31 (by decide) (rho4 (M.or C) M C T) rfl (df_em (M.or C)) hC hM
  have hcut1 : SchemaDerives demorganFrege prems ((M.or C).or T) := df_cut h hW
  exact df_or_dup (df_cut hcut1 hMC)

private lemma df_or_assoc_right {prems : List DeMorganSchema} {W M C : DeMorganSchema}
    (h : SchemaDerives demorganFrege prems ((W.or M).or C)) :
    SchemaDerives demorganFrege prems (W.or (M.or C)) := by
  let T := W.or (M.or C)
  have hW : SchemaDerives demorganFrege prems (W.neg.or T) := df_imp_or_right W (M.or C)
  have hM : SchemaDerives demorganFrege prems (M.neg.or T) :=
    df_or_insert_mid (df_imp_or_right M C)
  have hC : SchemaDerives demorganFrege prems (C.neg.or T) :=
    df_or_insert_mid (df_or_insert_mid (df_em C))
  have hWM : SchemaDerives demorganFrege prems ((W.or M).neg.or T) :=
    df_rule3 31 (by decide) (rho4 (W.or M) W M T) rfl (df_em (W.or M)) hM hW
  exact df_or_dup (df_cut (df_cut h hWM) hC)

private def ctxDisj (v : ℕ → Bool) : ℕ → DeMorganSchema → DeMorganSchema
  | 0, φ => φ
  | n + 1, φ =>
    (if v n then (DeMorganSchema.var n).neg else DeMorganSchema.var n).or (ctxDisj v n φ)

private lemma ctxDisj_lift {prems : List DeMorganSchema} (v : ℕ → Bool) (n : ℕ)
    {φ : DeMorganSchema} (hφ : SchemaDerives demorganFrege prems φ) :
    SchemaDerives demorganFrege prems (ctxDisj v n φ) := by
  induction n with
  | zero => exact hφ
  | succ n ih => exact df_or_inr ih

private lemma ctxDisj_lift_left1 {prems : List DeMorganSchema} (v : ℕ → Bool) (n : ℕ)
    {A B : DeMorganSchema}
    (hlift : ∀ X : DeMorganSchema,
      SchemaDerives demorganFrege prems (X.or A) →
      SchemaDerives demorganFrege prems (X.or B)) :
    ∀ W : DeMorganSchema,
      SchemaDerives demorganFrege prems (W.or (ctxDisj v n A)) →
      SchemaDerives demorganFrege prems (W.or (ctxDisj v n B)) := by
  induction n with
  | zero => exact hlift
  | succ n ih =>
    intro W hW
    change SchemaDerives demorganFrege prems (W.or (DeMorganSchema.or _ (ctxDisj v n A))) at hW
    exact df_or_assoc_right (ih _ (df_or_assoc_left hW))

private lemma ctxDisj_lift1 {prems : List DeMorganSchema} (v : ℕ → Bool) (n : ℕ)
    {A B : DeMorganSchema}
    (hlift : ∀ X : DeMorganSchema,
      SchemaDerives demorganFrege prems (X.or A) →
      SchemaDerives demorganFrege prems (X.or B))
    (hctx : SchemaDerives demorganFrege prems (ctxDisj v n A)) :
    SchemaDerives demorganFrege prems (ctxDisj v n B) := by
  cases n with
  | zero =>
    exact df_or_elim_same
      (hlift (.const false) (df_or_inr hctx))
      (df_or_inl (df_neg_const_false prems))
  | succ n =>
    change SchemaDerives demorganFrege prems (DeMorganSchema.or _ (ctxDisj v n A)) at hctx
    exact ctxDisj_lift_left1 v n hlift _ hctx

private lemma ctxDisj_lift_left2 {prems : List DeMorganSchema} (v : ℕ → Bool) (n : ℕ)
    {A B C : DeMorganSchema}
    (hlift : ∀ X : DeMorganSchema,
      SchemaDerives demorganFrege prems (X.or A) →
      SchemaDerives demorganFrege prems (X.or B) →
      SchemaDerives demorganFrege prems (X.or C)) :
    ∀ W : DeMorganSchema,
      SchemaDerives demorganFrege prems (W.or (ctxDisj v n A)) →
      SchemaDerives demorganFrege prems (W.or (ctxDisj v n B)) →
      SchemaDerives demorganFrege prems (W.or (ctxDisj v n C)) := by
  induction n with
  | zero => exact hlift
  | succ n ih =>
    intro W hWA hWB
    change SchemaDerives demorganFrege prems (W.or (DeMorganSchema.or _ (ctxDisj v n A))) at hWA
    change SchemaDerives demorganFrege prems (W.or (DeMorganSchema.or _ (ctxDisj v n B))) at hWB
    exact df_or_assoc_right (ih _ (df_or_assoc_left hWA) (df_or_assoc_left hWB))

private lemma ctxDisj_lift2 {prems : List DeMorganSchema} (v : ℕ → Bool) (n : ℕ)
    {A B C : DeMorganSchema}
    (hlift : ∀ X : DeMorganSchema,
      SchemaDerives demorganFrege prems (X.or A) →
      SchemaDerives demorganFrege prems (X.or B) →
      SchemaDerives demorganFrege prems (X.or C))
    (hA : SchemaDerives demorganFrege prems (ctxDisj v n A))
    (hB : SchemaDerives demorganFrege prems (ctxDisj v n B)) :
    SchemaDerives demorganFrege prems (ctxDisj v n C) := by
  cases n with
  | zero =>
    exact df_or_elim_same
      (hlift (.const false) (df_or_inr hA) (df_or_inr hB))
      (df_or_inl (df_neg_const_false prems))
  | succ n =>
    change SchemaDerives demorganFrege prems (DeMorganSchema.or _ (ctxDisj v n A)) at hA
    change SchemaDerives demorganFrege prems (DeMorganSchema.or _ (ctxDisj v n B)) at hB
    exact ctxDisj_lift_left2 v n hlift _ hA hB

private lemma ctxDisj_var {prems : List DeMorganSchema} (v : ℕ → Bool) :
    ∀ (n k : ℕ), k < n →
      SchemaDerives demorganFrege prems
        (ctxDisj v n (if v k then DeMorganSchema.var k else (DeMorganSchema.var k).neg))
  | 0, _, hk => by omega
  | n + 1, k, hk => by
    by_cases hkn : k = n
    · subst hkn
      have h0 : SchemaDerives demorganFrege prems
          ((if v k then (DeMorganSchema.var k).neg else DeMorganSchema.var k).or
            (if v k then DeMorganSchema.var k else (DeMorganSchema.var k).neg)) := by
        cases hvk : v k <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact df_em_comm (.var k)
        · exact df_em (.var k)
      have hinsert : ∀ (m : ℕ) (X Y : DeMorganSchema),
          SchemaDerives demorganFrege prems (X.or Y) →
          SchemaDerives demorganFrege prems (X.or (ctxDisj v m Y)) := by
        intro m X Y hXY
        induction m with
        | zero => exact hXY
        | succ m ihm =>
          change SchemaDerives demorganFrege prems (X.or (DeMorganSchema.or _ (ctxDisj v m Y)))
          exact df_or_insert_mid ihm
      exact hinsert k _ _ h0
    · exact df_or_inr (ctxDisj_var v n k (by omega))

private lemma ctxDisj_eval {prems : List DeMorganSchema} (v : ℕ → Bool) (n : ℕ) :
    ∀ s : DeMorganSchema, schemaVarBound s ≤ n →
      (s.eval v = true → SchemaDerives demorganFrege prems (ctxDisj v n s)) ∧
      (s.eval v = false → SchemaDerives demorganFrege prems (ctxDisj v n s.neg))
  | .const true, _ => ⟨fun _ ↦ ctxDisj_lift v n (df_const_true prems), fun h ↦ by simp at h⟩
  | .const false, _ => ⟨fun h ↦ by simp at h, fun _ ↦ ctxDisj_lift v n (df_neg_const_false prems)⟩
  | .var k, hk => by
    have hk' : k < n := by simpa [schemaVarBound] using hk
    have hvar := ctxDisj_var (prems := prems) v n k hk'
    cases hvk : v k
    · simp only [hvk, Bool.false_eq_true, ↓reduceIte] at hvar
      exact ⟨fun h ↦ by simp only [DeMorganSchema.eval, hvk, Bool.false_eq_true] at h,
        fun _ ↦ hvar⟩
    · simp only [hvk, ↓reduceIte] at hvar
      exact ⟨fun _ ↦ hvar,
        fun h ↦ by simp only [DeMorganSchema.eval, hvk, Bool.true_eq_false] at h⟩
  | .neg s, hk => by
    have hs := ctxDisj_eval (prems := prems) v n s (by simpa [schemaVarBound] using hk)
    constructor
    · intro h
      have hs' : s.eval v = false := by
        simp only [DeMorganSchema.eval, Bool.not_eq_true'] at h; exact h
      exact hs.2 hs'
    · intro h
      have hs' : s.eval v = true := by
        simp only [DeMorganSchema.eval, Bool.not_eq_false'] at h; exact h
      exact ctxDisj_lift1 v n (fun _ hX ↦ df_or_dneg_left hX) (hs.1 hs')
  | .or s₁ s₂, hk => by
    have hk12 : schemaVarBound s₁ ≤ n ∧ schemaVarBound s₂ ≤ n := by
      simpa [schemaVarBound, max_le_iff] using hk
    have h1 := ctxDisj_eval (prems := prems) v n s₁ hk12.1
    have h2 := ctxDisj_eval (prems := prems) v n s₂ hk12.2
    constructor
    · intro h
      simp only [DeMorganSchema.eval, Bool.or_eq_true] at h
      rcases h with h1t | h2t
      · exact ctxDisj_lift1 v n (fun _ hX ↦ df_or_insert_right hX) (h1.1 h1t)
      · exact ctxDisj_lift1 v n (fun _ hX ↦ df_or_insert_mid hX) (h2.1 h2t)
    · intro h
      simp only [DeMorganSchema.eval, Bool.or_eq_false_iff] at h
      exact ctxDisj_lift2 v n (fun _ hA hB ↦ df_or_neg_or_left hA hB) (h1.2 h.1) (h2.2 h.2)
  | .and s₁ s₂, hk => by
    have hk12 : schemaVarBound s₁ ≤ n ∧ schemaVarBound s₂ ≤ n := by
      simpa [schemaVarBound, max_le_iff] using hk
    have h1 := ctxDisj_eval (prems := prems) v n s₁ hk12.1
    have h2 := ctxDisj_eval (prems := prems) v n s₂ hk12.2
    constructor
    · intro h
      simp only [DeMorganSchema.eval, Bool.and_eq_true] at h
      exact ctxDisj_lift2 v n (fun _ hA hB ↦ df_and_intro_left hA hB) (h1.1 h.1) (h2.1 h.2)
    · intro h
      simp only [DeMorganSchema.eval, Bool.and_eq_false_iff] at h
      rcases h with h1f | h2f
      · exact ctxDisj_lift1 v n (fun _ hX ↦ df_neg_and_inl_left hX) (h1.2 h1f)
      · exact ctxDisj_lift1 v n (fun _ hX ↦ df_neg_and_inr_left hX) (h2.2 h2f)

private lemma ctxDisj_contra {prems : List DeMorganSchema} (v : ℕ → Bool) (n : ℕ)
    {B C : DeMorganSchema}
    (hB : SchemaDerives demorganFrege prems (ctxDisj v n B))
    (hnB : SchemaDerives demorganFrege prems (ctxDisj v n B.neg)) :
    SchemaDerives demorganFrege prems (ctxDisj v n C) :=
  ctxDisj_lift2 v n (fun _ h1 h2 ↦ df_or_contra_left h1 h2) hB hnB

end CompletenessHelpers

/-- `demorganFrege` is implicationally complete for all schematic DeMorgan inferences. -/
theorem demorganFrege_isImplicationallyComplete : IsImplicationallyComplete demorganFrege := by
  intro prems concl hsound
  let N := max (schemaVarBound concl) (prems.foldr (fun s m ↦ max (schemaVarBound s) m) 0)
  have hconcl_le : schemaVarBound concl ≤ N := le_max_left _ _
  have hfold_le : ∀ (l : List DeMorganSchema) {s : DeMorganSchema},
      s ∈ l → schemaVarBound s ≤ l.foldr (fun x m ↦ max (schemaVarBound x) m) 0 := by
    intro l s hs
    induction l with
    | nil => simp at hs
    | cons a t ih =>
      rcases List.mem_cons.mp hs with rfl | ht
      · exact le_max_left _ _
      · exact (ih ht).trans (le_max_right _ _)
  have hprems_le : ∀ s ∈ prems, schemaVarBound s ≤ N := fun s hs ↦
    (hfold_le prems hs).trans (le_max_right _ _)
  have hctx_all : ∀ v : ℕ → Bool, SchemaDerives demorganFrege prems (ctxDisj v N concl) := by
    intro v
    by_cases hprem_true : ∀ s ∈ prems, s.eval v = true
    · exact (ctxDisj_eval (prems := prems) v N concl hconcl_le).1 (hsound v hprem_true)
    · push Not at hprem_true
      obtain ⟨s, hs_mem, hs_false⟩ := hprem_true
      have hs_f : s.eval v = false := Bool.eq_false_iff.mpr hs_false
      have hpos := ctxDisj_lift (prems := prems) v N (mem_schemaDerives hs_mem)
      have hneg := (ctxDisj_eval (prems := prems) v N s (hprems_le s hs_mem)).2 hs_f
      exact ctxDisj_contra v N hpos hneg
  have elim_ctx : ∀ (m : ℕ),
      (∀ v : ℕ → Bool, SchemaDerives demorganFrege prems (ctxDisj v m concl)) →
      SchemaDerives demorganFrege prems concl := by
    intro m hm
    induction m with
    | zero => exact hm (fun _ ↦ true)
    | succ m ih =>
      refine ih fun v ↦ ?_
      let vT : ℕ → Bool := fun k ↦ if k = m then true else v k
      let vF : ℕ → Bool := fun k ↦ if k = m then false else v k
      have hcongr : ∀ (j : ℕ) (w₁ w₂ : ℕ → Bool),
          (∀ k < j, w₁ k = w₂ k) → ctxDisj w₁ j concl = ctxDisj w₂ j concl := by
        intro j w₁ w₂ hw
        induction j with
        | zero => rfl
        | succ j ihj =>
          simp only [ctxDisj]
          rw [hw j (Nat.lt_succ_self j), ihj (fun k hk ↦ hw k (Nat.lt_succ_of_lt hk))]
      have hvT := hm vT
      have hvF := hm vF
      have hT_eq : ctxDisj vT (m + 1) concl =
          (DeMorganSchema.var m).neg.or (ctxDisj v m concl) := by
        simp only [ctxDisj]
        have hvTm : vT m = true := by simp [vT]
        rw [hvTm]
        simp only [↓reduceIte]
        rw [hcongr m vT v (fun k hk ↦ by simp [vT, Nat.ne_of_lt hk])]
      have hF_eq : ctxDisj vF (m + 1) concl =
          (DeMorganSchema.var m).or (ctxDisj v m concl) := by
        simp only [ctxDisj]
        have hvFm : vF m = false := by simp [vF]
        rw [hvFm]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hcongr m vF v (fun k hk ↦ by simp [vF, Nat.ne_of_lt hk])]
      rw [hT_eq] at hvT
      rw [hF_eq] at hvF
      exact df_or_elim_same hvF hvT
  exact elim_ctx N hctx_all

section BasisSimulation

private def schemaOccurs (m : ℕ) : DeMorganSchema → Bool
  | .const _ => false
  | .var n => decide (m = n)
  | .neg s => schemaOccurs m s
  | .or s₁ s₂ => schemaOccurs m s₁ || schemaOccurs m s₂
  | .and s₁ s₂ => schemaOccurs m s₁ || schemaOccurs m s₂

private lemma inst_congr_of_occurs {p : ℕ} {σ : Type*} {s : DeMorganSchema}
    {ρ₁ ρ₂ : ℕ → ModPFormula p σ} (h : ∀ m, schemaOccurs m s = true → ρ₁ m = ρ₂ m) :
    s.inst ρ₁ = s.inst ρ₂ := by
  induction s with
  | const b => rfl
  | var n => exact h n (by simp [schemaOccurs])
  | neg s ih =>
    simp only [DeMorganSchema.inst_neg]
    congr 1
    exact ih (fun m hm ↦ h m hm)
  | or s₁ s₂ ih₁ ih₂ =>
    simp only [DeMorganSchema.inst_or]
    congr 1
    · exact ih₁ (fun m hm ↦ h m (by simp [schemaOccurs, hm]))
    · exact ih₂ (fun m hm ↦ h m (by simp [schemaOccurs, hm]))
  | and s₁ s₂ ih₁ ih₂ =>
    simp only [DeMorganSchema.inst_and]
    congr 1
    · exact ih₁ (fun m hm ↦ h m (by simp [schemaOccurs, hm]))
    · exact ih₂ (fun m hm ↦ h m (by simp [schemaOccurs, hm]))

private lemma depth_le_orSubdepth_add_one {p : ℕ} {σ : Type*} (a : ModPFormula p σ) :
    a.depth ≤ a.orSubdepth + 1 := by
  cases a <;> simp

private lemma depth_le_andSubdepth_add_one {p : ℕ} {σ : Type*} (a : ModPFormula p σ) :
    a.depth ≤ a.andSubdepth + 1 := by
  cases a <;> simp

private lemma depth_le_or_left {p : ℕ} {σ : Type*} (a b : ModPFormula p σ) :
    a.depth ≤ (a.or b).depth := by
  rw [ModPFormula.depth_or]
  exact (depth_le_orSubdepth_add_one a).trans (Nat.add_le_add_right (le_max_left _ _) 1)

private lemma depth_le_or_right {p : ℕ} {σ : Type*} (a b : ModPFormula p σ) :
    b.depth ≤ (a.or b).depth := by
  rw [ModPFormula.depth_or]
  exact (depth_le_orSubdepth_add_one b).trans (Nat.add_le_add_right (le_max_right _ _) 1)

private lemma depth_le_and_left {p : ℕ} {σ : Type*} (a b : ModPFormula p σ) :
    a.depth ≤ (a.and b).depth := by
  rw [ModPFormula.depth_and]
  exact (depth_le_andSubdepth_add_one a).trans (Nat.add_le_add_right (le_max_left _ _) 1)

private lemma depth_le_and_right {p : ℕ} {σ : Type*} (a b : ModPFormula p σ) :
    b.depth ≤ (a.and b).depth := by
  rw [ModPFormula.depth_and]
  exact (depth_le_andSubdepth_add_one b).trans (Nat.add_le_add_right (le_max_right _ _) 1)

private lemma occurs_depth_size_le_inst {p : ℕ} {σ : Type*} (s : DeMorganSchema)
    (ρ : ℕ → ModPFormula p σ) {m : ℕ} (hm : schemaOccurs m s = true) :
    (ρ m).depth ≤ (s.inst ρ).depth ∧ (ρ m).size ≤ (s.inst ρ).size := by
  induction s with
  | const b => simp [schemaOccurs] at hm
  | var n =>
    simp only [schemaOccurs, decide_eq_true_eq] at hm
    subst hm
    exact ⟨le_refl _, le_refl _⟩
  | neg s ih =>
    have h := ih hm
    simp only [DeMorganSchema.inst_neg, ModPFormula.depth_neg, ModPFormula.size_neg]
    exact ⟨h.1.trans (Nat.le_succ _), h.2.trans (Nat.le_succ _)⟩
  | or s₁ s₂ ih₁ ih₂ =>
    simp only [schemaOccurs, Bool.or_eq_true] at hm
    simp only [DeMorganSchema.inst_or, ModPFormula.size_or]
    rcases hm with hm₁ | hm₂
    · have h := ih₁ hm₁
      exact ⟨h.1.trans (depth_le_or_left _ _), by omega⟩
    · have h := ih₂ hm₂
      exact ⟨h.1.trans (depth_le_or_right _ _), by omega⟩
  | and s₁ s₂ ih₁ ih₂ =>
    simp only [schemaOccurs, Bool.or_eq_true] at hm
    simp only [DeMorganSchema.inst_and, ModPFormula.size_and]
    rcases hm with hm₁ | hm₂
    · have h := ih₁ hm₁
      exact ⟨h.1.trans (depth_le_and_left _ _), by omega⟩
    · have h := ih₂ hm₂
      exact ⟨h.1.trans (depth_le_and_right _ _), by omega⟩

private lemma depth_inst_le_add_rawDepth {p : ℕ} {σ : Type*} (s : DeMorganSchema)
    (ρ : ℕ → ModPFormula p σ) {ℓ₀ : ℕ} (hρ : ∀ m, (ρ m).depth ≤ ℓ₀) :
    (s.inst ρ).depth ≤ ℓ₀ + schemaRawDepth s := by
  induction s with
  | const b => simp [schemaRawDepth]
  | var n => simpa [schemaRawDepth] using hρ n
  | neg s ih =>
    simp only [DeMorganSchema.inst_neg, ModPFormula.depth_neg, schemaRawDepth]
    omega
  | or s₁ s₂ ih₁ ih₂ =>
    simp only [DeMorganSchema.inst_or, ModPFormula.depth_or, schemaRawDepth]
    have h1 := (ModPFormula.orSubdepth_le_depth (s₁.inst ρ)).trans ih₁
    have h2 := (ModPFormula.orSubdepth_le_depth (s₂.inst ρ)).trans ih₂
    omega
  | and s₁ s₂ ih₁ ih₂ =>
    simp only [DeMorganSchema.inst_and, ModPFormula.depth_and, schemaRawDepth]
    have h1 := (ModPFormula.andSubdepth_le_depth (s₁.inst ρ)).trans ih₁
    have h2 := (ModPFormula.andSubdepth_le_depth (s₂.inst ρ)).trans ih₂
    omega

private lemma size_inst_le_mul_bound {p : ℕ} {σ : Type*} (s : DeMorganSchema)
    (ρ : ℕ → ModPFormula p σ) {M : ℕ} (hM : 1 ≤ M) (hρ : ∀ m, (ρ m).size ≤ M) :
    (s.inst ρ).size ≤ schemaNodeSize s * M := by
  induction s with
  | const b => simpa [schemaNodeSize] using hM
  | var n => simpa [schemaNodeSize] using hρ n
  | neg s ih =>
    simp only [DeMorganSchema.inst_neg, ModPFormula.size_neg, schemaNodeSize]
    nlinarith
  | or s₁ s₂ ih₁ ih₂ =>
    simp only [DeMorganSchema.inst_or, ModPFormula.size_or, schemaNodeSize]
    nlinarith
  | and s₁ s₂ ih₁ ih₂ =>
    simp only [DeMorganSchema.inst_and, ModPFormula.size_and, schemaNodeSize]
    nlinarith

private def appendLine {F_calc : FregeCalculus} {p : ℕ} {σ : Type*}
    {H : Finset (ModPFormula p σ)} {ℓ : ℕ}
    (π : ModPFregeProof F_calc p H ℓ) (φ : ModPFormula p σ) (hdepth : φ.depth ≤ ℓ)
    (hstep :
      φ ∈ H ∨
      IsModPAxiom p φ ∨
      ∃ r ∈ F_calc.rules, ∃ ρ : ℕ → ModPFormula p σ,
        φ = r.conclusion.inst ρ ∧ ∀ s ∈ r.premises, s.inst ρ ∈ π.lines) :
    ModPFregeProof F_calc p H ℓ where
  lines := π.lines ++ [φ]
  depth_le ψ hψ := by
    rcases List.mem_append.mp hψ with h | h
    · exact π.depth_le ψ h
    · simp only [List.mem_singleton] at h; exact h ▸ hdepth
  valid k hk := by
    rw [List.length_append, List.length_singleton] at hk
    by_cases hk₁ : k < π.lines.length
    · rw [List.getElem_append_left hk₁]
      rcases π.valid k hk₁ with hH | hax | ⟨r', hr', ρ', hc', hp'⟩
      · exact Or.inl hH
      · exact Or.inr (Or.inl hax)
      · refine Or.inr (Or.inr ⟨r', hr', ρ', hc', fun s hs ↦ ?_⟩)
        obtain ⟨j, hjk, hj⟩ := hp' s hs
        exact ⟨j, hjk, by rw [List.getElem_append_left (lt_trans hjk hk₁)]; exact hj⟩
    · obtain rfl : k = π.lines.length := by omega
      rw [List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      rcases hstep with hH | hax | ⟨r, hr, ρ, hc, hp⟩
      · exact Or.inl hH
      · exact Or.inr (Or.inl hax)
      · refine Or.inr (Or.inr ⟨r, hr, ρ, hc, fun s hs ↦ ?_⟩)
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp (hp s hs)
        exact ⟨j, hj, by rw [List.getElem_append_left hj]; exact hget⟩

private lemma foldr_max_le {α : Type*} (l : List α) (f : α → ℕ) {a : α} (ha : a ∈ l) :
    f a ≤ l.foldr (fun x m ↦ max (f x) m) 0 := by
  induction l with
  | nil => simp at ha
  | cons b t ih =>
    rcases List.mem_cons.mp ha with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

private lemma mem_size_le_proof_size {F_calc : FregeCalculus} {p : ℕ} {σ : Type*}
    {H : Finset (ModPFormula p σ)} {ℓ : ℕ} (π : ModPFregeProof F_calc p H ℓ)
    {φ : ModPFormula p σ} (hφ : φ ∈ π.lines) : φ.size ≤ π.size := by
  rw [ModPFregeProof.size_def]
  have hmem : φ.size ∈ π.lines.map ModPFormula.size := List.mem_map_of_mem hφ
  exact List.le_sum_of_mem hmem

private lemma length_le_proof_size {F_calc : FregeCalculus} {p : ℕ} {σ : Type*}
    {H : Finset (ModPFormula p σ)} {ℓ : ℕ} (π : ModPFregeProof F_calc p H ℓ) :
    π.lines.length ≤ π.size := by
  rw [ModPFregeProof.size_def]
  induction π.lines with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have ha : 1 ≤ a.size := ModPFormula.size_pos a
    omega

/-- Any `ModPFregeProof demorganFrege p H ℓ₀` can be simulated in any implicationally complete
DeMorgan Frege calculus `F_calc` at constant depth `ℓ` depending only on `F_calc` and `ℓ₀` with
syntactic proof size bounded by `C * (π.size + 1) ^ 2` where `C` depends only on `F_calc`. -/
theorem simulate_demorganFrege_of_complete (F_calc : FregeCalculus)
    (hcomp : IsImplicationallyComplete F_calc) :
    ∃ D_max C : ℕ, ∀ (p ℓ₀ : ℕ) {σ : Type*} {H : Finset (ModPFormula p σ)}
      (π : ModPFregeProof demorganFrege p H ℓ₀),
      ∃ π' : ModPFregeProof F_calc p H (ℓ₀ + D_max),
        (∀ φ ∈ π.lines, φ ∈ π'.lines) ∧ π'.size ≤ C * (π.size + 1) ^ 2 := by
  classical
  let ruleDeriv : FregeRule → List DeMorganSchema := fun r ↦
    if hr : r ∈ demorganFrege.rules then
      Classical.choose (hcomp r.premises r.conclusion r.sound)
    else []
  let L_max : ℕ := demorganFrege.rules.foldr (fun r m ↦ max (ruleDeriv r).length m) 0
  let D_max : ℕ := demorganFrege.rules.foldr
    (fun r m ↦ max ((ruleDeriv r).foldr (fun s d ↦ max (schemaRawDepth s) d) 0) m) 0
  let S_max : ℕ := demorganFrege.rules.foldr
    (fun r m ↦ max ((ruleDeriv r).foldr (fun s sz ↦ max (schemaNodeSize s) sz) 0) m) 0
  refine ⟨D_max, L_max * S_max + 2, ?_⟩
  intro p ℓ₀ σ H π
  let stepCost := L_max * S_max * (π.size + 1) + (π.size + 1)
  have hprefix : ∀ (k : ℕ) (hk : k ≤ π.lines.length),
      ∃ π' : ModPFregeProof F_calc p H (ℓ₀ + D_max),
        (∀ j (hj : j < k), π.lines[j]'(lt_of_lt_of_le hj hk) ∈ π'.lines) ∧
        π'.size ≤ k * stepCost := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨{ lines := [], depth_le := fun _ h ↦ by simp at h,
                valid := fun _ h ↦ by simp at h },
        fun _ hj ↦ by omega, by simp [ModPFregeProof.size]⟩
    | succ k ih =>
      obtain ⟨π', hmem', hsz'⟩ := ih (Nat.le_of_lt hk)
      let φ := π.lines[k]
      have hφ_mem : φ ∈ π.lines := List.getElem_mem hk
      have hφ_depth : φ.depth ≤ ℓ₀ := π.depth_le φ hφ_mem
      have hφ_size : φ.size ≤ π.size := mem_size_le_proof_size π hφ_mem
      rcases π.valid k hk with hH | hax | ⟨r, hr, ρ, hconcl, hprems⟩
      · refine ⟨appendLine π' φ (hφ_depth.trans (Nat.le_add_right _ _)) (Or.inl hH),
          fun j hj ↦ ?_, ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
          · exact List.mem_append_left _ (hmem' j hjk)
          · exact List.mem_append_right _ (by simp [φ])
        · simp only [appendLine, ModPFregeProof.size_def, List.map_append, List.map_singleton,
            List.sum_append, List.sum_singleton]
          rw [← ModPFregeProof.size_def]
          have hsc : φ.size ≤ stepCost := by
            have : φ.size ≤ π.size + 1 := by omega
            exact this.trans (Nat.le_add_left _ _)
          calc π'.size + φ.size ≤ k * stepCost + stepCost := by omega
            _ = (k + 1) * stepCost := by ring
      · refine ⟨appendLine π' φ (hφ_depth.trans (Nat.le_add_right _ _)) (Or.inr (Or.inl hax)),
          fun j hj ↦ ?_, ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
          · exact List.mem_append_left _ (hmem' j hjk)
          · exact List.mem_append_right _ (by simp [φ])
        · simp only [appendLine, ModPFregeProof.size_def, List.map_append, List.map_singleton,
            List.sum_append, List.sum_singleton]
          rw [← ModPFregeProof.size_def]
          have hsc : φ.size ≤ stepCost := by
            have : φ.size ≤ π.size + 1 := by omega
            exact this.trans (Nat.le_add_left _ _)
          calc π'.size + φ.size ≤ k * stepCost + stepCost := by omega
            _ = (k + 1) * stepCost := by ring
      · have hspec := Classical.choose_spec (hcomp r.premises r.conclusion r.sound)
        let D : List DeMorganSchema := ruleDeriv r
        have hD_eq : D = Classical.choose (hcomp r.premises r.conclusion r.sound) := by
          simp [D, ruleDeriv, hr]
        have hD_concl : r.conclusion ∈ D := hD_eq ▸ hspec.1
        have hD_valid := hD_eq ▸ hspec.2
        have hL_le : D.length ≤ L_max :=
          foldr_max_le demorganFrege.rules (fun x ↦ (ruleDeriv x).length) hr
        have hD_depth : ∀ s ∈ D, schemaRawDepth s ≤ D_max := fun s hs ↦
          (foldr_max_le D schemaRawDepth hs).trans
            (foldr_max_le demorganFrege.rules
              (fun x ↦ (ruleDeriv x).foldr (fun y d ↦ max (schemaRawDepth y) d) 0) hr)
        have hS_le : ∀ s ∈ D, schemaNodeSize s ≤ S_max := fun s hs ↦
          (foldr_max_le D schemaNodeSize hs).trans
            (foldr_max_le demorganFrege.rules
              (fun x ↦ (ruleDeriv x).foldr (fun y sz ↦ max (schemaNodeSize y) sz) 0) hr)
        let ρ_loc : ℕ → ModPFormula p σ := fun m ↦
          if (r.conclusion :: r.premises).any (schemaOccurs m) then ρ m else .const false
        have hρ_congr : ∀ s ∈ r.conclusion :: r.premises, s.inst ρ_loc = s.inst ρ := by
          intro s hs
          refine inst_congr_of_occurs fun m hm ↦ ?_
          have hany : (r.conclusion :: r.premises).any (schemaOccurs m) = true :=
            List.any_eq_true.mpr ⟨s, hs, hm⟩
          simp only [ρ_loc, hany, ↓reduceIte]
        have hρ_depth : ∀ m, (ρ_loc m).depth ≤ ℓ₀ := by
          intro m
          by_cases hm : (r.conclusion :: r.premises).any (schemaOccurs m) = true
          · simp only [ρ_loc, hm, ↓reduceIte]
            obtain ⟨s, hs, hms⟩ := List.any_eq_true.mp hm
            rcases List.mem_cons.mp hs with rfl | hs_prem
            · exact (occurs_depth_size_le_inst r.conclusion ρ hms).1.trans (hconcl ▸ hφ_depth)
            · obtain ⟨j, hjk, hj⟩ := hprems s hs_prem
              have hj_mem : π.lines[j] ∈ π.lines := List.getElem_mem (lt_trans hjk hk)
              exact (occurs_depth_size_le_inst s ρ hms).1.trans
                (hj ▸ π.depth_le _ hj_mem)
          · simp only [ρ_loc, hm, Bool.false_eq_true, ↓reduceIte, ModPFormula.depth_const]
            exact Nat.zero_le _
        have hρ_size : ∀ m, (ρ_loc m).size ≤ π.size + 1 := by
          intro m
          by_cases hm : (r.conclusion :: r.premises).any (schemaOccurs m) = true
          · simp only [ρ_loc, hm, ↓reduceIte]
            obtain ⟨s, hs, hms⟩ := List.any_eq_true.mp hm
            rcases List.mem_cons.mp hs with rfl | hs_prem
            · have hsz_c : (r.conclusion.inst ρ).size ≤ π.size := by
                dsimp only [φ] at hφ_size; rw [← hconcl]; exact hφ_size
              exact (occurs_depth_size_le_inst r.conclusion ρ hms).2.trans
                (hsz_c.trans (Nat.le_succ _))
            · obtain ⟨j, hjk, hj⟩ := hprems s hs_prem
              have hj_mem : π.lines[j] ∈ π.lines := List.getElem_mem (lt_trans hjk hk)
              exact (occurs_depth_size_le_inst s ρ hms).2.trans
                ((hj ▸ mem_size_le_proof_size π hj_mem).trans (Nat.le_succ _))
          · simp only [ρ_loc, hm, Bool.false_eq_true, ↓reduceIte, ModPFormula.size_const]
            omega
        have inner : ∀ (i : ℕ) (hi : i ≤ D.length),
            ∃ π_i : ModPFregeProof F_calc p H (ℓ₀ + D_max),
              (∀ x ∈ π'.lines, x ∈ π_i.lines) ∧
              (∀ m (hm : m < i), (D[m]'(lt_of_lt_of_le hm hi)).inst ρ_loc ∈ π_i.lines) ∧
              π_i.size ≤ π'.size + i * (S_max * (π.size + 1)) := by
          intro i hi
          induction i with
          | zero => exact ⟨π', fun _ h ↦ h, fun _ hm ↦ by omega, by simp⟩
          | succ i ihi =>
            obtain ⟨π_i, hsub_i, hD_i, hsz_i⟩ := ihi (Nat.le_of_lt hi)
            let ψ_s := D[i]
            have hψ_mem : ψ_s ∈ D := List.getElem_mem hi
            let ψ := ψ_s.inst ρ_loc
            by_cases hprem_s : ψ_s ∈ r.premises
            · refine ⟨π_i, hsub_i, fun m hm ↦ ?_, ?_⟩
              · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hmi | rfl
                · exact hD_i m hmi
                · have heq1 : ψ = ψ_s.inst ρ := hρ_congr ψ_s (List.mem_cons_of_mem _ hprem_s)
                  obtain ⟨j, hjk, hj⟩ := hprems ψ_s hprem_s
                  have hmem_π' : π.lines[j] ∈ π'.lines := hmem' j hjk
                  have hmem_ψ : (D[m]).inst ρ_loc ∈ π_i.lines := by
                    change ψ ∈ π_i.lines
                    rw [heq1, ← hj]
                    exact hsub_i _ hmem_π'
                  exact hmem_ψ
              · exact hsz_i.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ i)) _)
            · rcases hD_valid i hi with hprem_abs | ⟨r', hr', ρ', hconcl', hprems'⟩
              · exact absurd hprem_abs hprem_s
              · have hψ_depth : ψ.depth ≤ ℓ₀ + D_max :=
                  (depth_inst_le_add_rawDepth ψ_s ρ_loc hρ_depth).trans
                    (Nat.add_le_add_left (hD_depth ψ_s hψ_mem) _)
                have hψ_size : ψ.size ≤ S_max * (π.size + 1) :=
                  (size_inst_le_mul_bound ψ_s ρ_loc (by omega) hρ_size).trans
                    (Nat.mul_le_mul_right _ (hS_le ψ_s hψ_mem))
                have hstep : ∃ r' ∈ F_calc.rules, ∃ ρ'' : ℕ → ModPFormula p σ,
                    ψ = r'.conclusion.inst ρ'' ∧ ∀ s ∈ r'.premises, s.inst ρ'' ∈ π_i.lines := by
                  refine ⟨r', hr', fun n ↦ (ρ' n).inst ρ_loc, ?_, ?_⟩
                  · dsimp only [ψ, ψ_s]
                    rw [hconcl', schemaInst_inst]
                  · intro s hs
                    obtain ⟨m, hmi, hm⟩ := hprems' s hs
                    have hmem_m := hD_i m hmi
                    rw [← schemaInst_inst, ← hm]
                    exact hmem_m
                refine ⟨appendLine π_i ψ hψ_depth (Or.inr (Or.inr hstep)),
                  fun x hx ↦ List.mem_append_left _ (hsub_i x hx),
                  fun m hm ↦ ?_, ?_⟩
                · rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hmi | rfl
                  · exact List.mem_append_left _ (hD_i m hmi)
                  · exact List.mem_append_right _ (by dsimp only [ψ, ψ_s]; simp)
                · simp only [appendLine, ModPFregeProof.size_def, List.map_append,
                    List.map_singleton, List.sum_append, List.sum_singleton]
                  rw [← ModPFregeProof.size_def]
                  calc π_i.size + ψ.size
                      ≤ (π'.size + i * (S_max * (π.size + 1))) + S_max * (π.size + 1) := by omega
                    _ = π'.size + (i + 1) * (S_max * (π.size + 1)) := by ring
        obtain ⟨π_next, hsub_next, hD_next, hsz_next⟩ := inner D.length (le_refl _)
        refine ⟨π_next, fun j hj ↦ ?_, ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
          · exact hsub_next _ (hmem' j hjk)
          · obtain ⟨m, hm, hm_eq⟩ := List.mem_iff_getElem.mp hD_concl
            have hmem_m := hD_next m hm
            have hconcl_eq : φ = (D[m]).inst ρ_loc := by
              dsimp only [φ]
              rw [hm_eq, hρ_congr r.conclusion (List.mem_cons_self), hconcl]
            simpa [← hconcl_eq] using hmem_m
        · have hmul_le : D.length * (S_max * (π.size + 1)) ≤ L_max * S_max * (π.size + 1) := by
            calc D.length * (S_max * (π.size + 1))
                ≤ L_max * (S_max * (π.size + 1)) := Nat.mul_le_mul_right _ hL_le
              _ = L_max * S_max * (π.size + 1) := by ring
          calc π_next.size ≤ π'.size + D.length * (S_max * (π.size + 1)) := hsz_next
            _ ≤ k * stepCost + stepCost := by omega
            _ = (k + 1) * stepCost := by ring
  obtain ⟨π', hmem, hsz⟩ := hprefix π.lines.length (le_refl _)
  refine ⟨π', fun φ hφ ↦ ?_, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hφ
    exact hmem j hj
  · have hlen : π.lines.length ≤ π.size := length_le_proof_size π
    have hstep_le : stepCost ≤ (L_max * S_max + 2) * (π.size + 1) := by
      dsimp only [stepCost]
      nlinarith
    calc π'.size ≤ π.lines.length * stepCost := hsz
      _ ≤ (π.size + 1) * ((L_max * S_max + 2) * (π.size + 1)) :=
          Nat.mul_le_mul (hlen.trans (Nat.le_succ _)) hstep_le
      _ = (L_max * S_max + 2) * (π.size + 1) ^ 2 := by ring

end BasisSimulation

end SchematicCompleteness

end Papers.arxiv_2301_10617

