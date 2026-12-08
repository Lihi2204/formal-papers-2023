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
import Mathlib.Data.List.Count
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded-Depth De Morgan and $\mathrm{MOD}_p$ Frege Derivation Combinators

This module develops a size-tracked depth-$\ell$ derivation relation `ProofComplexity.DerivAt`
for the De Morgan Frege calculus augmented with $\mathrm{MOD}_{p, i}$ counting axioms
(`ProofComplexity.demorganFrege`), together with structural combinators for conjunctions,
disjunctions, case splits, and sequential accumulation of $\mathrm{MOD}_{p, i}$ formulas.

## Main declarations

- `ProofComplexity.DerivAt`: inductive witness for depth-$\le \ell$ derivations in `demorganFrege`
  with an explicit syntactic size bound, compiling via `ProofComplexity.DerivAt.toProof` to a
  verified `ProofComplexity.ModPFregeProof demorganFrege p H ℓ`, along with depth monotonicity
  `ProofComplexity.DerivAt.depth_le` and `ProofComplexity.DerivAt.mono_depth`.
- `ProofComplexity.deriv_bigAnd_intro`, `ProofComplexity.deriv_bigAnd_elim`: polynomial-size
  introduction and elimination combinators for iterated conjunctions `ModPFormula.bigAnd`.
- `ProofComplexity.deriv_mem_imp_bigOr`, `ProofComplexity.deriv_bigOr_cases`: polynomial-size
  introduction and case-analysis combinators for iterated disjunctions `ModPFormula.bigOr`.
- `ProofComplexity.deriv_neg_of_mod0_singleton`, `ProofComplexity.deriv_mod0_singleton_of_neg`:
  equivalence between $\neg \varphi$ and $\mathrm{MOD}_{p, 0}([\varphi])$ at depth
  $\ell \ge \mathrm{dp}(\varphi) + 6$.
- `ProofComplexity.deriv_mod_backward_list`, `ProofComplexity.deriv_mod_forward_ctx`,
  `ProofComplexity.deriv_mod0_replicate_p`: sequential $\mathrm{MOD}_{p, i}$ counting combinators
  at depth $\ell \ge 6$ and the $p$-fold repetition rule $\mathrm{MOD}_{p, 0}(x, \dots, x)$.
-/

@[expose] public section

namespace ProofComplexity

section DerivationCombinators

/-- Inductive derivation witness in `demorganFrege` at depth `≤ ℓ` with explicit syntactic size
budget `S`, compiling directly to a verified `ModPFregeProof demorganFrege p H ℓ` of size `≤ S`. -/
inductive DerivAt (p : ℕ) {σ : Type*} (H : Finset (ModPFormula p σ)) (ℓ : ℕ) :
    ModPFormula p σ → ℕ → Prop where
  | hyp {φ : ModPFormula p σ} (hmem : φ ∈ H) (hd : φ.depth ≤ ℓ) : DerivAt p H ℓ φ φ.size
  | modAx {φ : ModPFormula p σ} (hax : IsModPAxiom p φ) (hd : φ.depth ≤ ℓ) :
      DerivAt p H ℓ φ φ.size
  | rule2 (idx : ℕ) (hidx : idx < demorganFrege.rules.length)
      (ρ : ℕ → ModPFormula p σ) {ψ₁ ψ₂ φ : ModPFormula p σ} {s₁ s₂ : ℕ}
      (hd₁ : DerivAt p H ℓ ψ₁ s₁) (hd₂ : DerivAt p H ℓ ψ₂ s₂)
      (hprems : ((demorganFrege.rules[idx]'hidx).premises.map (·.inst ρ)) = [ψ₁, ψ₂])
      (hconcl : φ = (demorganFrege.rules[idx]'hidx).conclusion.inst ρ)
      (hd : φ.depth ≤ ℓ) : DerivAt p H ℓ φ (s₁ + s₂ + φ.size)
  | rule3 (idx : ℕ) (hidx : idx < demorganFrege.rules.length)
      (ρ : ℕ → ModPFormula p σ) {ψ₁ ψ₂ ψ₃ φ : ModPFormula p σ} {s₁ s₂ s₃ : ℕ}
      (hd₁ : DerivAt p H ℓ ψ₁ s₁) (hd₂ : DerivAt p H ℓ ψ₂ s₂) (hd₃ : DerivAt p H ℓ ψ₃ s₃)
      (hprems : ((demorganFrege.rules[idx]'hidx).premises.map (·.inst ρ)) = [ψ₁, ψ₂, ψ₃])
      (hconcl : φ = (demorganFrege.rules[idx]'hidx).conclusion.inst ρ)
      (hd : φ.depth ≤ ℓ) : DerivAt p H ℓ φ (s₁ + s₂ + s₃ + φ.size)
  | rule (idx : ℕ) (hidx : idx < demorganFrege.rules.length)
      (ρ : ℕ → ModPFormula p σ) {φ : ModPFormula p σ} (M : ℕ)
      (hprems : ∀ s ∈ (demorganFrege.rules[idx]'hidx).premises, DerivAt p H ℓ (s.inst ρ) M)
      (hconcl : φ = (demorganFrege.rules[idx]'hidx).conclusion.inst ρ)
      (hd : φ.depth ≤ ℓ) :
      DerivAt p H ℓ φ ((demorganFrege.rules[idx]'hidx).premises.length * M + φ.size)
  | mono {φ : ModPFormula p σ} {s s' : ℕ} (hd : DerivAt p H ℓ φ s) (hle : s ≤ s') :
      DerivAt p H ℓ φ s'

/-- Every formula derived by `DerivAt p H ℓ φ S` has alternating depth at most `ℓ`. -/
theorem DerivAt.depth_le {p ℓ : ℕ} {σ : Type*} {H : Finset (ModPFormula p σ)}
    {φ : ModPFormula p σ} {S : ℕ} (h : DerivAt p H ℓ φ S) : φ.depth ≤ ℓ := by
  induction h with
  | hyp _ hd => exact hd
  | modAx _ hd => exact hd
  | rule2 _ _ _ _ _ _ _ hd => exact hd
  | rule3 _ _ _ _ _ _ _ _ hd => exact hd
  | rule _ _ _ _ _ _ hd => exact hd
  | mono _ _ ih => exact ih

/-- Weakening the alternating depth bound from `ℓ₁` to `ℓ₂` preserves derivations. -/
theorem DerivAt.mono_depth {p ℓ₁ ℓ₂ : ℕ} {σ : Type*} {H : Finset (ModPFormula p σ)}
    {φ : ModPFormula p σ} {S : ℕ} (h : DerivAt p H ℓ₁ φ S) (hℓ : ℓ₁ ≤ ℓ₂) :
    DerivAt p H ℓ₂ φ S := by
  induction h with
  | hyp hm hd => exact .hyp hm (le_trans hd hℓ)
  | modAx ha hd => exact .modAx ha (le_trans hd hℓ)
  | rule2 idx hidx ρ _ _ hp hc hd ih₁ ih₂ =>
    exact .rule2 idx hidx ρ ih₁ ih₂ hp hc (le_trans hd hℓ)
  | rule3 idx hidx ρ _ _ _ hp hc hd ih₁ ih₂ ih₃ =>
    exact .rule3 idx hidx ρ ih₁ ih₂ ih₃ hp hc (le_trans hd hℓ)
  | rule idx hidx ρ M _ hc hd ih => exact .rule idx hidx ρ M ih hc (le_trans hd hℓ)
  | mono _ hle ih => exact .mono ih hle

private def proofAppend {F : FregeCalculus} {p : ℕ} {σ : Type*}
    {H : Finset (ModPFormula p σ)} {ℓ : ℕ}
    (π₁ π₂ : ModPFregeProof F p H ℓ) : ModPFregeProof F p H ℓ where
  lines := π₁.lines ++ π₂.lines
  depth_le φ hφ := (List.mem_append.mp hφ).elim (π₁.depth_le φ) (π₂.depth_le φ)
  valid k hk := by
    rw [List.length_append] at hk
    by_cases hk₁ : k < π₁.lines.length
    · rw [List.getElem_append_left hk₁]
      rcases π₁.valid k hk₁ with hH | hax | ⟨r, hr, ρ, hconcl, hprem⟩
      · exact Or.inl hH
      · exact Or.inr (Or.inl hax)
      · refine Or.inr (Or.inr ⟨r, hr, ρ, hconcl, fun s hs ↦ ?_⟩)
        rcases hprem s hs with ⟨j, hjk, hj⟩
        exact ⟨j, hjk, by rw [List.getElem_append_left (lt_trans hjk hk₁)]; exact hj⟩
    · rw [List.getElem_append_right (by omega)]
      rcases π₂.valid (k - π₁.lines.length) (by omega) with hH | hax | ⟨r, hr, ρ, hconcl, hprem⟩
      · exact Or.inl hH
      · exact Or.inr (Or.inl hax)
      · refine Or.inr (Or.inr ⟨r, hr, ρ, hconcl, fun s hs ↦ ?_⟩)
        rcases hprem s hs with ⟨j, hjk, hj⟩
        refine ⟨π₁.lines.length + j, by omega, ?_⟩
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simpa [Nat.add_sub_cancel_left] using hj

private def proofExtendRule {F : FregeCalculus} {p : ℕ} {σ : Type*}
    {H : Finset (ModPFormula p σ)} {ℓ : ℕ}
    (π : ModPFregeProof F p H ℓ) {r : FregeRule} (hr : r ∈ F.rules)
    (ρ : ℕ → ModPFormula p σ) {φ : ModPFormula p σ} (hconcl : φ = r.conclusion.inst ρ)
    (hdepth : φ.depth ≤ ℓ) (hprems : ∀ s ∈ r.premises, s.inst ρ ∈ π.lines) :
    ModPFregeProof F p H ℓ where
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
        rcases hp' s hs with ⟨j, hjk, hj⟩
        exact ⟨j, hjk, by rw [List.getElem_append_left (lt_trans hjk hk₁)]; exact hj⟩
    · obtain rfl : k = π.lines.length := by omega
      rw [List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      refine Or.inr (Or.inr ⟨r, hr, ρ, hconcl, fun s hs ↦ ?_⟩)
      rcases List.mem_iff_getElem.mp (hprems s hs) with ⟨j, hj, hget⟩
      exact ⟨j, hj, by rw [List.getElem_append_left hj]; exact hget⟩

private lemma exists_proof_list {p ℓ : ℕ} {σ : Type*} {H : Finset (ModPFormula p σ)}
    (L : List (ModPFormula p σ)) (M : ℕ)
    (hL : ∀ ψ ∈ L, ∃ π : ModPFregeProof demorganFrege p H ℓ, π.Proves ψ ∧ π.size ≤ M) :
    ∃ π : ModPFregeProof demorganFrege p H ℓ,
      (∀ ψ ∈ L, ψ ∈ π.lines) ∧ π.size ≤ L.length * M := by
  induction L with
  | nil =>
    exact ⟨⟨[], by simp, fun _ hk ↦ by simp at hk⟩, by simp, by simp [ModPFregeProof.size_def]⟩
  | cons ψ L ih =>
    rcases hL ψ List.mem_cons_self with ⟨π₁, hp₁, hs₁⟩
    rcases ih (fun χ hχ ↦ hL χ (List.mem_cons_of_mem _ hχ)) with ⟨π₂, hp₂, hs₂⟩
    refine ⟨proofAppend π₁ π₂, fun χ hχ ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hχ with rfl | htail
      · exact List.mem_append_left _ hp₁
      · exact List.mem_append_right _ (hp₂ χ htail)
    · simp only [ModPFregeProof.size_def] at hs₁ hs₂
      simp only [proofAppend, ModPFregeProof.size_def, List.map_append, List.sum_append,
        List.length_cons, Nat.add_mul, one_mul]
      omega

/-- Compile a `DerivAt` witness into a concrete `ModPFregeProof demorganFrege p H ℓ` of size
at most `S`. -/
theorem DerivAt.toProof {p ℓ : ℕ} {σ : Type*} {H : Finset (ModPFormula p σ)}
    {φ : ModPFormula p σ} {S : ℕ} (h : DerivAt p H ℓ φ S) :
    ∃ π : ModPFregeProof demorganFrege p H ℓ, π.Proves φ ∧ π.size ≤ S := by
  induction h with
  | @hyp φ hmem hd =>
    refine ⟨⟨[φ], fun ψ hψ ↦ ?_, fun k hk ↦ ?_⟩,
      by simp [ModPFregeProof.Proves_def], by simp [ModPFregeProof.size_def]⟩
    · simp only [List.mem_singleton] at hψ; exact hψ ▸ hd
    · simp only [List.length_singleton] at hk; obtain rfl : k = 0 := by omega
      exact Or.inl hmem
  | @modAx φ hax hd =>
    refine ⟨⟨[φ], fun ψ hψ ↦ ?_, fun k hk ↦ ?_⟩,
      by simp [ModPFregeProof.Proves_def], by simp [ModPFregeProof.size_def]⟩
    · simp only [List.mem_singleton] at hψ; exact hψ ▸ hd
    · simp only [List.length_singleton] at hk; obtain rfl : k = 0 := by omega
      exact Or.inr (Or.inl hax)
  | rule2 idx hidx ρ _ _ hprems hconcl hd ih₁ ih₂ =>
    rcases ih₁ with ⟨π₁, hp₁, hs₁⟩; rcases ih₂ with ⟨π₂, hp₂, hs₂⟩
    refine ⟨proofExtendRule (proofAppend π₁ π₂) (List.getElem_mem hidx) ρ hconcl hd (fun s hs ↦ ?_),
      by simp [proofExtendRule, ModPFregeProof.Proves_def], ?_⟩
    · have hm := hprems ▸ List.mem_map_of_mem hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      exact hm.elim (· ▸ List.mem_append_left _ hp₁) (· ▸ List.mem_append_right _ hp₂)
    · simp only [ModPFregeProof.size_def] at hs₁ hs₂
      simp only [proofExtendRule, proofAppend, ModPFregeProof.size_def, List.map_append,
        List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      omega
  | rule3 idx hidx ρ _ _ _ hprems hconcl hd ih₁ ih₂ ih₃ =>
    rcases ih₁ with ⟨π₁, hp₁, hs₁⟩; rcases ih₂ with ⟨π₂, hp₂, hs₂⟩
    rcases ih₃ with ⟨π₃, hp₃, hs₃⟩
    refine ⟨proofExtendRule (proofAppend (proofAppend π₁ π₂) π₃) (List.getElem_mem hidx) ρ hconcl hd
        (fun s hs ↦ ?_), by simp [proofExtendRule, ModPFregeProof.Proves_def], ?_⟩
    · have hm := hprems ▸ List.mem_map_of_mem hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · exact List.mem_append_left _ (List.mem_append_left _ hp₁)
      · exact List.mem_append_left _ (List.mem_append_right _ hp₂)
      · exact List.mem_append_right _ hp₃
    · simp only [ModPFregeProof.size_def] at hs₁ hs₂ hs₃
      simp only [proofExtendRule, proofAppend, ModPFregeProof.size_def, List.map_append,
        List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      omega
  | rule idx hidx ρ M _ hconcl hd ih =>
    have hlist : ∀ ψ ∈ (demorganFrege.rules[idx]'hidx).premises.map (·.inst ρ),
        ∃ π : ModPFregeProof demorganFrege p H ℓ, π.Proves ψ ∧ π.size ≤ M := by
      intro ψ hψ; rcases List.mem_map.mp hψ with ⟨s, hs, rfl⟩; exact ih s hs
    rcases exists_proof_list _ M hlist with ⟨π₀, hp₀, hs₀⟩
    refine ⟨proofExtendRule π₀ (List.getElem_mem hidx) ρ hconcl hd
        (fun s hs ↦ hp₀ _ (List.mem_map_of_mem hs)),
      by simp [proofExtendRule, ModPFregeProof.Proves_def], ?_⟩
    simp only [List.length_map, ModPFregeProof.size_def] at hs₀
    simp only [proofExtendRule, ModPFregeProof.size_def, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    omega
  | mono _ hle ih =>
    rcases ih with ⟨π, hp, hs⟩
    exact ⟨π, hp, le_trans hs hle⟩

/-- Four-variable schematic substitution `ℕ → ModPFormula p σ`. -/
def mkRho4 {p : ℕ} {σ : Type*}
    (f₀ f₁ f₂ f₃ : ModPFormula p σ) : ℕ → ModPFormula p σ
  | 0 => f₀ | 1 => f₁ | 2 => f₂ | 3 => f₃ | _ => .const false

@[simp] theorem mkRho4_0 {p : ℕ} {σ : Type*} (f₀ f₁ f₂ f₃ : ModPFormula p σ) :
    mkRho4 f₀ f₁ f₂ f₃ 0 = f₀ := rfl

@[simp] theorem mkRho4_1 {p : ℕ} {σ : Type*} (f₀ f₁ f₂ f₃ : ModPFormula p σ) :
    mkRho4 f₀ f₁ f₂ f₃ 1 = f₁ := rfl

@[simp] theorem mkRho4_2 {p : ℕ} {σ : Type*} (f₀ f₁ f₂ f₃ : ModPFormula p σ) :
    mkRho4 f₀ f₁ f₂ f₃ 2 = f₂ := rfl

@[simp] theorem mkRho4_3 {p : ℕ} {σ : Type*} (f₀ f₁ f₂ f₃ : ModPFormula p σ) :
    mkRho4 f₀ f₁ f₂ f₃ 3 = f₃ := rfl

/-- Zero-premise rule application in `DerivAt`. -/
theorem deriv_rule0 {p ℓ : ℕ} {σ : Type*} {H : Finset (ModPFormula p σ)}
    (idx : ℕ) (hidx : idx < demorganFrege.rules.length)
    (ρ : ℕ → ModPFormula p σ) {φ : ModPFormula p σ}
    (hprems : (demorganFrege.rules[idx]'hidx).premises = [])
    (hconcl : φ = (demorganFrege.rules[idx]'hidx).conclusion.inst ρ)
    (hd : φ.depth ≤ ℓ) : DerivAt p H ℓ φ φ.size :=
  .mono (.rule idx hidx ρ 0 (by simp [hprems]) hconcl hd) (by simp [hprems])

/-- Single-premise rule application in `DerivAt`. -/
theorem deriv_rule1 {p ℓ : ℕ} {σ : Type*} {H : Finset (ModPFormula p σ)}
    (idx : ℕ) (hidx : idx < demorganFrege.rules.length)
    (ρ : ℕ → ModPFormula p σ) {ψ₁ φ : ModPFormula p σ} {s₁ : ℕ}
    (hd₁ : DerivAt p H ℓ ψ₁ s₁)
    (hprems : ((demorganFrege.rules[idx]'hidx).premises.map (·.inst ρ)) = [ψ₁])
    (hconcl : φ = (demorganFrege.rules[idx]'hidx).conclusion.inst ρ)
    (hd : φ.depth ≤ ℓ) : DerivAt p H ℓ φ (s₁ + φ.size) := by
  refine .mono (.rule idx hidx ρ s₁ (fun s hs ↦ ?_) hconcl hd) ?_
  · have hm := hprems ▸ List.mem_map_of_mem hs
    simp only [List.mem_singleton] at hm; exact hm ▸ hd₁
  · have hl : (demorganFrege.rules[idx]'hidx).premises.length = 1 := by
      have := congrArg List.length hprems; simpa using this
    rw [hl]; omega

/-- Derivation of `ModPFormula.const true` of size `1`. -/
theorem deriv_const_true {p ℓ : ℕ} {σ : Type*} {H : Finset (ModPFormula p σ)} :
    DerivAt p H ℓ (.const true) 1 :=
  deriv_rule0 0 (by decide) (mkRho4 (.const true) (.const false) (.const false) (.const false))
    rfl rfl (by simp)

/-- Derivation of `(ModPFormula.const false).neg` of size `2`. -/
theorem deriv_neg_const_false {p ℓ : ℕ} {σ : Type*} {H : Finset (ModPFormula p σ)}
    (hℓ : 1 ≤ ℓ) :
    DerivAt p H ℓ ((ModPFormula.const false).neg) 2 :=
  deriv_rule0 1 (by decide) (mkRho4 (.const false) (.const false) (.const false) (.const false))
    rfl rfl (by simpa using hℓ)

/-- Derivation of the excluded middle instance `A.neg.or A` of size `2 * A.size + 2`. -/
theorem deriv_em {p ℓ : ℕ} {σ : Type*} {H : Finset (ModPFormula p σ)}
    (A : ModPFormula p σ) (hd : (A.neg.or A).depth ≤ ℓ) :
    DerivAt p H ℓ (A.neg.or A) (2 * A.size + 2) := by
  refine .mono (deriv_rule0 10 (by decide) (mkRho4 A A A A) rfl rfl hd) ?_
  simp; omega

/-- Ex falso quodlibet from `ModPFormula.const false`. -/
theorem deriv_exFalso {p ℓ : ℕ} {σ : Type*} {H : Finset (ModPFormula p σ)}
    {S : ℕ} (h : DerivAt p H ℓ (.const false) S) (A : ModPFormula p σ) (hd : A.depth ≤ ℓ) :
    DerivAt p H ℓ A (S + A.size) :=
  deriv_rule1 11 (by decide) (mkRho4 A A A A) h rfl rfl hd

/-- Derivation of `ModPFormula.const false` from `A` and `A.neg`. -/
theorem deriv_contradiction {p ℓ : ℕ} {σ : Type*} {H : Finset (ModPFormula p σ)}
    {A : ModPFormula p σ} {S₁ S₂ : ℕ}
    (h₁ : DerivAt p H ℓ A S₁) (h₂ : DerivAt p H ℓ A.neg S₂) :
    DerivAt p H ℓ (.const false) (S₁ + S₂ + 1) :=
  .rule2 12 (by decide) (mkRho4 A A A A) h₁ h₂ rfl rfl (by simp)

/-- Conjunction introduction in `DerivAt`. -/
theorem deriv_and_intro {p ℓ : ℕ} {σ : Type*} {H : Finset (ModPFormula p σ)}
    {A B : ModPFormula p σ} {S₁ S₂ : ℕ}
    (h₁ : DerivAt p H ℓ A S₁) (h₂ : DerivAt p H ℓ B S₂) (hd : (A.and B).depth ≤ ℓ) :
    DerivAt p H ℓ (A.and B) (S₁ + S₂ + (A.and B).size) :=
  .rule2 3 (by decide) (mkRho4 A B A A) h₁ h₂ rfl rfl hd

/-- Left conjunction elimination in `DerivAt`. -/
theorem deriv_and_left {p ℓ : ℕ} {σ : Type*} {H : Finset (ModPFormula p σ)}
    {A B : ModPFormula p σ} {S : ℕ} (h : DerivAt p H ℓ (A.and B) S) (hd : A.depth ≤ ℓ) :
    DerivAt p H ℓ A (S + A.size) :=
  deriv_rule1 4 (by decide) (mkRho4 A B A A) h rfl rfl hd

/-- Right conjunction elimination in `DerivAt`. -/
theorem deriv_and_right {p ℓ : ℕ} {σ : Type*} {H : Finset (ModPFormula p σ)}
    {A B : ModPFormula p σ} {S : ℕ} (h : DerivAt p H ℓ (A.and B) S) (hd : B.depth ≤ ℓ) :
    DerivAt p H ℓ B (S + B.size) :=
  deriv_rule1 5 (by decide) (mkRho4 A B A A) h rfl rfl hd

/-- Left disjunction introduction in `DerivAt`. -/
theorem deriv_or_left {p ℓ : ℕ} {σ : Type*} {H : Finset (ModPFormula p σ)}
    {A : ModPFormula p σ} (B : ModPFormula p σ) {S : ℕ}
    (h : DerivAt p H ℓ A S) (hd : (A.or B).depth ≤ ℓ) :
    DerivAt p H ℓ (A.or B) (S + (A.or B).size) :=
  deriv_rule1 6 (by decide) (mkRho4 A B A A) h rfl rfl hd

/-- Right disjunction introduction in `DerivAt`. -/
theorem deriv_or_right {p ℓ : ℕ} {σ : Type*} {H : Finset (ModPFormula p σ)}
    (A : ModPFormula p σ) {B : ModPFormula p σ} {S : ℕ}
    (h : DerivAt p H ℓ B S) (hd : (A.or B).depth ≤ ℓ) :
    DerivAt p H ℓ (A.or B) (S + (A.or B).size) :=
  deriv_rule1 7 (by decide) (mkRho4 A B A A) h rfl rfl hd

/-- Iterated conjunction introduction `ModPFormula.bigAnd l` from uniform derivations of its
conjuncts. -/
theorem deriv_bigAnd_intro {p ℓ : ℕ} {σ : Type*} {H : Finset (ModPFormula p σ)}
    (l : List (ModPFormula p σ)) {M : ℕ}
    (hd : ∀ φ ∈ l, φ.depth + 1 ≤ ℓ)
    (hmem : ∀ φ ∈ l, DerivAt p H ℓ φ M) :
    DerivAt p H ℓ (ModPFormula.bigAnd l)
      ((l.length + 1) * (M + (ModPFormula.bigAnd l).size + 1)) := by
  induction l with
  | nil =>
    refine .mono deriv_const_true ?_; simp
  | cons φ l ih =>
    cases l with
    | nil =>
      refine .mono (hmem φ (by simp)) ?_; simp; omega
    | cons ψ l' =>
      have hℓ1 : 1 ≤ ℓ := by have := hd φ List.mem_cons_self; omega
      have hd_tail : (ModPFormula.bigAnd (ψ :: l')).depth ≤ ℓ := by
        simpa [Nat.sub_add_cancel hℓ1] using
          ModPFormula.depth_bigAnd_le (d := ℓ - 1) fun χ hχ ↦ by
            have := hd χ (List.mem_cons_of_mem _ hχ); omega
      have hd_all : (φ.and (ModPFormula.bigAnd (ψ :: l'))).depth ≤ ℓ := by
        have h_big := ModPFormula.depth_bigAnd_le (d := ℓ - 1) (l := φ :: ψ :: l')
          fun χ hχ ↦ by have := hd χ hχ; omega
        change (ModPFormula.bigAnd (φ :: ψ :: l')).depth ≤ ℓ
        omega
      have ih' := ih (fun χ hχ ↦ hd χ (List.mem_cons_of_mem _ hχ))
        (fun χ hχ ↦ hmem χ (List.mem_cons_of_mem _ hχ))
      have hstep := deriv_and_intro (hmem φ (by simp)) ih' hd_all
      refine .mono hstep ?_
      have hsize : (ModPFormula.bigAnd (ψ :: l')).size ≤
          (ModPFormula.bigAnd (φ :: ψ :: l')).size := by simp; omega
      simp only [ModPFormula.bigAnd_cons_cons, List.length_cons] at hsize ⊢
      nlinarith

/-- Iterated conjunction elimination extracting `φ ∈ l` from `ModPFormula.bigAnd l`. -/
theorem deriv_bigAnd_elim {p ℓ : ℕ} {σ : Type*} {H : Finset (ModPFormula p σ)}
    {l : List (ModPFormula p σ)} {S : ℕ}
    (hd : ∀ ψ ∈ l, ψ.depth ≤ ℓ)
    (h : DerivAt p H ℓ (ModPFormula.bigAnd l) S)
    {φ : ModPFormula p σ} (hφ : φ ∈ l) :
    DerivAt p H ℓ φ (S + l.length * (ModPFormula.bigAnd l).size) := by
  induction l generalizing S with
  | nil => simp at hφ
  | cons ψ l ih =>
    cases l with
    | nil =>
      simp only [List.mem_singleton] at hφ; subst hφ
      exact .mono h (by omega)
    | cons χ l' =>
      rcases List.mem_cons.mp hφ with rfl | htail
      · have hleft := deriv_and_left h (hd φ (by simp))
        refine .mono hleft ?_
        simp only [ModPFormula.bigAnd_cons_cons, ModPFormula.size_and, List.length_cons]
        nlinarith
      · have h_ell : (ModPFormula.bigAnd (ψ :: χ :: l')).depth ≤ ℓ := h.depth_le
        have h_sub : (ModPFormula.bigAnd (χ :: l')).andSubdepth ≤ ℓ - 1 := by
          simp only [ModPFormula.bigAnd_cons_cons, ModPFormula.depth_and] at h_ell
          have := le_max_right ψ.andSubdepth (ModPFormula.bigAnd (χ :: l')).andSubdepth
          omega
        have hd_tail : (ModPFormula.bigAnd (χ :: l')).depth ≤ ℓ := by
          cases l' with
          | nil => exact hd χ (by simp)
          | cons ξ l'' =>
            have hpos : 1 ≤ ℓ := by
              simp only [ModPFormula.bigAnd_cons_cons, ModPFormula.depth_and] at h_ell; omega
            rw [ModPFormula.bigAnd_cons_cons, ModPFormula.depth_and]
            rw [ModPFormula.bigAnd_cons_cons, ModPFormula.andSubdepth_and] at h_sub
            omega
        have hright := deriv_and_right h hd_tail
        have ih' := ih (fun ξ hξ ↦ hd ξ (List.mem_cons_of_mem _ hξ)) hright htail
        refine .mono ih' ?_
        simp only [ModPFormula.bigAnd_cons_cons, ModPFormula.size_and, List.length_cons]
        nlinarith

/-- Derivation of `φ.neg.or (ModPFormula.bigOr l)` for any member `φ ∈ l`. -/
theorem deriv_mem_imp_bigOr {p ℓ : ℕ} {σ : Type*} {H : Finset (ModPFormula p σ)}
    (l : List (ModPFormula p σ)) (hd : ∀ ψ ∈ l, ψ.depth + 2 ≤ ℓ)
    {φ : ModPFormula p σ} (hφ : φ ∈ l) :
    DerivAt p H ℓ (φ.neg.or (ModPFormula.bigOr l))
      ((l.length + 1) * (φ.size + (ModPFormula.bigOr l).size + 4)) := by
  induction l with
  | nil => simp at hφ
  | cons ψ l ih =>
    have hℓ2 : 2 ≤ ℓ := by have := hd φ hφ; omega
    have hd_or : (ModPFormula.bigOr (ψ :: l)).depth ≤ ℓ - 1 := by
      have := ModPFormula.depth_bigOr_le (d := ℓ - 2) (l := ψ :: l) fun χ hχ ↦ by
        have := hd χ hχ; omega
      omega
    have hdφ : φ.depth ≤ ℓ - 2 := by have := hd φ hφ; omega
    cases l with
    | nil =>
      simp only [List.mem_singleton] at hφ; subst hφ
      have hem := deriv_em (H := H) (ℓ := ℓ) φ (by
        simp only [ModPFormula.depth_or, ModPFormula.orSubdepth_neg]
        have := ModPFormula.orSubdepth_le_depth φ; omega)
      refine .mono hem ?_; simp; omega
    | cons χ l' =>
      have hd_goal : (φ.neg.or (ψ.or (ModPFormula.bigOr (χ :: l')))).depth ≤ ℓ := by
        change (φ.neg.or (ModPFormula.bigOr (ψ :: χ :: l'))).depth ≤ ℓ
        simp only [ModPFormula.depth_or, ModPFormula.orSubdepth_neg]
        have := le_trans (ModPFormula.orSubdepth_le_depth (ModPFormula.bigOr (ψ :: χ :: l'))) hd_or
        omega
      rcases List.mem_cons.mp hφ with rfl | htail
      · have h0 : DerivAt p H ℓ (φ.neg.or (φ.or (ModPFormula.bigOr (χ :: l'))))
            ((φ.neg.or (φ.or (ModPFormula.bigOr (χ :: l')))).size) :=
          deriv_rule0 45 (by decide) (mkRho4 φ (ModPFormula.bigOr (χ :: l')) φ φ) rfl rfl hd_goal
        refine .mono h0 ?_
        simp only [ModPFormula.bigOr_cons_cons, ModPFormula.size_or, ModPFormula.size_neg,
          List.length_cons]
        nlinarith
      · have ih' := ih (fun ξ hξ ↦ hd ξ (List.mem_cons_of_mem _ hξ)) htail
        have hstep : DerivAt p H ℓ (φ.neg.or (ψ.or (ModPFormula.bigOr (χ :: l'))))
            (_ + (φ.neg.or (ψ.or (ModPFormula.bigOr (χ :: l')))).size) :=
          deriv_rule1 46 (by decide) (mkRho4 φ.neg ψ (ModPFormula.bigOr (χ :: l')) φ) ih'
            rfl rfl hd_goal
        refine .mono hstep ?_
        simp only [ModPFormula.bigOr_cons_cons, ModPFormula.size_or, ModPFormula.size_neg,
          List.length_cons]
        nlinarith

private lemma deriv_bigOr_cases_aux {p ℓ : ℕ} {σ : Type*} {H : Finset (ModPFormula p σ)}
    (t : List (ModPFormula p σ)) {C : ModPFormula p σ} {St M : ℕ}
    (hdt : ∀ ξ ∈ t, ξ.depth + 2 ≤ ℓ) (hdC : C.depth + 1 ≤ ℓ)
    (hct : ∀ ξ ∈ t, DerivAt p H ℓ (ξ.neg.or C) M)
    (hSt : DerivAt p H ℓ ((ModPFormula.bigOr t).or C) St) :
    DerivAt p H ℓ C
      (St + (t.length + 1) * (M + (ModPFormula.bigOr t).size + 2 * C.size + 4)) := by
  have hC_sub : C.orSubdepth ≤ C.depth := ModPFormula.orSubdepth_le_depth C
  induction t generalizing St with
  | nil =>
    have hcomm : DerivAt p H ℓ (C.or (.const false)) (St + (C.or (.const false)).size) :=
      deriv_rule1 8 (by decide) (mkRho4 (.const false) C C C) hSt rfl rfl (by
        simp only [ModPFormula.depth_or, ModPFormula.orSubdepth_const]; omega)
    have helim : DerivAt p H ℓ C (St + (C.or (.const false)).size + C.size) :=
      deriv_rule1 13 (by decide) (mkRho4 C C C C) hcomm rfl rfl (by omega)
    refine .mono helim ?_; simp; omega
  | cons a u ihu =>
    cases u with
    | nil =>
      have hcut1 : DerivAt p H ℓ (C.or C) (St + M + (C.or C).size) :=
        .rule2 9 (by decide) (mkRho4 a C C C) hSt (hct a (by simp)) rfl rfl (by
          simp only [ModPFormula.depth_or]; omega)
      have hidem : DerivAt p H ℓ C (St + M + (C.or C).size + C.size) :=
        deriv_rule1 48 (by decide) (mkRho4 C C C C) hcut1 rfl rfl (by omega)
      refine .mono hidem ?_; simp; omega
    | cons b u' =>
      have hℓ2 : 2 ≤ ℓ := by have := hdt a List.mem_cons_self; omega
      have hd_rem : ((ModPFormula.bigOr (b :: u')).or C).depth ≤ ℓ := by
        simp only [ModPFormula.depth_or]
        have h1 : (ModPFormula.bigOr (b :: u')).orSubdepth ≤ ℓ - 1 := by
          refine le_trans (ModPFormula.orSubdepth_le_depth _) ?_
          have := ModPFormula.depth_bigOr_le (d := ℓ - 2) (l := b :: u') fun ξ hξ ↦ by
            have := hdt ξ (List.mem_cons_of_mem _ hξ); omega
          omega
        omega
      have hstep : DerivAt p H ℓ ((ModPFormula.bigOr (b :: u')).or C)
          (St + M + ((ModPFormula.bigOr (b :: u')).or C).size) :=
        .rule2 47 (by decide) (mkRho4 a (ModPFormula.bigOr (b :: u')) C C)
          hSt (hct a (by simp)) rfl rfl hd_rem
      have ih' := ihu (fun ξ hξ ↦ hdt ξ (List.mem_cons_of_mem _ hξ))
        (fun ξ hξ ↦ hct ξ (List.mem_cons_of_mem _ hξ)) hstep
      refine .mono ih' ?_
      simp only [ModPFormula.bigOr_cons_cons, ModPFormula.size_or, List.length_cons]
      nlinarith

/-- Disjunction elimination by case split over `ModPFormula.bigOr l`. -/
theorem deriv_bigOr_cases {p ℓ : ℕ} {σ : Type*} {H : Finset (ModPFormula p σ)}
    {l : List (ModPFormula p σ)} {C : ModPFormula p σ} {S₀ M : ℕ}
    (hdl : ∀ ψ ∈ l, ψ.depth + 2 ≤ ℓ) (hdC : C.depth + 1 ≤ ℓ)
    (hor : DerivAt p H ℓ (ModPFormula.bigOr l) S₀)
    (hcases : ∀ ψ ∈ l, DerivAt p H ℓ (ψ.neg.or C) M) :
    DerivAt p H ℓ C
      (S₀ + (l.length + 2) * (M + (ModPFormula.bigOr l).size + 2 * C.size + 4)) := by
  have hC_sub : C.orSubdepth ≤ C.depth := ModPFormula.orSubdepth_le_depth C
  have horC := deriv_or_left C hor (by
    simp only [ModPFormula.depth_or]
    have h1 : (ModPFormula.bigOr l).orSubdepth ≤ ℓ - 1 := by
      cases l with
      | nil => simp
      | cons ψ l' =>
        have hℓ2 : 2 ≤ ℓ := by have := hdl ψ List.mem_cons_self; omega
        refine le_trans (ModPFormula.orSubdepth_le_depth _) ?_
        have := ModPFormula.depth_bigOr_le (d := ℓ - 2) (l := ψ :: l') fun χ hχ ↦ by
          have := hdl χ hχ; omega
        omega
    omega)
  refine .mono (deriv_bigOr_cases_aux l hdl hdC hcases horC) ?_
  simp only [ModPFormula.size_or]; nlinarith

end DerivationCombinators

section ModPCombinators

private lemma isModPAx_empty_zero (p : ℕ) {σ : Type*} :
    IsModPAxiom p (ModPFormula.mod 0 ([] : List (ModPFormula p σ))) := Or.inl rfl

private lemma isModPAx_empty_ne (p : ℕ) {σ : Type*} {i : ZMod p} (hi : i ≠ 0) :
    IsModPAxiom p ((ModPFormula.mod i ([] : List (ModPFormula p σ))).neg) :=
  Or.inr (Or.inl ⟨i, hi, rfl⟩)

private lemma sizeList_append_singleton {p : ℕ} {σ : Type*}
    (Γ : List (ModPFormula p σ)) (ψ : ModPFormula p σ) :
    ModPFormula.sizeList (Γ ++ [ψ]) = ModPFormula.sizeList Γ + ψ.size := by
  rw [ModPFormula.sizeList_eq_sum_map, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← ModPFormula.sizeList_eq_sum_map]

private lemma deriv_mod_step_axiom {p ℓ : ℕ} {σ : Type*} {H : Finset (ModPFormula p σ)}
    (i : ZMod p) (Γ : List (ModPFormula p σ)) (ψ : ModPFormula p σ)
    (hd : max (ModPFormula.depthList Γ) ψ.depth + 6 ≤ ℓ) :
    DerivAt p H ℓ ((ModPFormula.mod i (Γ ++ [ψ])).iff
      (((ModPFormula.mod i Γ).and ψ.neg).or ((ModPFormula.mod (i - 1) Γ).and ψ)))
      (6 * ModPFormula.sizeList Γ + 6 * ψ.size + 19) := by
  refine .mono (.modAx (Or.inr (Or.inr ⟨i, Γ, ψ, rfl⟩)) ?_) ?_
  · rw [depth_mod_iff_axiom]; exact hd
  · simp only [ModPFormula.iff_def, ModPFormula.imp_def, ModPFormula.size_and, ModPFormula.size_or,
      ModPFormula.size_neg, ModPFormula.size_mod, sizeList_append_singleton]
    omega

private lemma deriv_mod_step1 {p ℓ : ℕ} {σ : Type*} {H : Finset (ModPFormula p σ)}
    (i : ZMod p) (Γ : List (ModPFormula p σ)) (ψ : ModPFormula p σ)
    (hd : max (ModPFormula.depthList Γ) ψ.depth + 6 ≤ ℓ) :
    DerivAt p H ℓ ((ModPFormula.mod i (Γ ++ [ψ])).neg.or (ψ.or (ModPFormula.mod i Γ)))
      (8 * ModPFormula.sizeList Γ + 8 * ψ.size + 26) := by
  have hax := deriv_mod_step_axiom (H := H) i Γ ψ hd
  have hρ : ((ModPFormula.mod i (Γ ++ [ψ])).neg.or (ψ.or (ModPFormula.mod i Γ))).depth ≤ ℓ := by
    simp only [ModPFormula.depth_or, ModPFormula.orSubdepth_neg, ModPFormula.orSubdepth_or,
      ModPFormula.orSubdepth_mod, ModPFormula.depth_mod, ModPFormula.depthList_append,
      ModPFormula.depthList_cons, ModPFormula.depthList_nil]
    have hψ := ModPFormula.orSubdepth_le_depth ψ
    omega
  refine .mono (deriv_rule1 49 (by decide)
    (mkRho4 (.mod i (Γ ++ [ψ])) (.mod i Γ) ψ (.mod (i - 1) Γ)) hax rfl rfl hρ) ?_
  simp only [ModPFormula.size_or, ModPFormula.size_neg, ModPFormula.size_mod,
    sizeList_append_singleton]
  omega

private lemma deriv_mod_step2 {p ℓ : ℕ} {σ : Type*} {H : Finset (ModPFormula p σ)}
    (i : ZMod p) (Γ : List (ModPFormula p σ)) (ψ : ModPFormula p σ)
    (hd : max (ModPFormula.depthList Γ) ψ.depth + 6 ≤ ℓ) :
    DerivAt p H ℓ ((ModPFormula.mod i (Γ ++ [ψ])).neg.or (ψ.neg.or (ModPFormula.mod (i - 1) Γ)))
      (8 * ModPFormula.sizeList Γ + 8 * ψ.size + 26) := by
  have hax := deriv_mod_step_axiom (H := H) i Γ ψ hd
  have hρ :
      ((ModPFormula.mod i (Γ ++ [ψ])).neg.or (ψ.neg.or (ModPFormula.mod (i - 1) Γ))).depth ≤ ℓ := by
    simp only [ModPFormula.depth_or, ModPFormula.orSubdepth_neg, ModPFormula.orSubdepth_or,
      ModPFormula.orSubdepth_mod, ModPFormula.depth_mod, ModPFormula.depthList_append,
      ModPFormula.depthList_cons, ModPFormula.depthList_nil]
    omega
  refine .mono (deriv_rule1 50 (by decide)
    (mkRho4 (.mod i (Γ ++ [ψ])) (.mod i Γ) ψ (.mod (i - 1) Γ)) hax rfl rfl hρ) ?_
  simp only [ModPFormula.size_or, ModPFormula.size_neg, ModPFormula.size_mod,
    sizeList_append_singleton]
  omega

private lemma deriv_mod_step3 {p ℓ : ℕ} {σ : Type*} {H : Finset (ModPFormula p σ)}
    (i : ZMod p) (Γ : List (ModPFormula p σ)) (ψ : ModPFormula p σ)
    (hd : max (ModPFormula.depthList Γ) ψ.depth + 6 ≤ ℓ) :
    DerivAt p H ℓ ((ModPFormula.mod i Γ).neg.or (ψ.or (ModPFormula.mod i (Γ ++ [ψ]))))
      (8 * ModPFormula.sizeList Γ + 8 * ψ.size + 26) := by
  have hax := deriv_mod_step_axiom (H := H) i Γ ψ hd
  have hρ :
      ((ModPFormula.mod i Γ).neg.or (ψ.or (ModPFormula.mod i (Γ ++ [ψ])))).depth ≤ ℓ := by
    simp only [ModPFormula.depth_or, ModPFormula.orSubdepth_neg, ModPFormula.orSubdepth_or,
      ModPFormula.orSubdepth_mod, ModPFormula.depth_mod, ModPFormula.depthList_append,
      ModPFormula.depthList_cons, ModPFormula.depthList_nil]
    have hψ := ModPFormula.orSubdepth_le_depth ψ
    omega
  refine .mono (deriv_rule1 51 (by decide)
    (mkRho4 (.mod i (Γ ++ [ψ])) (.mod i Γ) ψ (.mod (i - 1) Γ)) hax rfl rfl hρ) ?_
  simp only [ModPFormula.size_or, ModPFormula.size_neg, ModPFormula.size_mod,
    sizeList_append_singleton]
  omega

private lemma deriv_mod_step4 {p ℓ : ℕ} {σ : Type*} {H : Finset (ModPFormula p σ)}
    (i : ZMod p) (Γ : List (ModPFormula p σ)) (ψ : ModPFormula p σ)
    (hd : max (ModPFormula.depthList Γ) ψ.depth + 6 ≤ ℓ) :
    DerivAt p H ℓ
      ((ModPFormula.mod (i - 1) Γ).neg.or (ψ.neg.or (ModPFormula.mod i (Γ ++ [ψ]))))
      (8 * ModPFormula.sizeList Γ + 8 * ψ.size + 26) := by
  have hax := deriv_mod_step_axiom (H := H) i Γ ψ hd
  have hρ :
      ((ModPFormula.mod (i - 1) Γ).neg.or (ψ.neg.or (ModPFormula.mod i (Γ ++ [ψ])))).depth ≤ ℓ := by
    simp only [ModPFormula.depth_or, ModPFormula.orSubdepth_neg, ModPFormula.orSubdepth_or,
      ModPFormula.orSubdepth_mod, ModPFormula.depth_mod, ModPFormula.depthList_append,
      ModPFormula.depthList_cons, ModPFormula.depthList_nil]
    omega
  refine .mono (deriv_rule1 52 (by decide)
    (mkRho4 (.mod i (Γ ++ [ψ])) (.mod i Γ) ψ (.mod (i - 1) Γ)) hax rfl rfl hρ) ?_
  simp only [ModPFormula.size_or, ModPFormula.size_neg, ModPFormula.size_mod,
    sizeList_append_singleton]
  omega

/-- Derive `φ.neg` from `ModPFormula.mod 0 [φ]` in `demorganFrege` at depth `ℓ ≥ φ.depth + 6`. -/
theorem deriv_neg_of_mod0_singleton {p ℓ : ℕ} [Fact p.Prime] {σ : Type*}
    {H : Finset (ModPFormula p σ)} {φ : ModPFormula p σ} {S : ℕ}
    (hdφ : φ.depth + 6 ≤ ℓ) (hmod : DerivAt p H ℓ (ModPFormula.mod 0 [φ]) S) :
    DerivAt p H ℓ φ.neg (S + 11 * φ.size + 35) := by
  have hne : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hax0 : DerivAt p H ℓ ((ModPFormula.mod (-1) ([] : List (ModPFormula p σ))).neg) 2 :=
    .modAx (isModPAx_empty_ne p hne) (by simp; omega)
  have hax2 : DerivAt p H ℓ
      ((ModPFormula.mod 0 ([] ++ [φ])).neg.or (φ.neg.or (ModPFormula.mod (0 - 1) [])))
      (8 * φ.size + 26) := by
    have hst := deriv_mod_step2 (p := p) (H := H) (ℓ := ℓ) 0 [] φ
      (by simp only [ModPFormula.depthList_nil, Nat.zero_max]; exact hdφ)
    simpa only [ModPFormula.sizeList_nil, mul_zero, zero_add] using hst
  simp only [List.nil_append, zero_sub] at hax2
  have h1 : DerivAt p H ℓ (φ.neg.or (ModPFormula.mod (-1) []))
      (S + (8 * φ.size + 26) + (φ.size + 3)) :=
    .mono (.rule2 2 (by decide) (mkRho4 (.mod 0 [φ]) (φ.neg.or (.mod (-1) [])) φ φ)
      hmod hax2 rfl (rfl : φ.neg.or (.mod (-1) []) = _) (by simp; omega)) (by simp)
  have h2 : DerivAt p H ℓ ((ModPFormula.mod (-1) []).or φ.neg)
      (S + (8 * φ.size + 26) + (φ.size + 3) + (φ.size + 3)) :=
    .mono (deriv_rule1 8 (by decide) (mkRho4 φ.neg (.mod (-1) []) φ φ) h1 rfl
      (rfl : (ModPFormula.mod (-1) []).or φ.neg = _) (by simp; omega)) (by simp; omega)
  have h3 : DerivAt p H ℓ φ.neg
      ((S + (8 * φ.size + 26) + (φ.size + 3) + (φ.size + 3)) + 2 + (φ.size + 1)) :=
    .rule2 25 (by decide) (mkRho4 (.mod (-1) []) φ.neg φ φ) h2 hax0 rfl
      (rfl : φ.neg = _) (by simp; omega)
  exact .mono h3 (by omega)

/-- Derive `ModPFormula.mod 0 [φ]` from `φ.neg` in `demorganFrege` at depth `ℓ ≥ φ.depth + 6`. -/
theorem deriv_mod0_singleton_of_neg {p ℓ : ℕ} {σ : Type*}
    {H : Finset (ModPFormula p σ)} {φ : ModPFormula p σ} {S : ℕ}
    (hdφ : φ.depth + 6 ≤ ℓ) (hneg : DerivAt p H ℓ φ.neg S) :
    DerivAt p H ℓ (ModPFormula.mod 0 [φ]) (S + 9 * φ.size + 28) := by
  have hax0 : DerivAt p H ℓ (ModPFormula.mod 0 ([] : List (ModPFormula p σ))) 1 :=
    .modAx (isModPAx_empty_zero p) (by simp; omega)
  have hax3 : DerivAt p H ℓ
      ((ModPFormula.mod 0 []).neg.or (φ.or (ModPFormula.mod 0 ([] ++ [φ]))))
      (8 * φ.size + 26) := by
    have hst := deriv_mod_step3 (p := p) (H := H) (ℓ := ℓ) 0 [] φ
      (by simp only [ModPFormula.depthList_nil, Nat.zero_max]; exact hdφ)
    simpa only [ModPFormula.sizeList_nil, mul_zero, zero_add] using hst
  simp only [List.nil_append] at hax3
  have hres : DerivAt p H ℓ (ModPFormula.mod 0 [φ])
      ((8 * φ.size + 26) + S + 1 + (φ.size + 1)) :=
    .rule3 33 (by decide) (mkRho4 (.mod 0 []) φ (.mod 0 [φ]) φ) hax3 hneg hax0 rfl
      (rfl : ModPFormula.mod 0 [φ] = _) (by simp; omega)
  exact .mono hres (by omega)

/-- Total size of a list of unit-size formulas equals its length. -/
theorem sizeList_eq_length {p : ℕ} {σ : Type*} {l : List (ModPFormula p σ)}
    (hl : ∀ ψ ∈ l, ψ.size = 1) : ModPFormula.sizeList l = l.length := by
  induction l with
  | nil => rfl
  | cons ψ l ih =>
    simp [hl ψ List.mem_cons_self, ih fun χ hχ ↦ hl χ (List.mem_cons_of_mem _ hχ), Nat.add_comm]

/-- Maximum depth of a list of depth-`0` formulas is `0`. -/
theorem depthList_eq_zero {p : ℕ} {σ : Type*} {l : List (ModPFormula p σ)}
    (hl : ∀ ψ ∈ l, ψ.depth = 0) : ModPFormula.depthList l = 0 := by
  induction l with
  | nil => rfl
  | cons ψ l ih =>
    simp [hl ψ List.mem_cons_self, ih fun χ hχ ↦ hl χ (List.mem_cons_of_mem _ hχ)]

/-- Boolean recognizer for the syntactic constant `ModPFormula.const true`. -/
def isConstTrueFormula {p : ℕ} {σ : Type*} : ModPFormula p σ → Bool
  | .const true => true | _ => false

/-- Backward induction deriving `(ModPFormula.mod i Γ).neg.or C` when `i` differs modulo `p` from
the count of `ModPFormula.const true` entries in `Γ` and every other entry implies `C`. -/
theorem deriv_mod_backward_list {p ℓ : ℕ} {σ : Type*}
    {H : Finset (ModPFormula p σ)} {C : ModPFormula p σ}
    (hdC : C.depth + 1 ≤ ℓ) (hℓ : 6 ≤ ℓ) {M : ℕ}
    (Γ : List (ModPFormula p σ)) (hΓ : ∀ ψ ∈ Γ, ψ.depth = 0 ∧ ψ.size = 1)
    (hstep : ∀ ψ ∈ Γ,
      ψ = .const true ∨ (isConstTrueFormula ψ = false ∧ DerivAt p H ℓ (ψ.neg.or C) M))
    (i : ZMod p) (hi : i ≠ ((Γ.countP isConstTrueFormula : ℕ) : ZMod p)) :
    DerivAt p H ℓ ((ModPFormula.mod i Γ).neg.or C)
      ((Γ.length + 2) * (M + 12 * Γ.length + 4 * C.size + 45)) := by
  induction Γ using List.reverseRecOn generalizing i with
  | nil =>
    have hax : DerivAt p H ℓ ((ModPFormula.mod i ([] : List (ModPFormula p σ))).neg) 2 :=
      .modAx (isModPAx_empty_ne p (by simpa using hi)) (by simp; omega)
    have hw := deriv_or_left C hax (by
      simp; have := ModPFormula.orSubdepth_le_depth C; omega)
    exact .mono hw (by simp; omega)
  | append_singleton Γ ψ ih =>
    have hΓ' : ∀ χ ∈ Γ, χ.depth = 0 ∧ χ.size = 1 := fun χ hχ ↦ hΓ χ (by simp [hχ])
    have hψ : ψ.depth = 0 ∧ ψ.size = 1 := hΓ ψ (by simp)
    have hstep' : ∀ χ ∈ Γ,
        χ = .const true ∨ (isConstTrueFormula χ = false ∧ DerivAt p H ℓ (χ.neg.or C) M) :=
      fun χ hχ ↦ hstep χ (by simp [hχ])
    have hd_goal : ((ModPFormula.mod i (Γ ++ [ψ])).neg.or C).depth ≤ ℓ := by
      simp [depthList_eq_zero (fun χ hχ ↦ (hΓ χ hχ).1)]
      have := ModPFormula.orSubdepth_le_depth C; omega
    rcases hstep ψ (by simp) with rfl | ⟨hnotT, hψC⟩
    · have hi' : i - 1 ≠ ((Γ.countP isConstTrueFormula : ℕ) : ZMod p) := fun heq ↦ hi <| by
        simp only [List.countP_append, List.countP_cons, List.countP_nil, isConstTrueFormula,
          ↓reduceIte, zero_add, Nat.cast_add, Nat.cast_one]
        exact eq_add_of_sub_eq heq
      have ih' := ih hΓ' hstep' (i - 1) hi'
      have hax2 : DerivAt p H ℓ
          ((ModPFormula.mod i (Γ ++ [.const true])).neg.or
            ((ModPFormula.const true).neg.or (ModPFormula.mod (i - 1) Γ)))
          (8 * Γ.length + 34) := by
        have hst := deriv_mod_step2 (p := p) (H := H) (ℓ := ℓ) i Γ (.const true)
          (by rw [depthList_eq_zero (fun χ hχ ↦ (hΓ' χ hχ).1), ModPFormula.depth_const, max_self]
              exact hℓ)
        simpa only [sizeList_eq_length (fun χ hχ ↦ (hΓ' χ hχ).2), ModPFormula.size_const] using hst
      have hres : DerivAt p H ℓ ((ModPFormula.mod i (Γ ++ [.const true])).neg.or C) _ :=
        .rule3 32 (by decide)
          (mkRho4 (ModPFormula.mod i (Γ ++ [ModPFormula.const true])) (.const true)
            (ModPFormula.mod (i - 1) Γ) C)
          hax2 deriv_const_true ih' rfl
          (rfl : (ModPFormula.mod i (Γ ++ [.const true])).neg.or C = _) hd_goal
      refine .mono hres ?_
      simp [sizeList_eq_length (fun χ hχ ↦ (hΓ χ hχ).2)]; nlinarith
    · have hnot_true : ψ ≠ .const true := fun hEq ↦ by simp [hEq, isConstTrueFormula] at hnotT
      have hi' : i ≠ ((Γ.countP isConstTrueFormula : ℕ) : ZMod p) := fun heq ↦ hi <| by
        simp only [List.countP_append, List.countP_cons, List.countP_nil, hnotT,
          Bool.false_eq_true, ↓reduceIte, add_zero]
        exact heq
      have ih' := ih hΓ' hstep' i hi'
      have hax1 : DerivAt p H ℓ
          ((ModPFormula.mod i (Γ ++ [ψ])).neg.or (ψ.or (ModPFormula.mod i Γ)))
          (8 * Γ.length + 34) := by
        have hst := deriv_mod_step1 (p := p) (H := H) (ℓ := ℓ) i Γ ψ
          (by rw [depthList_eq_zero (fun χ hχ ↦ (hΓ' χ hχ).1), hψ.1, max_self]; exact hℓ)
        simpa only [sizeList_eq_length (fun χ hχ ↦ (hΓ' χ hχ).2), hψ.2] using hst
      have hres : DerivAt p H ℓ ((ModPFormula.mod i (Γ ++ [ψ])).neg.or C) _ :=
        .rule3 31 (by decide) (mkRho4 (.mod i (Γ ++ [ψ])) ψ (.mod i Γ) C)
          hax1 ih' hψC rfl (rfl : (ModPFormula.mod i (Γ ++ [ψ])).neg.or C = _) hd_goal
      refine .mono hres ?_
      simp [sizeList_eq_length (fun χ hχ ↦ (hΓ χ hχ).2)]; nlinarith

/-- Forward accumulation deriving `A.or (ModPFormula.mod (Γ.countP tag) Γ)` from conditional
derivations of `A.or ψ` (when `tag ψ = true`) and `A.or ψ.neg` (when `tag ψ = false`). -/
theorem deriv_mod_forward_ctx {p ℓ : ℕ} {σ : Type*}
    {H : Finset (ModPFormula p σ)} {A : ModPFormula p σ}
    (hdA : A.depth + 1 ≤ ℓ) (hℓ : 6 ≤ ℓ) {M : ℕ}
    (tag : ModPFormula p σ → Bool)
    (Γ : List (ModPFormula p σ)) (hΓ : ∀ ψ ∈ Γ, ψ.depth = 0 ∧ ψ.size = 1)
    (htag : ∀ ψ ∈ Γ, if tag ψ then DerivAt p H ℓ (A.or ψ) M else DerivAt p H ℓ (A.or ψ.neg) M) :
    DerivAt p H ℓ (A.or (ModPFormula.mod ((Γ.countP tag : ℕ) : ZMod p) Γ))
      ((Γ.length + 2) * (M + 12 * Γ.length + 2 * A.size + 45)) := by
  induction Γ using List.reverseRecOn with
  | nil =>
    have hax : DerivAt p H ℓ (ModPFormula.mod 0 ([] : List (ModPFormula p σ))) 1 :=
      .modAx (isModPAx_empty_zero p) (by simp; omega)
    have hw := deriv_or_right A hax (by
      simp; have := ModPFormula.orSubdepth_le_depth A; omega)
    simpa using .mono hw (by simp; omega)
  | append_singleton Γ ψ ih =>
    have hΓ' : ∀ χ ∈ Γ, χ.depth = 0 ∧ χ.size = 1 := fun χ hχ ↦ hΓ χ (by simp [hχ])
    have hψ : ψ.depth = 0 ∧ ψ.size = 1 := hΓ ψ (by simp)
    have ih' := ih hΓ' (fun χ hχ ↦ htag χ (by simp [hχ]))
    have hψtag := htag ψ (by simp)
    set k : ZMod p := ((Γ.countP tag : ℕ) : ZMod p)
    cases htb : tag ψ
    · simp only [htb, Bool.false_eq_true, ↓reduceIte] at hψtag
      have hcnt : (((Γ ++ [ψ]).countP tag : ℕ) : ZMod p) = k := by
        simp [List.countP_append, htb, k]
      rw [hcnt]
      have hd_goal : (A.or (ModPFormula.mod k (Γ ++ [ψ]))).depth ≤ ℓ := by
        simp [depthList_eq_zero (fun χ hχ ↦ (hΓ χ hχ).1)]
        have := ModPFormula.orSubdepth_le_depth A; omega
      have hax3 : DerivAt p H ℓ
          ((ModPFormula.mod k Γ).neg.or (ψ.or (ModPFormula.mod k (Γ ++ [ψ]))))
          (8 * Γ.length + 34) := by
        have hst := deriv_mod_step3 (p := p) (H := H) (ℓ := ℓ) k Γ ψ
          (by rw [depthList_eq_zero (fun χ hχ ↦ (hΓ' χ hχ).1), hψ.1, max_self]; exact hℓ)
        simpa only [sizeList_eq_length (fun χ hχ ↦ (hΓ' χ hχ).2), hψ.2] using hst
      have hres : DerivAt p H ℓ (A.or (ModPFormula.mod k (Γ ++ [ψ]))) _ :=
        .rule3 37 (by decide) (mkRho4 A (.mod k Γ) ψ (.mod k (Γ ++ [ψ])))
          ih' hψtag hax3 rfl (rfl : A.or (ModPFormula.mod k (Γ ++ [ψ])) = _) hd_goal
      refine .mono hres ?_
      simp [sizeList_eq_length (fun χ hχ ↦ (hΓ χ hχ).2)]; nlinarith
    · simp only [htb, ↓reduceIte] at hψtag
      have hcnt : (((Γ ++ [ψ]).countP tag : ℕ) : ZMod p) = k + 1 := by
        simp [List.countP_append, htb, k]
      rw [hcnt]
      have hd_goal : (A.or (ModPFormula.mod (k + 1) (Γ ++ [ψ]))).depth ≤ ℓ := by
        simp [depthList_eq_zero (fun χ hχ ↦ (hΓ χ hχ).1)]
        have := ModPFormula.orSubdepth_le_depth A; omega
      have hax4 : DerivAt p H ℓ
          ((ModPFormula.mod k Γ).neg.or (ψ.neg.or (ModPFormula.mod (k + 1) (Γ ++ [ψ]))))
          (8 * Γ.length + 34) := by
        have hstep4 := deriv_mod_step4 (p := p) (H := H) (ℓ := ℓ) (k + 1) Γ ψ
          (by rw [depthList_eq_zero (fun χ hχ ↦ (hΓ' χ hχ).1), hψ.1, max_self]; exact hℓ)
        rw [add_sub_cancel_right] at hstep4
        simpa only [sizeList_eq_length (fun χ hχ ↦ (hΓ' χ hχ).2), hψ.2] using hstep4
      have hres : DerivAt p H ℓ (A.or (ModPFormula.mod (k + 1) (Γ ++ [ψ]))) _ :=
        .rule3 38 (by decide) (mkRho4 A (.mod k Γ) ψ (.mod (k + 1) (Γ ++ [ψ])))
          ih' hψtag hax4 rfl (rfl : A.or (ModPFormula.mod (k + 1) (Γ ++ [ψ])) = _) hd_goal
      refine .mono hres ?_
      simp [sizeList_eq_length (fun χ hχ ↦ (hΓ χ hχ).2)]; nlinarith

/-- Derivation of the characteristic-$p$ identity $\mathrm{MOD}_{p, 0}(v, \dots, v)$ ($p$ copies
of the propositional variable `v`) in `demorganFrege` at depth `ℓ ≥ 6` with size
`≤ 25 * (p + 2)^2`. -/
theorem deriv_mod0_replicate_p {p ℓ : ℕ} {σ : Type*}
    {H : Finset (ModPFormula p σ)} (hℓ : 6 ≤ ℓ) (v : σ) :
    DerivAt p H ℓ (ModPFormula.mod 0 (List.replicate p (.var v))) (25 * (p + 2) ^ 2) := by
  let x : ModPFormula p σ := .var v
  have hrep : ∀ k : ℕ, ∀ χ ∈ List.replicate k x, χ.depth = 0 ∧ χ.size = 1 := by
    intro k χ hχ; obtain rfl := List.eq_of_mem_replicate hχ; simp [x]
  have hpos : ∀ k : ℕ,
      DerivAt p H ℓ (x.or (ModPFormula.mod 0 (List.replicate k x)))
        ((k + 1) * (9 * k + 40)) := by
    intro k; induction k with
    | zero =>
      have h0 : DerivAt p H ℓ (ModPFormula.mod 0 ([] : List (ModPFormula p σ))) 1 :=
        .modAx (isModPAx_empty_zero p) (by simp; omega)
      exact .mono (deriv_or_right x h0 (by simp [x]; omega)) (by simp [x])
    | succ k ih =>
      rw [List.replicate_succ']
      have hk1 : ∀ χ ∈ List.replicate k x ++ [x], χ.depth = 0 ∧ χ.size = 1 := by
        intro χ hχ; exact hrep (k + 1) χ (by simpa [List.replicate_succ'] using hχ)
      have hax3 : DerivAt p H ℓ
          ((ModPFormula.mod 0 (List.replicate k x)).neg.or
            (x.or (ModPFormula.mod 0 (List.replicate k x ++ [x])))) (8 * k + 34) := by
        have hst := deriv_mod_step3 (p := p) (H := H) (ℓ := ℓ) 0 (List.replicate k x) x
          (by rw [depthList_eq_zero (fun χ hχ ↦ (hrep k χ hχ).1)]; simp only [x,
            ModPFormula.depth_var, max_self]; exact hℓ)
        simpa only [sizeList_eq_length (fun χ hχ ↦ (hrep k χ hχ).2),
          List.length_replicate, x, ModPFormula.size_var] using hst
      have hstep : DerivAt p H ℓ (x.or (ModPFormula.mod 0 (List.replicate k x ++ [x]))) _ :=
        .rule2 35 (by decide)
          (mkRho4 x (.mod 0 (List.replicate k x)) (.mod 0 (List.replicate k x ++ [x])) x)
          ih hax3 rfl (rfl : x.or (ModPFormula.mod 0 (List.replicate k x ++ [x])) = _)
          (by simp [depthList_eq_zero (fun χ hχ ↦ (hk1 χ hχ).1), x]; omega)
      refine .mono hstep ?_
      simp [sizeList_eq_length (fun χ hχ ↦ (hk1 χ hχ).2), x]; nlinarith
  have hneg : ∀ k : ℕ,
      DerivAt p H ℓ (x.neg.or (ModPFormula.mod (k : ZMod p) (List.replicate k x)))
        ((k + 1) * (9 * k + 42)) := by
    intro k; induction k with
    | zero =>
      have h0 : DerivAt p H ℓ (ModPFormula.mod 0 ([] : List (ModPFormula p σ))) 1 :=
        .modAx (isModPAx_empty_zero p) (by simp; omega)
      simpa using .mono (deriv_or_right x.neg h0 (by simp [x]; omega)) (by simp [x])
    | succ k ih =>
      rw [List.replicate_succ', Nat.cast_add, Nat.cast_one]
      have hk1 : ∀ χ ∈ List.replicate k x ++ [x], χ.depth = 0 ∧ χ.size = 1 := by
        intro χ hχ; exact hrep (k + 1) χ (by simpa [List.replicate_succ'] using hχ)
      have hax4 : DerivAt p H ℓ
          ((ModPFormula.mod (k : ZMod p) (List.replicate k x)).neg.or
            (x.neg.or (ModPFormula.mod ((k : ZMod p) + 1) (List.replicate k x ++ [x]))))
          (8 * k + 34) := by
        have hstep4 := deriv_mod_step4 (p := p) (H := H) (ℓ := ℓ) ((k : ZMod p) + 1)
          (List.replicate k x) x
          (by rw [depthList_eq_zero (fun χ hχ ↦ (hrep k χ hχ).1)]; simp only [x,
            ModPFormula.depth_var, max_self]; exact hℓ)
        rw [add_sub_cancel_right] at hstep4
        simpa only [sizeList_eq_length (fun χ hχ ↦ (hrep k χ hχ).2),
          List.length_replicate, x, ModPFormula.size_var] using hstep4
      have hstep : DerivAt p H ℓ
          (x.neg.or (ModPFormula.mod ((k : ZMod p) + 1) (List.replicate k x ++ [x]))) _ :=
        .rule2 36 (by decide)
          (mkRho4 x (.mod (k : ZMod p) (List.replicate k x))
            (.mod ((k : ZMod p) + 1) (List.replicate k x ++ [x])) x)
          ih hax4 rfl
          (rfl : x.neg.or (ModPFormula.mod ((k : ZMod p) + 1) (List.replicate k x ++ [x])) = _)
          (by simp [depthList_eq_zero (fun χ hχ ↦ (hk1 χ hχ).1), x]; omega)
      refine .mono hstep ?_
      simp [sizeList_eq_length (fun χ hχ ↦ (hk1 χ hχ).2), x]; nlinarith
  have hp0 := hpos p
  have hn0 := hneg p
  rw [ZMod.natCast_self] at hn0
  have hfin : DerivAt p H ℓ (ModPFormula.mod 0 (List.replicate p x)) _ :=
    .rule2 44 (by decide) (mkRho4 x (.mod 0 (List.replicate p x)) x x) hp0 hn0 rfl
      (rfl : ModPFormula.mod 0 (List.replicate p x) = _)
      (by simp [depthList_eq_zero (fun χ hχ ↦ (hrep p χ hχ).1)]; omega)
  refine .mono hfin ?_
  rw [ModPFormula.size_mod, sizeList_eq_length (fun χ hχ ↦ (hrep p χ hχ).2), List.length_replicate]
  cases p with
  | zero => decide
  | succ q => nlinarith

end ModPCombinators

end ProofComplexity
